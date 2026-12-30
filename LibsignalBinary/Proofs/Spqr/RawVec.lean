/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5GrowOne2Decomp
import GeneratedLean.VDec.SpqrV5GrowOne3Decomp
import GeneratedLean.VDec.SpqrV5GrowOne4Decomp
import GeneratedLean.VDec.SpqrV5GrowOne5Decomp
import GeneratedLean.VDec.SpqrV5GrowOne6Decomp

/-!
# SPQR v1.6.0 `RawVec<T>::grow_one` Monomorphizations (`LibsignalBinary.Proofs.Spqr.RawVec`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for all five exported `RawVec<T>::grow_one`
monomorphizations in `SpqrAtoms` using ProofLib V5 (`MidProg` + `Arm64ProgLinked`):
- `RawVec<GF16>::grow_one` (`align = 2, size = 2`),
- `RawVec<Pt>::grow_one` (`align = 2, size = 4`),
- `RawVec<&[Pt]>::grow_one` (`align = 8, size = 16`),
- `RawVec<Poly>::grow_one` (`align = 8, size = 24`),
- `RawVec<ChainEpoch>::grow_one` (`align = 8, size = 112`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.RawVec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs SepProp SepPersistent Entails
  ptsTo ptsToU64 ptsToUninit emp sepExists_intro sepExists_elim sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlReallocSpec
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  spqrFinishGrowAtom spqrDoReserveAtom bv_max_if
  finishGrowFreshUnifiedSpec finishGrowReallocUnifiedSpec
  spqr_finish_grow_fresh_unified_atom_ok spqr_finish_grow_realloc_unified_atom_ok
)
open LibsignalBinary.Generated.Spqr (
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBSAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBSAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecRSNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBUAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4PolyE8grow_oneBSAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE8grow_oneBQAtom
)

/-! ## 1. Symbols, Atoms, & Placement Bundle -/

@[expose] def growOneGf16Sym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBS_"

@[expose] def growOnePtSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBS_"

@[expose] def growOnePtSliceSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecRSNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBU_"

@[expose] def growOnePolySym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4PolyE8grow_oneBS_"

@[expose] def growOneChainEpochSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE8grow_oneBQ_"

abbrev growOneGf16Atom :=
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBSAtom
abbrev growOnePtAtom :=
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBSAtom
abbrev growOnePtSliceAtom :=
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecRSNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBUAtom
abbrev growOnePolyAtom :=
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4PolyE8grow_oneBSAtom
abbrev growOneChainEpochAtom :=
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE8grow_oneBQAtom

/-- Veneer and symbol-binding invariants for `Spqr`'s `RawVec` growth atoms. -/
structure SpqrRawVecPlacement (pl : LinkPlacement) : Prop where
  ven_fg_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none := by decide
  ven_fg_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none := by decide
  ven_fg_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none := by decide
  ven_do_res_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none := by decide
  ven_grow_gf16_fg : pl.veneerAt growOneGf16Atom.id 0x38 = none := by decide
  ven_grow_pt_fg : pl.veneerAt growOnePtAtom.id 0x38 = none := by decide
  ven_grow_ptslice_fg : pl.veneerAt growOnePtSliceAtom.id 0x38 = none := by decide
  ven_grow_poly_fg : pl.veneerAt growOnePolyAtom.id 0x38 = none := by decide
  ven_grow_epoch_fg : pl.veneerAt growOneChainEpochAtom.id 0x38 = none := by decide
  sym_grow_gf16 : pl.symAddr growOneGf16Sym = pl.atomAddr growOneGf16Atom.id := by decide
  sym_grow_pt : pl.symAddr growOnePtSym = pl.atomAddr growOnePtAtom.id := by decide
  sym_grow_ptslice : pl.symAddr growOnePtSliceSym = pl.atomAddr growOnePtSliceAtom.id := by decide
  sym_grow_poly : pl.symAddr growOnePolySym = pl.atomAddr growOnePolyAtom.id := by decide
  sym_grow_epoch : pl.symAddr growOneChainEpochSym = pl.atomAddr growOneChainEpochAtom.id := by decide

/-- Persistent code-atom bundle for `Spqr`'s `RawVec` growth routines. -/
@[expose] def SpqrRawVecCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded spqrFinishGrowAtom pl ∗
  CodeAtomLoaded spqrDoReserveAtom pl ∗
  CodeAtomLoaded growOneGf16Atom pl ∗
  CodeAtomLoaded growOnePtAtom pl ∗
  CodeAtomLoaded growOnePtSliceAtom pl ∗
  CodeAtomLoaded growOnePolyAtom pl ∗
  CodeAtomLoaded growOneChainEpochAtom pl

instance instSepPersistentSpqrRawVecCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrRawVecCodeCtx pl) := by
  unfold SpqrRawVecCodeCtx; infer_instance

/-! ## 2. `RawVec<T>::grow_one` Contracts & Five Monomorphizations -/

/-- New capacity computed by `RawVec<T>::grow_one` for `2 ≤ elemSize ≤ 1024`: `max(2 * oldCap, 4)`. -/
@[expose] def rawVecGrowOneCap (oldCap : Nat) : Nat :=
  Nat.max (2 * oldCap) 4

/-- Parametric initial-allocation contract for `RawVec<T>::grow_one` when `oldCap = 0` (`newCap = 4`).
Definitionally (`rfl`) equal to `rawVecGrowOneFreshSpec` at `(MAX_MALLOC_REQ, mallocPhysCost, mallocSlotsCost)`. -/
@[expose] def rawVecGrowOneFreshUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newReq ≤ maxReq ∧
      allocPhys newReq ≤ physAvail ∧ allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq)

#derive_abi_frames rawVecGrowOneFreshUnifiedSpec

/-- Non-OOM initial-allocation contract for `RawVec<T>::grow_one` when `oldCap = 0` (`newCap = 4`). -/
@[expose] def rawVecGrowOneFreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newReq ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost newReq ≤ physAvail ∧ mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - mallocPhysCost newReq) (slotsAvail - mallocSlotsCost newReq)

#derive_abi_frames rawVecGrowOneFreshSpec

/-- Parametric growth contract for `RawVec<T>::grow_one` when `1 ≤ oldCap` (`newCap = max(2 * oldCap, 4)`).
Definitionally (`rfl`) equal to `rawVecGrowOneGrowSpec` at `(MAX_MALLOC_REQ, reallocPhysCost, reallocSlotsCost, freePhysRefund)`. -/
@[expose] def rawVecGrowOneGrowUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ newReq ≤ maxReq ∧
      reallocPhys newReq ≤ physAvail ∧ reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhys newReq + freeRefund oldReq) (slotsAvail - reallocSlots newReq)

#derive_abi_frames rawVecGrowOneGrowUnifiedSpec

/-- Non-OOM growth contract for `RawVec<T>::grow_one` when `1 ≤ oldCap` (`newCap = max(2 * oldCap, 4)`). -/
@[expose] def rawVecGrowOneGrowSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ newReq ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newReq ≤ physAvail ∧ reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq)
        (slotsAvail - reallocSlotsCost newReq)

#derive_abi_frames rawVecGrowOneGrowSpec

/-! ### 2.0 Parametric ProofLib V5 Core for `RawVec<T>::grow_one` -/

section V5Core

open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open GeneratedLean.VDec.SpqrV5GrowOne2Decomp (spqrGrowOne2_atom_ok)
open GeneratedLean.VDec.SpqrV5GrowOne3Decomp (spqrGrowOne3_atom_ok)
open GeneratedLean.VDec.SpqrV5GrowOne4Decomp (spqrGrowOne4_atom_ok)
open GeneratedLean.VDec.SpqrV5GrowOne5Decomp (spqrGrowOne5_ccTable spqrGrowOne5_hints spqrGrowOne5_atom_ok)
open GeneratedLean.VDec.SpqrV5GrowOne6Decomp (spqrGrowOne6_atom_ok)

/-- Shared 3-block L1 CFG for all five `RawVec<T>::grow_one` monomorphizations,
parameterized by `(elemAlign, elemSize)`. Equal (`rfl`) to `spqrGrowOne{2..6}_l1`. -/
private def growOneFn (elemAlign elemSize : BitVec 32) : V4Fn :=
  { cc := 0, allocas := [{ size := 32, align := 16 }], entry := 0, blocks := [
    { params := [.int .w64]
      ops := [
        .pure (.allocaAddr 0 32) [], .load .w64 1,
        .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [3, 0], .load .w64 0,
        .pure (.const .w32 4#32) [], .pure (.zext .w32 .w64) [0],
        .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 8],
        .pure (.allocaAddr 0 8) [],
        .pure (.const .w32 elemAlign) [], .pure (.zext .w32 .w64) [0],
        .pure (.const .w32 elemSize) [], .pure (.zext .w32 .w64) [0],
        .pure (.const .w64 1#64) [], .pure (.bin .shl .w64) [13, 0],
        .pure (.const .w64 4#64) [], .pure (.bin .sub .w64) [1, 0],
        .pure (.const .w64 0#64) [],
        .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1],
        .pure (.cmp .uge .w64) [5, 4], .pure (.ovf .subS .w64) [6, 5],
        .pure .boolNot [2], .pure .boolAnd [2, 0],
        .pure (.select (.int .w64)) [0, 9, 18],
        .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 1],
        .call 0 1 [18, 26, 23, 0, 16, 14],
        .pure (.allocaAddr 0 8) [], .load .w64 0,
        .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [1, 0],
        .pure (.const .w64 0#64) [],
        .pure (.cmp .slt .w64) [1, 0], .pure (.cmp .eq .w64) [2, 1],
        .pure (.cmp .uge .w64) [5, 4], .pure (.ovf .subS .w64) [6, 5] ]
      term := .condBr 2 2 [] 1 [28, 11] },
    { params := [.int .w64, .int .w64]
      ops := [
        .pure (.allocaAddr 0 16) [], .load .w64 0, .store .w64 3 2,
        .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [4, 0], .store .w64 0 2 ]
      term := .ret [] },
    { params := [], ops := [], term := .unreachable } ] }

private theorem growOneFn_no_tls (a s : BitVec 32) : fnUsesTlsBase (growOneFn a s) = false := rfl
private theorem growOne_cc0 : spqrGrowOne5_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := rfl
private theorem growOne_cc1 : spqrGrowOne5_ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false) := rfl

private theorem entails_exists_left {α : Type} {F : α → SepProp} {R Q : SepProp}
    (h : ∀ a, (F a ∗ R) ⊢ Q) : ((∃ₛ a, F a) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h

private theorem toNat_zext32_64 {x : BitVec 32} {y : BitVec 64} (h : y = BitVec.zeroExtend 64 x) :
    y.toNat = x.toNat := by
  rw [h, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (by decide))

private theorem grow_one_cap_v5 {elemSize oldCap : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) :
    (if ((4#64 : BitVec 64).ule (BitVec.ofNat 64 oldCap <<< 1) &&
        !(BitVec.ofNat 64 oldCap <<< 1 - 4#64 == 0#64)) = true then
      BitVec.ofNat 64 oldCap <<< 1
    else 4#64) = BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hcap_le : rawVecGrowOneCap oldCap ≤ elemSize * rawVecGrowOneCap oldCap := by
    simpa using Nat.mul_le_mul_right (rawVecGrowOneCap oldCap) hsz
  have hcap_lt : rawVecGrowOneCap oldCap < 2 ^ 64 := by
    have hle := Nat.le_trans hcap_le hmax; dsimp [MAX_MALLOC_REQ] at hle; omega
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by
    have : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _; omega
  have hdbl_eq : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show oldCap < 2 ^ 64 by omega), Nat.shiftLeft_eq,
      show oldCap * 2 ^ 1 = 2 * oldCap by omega, Nat.mod_eq_of_lt hdbl_lt]
  have hcond : ∀ a b : BitVec 64, (b.ule a && !(a - b == 0#64)) = decide (b < a) := by
    intro a b
    have hsub : (a - b == 0#64) = decide (a.toNat = b.toNat) := by
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.toNat ≠ b.toNat := fun h => hab (BitVec.eq_of_toNat_eq h)
        have hsub_ne : a - b ≠ 0#64 := fun h => hab (BitVec.eq_of_toNat_eq (by
          have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_sub] at ht
          change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = 0 at ht; omega))
        simp [beq_eq_false_iff_ne.mpr hsub_ne, hne]
    rw [hsub]; simp only [BitVec.ule, BitVec.lt_def]
    by_cases h : b.toNat < a.toNat <;> simp [h] <;> omega
  rw [hcond, hdbl_eq]
  change (if decide (BitVec.ofNat 64 4 < BitVec.ofNat 64 (2 * oldCap)) = true then
      BitVec.ofNat 64 (2 * oldCap) else BitVec.ofNat 64 4) =
    BitVec.ofNat 64 (rawVecGrowOneCap oldCap)
  simp only [decide_eq_true_eq]
  exact bv_max_if hdbl_lt (by decide)

private theorem abiCallOk_forall_x0 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {fgStackNeed : Nat} (fgAbiSpec : BitVec 64 → AbiSpec)
    (hStack : ∀ outPtr, (fgAbiSpec outPtr).stackNeed ≤ fgStackNeed)
    (hOk : ∀ outPtr, AbiCallOk onExit entry ctx (fgAbiSpec outPtr)) :
    AbiCallOk onExit entry ctx
      { stackNeed := fgStackNeed, pre := fun rb => (fgAbiSpec rb.x0).pre rb
        post := fun rb rb' => (fgAbiSpec rb.x0).post rb rb' } :=
  fun rb cap hsp hcap => hOk rb.x0 rb cap hsp (Nat.le_trans (hStack rb.x0) hcap)

private theorem atomLiveVeneersLoaded_of_off38 {atom : CodeAtom} {pl : LinkPlacement}
    (hchk : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if spqrGrowOne5_hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) &&
            decide (r.offset < b.off + b.insnsLen * 4)) then r.offset == 0x38 else true
      else true) = true)
    (hven : pl.veneerAt atom.id 0x38 = none) :
    emp ⊢ AtomLiveVeneersLoaded atom spqrGrowOne5_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind ⟨b, hb, hnd, hlo, hhi⟩ => ?_
  have hmem := (List.all_eq_true.mp hchk) r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  have hl : spqrGrowOne5_hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) &&
      decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hk, hl, ↓reduceIte, beq_iff_eq] at hmem
  rw [hmem]; exact hven

private theorem outPtr_no_wrap {ab0 : BitVec 64} (h : ab0.toNat + 32 ≤ 2 ^ 64) :
    (ab0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]; omega

/-- Monomorphization bundle for a `RawVec<T>::grow_one` atom sharing `growOneFn`. -/
private structure GrowOneInst (pl : LinkPlacement) (ctx : SepProp) where
  atom : CodeAtom
  elemAlign : BitVec 32
  elemSize : BitVec 32
  hsz1 : 1 ≤ elemSize.toNat := by decide
  hal16 : elemAlign.toNat ≤ 16 := by decide
  halSz : elemAlign.toNat ≤ elemSize.toNat := by decide
  hAtomOk : checkArm64Atom atom spqrGrowOne5_ccTable spqrGrowOne5_hints
    (growOneFn elemAlign elemSize) = true
  hNoJump : (atom.relocs.all fun r => r.kind != .jump26) = true := by decide
  hcode : ctx ⊢ CodeAtomLoaded atom pl
  hven : emp ⊢ AtomLiveVeneersLoaded atom spqrGrowOne5_hints pl

/-- Generic ProofLib V5 theorem shared across all five `RawVec<T>::grow_one` monomorphizations
and both initial (`oldCap = 0`) and reallocation (`1 ≤ oldCap`) growth paths. -/
private theorem grow_one_v5_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (g : GrowOneInst pl ctx)
    (selfPtr oldPtr : BitVec 64) (oldCap fgStackNeed : Nat)
    (extraPure : Prop) (extraPre : SepProp) (extraPost : BitVec 64 → SepProp)
    (fgAbiSpec : BitVec 64 → AbiSpec) (growSpec : AbiSpec)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx (fgAbiSpec outPtr))
    (hStackFg : ∀ outPtr, (fgAbiSpec outPtr).stackNeed ≤ fgStackNeed)
    (hStackGrow : 64 + fgStackNeed ≤ growSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, growSpec.pre rb ⊢
      ⌜rb.x0 = selfPtr ∧ g.elemSize.toNat * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ ∧ extraPure⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraPre)
    (hFgPre : ∀ rb : MachineRegs, extraPure → rb.x0.toNat + 24 ≤ 2 ^ 64 →
      rb.x1 = BitVec.ofNat 64 oldCap → rb.x2 = oldPtr →
      rb.x3 = BitVec.ofNat 64 (rawVecGrowOneCap oldCap) →
      rb.x4 = BitVec.zeroExtend 64 g.elemAlign → rb.x5 = BitVec.zeroExtend 64 g.elemSize →
      (ptsToUninit rb.x0 24 ∗ extraPre) ⊢ (fgAbiSpec rb.x0).pre rb)
    (hFgPost : ∀ rb rb' : MachineRegs,
      g.elemSize.toNat * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ →
      rb.x1 = BitVec.ofNat 64 oldCap → rb.x2 = oldPtr →
      rb.x3 = BitVec.ofNat 64 (rawVecGrowOneCap oldCap) →
      rb.x4 = BitVec.zeroExtend 64 g.elemAlign → rb.x5 = BitVec.zeroExtend 64 g.elemSize →
      (fgAbiSpec rb.x0).post rb rb' ⊢
      ∃ₛ newPtr : BitVec 64, ∃ₛ reqBv : BitVec 64,
        ptsToU64 rb.x0 .full 0#64 ∗ ptsToU64 (rb.x0 + 8#64) .full newPtr ∗
        ptsToU64 (rb.x0 + 16#64) .full reqBv ∗ extraPost newPtr)
    (hPost : ∀ rb rb' : MachineRegs,
      (∃ₛ newPtr : BitVec 64,
        ptsToU64 selfPtr .full (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)) ∗
        ptsToU64 (selfPtr + 8#64) .full newPtr ∗ extraPost newPtr) ⊢ growSpec.post rb rb') :
    AbiCallOk onExit (pl.atomAddr g.atom.id) ctx growSpec := by
  let symAddr : SymId → BitVec 64 | 0 => pl.atomAddr spqrFinishGrowAtom.id | _ => pl.atomAddr g.atom.id
  let stackOf : SymId → Nat | 0 => fgStackNeed | _ => 64 + fgStackNeed
  let fgPreFn : List (BitVec 64) → SepProp
    | [x0, x1, x2, x3, x4, x5] =>
      ⌜extraPure ∧ x0.toNat + 24 ≤ 2 ^ 64 ∧ x1 = BitVec.ofNat 64 oldCap ∧ x2 = oldPtr ∧
        x3 = BitVec.ofNat 64 (rawVecGrowOneCap oldCap) ∧
        x4 = BitVec.zeroExtend 64 g.elemAlign ∧ x5 = BitVec.zeroExtend 64 g.elemSize⌝ ∗
      ptsToUninit x0 24 ∗ extraPre
    | _ => ⌜False⌝
  let fgPostFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs _ =>
    match xs with
    | [x0, x1, x2, x3, x4, x5] =>
      if g.elemSize.toNat * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ ∧
         x1 = BitVec.ofNat 64 oldCap ∧ x2 = oldPtr ∧
         x3 = BitVec.ofNat 64 (rawVecGrowOneCap oldCap) ∧
         x4 = BitVec.zeroExtend 64 g.elemAlign ∧ x5 = BitVec.zeroExtend 64 g.elemSize then
        ∃ₛ newPtr : BitVec 64, ∃ₛ reqBv : BitVec 64,
          ptsToU64 x0 .full 0#64 ∗ ptsToU64 (x0 + 8#64) .full newPtr ∗
          ptsToU64 (x0 + 16#64) .full reqBv ∗ extraPost newPtr
      else ⌜True⌝
    | _ => ⌜True⌝
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr spqrGrowOne5_ccTable).withCall 0 1 (mkV4GprSpec 1 6 0 fgPreFn fgPostFn)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    refine arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr spqrGrowOne5_ccTable stackOf) growOne_cc1 (Nat.le_refl _)
      (abiSpec := { stackNeed := fgStackNeed, pre := fun rb => (fgAbiSpec rb.x0).pre rb
                    post := fun rb rb' => (fgAbiSpec rb.x0).post rb rb' })
      (fun rb => by
        simp only [fgPreFn, aapcs64GprVals]
        exact AtomSep.pure_sepConj_elim_left fun ⟨hep, h24, h1, h2, h3, h4, h5⟩ =>
          hFgPre rb hep h24 h1 h2 h3 h4 h5)
      (fun rb rb' => by
        simp only [fgPostFn, aapcs64GprVals]
        by_cases h : g.elemSize.toNat * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ ∧
            rb.x1 = BitVec.ofNat 64 oldCap ∧ rb.x2 = oldPtr ∧
            rb.x3 = BitVec.ofNat 64 (rawVecGrowOneCap oldCap) ∧
            rb.x4 = BitVec.zeroExtend 64 g.elemAlign ∧ rb.x5 = BitVec.zeroExtend 64 g.elemSize
        · simp only [h]; exact hFgPost rb rb' h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
        · simp only [h, ↓reduceIte]; exact AtomSep.pure_intro trivial)
      (abiCallOk_forall_x0 fgAbiSpec hStackFg hfg)
  let mf : MidFn :=
    { fn := growOneFn g.elemAlign g.elemSize, cc := 0
      abPred := FrameChunksAbLayout spqrGrowOne5_hints.frameSize spqrGrowOne5_hints.chunks }
  let P : MidProg := MidProg.add MidProg.empty 1 mf
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) growOne_cc0
      fun envCtx _ _ _ hCalls => ?_
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit g.atom pl ctx spqrGrowOne5_ccTable (aapcs64CallConv 1 0 0 0 false) spqrGrowOne5_hints
      (growOneFn g.elemAlign g.elemSize) envCtx fgStackNeed (fun _ => fgStackNeed)
      growOne_cc0 (fun _ hl => hl) (growOneFn_no_tls g.elemAlign g.elemSize) g.hcode
      (Entails.trans (AtomSep.affine_elim ctx) g.hven) g.hAtomOk
      (by intro d hd; simp [spqrGrowOne5_hints] at hd; subst hd; exact Nat.le_refl _)
      (by
        intro desc calleeCc sig spec hmem hlu hsig hcall
        simp [spqrGrowOne5_hints] at hmem; subst hmem
        refine ⟨rfl, ?_⟩
        have hres : pl.resolveTarget (.atom spqrFinishGrowAtom.id 0) (0 : Int) = ext.symAddr 0 := by
          change pl.atomAddr spqrFinishGrowAtom.id + 0#64 + BitVec.ofInt 64 0 =
            pl.atomAddr spqrFinishGrowAtom.id
          bv_omega
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
          (pl.resolveTarget (.atom spqrFinishGrowAtom.id 0) (0 : Int))
          (V4CallSpec.toCallSpec sig spec)
        rw [hres]; exact hCalls 0 1 calleeCc sig spec hlu hsig hcall)
      (hTailTop := Or.inr (Or.inl g.hNoJump))
  let preFn : List (BitVec 64) → SepProp
    | [x0] =>
      ⌜x0 = selfPtr ∧ g.elemSize.toNat * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ ∧ extraPure⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraPre
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ptsToU64 selfPtr .full (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ extraPost newPtr
  have hSym1 : ext.symAddr 1 = pl.atomAddr g.atom.id := rfl
  rw [← hSym1]
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) hLinked growOne_cc0 hStackGrow preFn postFn
    (fun rb => by simp only [preFn, aapcs64GprVals]; exact hPre rb)
    (fun rb rb' => by simp only [postFn, aapcs64GprVals]; exact hPost rb rb') ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨_, _⟩⟩
  · simp at hlen
  · simp only [preFn, List.map]
    rw [AtomSep.sepConj_left_comm ctx]
    refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hmax, hep⟩ => ?_; subst hx0
    prog_inline; intro ab _hab
    have hallocaL : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep (growOneFn g.elemAlign g.elemSize).allocas ab =
        (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := by
      have hallocas : (growOneFn g.elemAlign g.elemSize).allocas = [{ size := 32, align := 16 }] := rfl
      rw [hallocas, midAllocaRes_singleton]; rfl
    refine Entails.trans (sepConj_mono_right _ (Entails.of_eq hallocaL)) ?_
    rw [AtomSep.sepConj_comm, AtomSep.sepConj_assoc]
    refine AtomSep.pure_sepConj_elim_left fun hab32 => ?_
    rw [AtomSep.ptsToUninit_split (ab 0) 8 24 (by decide)]
    prog_enter; prog_steps_block
    have hcap := grow_one_cap_v5 g.hsz1 hmax
    have hExt0 : ext.calls 0 1 (mkV4GprSpec 1 6 0 fgPreFn fgPostFn) := Or.inl ⟨rfl, rfl, rfl⟩
    refine wpProgOps_call_ext_gpr0 (P := P) (ext := ext) (sym := 0) (cc := 1)
      (xs := [ab 0 + 8#64, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 (rawVecGrowOneCap oldCap),
        BitVec.zeroExtend 64 g.elemAlign, BitVec.zeroExtend 64 g.elemSize])
      (F := ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (x0 + 8#64) .full oldPtr ∗ emp) rfl hExt0
      (by simp only [envGetList, envGet, List.map, hcap]; rfl) rfl
      (by
        dsimp only [fgPreFn]
        refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 8#64) 24 ∗ extraPre) ∗ _)
          (sepConj_mono_left _ ?_)
        exact AtomSep.pure_sepConj_intro_left ⟨hep, outPtr_no_wrap hab32, rfl, rfl, rfl, rfl, rfl⟩
          (Entails.refl _)) ?_
    simp only [fgPostFn, hmax, true_and, and_self, ↓reduceIte]
    refine entails_exists_left fun newPtr => entails_exists_left fun reqBv => ?_
    rw [show ab 0 + 8#64 + 8#64 = ab 0 + 16#64 by bv_omega,
        show ab 0 + 8#64 + 16#64 = ab 0 + 24#64 by bv_omega]
    prog_steps_block
    simp only [show ((0#64 : BitVec 64) - 1#64 == 0#64) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hcap]
    prog_enter; prog_steps_block; prog_reclaim
    dsimp only [matchGprList, postFn, Val.encodeLE, ptsToU64]
    exact Entails.trans (by sep_cancel) (sepExists_intro _ newPtr)
  · simp at hlen

private theorem grow_one_fresh_unified_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (g : GrowOneInst pl ctx)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr g.atom.id) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr g.elemSize.toNat physAvail slotsAvail allocStackNeed) := by
  let newReq := g.elemSize.toNat * 4
  refine grow_one_v5_core_ok g selfPtr oldPtr 0 (48 + allocStackNeed)
    (newReq ≤ maxReq ∧ allocPhys newReq ≤ physAvail ∧ allocSlots newReq ≤ slotsAvail)
    (heap physAvail slotsAvail)
    (fun newPtr =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq))
    (fun outPtr => finishGrowFreshUnifiedSpec heap block maxReq allocPhys allocSlots
      outPtr physAvail slotsAvail allocStackNeed)
    (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
      selfPtr oldPtr g.elemSize.toNat physAvail slotsAvail allocStackNeed)
    (fun outPtr => spqr_finish_grow_fresh_unified_atom_ok heap block maxReq hmaxReq_le
      allocPhys allocSlots outPtr physAvail slotsAvail allocStackNeed hcode_fg hven_shim hven_alloc hshim halloc)
    (fun _ => Nat.le_refl _) (by dsimp [rawVecGrowOneFreshUnifiedSpec]; omega)
    (fun rb => by
      dsimp only [rawVecGrowOneFreshUnifiedSpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨hx0, _, hreqMax, hphys, hslots⟩ =>
        AtomSep.pure_sepConj_intro_left ⟨hx0, Nat.le_trans hreqMax hmaxReq_le, hreqMax, hphys, hslots⟩ (by sep_perm))
    (fun rb ⟨hreqMax, hphys, hslots⟩ h24 h1 _ h3 h4 h5 => by
      dsimp only [finishGrowFreshUnifiedSpec]
      have hmul : rb.x5.toNat * rb.x3.toNat = newReq := by rw [toNat_zext32_64 h5, h3]; rfl
      rw [hmul, toNat_zext32_64 h4]
      exact AtomSep.pure_sepConj_intro_left
        ⟨rfl, h24, h1, by have := g.hsz1; omega, hreqMax, g.hal16, by have := g.halSz; omega, hphys, hslots⟩
        (Entails.refl _))
    (fun rb rb' _ _ _ h3 _ h5 => by
      dsimp only [finishGrowFreshUnifiedSpec]
      have hmul : rb.x5.toNat * rb.x3.toNat = newReq := by rw [toNat_zext32_64 h5, h3]; rfl
      rw [hmul]
      refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
      refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 newReq))
      sep_perm)
    (fun _ _ => by
      dsimp only [rawVecGrowOneFreshUnifiedSpec]
      exact sepExists_elim fun newPtr => Entails.trans (by sep_perm) (sepExists_intro _ newPtr))

private theorem grow_one_grow_unified_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (g : GrowOneInst pl ctx)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr g.atom.id) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr g.elemSize.toNat oldCap bs physAvail slotsAvail reallocStackNeed) := by
  let oldReq := g.elemSize.toNat * oldCap
  let newCap := rawVecGrowOneCap oldCap
  let newReq := g.elemSize.toNat * newCap
  have hmul_caps : ∀ {rb : MachineRegs}, newReq ≤ MAX_MALLOC_REQ →
      rb.x1 = BitVec.ofNat 64 oldCap → rb.x3 = BitVec.ofNat 64 newCap →
      rb.x5 = BitVec.zeroExtend 64 g.elemSize →
      rb.x5.toNat * rb.x1.toNat = oldReq ∧ rb.x5.toNat * rb.x3.toNat = newReq ∧ rb.x1.toNat = oldCap := by
    intro rb hreqMaxM h1 h3 h5
    have hcap_le : newCap ≤ newReq := by simpa [newReq] using Nat.mul_le_mul_right newCap g.hsz1
    have hcap_lt : newCap < 2 ^ 64 := by
      have := Nat.le_trans hcap_le hreqMaxM; dsimp [MAX_MALLOC_REQ] at this; omega
    have hdbl : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
    have h1n : rb.x1.toNat = oldCap := by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h3n : rb.x3.toNat = newCap := by rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
    exact ⟨by rw [toNat_zext32_64 h5, h1n], by rw [toNat_zext32_64 h5, h3n], h1n⟩
  refine grow_one_v5_core_ok g selfPtr oldPtr oldCap (48 + reallocStackNeed)
    (1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ newReq ≤ maxReq ∧
      reallocPhys newReq ≤ physAvail ∧ reallocSlots newReq ≤ slotsAvail)
    (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
      block oldPtr oldReq ∗ heap physAvail slotsAvail)
    (fun newPtr =>
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhys newReq + freeRefund oldReq) (slotsAvail - reallocSlots newReq))
    (fun outPtr => finishGrowReallocUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
      outPtr oldPtr bs physAvail slotsAvail reallocStackNeed)
    (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
      selfPtr oldPtr g.elemSize.toNat oldCap bs physAvail slotsAvail reallocStackNeed)
    (fun outPtr => spqr_finish_grow_realloc_unified_atom_ok heap block maxReq hmaxReq_le
      reallocPhys reallocSlots freeRefund outPtr oldPtr bs physAvail slotsAvail reallocStackNeed
      hcode_fg hven_realloc hrealloc)
    (fun _ => Nat.le_refl _) (by dsimp [rawVecGrowOneGrowUnifiedSpec]; omega)
    (fun rb => by
      dsimp only [rawVecGrowOneGrowUnifiedSpec]
      exact AtomSep.pure_sepConj_elim_left fun ⟨hx0, _, hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ =>
        AtomSep.pure_sepConj_intro_left
          ⟨hx0, Nat.le_trans hreqMax hmaxReq_le, hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ (by sep_perm))
    (fun rb ⟨hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ h24 h1 h2 h3 h4 h5 => by
      dsimp only [finishGrowReallocUnifiedSpec]
      obtain ⟨hmul_old, hmul_new, h1n⟩ := hmul_caps (Nat.le_trans hreqMax hmaxReq_le) h1 h3 h5
      have hdbl : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
      have h1_ne : rb.x1 ≠ 0#64 := fun h => by
        have ht := congrArg BitVec.toNat h; rw [h1n] at ht; change oldCap = 0 at ht; omega
      have hold_le_new : oldReq ≤ newReq := Nat.mul_le_mul_left g.elemSize.toNat (by omega)
      have h1_le_new : 1 ≤ newReq :=
        Nat.le_trans g.hsz1 (by simpa [newReq] using Nat.mul_le_mul_left g.elemSize.toNat (show 1 ≤ newCap by omega))
      have hal_le_new : g.elemAlign.toNat ≤ newReq :=
        Nat.le_trans g.halSz (by simpa [newReq] using Nat.mul_le_mul_left g.elemSize.toNat (show 1 ≤ newCap by omega))
      rw [hmul_old, hmul_new, toNat_zext32_64 h4]
      exact AtomSep.pure_sepConj_intro_left
        ⟨rfl, h24, h1_ne, h2, hold_ne, hbsOld, hold_le_new, h1_le_new, hreqMax,
          g.hal16, hal_le_new, hphys, hslots⟩ (Entails.refl _))
    (fun rb rb' hreqMaxM h1 _ h3 _ h5 => by
      dsimp only [finishGrowReallocUnifiedSpec]
      obtain ⟨hmul_old, hmul_new, _⟩ := hmul_caps hreqMaxM h1 h3 h5
      rw [hmul_old, hmul_new]
      refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
      refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 newReq))
      sep_perm)
    (fun _ _ => by
      dsimp only [rawVecGrowOneGrowUnifiedSpec]
      exact sepExists_elim fun newPtr => Entails.trans (by sep_perm) (sepExists_intro _ newPtr))

private def mkGf16Inst {pl : LinkPlacement} {ctx : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl)
    (hven_fg : pl.veneerAt growOneGf16Atom.id 0x38 = none) : GrowOneInst pl ctx :=
  { atom := growOneGf16Atom, elemAlign := 2#32, elemSize := 2#32
    hAtomOk := spqrGrowOne5_atom_ok, hcode, hven := atomLiveVeneersLoaded_of_off38 (by decide) hven_fg }

private def mkPtInst {pl : LinkPlacement} {ctx : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl)
    (hven_fg : pl.veneerAt growOnePtAtom.id 0x38 = none) : GrowOneInst pl ctx :=
  { atom := growOnePtAtom, elemAlign := 2#32, elemSize := 4#32
    hAtomOk := spqrGrowOne3_atom_ok, hcode, hven := atomLiveVeneersLoaded_of_off38 (by decide) hven_fg }

private def mkPtSliceInst {pl : LinkPlacement} {ctx : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtSliceAtom pl)
    (hven_fg : pl.veneerAt growOnePtSliceAtom.id 0x38 = none) : GrowOneInst pl ctx :=
  { atom := growOnePtSliceAtom, elemAlign := 8#32, elemSize := 16#32
    hAtomOk := spqrGrowOne6_atom_ok, hcode, hven := atomLiveVeneersLoaded_of_off38 (by decide) hven_fg }

private def mkPolyInst {pl : LinkPlacement} {ctx : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded growOnePolyAtom pl)
    (hven_fg : pl.veneerAt growOnePolyAtom.id 0x38 = none) : GrowOneInst pl ctx :=
  { atom := growOnePolyAtom, elemAlign := 8#32, elemSize := 24#32
    hAtomOk := spqrGrowOne4_atom_ok, hcode, hven := atomLiveVeneersLoaded_of_off38 (by decide) hven_fg }

private def mkEpochInst {pl : LinkPlacement} {ctx : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl)
    (hven_fg : pl.veneerAt growOneChainEpochAtom.id 0x38 = none) : GrowOneInst pl ctx :=
  { atom := growOneChainEpochAtom, elemAlign := 8#32, elemSize := 112#32
    hAtomOk := spqrGrowOne2_atom_ok, hcode, hven := atomLiveVeneersLoaded_of_off38 (by decide) hven_fg }

end V5Core

/-! ### 2.1 `RawVec<GF16>::grow_one` (`elemAlign = 2, elemSize = 2`) -/

theorem grow_one_gf16_fresh_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOneGf16Sym = pl.atomAddr growOneGf16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneGf16Atom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 2 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact grow_one_fresh_unified_core_ok (mkGf16Inst hcode hven_fg)
    heap block maxReq hmaxReq_le allocPhys allocSlots selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hcode_fg hven_shim hven_alloc hshim halloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBS_"]
theorem grow_one_gf16_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOneGf16Sym = pl.atomAddr growOneGf16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneGf16Atom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 2 physAvail slotsAvail allocStackNeed) :=
  grow_one_gf16_fresh_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hsym hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

theorem grow_one_gf16_grow_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOneGf16Sym = pl.atomAddr growOneGf16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneGf16Atom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 2 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact grow_one_grow_unified_core_ok (mkGf16Inst hcode hven_fg)
    heap block maxReq hmaxReq_le reallocPhys reallocSlots freeRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBS_"]
theorem grow_one_gf16_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOneGf16Sym = pl.atomAddr growOneGf16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneGf16Atom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 2 oldCap bs physAvail slotsAvail reallocStackNeed) :=
  grow_one_gf16_grow_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hsym hcode hcode_fg hven_fg hven_realloc hrealloc

/-! ### 2.2 `RawVec<Pt>::grow_one` (`elemAlign = 2, elemSize = 4`) -/

theorem grow_one_pt_fresh_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSym = pl.atomAddr growOnePtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 4 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact grow_one_fresh_unified_core_ok (mkPtInst hcode hven_fg)
    heap block maxReq hmaxReq_le allocPhys allocSlots selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hcode_fg hven_shim hven_alloc hshim halloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBS_"]
theorem grow_one_pt_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSym = pl.atomAddr growOnePtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 4 physAvail slotsAvail allocStackNeed) :=
  grow_one_pt_fresh_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hsym hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

theorem grow_one_pt_grow_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSym = pl.atomAddr growOnePtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 4 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact grow_one_grow_unified_core_ok (mkPtInst hcode hven_fg)
    heap block maxReq hmaxReq_le reallocPhys reallocSlots freeRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBS_"]
theorem grow_one_pt_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSym = pl.atomAddr growOnePtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 4 oldCap bs physAvail slotsAvail reallocStackNeed) :=
  grow_one_pt_grow_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hsym hcode hcode_fg hven_fg hven_realloc hrealloc

/-! ### 2.2a `AllocIface` Convenience Wrappers for `GF16` & `Pt` -/

theorem grow_one_gf16_fresh_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (hraw : SpqrRawVecPlacement pl) (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneFreshUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        selfPtr oldPtr 2 physAvail slotsAvail A.allocStackNeed) :=
  grow_one_gf16_fresh_unified_sym_ok A.Heap A.Block A.maxReq A.maxReq_le A.allocPhys A.allocSlots
    selfPtr oldPtr physAvail slotsAvail A.allocStackNeed hraw.sym_grow_gf16
    (Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hraw.ven_grow_gf16_fg hraw.ven_fg_shim hraw.ven_fg_alloc hshim (A.alloc_ok physAvail slotsAvail)

theorem grow_one_gf16_grow_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (hraw : SpqrRawVecPlacement pl) (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneGrowUnifiedSpec A.Heap A.Block A.maxReq A.reallocPhys A.reallocSlots A.freeRefund
        selfPtr oldPtr 2 oldCap bs physAvail slotsAvail A.reallocStackNeed) :=
  grow_one_gf16_grow_unified_sym_ok A.Heap A.Block A.maxReq A.maxReq_le
    A.reallocPhys A.reallocSlots A.freeRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail A.reallocStackNeed hraw.sym_grow_gf16
    (Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hraw.ven_grow_gf16_fg hraw.ven_fg_realloc (fun oldReq => A.realloc_ok oldPtr bs oldReq physAvail slotsAvail)

theorem grow_one_pt_fresh_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (hraw : SpqrRawVecPlacement pl) (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneFreshUnifiedSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
        selfPtr oldPtr 4 physAvail slotsAvail A.allocStackNeed) :=
  grow_one_pt_fresh_unified_sym_ok A.Heap A.Block A.maxReq A.maxReq_le A.allocPhys A.allocSlots
    selfPtr oldPtr physAvail slotsAvail A.allocStackNeed hraw.sym_grow_pt
    (Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hraw.ven_grow_pt_fg hraw.ven_fg_shim hraw.ven_fg_alloc hshim (A.alloc_ok physAvail slotsAvail)

theorem grow_one_pt_grow_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (A : AllocIface onExit pl ctx)
    (hraw : SpqrRawVecPlacement pl) (hraw_ctx : ctx ⊢ SpqrRawVecCodeCtx pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneGrowUnifiedSpec A.Heap A.Block A.maxReq A.reallocPhys A.reallocSlots A.freeRefund
        selfPtr oldPtr 4 oldCap bs physAvail slotsAvail A.reallocStackNeed) :=
  grow_one_pt_grow_unified_sym_ok A.Heap A.Block A.maxReq A.maxReq_le
    A.reallocPhys A.reallocSlots A.freeRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail A.reallocStackNeed hraw.sym_grow_pt
    (Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel))
    (Entails.trans hraw_ctx (by unfold SpqrRawVecCodeCtx; sep_cancel))
    hraw.ven_grow_pt_fg hraw.ven_fg_realloc (fun oldReq => A.realloc_ok oldPtr bs oldReq physAvail slotsAvail)

/-! ### 2.3 `RawVec<&[Pt]>::grow_one` (`elemAlign = 8, elemSize = 16`) -/

theorem grow_one_ptslice_fresh_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSliceSym = pl.atomAddr growOnePtSliceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtSliceAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtSliceAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSliceSym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 16 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact grow_one_fresh_unified_core_ok (mkPtSliceInst hcode hven_fg)
    heap block maxReq hmaxReq_le allocPhys allocSlots selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hcode_fg hven_shim hven_alloc hshim halloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecRSNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBU_"]
theorem grow_one_ptslice_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSliceSym = pl.atomAddr growOnePtSliceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtSliceAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtSliceAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSliceSym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 16 physAvail slotsAvail allocStackNeed) :=
  grow_one_ptslice_fresh_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hsym hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

theorem grow_one_ptslice_grow_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSliceSym = pl.atomAddr growOnePtSliceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtSliceAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtSliceAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSliceSym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 16 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact grow_one_grow_unified_core_ok (mkPtSliceInst hcode hven_fg)
    heap block maxReq hmaxReq_le reallocPhys reallocSlots freeRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecRSNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBU_"]
theorem grow_one_ptslice_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSliceSym = pl.atomAddr growOnePtSliceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtSliceAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtSliceAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSliceSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 16 oldCap bs physAvail slotsAvail reallocStackNeed) :=
  grow_one_ptslice_grow_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hsym hcode hcode_fg hven_fg hven_realloc hrealloc

/-! ### 2.4 `RawVec<Poly>::grow_one` (`elemAlign = 8, elemSize = 24`) -/

theorem grow_one_poly_fresh_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePolySym = pl.atomAddr growOnePolyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePolyAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePolyAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePolySym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 24 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact grow_one_fresh_unified_core_ok (mkPolyInst hcode hven_fg)
    heap block maxReq hmaxReq_le allocPhys allocSlots selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hcode_fg hven_shim hven_alloc hshim halloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4PolyE8grow_oneBS_"]
theorem grow_one_poly_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePolySym = pl.atomAddr growOnePolyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePolyAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePolyAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePolySym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 24 physAvail slotsAvail allocStackNeed) :=
  grow_one_poly_fresh_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hsym hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

theorem grow_one_poly_grow_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePolySym = pl.atomAddr growOnePolyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePolyAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePolyAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePolySym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 24 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact grow_one_grow_unified_core_ok (mkPolyInst hcode hven_fg)
    heap block maxReq hmaxReq_le reallocPhys reallocSlots freeRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4PolyE8grow_oneBS_"]
theorem grow_one_poly_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePolySym = pl.atomAddr growOnePolyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePolyAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePolyAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePolySym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 24 oldCap bs physAvail slotsAvail reallocStackNeed) :=
  grow_one_poly_grow_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hsym hcode hcode_fg hven_fg hven_realloc hrealloc

/-! ### 2.5 `RawVec<ChainEpoch>::grow_one` (`elemAlign = 8, elemSize = 112`) -/

theorem grow_one_chain_epoch_fresh_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOneChainEpochSym = pl.atomAddr growOneChainEpochAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneChainEpochAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 112 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact grow_one_fresh_unified_core_ok (mkEpochInst hcode hven_fg)
    heap block maxReq hmaxReq_le allocPhys allocSlots selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hcode_fg hven_shim hven_alloc hshim halloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE8grow_oneBQ_"]
theorem grow_one_chain_epoch_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOneChainEpochSym = pl.atomAddr growOneChainEpochAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneChainEpochAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 112 physAvail slotsAvail allocStackNeed) :=
  grow_one_chain_epoch_fresh_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost selfPtr oldPtr physAvail slotsAvail allocStackNeed
    hsym hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

theorem grow_one_chain_epoch_grow_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOneChainEpochSym = pl.atomAddr growOneChainEpochAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneChainEpochAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 112 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact grow_one_grow_unified_core_ok (mkEpochInst hcode hven_fg)
    heap block maxReq hmaxReq_le reallocPhys reallocSlots freeRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE8grow_oneBQ_"]
theorem grow_one_chain_epoch_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOneChainEpochSym = pl.atomAddr growOneChainEpochAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl) (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneChainEpochAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 112 oldCap bs physAvail slotsAvail reallocStackNeed) :=
  grow_one_chain_epoch_grow_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hsym hcode hcode_fg hven_fg hven_realloc hrealloc

end LibsignalBinary.Proofs.Spqr.RawVec
