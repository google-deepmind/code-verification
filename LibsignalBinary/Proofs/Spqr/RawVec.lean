/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.RawVecBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `RawVec<T>::grow_one` Monomorphizations (`LibsignalBinary.Proofs.Spqr.RawVec`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for all five exported `RawVec<T>::grow_one`
monomorphizations in `SpqrAtoms`:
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
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails
  ptsTo ptsToU64 ptsToUninit bupd_mono sepExists_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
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
  spqrFinishGrowAtom spqrDoReserveAtom
  reaches_pure_4th sp_out_no_wrap ptsToU64_pair_eq out_pair_eq bv_max_if
  finishGrowFreshUnifiedSpec_frameX16 finishGrowFreshUnifiedSpec_frameX30
  finishGrowReallocUnifiedSpec_frameX16 finishGrowReallocUnifiedSpec_frameX30
  spqr_finish_grow_fresh_unified_atom_ok spqr_finish_grow_realloc_unified_atom_ok
  spqr_finish_grow_fresh_atom_ok spqr_finish_grow_realloc_atom_ok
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
  unfold SpqrRawVecCodeCtx
  infer_instance

/-! ## 2. `RawVec<T>::grow_one` Contracts & Five Monomorphizations -/

attribute [local simp]
  finishGrowFreshUnifiedSpec_frameX16 finishGrowFreshUnifiedSpec_frameX30
  finishGrowReallocUnifiedSpec_frameX16 finishGrowReallocUnifiedSpec_frameX30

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
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      newReq ≤ maxReq ∧
      allocPhys newReq ≤ physAvail ∧
      allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq)

theorem rawVecGrowOneFreshUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail allocStackNeed : Nat) :
    (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots selfPtr oldPtr elemSize
      physAvail slotsAvail allocStackNeed).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rawVecGrowOneFreshUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail allocStackNeed : Nat) :
    (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots selfPtr oldPtr elemSize
      physAvail slotsAvail allocStackNeed).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Non-OOM initial-allocation contract for `RawVec<T>::grow_one` when `oldCap = 0` (`newCap = 4`). -/
@[expose] def rawVecGrowOneFreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      newReq ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost newReq ≤ physAvail ∧
      mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - mallocPhysCost newReq) (slotsAvail - mallocSlotsCost newReq)

theorem rawVecGrowOneFreshSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (elemSize physAvail slotsAvail allocStackNeed : Nat) :
    (rawVecGrowOneFreshSpec heap block selfPtr oldPtr elemSize
      physAvail slotsAvail allocStackNeed).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rawVecGrowOneFreshSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (elemSize physAvail slotsAvail allocStackNeed : Nat) :
    (rawVecGrowOneFreshSpec heap block selfPtr oldPtr elemSize
      physAvail slotsAvail allocStackNeed).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ maxReq ∧
      reallocPhys newReq ≤ physAvail ∧
      reallocSlots newReq ≤ slotsAvail⌝ ∗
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
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhys newReq + freeRefund oldReq)
        (slotsAvail - reallocSlots newReq)

theorem rawVecGrowOneGrowUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) :
    (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
      selfPtr oldPtr elemSize oldCap bs physAvail slotsAvail reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rawVecGrowOneGrowUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) :
    (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
      selfPtr oldPtr elemSize oldCap bs physAvail slotsAvail reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newReq ≤ physAvail ∧
      reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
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
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq)
        (slotsAvail - reallocSlotsCost newReq)

theorem rawVecGrowOneGrowSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) :
    (rawVecGrowOneGrowSpec heap block selfPtr oldPtr elemSize oldCap bs
      physAvail slotsAvail reallocStackNeed).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem rawVecGrowOneGrowSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) :
    (rawVecGrowOneGrowSpec heap block selfPtr oldPtr elemSize oldCap bs
      physAvail slotsAvail reallocStackNeed).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem grow_one_cap_reg {elemSize oldCap : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hcap_le : rawVecGrowOneCap oldCap ≤ elemSize * rawVecGrowOneCap oldCap := by
    simpa using Nat.mul_le_mul_right (rawVecGrowOneCap oldCap) hsz
  have hcap_lt : rawVecGrowOneCap oldCap < 2 ^ 64 := by
    have hle := Nat.le_trans hcap_le hmax; dsimp [MAX_MALLOC_REQ] at hle; omega
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by
    have : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _; omega
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show oldCap < 2 ^ 64 by omega), Nat.shiftLeft_eq,
      show oldCap * 2 ^ 1 = 2 * oldCap by omega, Nat.mod_eq_of_lt hdbl_lt]
  dsimp only
  simp only [decide_eq_true_eq, hdbl_eq]
  change (if BitVec.ofNat 64 4 < BitVec.ofNat 64 (2 * oldCap) then BitVec.ofNat 64 (2 * oldCap)
    else BitVec.ofNat 64 4) = BitVec.ofNat 64 (rawVecGrowOneCap oldCap)
  exact bv_max_if hdbl_lt (by decide)

private theorem movw_2 : BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 := rfl
private theorem movw_4 : BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = 4#64 := rfl
private theorem movw_8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
private theorem movw_16 : BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) = 16#64 := rfl
private theorem movw_24 : BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = 24#64 := rfl
private theorem movw_112 : BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) = 112#64 := rfl
private theorem cap0_reg :
    (if decide (4#64 < if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
        else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = true then
      if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#64 := rfl

private theorem grow_one_fresh_hpure {elemSize elemAlign maxReq physAvail slotsAvail : Nat}
    {allocPhys allocSlots : Nat → Nat} {sp : BitVec 64}
    (hsz1 : 1 ≤ elemSize) (hal16 : elemAlign ≤ 16) (halSz : elemAlign ≤ elemSize)
    (hsz_lt : elemSize < 2 ^ 64) (hal_lt : elemAlign < 2 ^ 64)
    (hsp : (sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64)
    (hreqMax : elemSize * 4 ≤ maxReq)
    (hphys : allocPhys (elemSize * 4) ≤ physAvail)
    (hslots : allocSlots (elemSize * 4) ≤ slotsAvail) :
    True ∧ (sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧ True ∧
      1 ≤ (BitVec.ofNat 64 elemSize).toNat * (4#64 : BitVec 64).toNat ∧
      (BitVec.ofNat 64 elemSize).toNat * (4#64 : BitVec 64).toNat ≤ maxReq ∧
      (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
      (BitVec.ofNat 64 elemAlign).toNat ≤ (BitVec.ofNat 64 elemSize).toNat * (4#64 : BitVec 64).toNat ∧
      allocPhys ((BitVec.ofNat 64 elemSize).toNat * (4#64 : BitVec 64).toNat) ≤ physAvail ∧
      allocSlots ((BitVec.ofNat 64 elemSize).toNat * (4#64 : BitVec 64).toNat) ≤ slotsAvail := by
  have hsz : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hal : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt]
  rw [hsz, hal]
  change True ∧ _ ∧ True ∧ 1 ≤ elemSize * 4 ∧ elemSize * 4 ≤ maxReq ∧
    elemAlign ≤ 16 ∧ elemAlign ≤ elemSize * 4 ∧ allocPhys (elemSize * 4) ≤ physAvail ∧
    allocSlots (elemSize * 4) ≤ slotsAvail
  exact ⟨trivial, by omega, trivial, by omega, hreqMax, hal16, by omega, hphys, hslots⟩

private theorem grow_one_grow_prep {elemSize elemAlign oldCap maxReq physAvail slotsAvail : Nat}
    {reallocPhys reallocSlots : Nat → Nat} {oldPtr sp : BitVec 64} {bs : List (BitVec 8)}
    (hsz1 : 1 ≤ elemSize) (hal16 : elemAlign ≤ 16) (halSz : elemAlign ≤ elemSize)
    (hsz_lt : elemSize < 2 ^ 64) (hal_lt : elemAlign < 2 ^ 64)
    (hsp : (sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64)
    (hold1 : 1 ≤ oldCap) (hold_ne : oldPtr ≠ 0#64) (hbsOld : bs.length ≤ elemSize * oldCap)
    (hreqMax : elemSize * rawVecGrowOneCap oldCap ≤ maxReq)
    (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (hphys : reallocPhys (elemSize * rawVecGrowOneCap oldCap) ≤ physAvail)
    (hslots : reallocSlots (elemSize * rawVecGrowOneCap oldCap) ≤ slotsAvail) :
    let newCap := rawVecGrowOneCap oldCap
    (elemSize * newCap ≤ MAX_MALLOC_REQ) ∧
    ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat = elemSize * oldCap) ∧
    ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat = elemSize * newCap) ∧
    (True ∧ (sp - 64#64 + 8#64).toNat ≤ 18446744073709551592 ∧ BitVec.ofNat 64 oldCap ≠ 0#64 ∧
      True ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ∧
      (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat ≤
        (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
      1 ≤ (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
      (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ≤ maxReq ∧
      (BitVec.ofNat 64 elemAlign).toNat ≤ 16 ∧
      (BitVec.ofNat 64 elemAlign).toNat ≤
        (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat ∧
      reallocPhys ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ physAvail ∧
      reallocSlots ((BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat) ≤ slotsAvail) := by
  intro newCap
  have hreqMaxM : elemSize * newCap ≤ MAX_MALLOC_REQ := Nat.le_trans hreqMax hmaxReq_le
  have hcap_le : newCap ≤ elemSize * newCap := by
    simpa using Nat.mul_le_mul_right newCap hsz1
  have hcap_lt : newCap < 2 ^ 64 := by
    have := Nat.le_trans hcap_le hreqMaxM; dsimp [MAX_MALLOC_REQ] at this; omega
  have hdbl : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
  have hge4 : 4 ≤ newCap := Nat.le_max_right _ _
  have hsz_toNat : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hal_toNat : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt]
  have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
  have hold_bv_ne : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h; rw [hold_toNat] at ht; change oldCap = 0 at ht; omega
  have hmul_old : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat = elemSize * oldCap := by
    rw [hsz_toNat, hold_toNat]
  have hmul_new : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 newCap).toNat = elemSize * newCap := by
    rw [hsz_toNat, hcap_toNat]
  have hold_le_new : elemSize * oldCap ≤ elemSize * newCap :=
    Nat.mul_le_mul_left elemSize (by omega)
  have h1_le_new : 1 ≤ elemSize * newCap :=
    Nat.le_trans hsz1 (by simpa using Nat.mul_le_mul_left elemSize (show 1 ≤ newCap by omega))
  have hal_le_new : elemAlign ≤ elemSize * newCap :=
    Nat.le_trans halSz (by simpa using Nat.mul_le_mul_left elemSize (show 1 ≤ newCap by omega))
  refine ⟨hreqMaxM, hmul_old, hmul_new, ?_⟩
  rw [hmul_old, hmul_new, hal_toNat]
  exact ⟨trivial, by omega, hold_bv_ne, trivial, hold_ne, hbsOld, hold_le_new,
    h1_le_new, hreqMax, hal16, hal_le_new, hphys, hslots⟩

/-! ### 2.1 `RawVec<GF16>::grow_one` (`elemAlign = 2, elemSize = 2`) -/

theorem grow_one_gf16_fresh_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOneGf16Sym = pl.atomAddr growOneGf16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneGf16Atom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 2 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneFreshUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_2]
  have hpure_fg := grow_one_fresh_hpure (elemSize := 2) (elemAlign := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound) hreqMax hphys hslots
  sym_call (spqr_finish_grow_fresh_unified_atom_ok heap block maxReq hmaxReq_le allocPhys allocSlots
    ((rb.sp - 64#64) + 8#64) physAvail slotsAvail allocStackNeed hcode_fg hven_shim hven_alloc hshim halloc)
  rw [out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBS_"]
theorem grow_one_gf16_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOneGf16Sym = pl.atomAddr growOneGf16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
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
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOneGf16Sym = pl.atomAddr growOneGf16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneGf16Atom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 2 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneGrowUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  obtain ⟨hreqMaxM, hmul_old, hmul_new, hpure_fg⟩ := grow_one_grow_prep (elemSize := 2) (elemAlign := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound)
    hold1 hold_ne hbsOld hreqMax hmaxReq_le hphys hslots
  rw [grow_one_cap_reg (elemSize := 2) (by decide) hreqMaxM]
  sep_rw [Entails.of_eq (congrArg (block oldPtr) hmul_old.symm)]
  sep_rw [Entails.of_eq (congrArg (fun n => ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (n - bs.length)) hmul_old.symm)]
  sym_call (spqr_finish_grow_realloc_unified_atom_ok heap block maxReq hmaxReq_le
    reallocPhys reallocSlots freeRefund ((rb.sp - 64#64) + 8#64) oldPtr bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc)
  rw [movw_2, hmul_old, hmul_new, out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf4GF16E8grow_oneBS_"]
theorem grow_one_gf16_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOneGf16Sym = pl.atomAddr growOneGf16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneGf16Atom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneGf16Atom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneGf16Sym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 2 oldCap bs
        physAvail slotsAvail reallocStackNeed) :=
  grow_one_gf16_grow_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hsym hcode hcode_fg hven_fg hven_realloc hrealloc

/-! ### 2.2 `RawVec<Pt>::grow_one` (`elemAlign = 2, elemSize = 4`) -/

theorem grow_one_pt_fresh_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSym = pl.atomAddr growOnePtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 4 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneFreshUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_4, movw_2]
  have hpure_fg := grow_one_fresh_hpure (elemSize := 4) (elemAlign := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound) hreqMax hphys hslots
  sym_call (spqr_finish_grow_fresh_unified_atom_ok heap block maxReq hmaxReq_le allocPhys allocSlots
    ((rb.sp - 64#64) + 8#64) physAvail slotsAvail allocStackNeed hcode_fg hven_shim hven_alloc hshim halloc)
  rw [out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBS_"]
theorem grow_one_pt_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSym = pl.atomAddr growOnePtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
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
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSym = pl.atomAddr growOnePtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 4 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneGrowUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  obtain ⟨hreqMaxM, hmul_old, hmul_new, hpure_fg⟩ := grow_one_grow_prep (elemSize := 4) (elemAlign := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound)
    hold1 hold_ne hbsOld hreqMax hmaxReq_le hphys hslots
  rw [grow_one_cap_reg (elemSize := 4) (by decide) hreqMaxM]
  sep_rw [Entails.of_eq (congrArg (block oldPtr) hmul_old.symm)]
  sep_rw [Entails.of_eq (congrArg (fun n => ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (n - bs.length)) hmul_old.symm)]
  sym_call (spqr_finish_grow_realloc_unified_atom_ok heap block maxReq hmaxReq_le
    reallocPhys reallocSlots freeRefund ((rb.sp - 64#64) + 8#64) oldPtr bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc)
  rw [movw_4, hmul_old, hmul_new, out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBS_"]
theorem grow_one_pt_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSym = pl.atomAddr growOnePtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 4 oldCap bs
        physAvail slotsAvail reallocStackNeed) :=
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
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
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
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) :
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
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSliceSym = pl.atomAddr growOnePtSliceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtSliceAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtSliceAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSliceSym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 16 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneFreshUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_16, movw_8]
  have hpure_fg := grow_one_fresh_hpure (elemSize := 16) (elemAlign := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound) hreqMax hphys hslots
  sym_call (spqr_finish_grow_fresh_unified_atom_ok heap block maxReq hmaxReq_le allocPhys allocSlots
    ((rb.sp - 64#64) + 8#64) physAvail slotsAvail allocStackNeed hcode_fg hven_shim hven_alloc hshim halloc)
  rw [out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecRSNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBU_"]
theorem grow_one_ptslice_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSliceSym = pl.atomAddr growOnePtSliceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtSliceAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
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
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSliceSym = pl.atomAddr growOnePtSliceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtSliceAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtSliceAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSliceSym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 16 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneGrowUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  obtain ⟨hreqMaxM, hmul_old, hmul_new, hpure_fg⟩ := grow_one_grow_prep (elemSize := 16) (elemAlign := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound)
    hold1 hold_ne hbsOld hreqMax hmaxReq_le hphys hslots
  rw [grow_one_cap_reg (elemSize := 16) (by decide) hreqMaxM]
  sep_rw [Entails.of_eq (congrArg (block oldPtr) hmul_old.symm)]
  sep_rw [Entails.of_eq (congrArg (fun n => ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (n - bs.length)) hmul_old.symm)]
  sym_call (spqr_finish_grow_realloc_unified_atom_ok heap block maxReq hmaxReq_le
    reallocPhys reallocSlots freeRefund ((rb.sp - 64#64) + 8#64) oldPtr bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc)
  rw [movw_16, hmul_old, hmul_new, out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecRSNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial2PtE8grow_oneBU_"]
theorem grow_one_ptslice_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePtSliceSym = pl.atomAddr growOnePtSliceAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePtSliceAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePtSliceAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePtSliceSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 16 oldCap bs
        physAvail slotsAvail reallocStackNeed) :=
  grow_one_ptslice_grow_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hsym hcode hcode_fg hven_fg hven_realloc hrealloc

/-! ### 2.4 `RawVec<Poly>::grow_one` (`elemAlign = 8, elemSize = 24`) -/

theorem grow_one_poly_fresh_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePolySym = pl.atomAddr growOnePolyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePolyAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePolyAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePolySym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 24 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneFreshUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_24, movw_8]
  have hpure_fg := grow_one_fresh_hpure (elemSize := 24) (elemAlign := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound) hreqMax hphys hslots
  sym_call (spqr_finish_grow_fresh_unified_atom_ok heap block maxReq hmaxReq_le allocPhys allocSlots
    ((rb.sp - 64#64) + 8#64) physAvail slotsAvail allocStackNeed hcode_fg hven_shim hven_alloc hshim halloc)
  rw [out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4PolyE8grow_oneBS_"]
theorem grow_one_poly_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOnePolySym = pl.atomAddr growOnePolyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePolyAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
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
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePolySym = pl.atomAddr growOnePolyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePolyAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePolyAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePolySym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 24 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneGrowUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  obtain ⟨hreqMaxM, hmul_old, hmul_new, hpure_fg⟩ := grow_one_grow_prep (elemSize := 24) (elemAlign := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound)
    hold1 hold_ne hbsOld hreqMax hmaxReq_le hphys hslots
  rw [grow_one_cap_reg (elemSize := 24) (by decide) hreqMaxM]
  sep_rw [Entails.of_eq (congrArg (block oldPtr) hmul_old.symm)]
  sep_rw [Entails.of_eq (congrArg (fun n => ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (n - bs.length)) hmul_old.symm)]
  sym_call (spqr_finish_grow_realloc_unified_atom_ok heap block maxReq hmaxReq_le
    reallocPhys reallocSlots freeRefund ((rb.sp - 64#64) + 8#64) oldPtr bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc)
  rw [movw_24, hmul_old, hmul_new, out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtNtCs9vWyNfiRYgx_4spqr8encoding10polynomial4PolyE8grow_oneBS_"]
theorem grow_one_poly_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOnePolySym = pl.atomAddr growOnePolyAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOnePolyAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOnePolyAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOnePolySym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 24 oldCap bs
        physAvail slotsAvail reallocStackNeed) :=
  grow_one_poly_grow_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hsym hcode hcode_fg hven_fg hven_realloc hrealloc

/-! ### 2.5 `RawVec<ChainEpoch>::grow_one` (`elemAlign = 8, elemSize = 112`) -/

theorem grow_one_chain_epoch_fresh_unified_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOneChainEpochSym = pl.atomAddr growOneChainEpochAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneChainEpochAtom.id 0x38 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (rawVecGrowOneFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        selfPtr oldPtr 112 physAvail slotsAvail allocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneFreshUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_112, movw_8]
  have hpure_fg := grow_one_fresh_hpure (elemSize := 112) (elemAlign := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound) hreqMax hphys hslots
  sym_call (spqr_finish_grow_fresh_unified_atom_ok heap block maxReq hmaxReq_le allocPhys allocSlots
    ((rb.sp - 64#64) + 8#64) physAvail slotsAvail allocStackNeed hcode_fg hven_shim hven_alloc hshim halloc)
  rw [out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE8grow_oneBQ_"]
theorem grow_one_chain_epoch_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr growOneChainEpochSym = pl.atomAddr growOneChainEpochAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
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
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOneChainEpochSym = pl.atomAddr growOneChainEpochAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneChainEpochAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (rawVecGrowOneGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr 112 oldCap bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rawVecGrowOneGrowUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hold1, hold_ne, hbsOld, hreqMax, hphys, hslots⟩ => ?_; subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  obtain ⟨hreqMaxM, hmul_old, hmul_new, hpure_fg⟩ := grow_one_grow_prep (elemSize := 112) (elemAlign := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (sp_out_no_wrap hsp_bound)
    hold1 hold_ne hbsOld hreqMax hmaxReq_le hphys hslots
  rw [grow_one_cap_reg (elemSize := 112) (by decide) hreqMaxM]
  sep_rw [Entails.of_eq (congrArg (block oldPtr) hmul_old.symm)]
  sep_rw [Entails.of_eq (congrArg (fun n => ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (n - bs.length)) hmul_old.symm)]
  sym_call (spqr_finish_grow_realloc_unified_atom_ok heap block maxReq hmaxReq_le
    reallocPhys reallocSlots freeRefund ((rb.sp - 64#64) + 8#64) oldPtr bs
    physAvail slotsAvail reallocStackNeed hcode_fg hven_realloc hrealloc)
  rw [movw_112, hmul_old, hmul_new, out_pair_eq]; sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame

@[fn_spec "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecNtNtCs9vWyNfiRYgx_4spqr5chain10ChainEpochE8grow_oneBQ_"]
theorem grow_one_chain_epoch_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr growOneChainEpochSym = pl.atomAddr growOneChainEpochAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded growOneChainEpochAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt growOneChainEpochAtom.id 0x38 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 112 oldCap bs
        physAvail slotsAvail reallocStackNeed) :=
  grow_one_chain_epoch_grow_unified_sym_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr oldCap bs
    physAvail slotsAvail reallocStackNeed hsym hcode hcode_fg hven_fg hven_realloc hrealloc

end LibsignalBinary.Proofs.Spqr.RawVec
