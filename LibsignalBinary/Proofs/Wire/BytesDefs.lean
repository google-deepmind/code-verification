/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.StaticTypes
public import ProofLib.Arm64.ABI.RodataReloc
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Defs
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import

/-!
# `bytes` Placement, Loaded Context, Layouts & Specifications (`Wire.BytesDefs`)

Layout-generic static placement invariants (`WireBytesPlacement`), loaded code / `.rodata` context
(`WireBytesLoadedCtx`), heap / slice ownership predicates, and `AbiSpec` contracts (`WireBytesContracts`)
for all 23 `bytes` exports in `GeneratedLean.WireAtoms` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.BytesDefs

open Arm64 (USER_VA_LIMIT countLeadingZeros leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustReallocSym rustNoAllocShimSym
  divergeSpec rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap)
open VerifiedLibraries.MuslRust (memcpySpec memcpyUninitSpec memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Defs (
  panicFmtSym aarch64Ldadd8Spec aarch64Cas8AcqRelSpec
)
open LibsignalBinary.Generated.Wire (
  rNvCs4UbzI4zCyis_5bytes5abortAtom
  rNvCs4UbzI4zCyis_5bytes13panic_advanceAtom
  rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom
  rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes22PROMOTABLE_EVEN_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes21PROMOTABLE_ODD_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13SHARED_VTABLEAtom
  rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom
)

/-! ## 1. Exported Symbol Constants (All 23 `bytes` Exports) -/

@[expose] def bytesAbortSym : String := "_RNvCs4UbzI4zCyis_5bytes5abort"

@[expose] def bytesPanicAdvanceSym : String := "_RNvCs4UbzI4zCyis_5bytes13panic_advance"

@[expose] def bytesFromVecSym : String := "_RNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4from"

@[expose] def bytesStaticToVecSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vec"

@[expose] def bytesStaticToMutSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mut"

@[expose] def promotableEvenVtableSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes22PROMOTABLE_EVEN_VTABLE"

@[expose] def promotableOddVtableSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes21PROMOTABLE_ODD_VTABLE"

@[expose] def promotableIsUniqueSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_unique"

@[expose] def promotableOddDropSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_drop"

@[expose] def promotableEvenDropSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_drop"

@[expose] def promotableOddCloneSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_clone"

@[expose] def promotableEvenCloneSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_clone"

@[expose] def promotableOddToVecSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vec"

@[expose] def promotableEvenToVecSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vec"

@[expose] def promotableOddToMutSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mut"

@[expose] def promotableEvenToMutSym : String := "_RNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mut"

@[expose] def bytesMutSharedVtableSym : String := "_RNvNtCs4UbzI4zCyis_5bytes9bytes_mut13SHARED_VTABLE"

@[expose] def sharedVIsUniqueSym : String := "_RNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_unique"

@[expose] def sharedVDropSym : String := "_RNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_drop"

@[expose] def sharedVCloneSym : String := "_RNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_clone"

@[expose] def sharedVToMutSym : String := "_RNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mut"

@[expose] def sharedVToVecSym : String := "_RNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vec"

@[expose] def bytesMutReserveInnerSym : String := "_RNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_inner"

@[expose] def ldadd8RelSym : String := "__aarch64_ldadd8_rel"
@[expose] def ldadd8RelaxSym : String := "__aarch64_ldadd8_relax"
@[expose] def cas8AcqRelSym : String := "__aarch64_cas8_acq_rel"

/-! ## 2. Layout-Generic Placement (`WireBytesPlacement`) & Loaded Context (`WireBytesLoadedCtx`) -/
/-- Layout-generic symbol-binding and direct-branch veneer invariants for all 23 `bytes` exports
and their internal helpers in `GeneratedLean.WireAtoms`. -/
structure WireBytesPlacement (pl : LinkPlacement) : Prop where
  sym_abort : pl.symAddr bytesAbortSym = pl.atomAddr rNvCs4UbzI4zCyis_5bytes5abortAtom.id := by decide
  sym_panic_advance : pl.symAddr bytesPanicAdvanceSym = pl.atomAddr rNvCs4UbzI4zCyis_5bytes13panic_advanceAtom.id := by decide
  sym_from_vec : pl.symAddr bytesFromVecSym = pl.atomAddr rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom.id := by decide
  sym_static_to_vec : pl.symAddr bytesStaticToVecSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom.id := by decide
  sym_static_to_mut : pl.symAddr bytesStaticToMutSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom.id := by decide
  sym_promotable_even_vtable : pl.symAddr promotableEvenVtableSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes22PROMOTABLE_EVEN_VTABLEAtom.id := by decide
  sym_promotable_odd_vtable : pl.symAddr promotableOddVtableSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes21PROMOTABLE_ODD_VTABLEAtom.id := by decide
  sym_promotable_is_unique : pl.symAddr promotableIsUniqueSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_uniqueAtom.id := by decide
  sym_promotable_odd_drop : pl.symAddr promotableOddDropSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom.id := by decide
  sym_promotable_even_drop : pl.symAddr promotableEvenDropSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom.id := by decide
  sym_promotable_odd_clone : pl.symAddr promotableOddCloneSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom.id := by decide
  sym_promotable_even_clone : pl.symAddr promotableEvenCloneSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom.id := by decide
  sym_promotable_odd_to_vec : pl.symAddr promotableOddToVecSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom.id := by decide
  sym_promotable_even_to_vec : pl.symAddr promotableEvenToVecSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom.id := by decide
  sym_promotable_odd_to_mut : pl.symAddr promotableOddToMutSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom.id := by decide
  sym_promotable_even_to_mut : pl.symAddr promotableEvenToMutSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom.id := by decide
  sym_bytes_mut_shared_vtable : pl.symAddr bytesMutSharedVtableSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13SHARED_VTABLEAtom.id := by decide
  sym_shared_v_is_unique : pl.symAddr sharedVIsUniqueSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom.id := by decide
  sym_shared_v_drop : pl.symAddr sharedVDropSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id := by decide
  sym_shared_v_clone : pl.symAddr sharedVCloneSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom.id := by decide
  sym_shared_v_to_mut : pl.symAddr sharedVToMutSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id := by decide
  sym_shared_v_to_vec : pl.symAddr sharedVToVecSym = pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id := by decide
  sym_reserve_inner : pl.symAddr bytesMutReserveInnerSym = pl.atomAddr rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id := by decide
  -- Direct-call / tail-jump veneer absence on reachable `bytes` call sites:
  ven_abort_panic : pl.veneerAt rNvCs4UbzI4zCyis_5bytes5abortAtom.id 0x1c = none := by decide
  ven_panic_advance_panic : pl.veneerAt rNvCs4UbzI4zCyis_5bytes13panic_advanceAtom.id 0x34 = none := by decide
  ven_from_vec_shim : pl.veneerAt rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom.id 0x5c = none := by decide
  ven_from_vec_alloc : pl.veneerAt rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom.id 0x68 = none := by decide
  ven_static_to_vec_shim : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom.id 0x24 = none := by decide
  ven_static_to_vec_alloc : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom.id 0x34 = none := by decide
  ven_static_to_vec_memcpy : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom.id 0x48 = none := by decide
  ven_static_to_mut_shim : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom.id 0x20 = none := by decide
  ven_static_to_mut_alloc : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom.id 0x2c = none := by decide
  ven_static_to_mut_memcpy : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom.id 0x40 = none := by decide
  ven_odd_drop_ldadd : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom.id 0x24 = none := by decide
  ven_odd_drop_dealloc1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom.id 0x44 = none := by decide
  ven_odd_drop_dealloc2 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom.id 0x60 = none := by decide
  ven_odd_drop_dealloc3 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom.id 0x84 = none := by decide
  ven_even_drop_ldadd : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom.id 0x24 = none := by decide
  ven_even_drop_dealloc1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom.id 0x44 = none := by decide
  ven_even_drop_dealloc2 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom.id 0x60 = none := by decide
  ven_even_drop_dealloc3 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom.id 0x88 = none := by decide
  ven_shallow_shim : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom.id 0x30 = none := by decide
  ven_shallow_alloc : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom.id 0x3c = none := by decide
  ven_shallow_cas : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom.id 0x6c = none := by decide
  ven_odd_clone_ldadd : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom.id 0x2c = none := by decide
  ven_odd_clone_shallow : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom.id 0x78 = none := by decide
  ven_even_clone_ldadd : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom.id 0x2c = none := by decide
  ven_even_clone_shallow : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom.id 0x78 = none := by decide
  ven_shared_to_vec_cas : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id 0x34 = none := by decide
  ven_shared_to_vec_dealloc1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id 0x50 = none := by decide
  ven_shared_to_vec_memmove : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id 0x60 = none := by decide
  ven_odd_to_vec_shared : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom.id 0x3c = none := by decide
  ven_odd_to_vec_memmove : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom.id 0x58 = none := by decide
  ven_even_to_vec_shared : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom.id 0x38 = none := by decide
  ven_even_to_vec_memmove : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom.id 0x58 = none := by decide
  ven_shared_to_mut_dealloc1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id 0x48 = none := by decide
  ven_odd_to_mut_shared : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom.id 0x40 = none := by decide
  ven_even_to_mut_shared : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom.id 0x3c = none := by decide
  ven_shared_v_drop_ldadd : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id 0x1c = none := by decide
  ven_shared_v_drop_dealloc1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id 0x3c = none := by decide
  ven_shared_v_drop_dealloc2 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom.id 0x54 = none := by decide
  ven_shared_v_clone_ldadd : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom.id 0x28 = none := by decide
  ven_shared_v_to_mut_shim : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id 0x58 = none := by decide
  ven_shared_v_to_mut_alloc : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id 0x68 = none := by decide
  ven_shared_v_to_mut_memcpy : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id 0x7c = none := by decide
  ven_shared_v_to_mut_ldadd1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom.id 0x90 = none := by decide
  ven_shared_v_to_vec_ldadd1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id 0x58 = none := by decide
  ven_shared_v_to_vec_dealloc2 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id 0x8c = none := by decide
  ven_shared_v_to_vec_memmove : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id 0x9c = none := by decide
  ven_shared_v_to_vec_shim : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id 0xc0 = none := by decide
  ven_shared_v_to_vec_alloc : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id 0xd0 = none := by decide
  ven_shared_v_to_vec_memcpy : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id 0xe4 = none := by decide
  ven_shared_v_to_vec_ldadd2 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom.id 0xf8 = none := by decide
  ven_finish_grow_realloc : pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom.id 0x28 = none := by decide
  ven_finish_grow_shim : pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom.id 0x54 = none := by decide
  ven_finish_grow_alloc : pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom.id 0x60 = none := by decide
  ven_do_reserve_fg : pl.veneerAt rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom.id 0x40 = none := by decide
  ven_reserve_inner_memcpy_inline : pl.veneerAt rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id 0xbc = none := by decide
  ven_reserve_inner_shim : pl.veneerAt rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id 0x15c = none := by decide
  ven_reserve_inner_alloc : pl.veneerAt rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id 0x16c = none := by decide
  ven_reserve_inner_memcpy_cow : pl.veneerAt rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id 0x19c = none := by decide
  ven_reserve_inner_ldadd : pl.veneerAt rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id 0x1b8 = none := by decide
  ven_reserve_inner_do_reserve_inline : pl.veneerAt rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom.id 0x304 = none := by decide
  ven_shared_clone_ldadd : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom.id 0x28 = none := by decide
  ven_shared_to_vec_tail : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id 0x10 = none := by decide
  ven_shared_to_mut_tail : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id 0x10 = none := by decide
  ven_shared_drop_ldadd : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id 0x20 = none := by decide
  ven_shared_drop_dealloc1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id 0x40 = none := by decide
  ven_shared_drop_dealloc2 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id 0x5c = none := by decide
  ven_shared_to_vec_shim : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id 0x8c = none := by decide
  ven_shared_to_vec_alloc : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id 0x9c = none := by decide
  ven_shared_to_vec_memcpy : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id 0xb0 = none := by decide
  ven_shared_to_vec_ldadd1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id 0xc4 = none := by decide
  ven_shared_to_vec_ldadd2 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom.id 0x124 = none := by decide
  ven_shared_to_mut_shim : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id 0x9c = none := by decide
  ven_shared_to_mut_alloc : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id 0xac = none := by decide
  ven_shared_to_mut_memcpy : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id 0xc0 = none := by decide
  ven_shared_to_mut_ldadd1 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id 0xd0 = none := by decide
  ven_shared_to_mut_ldadd2 : pl.veneerAt rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom.id 0xf0 = none := by decide
/-- Persistent code and `.rodata` vtable context for the `bytes` subsystem in `WireAtoms`. -/
@[expose] def WireBytesLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvCs4UbzI4zCyis_5bytes5abortAtom pl ∗
  CodeAtomLoaded rNvCs4UbzI4zCyis_5bytes13panic_advanceAtom pl ∗
  CodeAtomLoaded rNvXsE_NtCs4UbzI4zCyis_5bytes5bytesNtB5_5BytesINtNtCs2kXltWtc1W_4core7convert4FromINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4fromAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_vecAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13static_to_mutAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_is_uniqueAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes19promotable_odd_dropAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_odd_cloneAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_even_cloneAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_vecAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_vecAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21promotable_odd_to_mutAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22promotable_even_to_mutAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes17shallow_clone_vecAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_vec_implAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes18shared_to_mut_implAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut18shared_v_is_uniqueAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13shared_v_dropAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut14shared_v_cloneAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_mutAtom pl ∗
  CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut15shared_v_to_vecAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4UbzI4zCyis_5bytesAtom pl ∗
  CodeAtomLoaded rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs4UbzI4zCyis_5bytesAtom pl ∗
  CodeAtomLoaded rNvMs_NtCs4UbzI4zCyis_5bytes9bytes_mutNtB4_8BytesMut13reserve_innerAtom pl ∗
  RODataAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes22PROMOTABLE_EVEN_VTABLEAtom pl ∗
  RODataAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes21PROMOTABLE_ODD_VTABLEAtom pl ∗
  RODataAtomLoaded rNvNtCs4UbzI4zCyis_5bytes9bytes_mut13SHARED_VTABLEAtom pl ∗
  RODataAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom pl ∗
  RODataAtomLoaded lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom pl

instance instSepPersistentWireBytesLoadedCtx (pl : LinkPlacement) :
    SepPersistent (WireBytesLoadedCtx pl) := by
  unfold WireBytesLoadedCtx
  infer_instance

/-! ## 3. Pure Representation Helpers & Memory Ownership Predicates -/
/-- Encodes `BytesMut`'s 3-bit `orig_capacity_repr` (`min(64 - clz(cap >>> 10), 7)`). -/
@[expose] def bytesMutOrigCapRepr (cap : BitVec 64) : BitVec 64 :=
  let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
  if decide (raw < 7#64) then raw else 7#64
/-- Encodes `BytesMut`'s inline `KIND_VEC` `data` word `(1 ||| (repr <<< 2)) + (off <<< 5)`. -/
@[expose] def bytesMutInlineData (off cap : BitVec 64) : BitVec 64 :=
  (1#64 ||| (bytesMutOrigCapRepr cap <<< 2)) + (off <<< 5)
/-- 40-byte `.rodata` vtable layout (`clone, to_vec, to_mut, is_unique, drop`). -/
@[expose] def BytesVtableSlotsLoaded (base fnClone fnToVec fnToMut fnIsUnique fnDrop : BitVec 64) : SepProp :=
  ptsToU64 (base + 0#64) .discarded fnClone ∗
  ptsToU64 (base + 8#64) .discarded fnToVec ∗
  ptsToU64 (base + 16#64) .discarded fnToMut ∗
  ptsToU64 (base + 24#64) .discarded fnIsUnique ∗
  ptsToU64 (base + 32#64) .discarded fnDrop
/-- Realized `PROMOTABLE_EVEN_VTABLE` at `pl.symAddr promotableEvenVtableSym`. -/
@[expose] def PromotableEvenVtableLoaded (pl : LinkPlacement) : SepProp :=
  BytesVtableSlotsLoaded (pl.symAddr promotableEvenVtableSym)
    (pl.symAddr promotableEvenCloneSym)
    (pl.symAddr promotableEvenToVecSym)
    (pl.symAddr promotableEvenToMutSym)
    (pl.symAddr promotableIsUniqueSym)
    (pl.symAddr promotableEvenDropSym)
/-- Realized `PROMOTABLE_ODD_VTABLE` at `pl.symAddr promotableOddVtableSym`. -/
@[expose] def PromotableOddVtableLoaded (pl : LinkPlacement) : SepProp :=
  BytesVtableSlotsLoaded (pl.symAddr promotableOddVtableSym)
    (pl.symAddr promotableOddCloneSym)
    (pl.symAddr promotableOddToVecSym)
    (pl.symAddr promotableOddToMutSym)
    (pl.symAddr promotableIsUniqueSym)
    (pl.symAddr promotableOddDropSym)
/-- Realized `bytes_mut::SHARED_VTABLE` at `pl.symAddr bytesMutSharedVtableSym`. -/
@[expose] def BytesMutSharedVtableLoaded (pl : LinkPlacement) : SepProp :=
  BytesVtableSlotsLoaded (pl.symAddr bytesMutSharedVtableSym)
    (pl.symAddr sharedVCloneSym)
    (pl.symAddr sharedVToVecSym)
    (pl.symAddr sharedVToMutSym)
    (pl.symAddr sharedVIsUniqueSym)
    (pl.symAddr sharedVDropSym)
/-- Realized internal `STATIC_VTABLE` at `pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom.id`. -/
@[expose] def StaticVtableLoaded (pl : LinkPlacement) : SepProp :=
  BytesVtableSlotsLoaded
    (pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom.id)
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom.id)
    (pl.symAddr bytesStaticToVecSym)
    (pl.symAddr bytesStaticToMutSym)
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom.id)
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id)
/-- Realized internal `bytes::SHARED_VTABLE` at `pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id`. -/
@[expose] def BytesSharedVtableLoaded (pl : LinkPlacement) : SepProp :=
  BytesVtableSlotsLoaded
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id)
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom.id)
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id)
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id)
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom.id)
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id)
/-- 24-byte `Vec<u8>` header `[+0] = cap, [+8] = ptr, [+16] = len`. -/
@[expose] def VecU8HeaderOwn (addr : BitVec 64) (dq : Dfrac) (cap ptr len : BitVec 64) : SepProp :=
  ptsToU64 addr dq cap ∗
  ptsToU64 (addr + 8#64) dq ptr ∗
  ptsToU64 (addr + 16#64) dq len
/-- 32-byte `Bytes` value `[+0] = vtable, [+8] = ptr, [+16] = len, [+24] = data`. -/
@[expose] def BytesValOwn (addr vtable ptr len data : BitVec 64) : SepProp :=
  ptsToU64 addr .full vtable ∗
  ptsToU64 (addr + 8#64) .full ptr ∗
  ptsToU64 (addr + 16#64) .full len ∗
  ptsToU64 (addr + 24#64) .full data
/-- 24-byte `bytes::Shared` heap header `[+0] = bufPtr, [+8] = cap, [+16] = refCnt`. -/
@[expose] def BytesSharedHeaderOwn (addr bufPtr cap refCnt : BitVec 64) : SepProp :=
  ptsToU64 addr .full bufPtr ∗
  ptsToU64 (addr + 8#64) .full cap ∗
  ptsToU64 (addr + 16#64) .full refCnt
/-- 32-byte `BytesMut` header `[+0] = ptr, [+8] = len, [+16] = cap, [+24] = data`. -/
@[expose] def BytesMutValOwn (addr ptr len cap data : BitVec 64) : SepProp :=
  ptsToU64 addr .full ptr ∗
  ptsToU64 (addr + 8#64) .full len ∗
  ptsToU64 (addr + 16#64) .full cap ∗
  ptsToU64 (addr + 24#64) .full data
/-- 40-byte `bytes_mut::Shared` heap header `[+0]=vecCap, [+8]=vecPtr, [+16]=vecLen, [+24]=origRepr, [+32]=refCnt`. -/
@[expose] def BytesMutSharedHeaderOwn
    (addr vecCap vecPtr vecLen origRepr refCnt : BitVec 64) : SepProp :=
  ptsToU64 addr .full vecCap ∗
  ptsToU64 (addr + 8#64) .full vecPtr ∗
  ptsToU64 (addr + 16#64) .full vecLen ∗
  ptsToU64 (addr + 24#64) .full origRepr ∗
  ptsToU64 (addr + 32#64) .full refCnt

/-! ## 4. `AbiSpec` Definitions for All 20 `bytes` Function Exports -/
/-- `Bytes::from<Vec<u8>>` on an empty `Vec<u8>` (`cap = 0`, `len = 0`). -/
@[expose] def bytesFromVecEmptySpec (pl : LinkPlacement)
    (vecPtr bufPtr sretPtr : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x8 = sretPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    VecU8HeaderOwn vecPtr dq 0#64 bufPtr 0#64 ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    VecU8HeaderOwn vecPtr dq 0#64 bufPtr 0#64 ∗
    BytesValOwn sretPtr
      (pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom.id) 1#64 0#64 0#64
/-- `Bytes::from<Vec<u8>>` on a full even-aligned buffer (`cap = len ≠ 0`, `bufPtr` bit 0 = 0). -/
@[expose] def bytesFromVecEvenSpec (pl : LinkPlacement)
    (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x8 = sretPtr ∧ len ≠ 0#64 ∧ bufPtr.getLsbD 0 = false ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    VecU8HeaderOwn vecPtr dq len bufPtr len ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    VecU8HeaderOwn vecPtr dq len bufPtr len ∗
    BytesValOwn sretPtr (pl.symAddr promotableEvenVtableSym) bufPtr len (bufPtr ||| 1#64)
/-- `Bytes::from<Vec<u8>>` on a full odd-aligned buffer (`cap = len ≠ 0`, `bufPtr` bit 0 = 1). -/
@[expose] def bytesFromVecOddSpec (pl : LinkPlacement)
    (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x8 = sretPtr ∧ len ≠ 0#64 ∧ bufPtr.getLsbD 0 = true ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    VecU8HeaderOwn vecPtr dq len bufPtr len ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    VecU8HeaderOwn vecPtr dq len bufPtr len ∗
    BytesValOwn sretPtr (pl.symAddr promotableOddVtableSym) bufPtr len bufPtr
/-- `Bytes::from<Vec<u8>>` when `len ≠ cap`: allocates a 24-byte `bytes::Shared` header (`refCnt = 1`). -/
@[expose] def bytesFromVecSharedSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtr sretPtr cap len : BitVec 64) (dq : Dfrac)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x8 = sretPtr ∧ len ≠ cap ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
    VecU8HeaderOwn vecPtr dq cap bufPtr len ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ sharedPtr : BitVec 64,
      ⌜sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 16 = 0 ∧
        sharedPtr.toNat + 24 ≤ USER_VA_LIMIT ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      VecU8HeaderOwn vecPtr dq cap bufPtr len ∗
      BytesSharedHeaderOwn sharedPtr bufPtr cap 1#64 ∗
      block sharedPtr 24 ∗
      BytesValOwn sretPtr
        (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id)
        bufPtr len sharedPtr ∗
      heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)
/-- `static_to_vec` on an empty slice (`len = 0`). -/
@[expose] def staticToVecEmptySpec (sretPtr : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x2 = 0#64 ∧ rb.x8 = sretPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    VecU8HeaderOwn sretPtr .full 0#64 1#64 0#64
/-- `static_to_vec` on a non-empty slice (`1 ≤ bs.length ≤ MAX_MALLOC_REQ`). -/
@[expose] def staticToVecNonemptySpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
      1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧
      srcPtr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsTo srcPtr dq bs ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsTo srcPtr dq bs ∗
      ptsTo newPtr .full bs ∗
      block newPtr n ∗
      VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 n) newPtr (BitVec.ofNat 64 n) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n)
/-- `static_to_mut` on an empty slice (`len = 0`). -/
@[expose] def staticToMutEmptySpec (sretPtr : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x2 = 0#64 ∧ rb.x8 = sretPtr ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    BytesMutValOwn sretPtr 1#64 0#64 0#64 (bytesMutInlineData 0#64 0#64)
/-- `static_to_mut` on a non-empty slice (`1 ≤ bs.length ≤ MAX_MALLOC_REQ`). -/
@[expose] def staticToMutNonemptySpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
      1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧
      srcPtr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsTo srcPtr dq bs ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    let nBv := BitVec.ofNat 64 n
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsTo srcPtr dq bs ∗
      ptsTo newPtr .full bs ∗
      block newPtr n ∗
      BytesMutValOwn sretPtr newPtr nBv nBv (bytesMutInlineData 0#64 nBv) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n)
/-- `promotable_is_unique` on an inline `KIND_VEC` pointer (`dataVal` bit 0 = 1 -> returns `1`). -/
@[expose] def promotableIsUniqueInlineSpec
    (dataPtr dataVal : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      dataVal.getLsbD 0 = true⌝ ∗
    ptsToU64 dataPtr dq dataVal
  post := fun _ rb' =>
    ⌜rb'.x0 = 1#64⌝ ∗
    ptsToU64 dataPtr dq dataVal
/-- `promotable_is_unique` on an `Arc`-promoted `bytes::Shared` (`dataVal` bit 0 = 0). -/
@[expose] def promotableIsUniqueArcSpec
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      sharedPtr.getLsbD 0 = false ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 16#64) dqRc refCnt
  post := fun _ rb' =>
    ⌜rb'.x0 = (if refCnt == 1#64 then 1#64 else 0#64)⌝ ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 16#64) dqRc refCnt
/-- `promotable_{odd,even}_drop` on an inline `KIND_VEC` buffer (`dataVal` bit 0 = 1):
frees `(origPtr, cap)` where `origPtr = if isEven then dataVal &&& ~1 else dataVal`. -/
@[expose] def promotableDropInlineSpec (isEven : Bool)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (dataVal slicePtr : BitVec 64) (off len physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb =>
    let origPtr := if isEven then dataVal &&& 0xfffffffffffffffe#64 else dataVal
    let cap := off + len
    ⌜rb.x0 = dataVal ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 len ∧
      dataVal.getLsbD 0 = true ∧ origPtr ≠ 0#64 ∧
      slicePtr = origPtr + BitVec.ofNat 64 off ∧
      1 ≤ cap ∧ cap < 2 ^ 63 ∧ origPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToUninit origPtr cap ∗
    block origPtr cap ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    heap (physAvail + freePhysRefund (off + len)) slotsAvail
/-- `promotable_{odd,even}_drop` on a shared `KIND_ARC` (`refCnt ≠ 1#64`): decrements `refCnt`. -/
@[expose] def promotableDropArcDecSpec
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr refCnt : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = sharedPtr ∧ sharedPtr.getLsbD 0 = false ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 16#64) .full refCnt
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64)
/-- `promotable_{odd,even}_drop` on the last `KIND_ARC` reference (`refCnt = 1#64`):
deallocates both `(bufPtr, cap)` and the 24-byte `bytes::Shared` header. -/
@[expose] def promotableDropArcLastSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr : BitVec 64) (cap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sharedPtr ∧ sharedPtr.getLsbD 0 = false ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ 1 ≤ cap ∧ cap < 2 ^ 63⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    ptsToUninit bufPtr cap ∗
    block bufPtr cap ∗
    block sharedPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    heap (physAvail + freePhysRefund cap + freePhysRefund 24) slotsAvail
/-- `promotable_{odd,even}_clone` on an already-promoted `KIND_ARC` (`sharedPtr` bit 0 = 0):
atomically increments `refCnt` (`< 2^63`) and writes a `SHARED_VTABLE` `Bytes` to `sretPtr`. -/
@[expose] def promotableCloneArcSpec (pl : LinkPlacement)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = ptr ∧ rb.x2 = len ∧ rb.x8 = sretPtr ∧
      dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      sharedPtr.getLsbD 0 = false ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      refCnt.toNat < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 16#64) .full (refCnt + 1#64) ∗
    BytesValOwn sretPtr
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id)
      ptr len sharedPtr
/-- `promotable_{odd,even}_clone` on an inline `KIND_VEC` (`dataVal` bit 0 = 1):
allocates a 24-byte `bytes::Shared` with `refCnt = 2`, CAS-promotes `*dataPtr := sharedPtr`,
and writes a `SHARED_VTABLE` `Bytes` to `sretPtr`. -/
@[expose] def promotableCloneInlineSpec (isEven : Bool) (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr dataVal ptr sretPtr : BitVec 64)
    (off len physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + allocStackNeed
  pre := fun rb =>
    let origPtr := if isEven then dataVal &&& 0xfffffffffffffffe#64 else dataVal
    let cap := off + len
    ⌜rb.x0 = dataPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 len ∧ rb.x8 = sretPtr ∧
      dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      dataVal.getLsbD 0 = true ∧
      ptr = origPtr + BitVec.ofNat 64 off ∧
      origPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      mallocPhysCost 24 ≤ physAvail ∧ mallocSlotsCost 24 ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 dataPtr .full dataVal ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let origPtr := if isEven then dataVal &&& 0xfffffffffffffffe#64 else dataVal
    let cap := off + len
    ∃ₛ sharedPtr : BitVec 64,
      ⌜sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 16 = 0 ∧
        sharedPtr.toNat + 24 ≤ USER_VA_LIMIT ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 dataPtr .full sharedPtr ∗
      BytesSharedHeaderOwn sharedPtr origPtr (BitVec.ofNat 64 cap) 2#64 ∗
      block sharedPtr 24 ∗
      BytesValOwn sretPtr
        (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id)
        ptr (BitVec.ofNat 64 len) sharedPtr ∗
      heap (physAvail - mallocPhysCost 24) (slotsAvail - mallocSlotsCost 24)
/-- `promotable_{odd,even}_to_vec` on an inline `KIND_VEC` (`dataVal` bit 0 = 1):
shifts `[off .. off + len)` to `origPtr` via `memmove` and returns `Vec<u8>(cap, origPtr, len)`. -/
@[expose] def promotableToVecInlineSpec (isEven : Bool)
    (dataVal ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len : Nat) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    let origPtr := if isEven then dataVal &&& 0xfffffffffffffffe#64 else dataVal
    ⌜rb.x0 = dataVal ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 len ∧ rb.x8 = sretPtr ∧
      dataVal.getLsbD 0 = true ∧
      ptr = origPtr + BitVec.ofNat 64 off ∧
      bufBs.length = off + len ∧ off + len < 2 ^ 63 ∧ origPtr.toNat + bufBs.length ≤ 2 ^ 64 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo origPtr .full bufBs ∗
    ptsToUninit sretPtr 24
  post := fun _ _ =>
    let origPtr := if isEven then dataVal &&& 0xfffffffffffffffe#64 else dataVal
    let moved := (bufBs.drop off).take len ++ bufBs.drop len
    ptsTo origPtr .full moved ∗
    VecU8HeaderOwn sretPtr .full
      (BitVec.ofNat 64 (off + len)) origPtr (BitVec.ofNat 64 len)
/-- `promotable_{odd,even}_to_vec` on a unique `KIND_ARC` (`refCnt = 1#64`):
deallocates `sharedPtr` (24B), shifts slice to `bufPtr` via `memmove`, returns `Vec<u8>(cap, bufPtr, len)`. -/
@[expose] def promotableToVecArcUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    let cap := bufBs.length
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 len ∧ rb.x8 = sretPtr ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.getLsbD 0 = false ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗
    ptsTo bufPtr .full bufBs ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let cap := bufBs.length
    let moved := (bufBs.drop off).take len ++ bufBs.drop len
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsTo bufPtr .full moved ∗
    VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 len) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail
/-- `promotable_{odd,even}_to_mut` on an inline `KIND_VEC` (`dataVal` bit 0 = 1, `off < 2^59`):
converts in-place to `BytesMut(ptr, len, len, bytesMutInlineData off (off + len))` with zero calls. -/
@[expose] def promotableToMutInlineSpec (isEven : Bool)
    (dataVal ptr sretPtr : BitVec 64) (off len : Nat) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    let origPtr := if isEven then dataVal &&& 0xfffffffffffffffe#64 else dataVal
    let cap := off + len
    ⌜rb.x0 = dataVal ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 len ∧ rb.x8 = sretPtr ∧
      dataVal.getLsbD 0 = true ∧
      ptr = origPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
      origPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧
      sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    let capBv := BitVec.ofNat 64 (off + len)
    let lenBv := BitVec.ofNat 64 len
    BytesMutValOwn sretPtr ptr lenBv lenBv (bytesMutInlineData (BitVec.ofNat 64 off) capBv)
/-- `promotable_{odd,even}_to_mut` on a unique `KIND_ARC` (`refCnt = 1#64`, `off < 2^59`):
deallocates `sharedPtr` (24B) and converts in-place to inline `BytesMut`. -/
@[expose] def promotableToMutArcUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 len ∧ rb.x8 = sretPtr ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.getLsbD 0 = false ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
      off + len ≤ cap ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧
      sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    BytesMutValOwn sretPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 (cap - off))
      (bytesMutInlineData (BitVec.ofNat 64 off) (BitVec.ofNat 64 cap)) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail
/-- `bytes_mut::shared_v_is_unique` (`x0 = dataPtr : &AtomicPtr<Shared>`). -/
@[expose] def sharedVIsUniqueSpec
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 32#64) dqRc refCnt
  post := fun _ rb' =>
    ⌜rb'.x0 = (if refCnt == 1#64 then 1#64 else 0#64)⌝ ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 32#64) dqRc refCnt
/-- `bytes_mut::shared_v_drop` when `refCnt ≠ 1#64`: decrements `refCnt` at `+32`. -/
@[expose] def sharedVDropDecSpec
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr refCnt : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = sharedPtr ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
      refCnt ≠ 1#64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 32#64) .full refCnt
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 32#64) .full (refCnt - 1#64)
/-- `bytes_mut::shared_v_drop` on the last reference (`refCnt = 1#64`, `1 ≤ vecCap`):
deallocates `(vecPtr, vecCap)` and the 40-byte `bytes_mut::Shared` header. -/
@[expose] def sharedVDropLastSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr vecPtr vecLen origRepr : BitVec 64)
    (vecCap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sharedPtr ∧ sharedPtr ≠ 0#64 ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
      vecPtr ≠ 0#64 ∧ 1 ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr 1#64 ∗
    ptsToUninit vecPtr vecCap ∗
    block vecPtr vecCap ∗
    block sharedPtr 40 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    heap (physAvail + freePhysRefund vecCap + freePhysRefund 40) slotsAvail
/-- `bytes_mut::shared_v_clone`: increments `refCnt` (`< 2^63`) and writes `bytes_mut::SHARED_VTABLE` `Bytes`. -/
@[expose] def sharedVCloneSpec (pl : LinkPlacement)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = ptr ∧ rb.x2 = len ∧ rb.x8 = sretPtr ∧
      dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
      refCnt.toNat < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 32#64) .full refCnt ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 32#64) .full (refCnt + 1#64) ∗
    BytesValOwn sretPtr (pl.symAddr bytesMutSharedVtableSym) ptr len sharedPtr
/-- `bytes_mut::shared_v_to_mut` when `refCnt = 1#64`: zero-call in-place conversion to `KIND_ARC` `BytesMut`. -/
@[expose] def sharedVToMutUniqueSpec
    (sharedPtr vecPtr ptr vecLen origRepr sretPtr : BitVec 64)
    (off len vecCap : Nat) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 len ∧ rb.x8 = sretPtr ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
      ptr = vecPtr + BitVec.ofNat 64 off ∧ off ≤ vecCap ∧
      vecPtr.toNat + vecCap ≤ 2 ^ 64 ∧ vecCap < 2 ^ 64 ∧
      sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr 1#64 ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr 1#64 ∗
    BytesMutValOwn sretPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 (vecCap - off)) sharedPtr
/-- `bytes_mut::shared_v_to_mut` when `refCnt ≠ 1#64` (`1 ≤ bs.length ≤ MAX_MALLOC_REQ`):
allocates fresh buffer, copies `bs`, decrements `refCnt`, and returns inline `BytesMut`. -/
@[expose] def sharedVToMutSharedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 64 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
      1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧
      ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 32#64) .full refCnt ∗
    ptsTo ptr dqSrc bs ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    let nBv := BitVec.ofNat 64 n
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 (sharedPtr + 32#64) .full (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗
      ptsTo newPtr .full bs ∗
      block newPtr n ∗
      BytesMutValOwn sretPtr newPtr nBv nBv (bytesMutInlineData 0#64 nBv) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n)
/-- `bytes_mut::shared_v_to_vec` when `refCnt = 1#64`:
takes ownership of `(vecPtr, vecCap)`, frees 40-byte `sharedPtr`, `memmove`s slice to `vecPtr`. -/
@[expose] def sharedVToVecUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr vecPtr ptr vecLen origRepr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 64 + freeStackNeed
  pre := fun rb =>
    let cap := bufBs.length
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 len ∧ rb.x8 = sretPtr ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
      ptr = vecPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
      vecPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 cap) vecPtr vecLen origRepr 1#64 ∗
    block sharedPtr 40 ∗
    ptsTo vecPtr .full bufBs ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let cap := bufBs.length
    let moved := (bufBs.drop off).take len ++ bufBs.drop len
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsTo vecPtr .full moved ∗
    VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 cap) vecPtr (BitVec.ofNat 64 len) ∗
    heap (physAvail + freePhysRefund 40) slotsAvail
/-- `bytes_mut::shared_v_to_vec` when `refCnt ≠ 1#64` (`1 ≤ bs.length ≤ MAX_MALLOC_REQ`):
allocates fresh buffer, copies `bs`, decrements `refCnt`, returns `Vec<u8>(n, newPtr, n)`. -/
@[expose] def sharedVToVecSharedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 64 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
      1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧
      ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 32#64) .full refCnt ∗
    ptsTo ptr dqSrc bs ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 (sharedPtr + 32#64) .full (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗
      ptsTo newPtr .full bs ∗
      block newPtr n ∗
      VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 n) newPtr (BitVec.ofNat 64 n) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n)
/-- `BytesMut::reserve_inner` inline `KIND_VEC` prefix reclamation (`off ≥ len`,
`(cap - len) + off ≥ additional`): copies `bs` back to `origPtr` via `memcpy`, returns `w0 = 1`. -/
@[expose] def bytesMutReserveInnerInlineReclaimSpec
    (selfPtr origPtr ptr data : BitVec 64) (bs : List (BitVec 8))
    (off cap additional : Nat) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    let len := bs.length
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 additional ∧
      selfPtr.toNat + 32 ≤ 2 ^ 64 ∧
      data.getLsbD 0 = true ∧ (data >>> 5) = BitVec.ofNat 64 off ∧
      ptr = origPtr + BitVec.ofNat 64 off ∧
      len ≤ off ∧ len ≤ cap ∧ additional ≤ (cap - len) + off ∧
      origPtr.toNat + off + cap ≤ 2 ^ 64 ∧ cap + off < 2 ^ 64⌝ ∗
    BytesMutValOwn selfPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap) data ∗
    ptsToUninit origPtr len ∗
    ptsTo ptr .full bs
  post := fun _ rb' =>
    let len := bs.length
    ⌜rb'.x0 = 1#64⌝ ∗
    BytesMutValOwn selfPtr origPtr (BitVec.ofNat 64 len)
      (BitVec.ofNat 64 (cap + off)) (data &&& 0x1f#64) ∗
    ptsTo origPtr .full bs ∗
    ptsTo ptr .full bs
/-- `BytesMut::reserve_inner` inline `KIND_VEC` reallocation growth (`off = 0`, `1 ≤ cap`,
`allocate = true` (`rb.x2` bit 0 = 1), `cap - len < additional`): grows via `do_reserve_and_handle`. -/
@[expose] def bytesMutReserveInnerInlineGrowSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr origPtr data : BitVec 64) (bs : List (BitVec 8))
    (cap additional physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 208 + reallocStackNeed
  pre := fun rb =>
    let len := bs.length
    let newCap := rawVecGrowCap cap (len + additional)
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 additional ∧
      (rb.x2.truncate 32).getLsbD 0 = true ∧
      selfPtr.toNat + 32 ≤ 2 ^ 64 ∧
      data.getLsbD 0 = true ∧ (data >>> 5) = 0#64 ∧
      origPtr ≠ 0#64 ∧ 1 ≤ cap ∧ len ≤ cap ∧ cap - len < additional ∧
      newCap ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    BytesMutValOwn selfPtr origPtr (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap) data ∗
    ptsTo origPtr .full bs ∗
    ptsToUninit (origPtr + BitVec.ofNat 64 len) (cap - len) ∗
    block origPtr cap ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    let len := bs.length
    let newCap := rawVecGrowCap cap (len + additional)
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 1#64 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      BytesMutValOwn selfPtr newPtr (BitVec.ofNat 64 len) (BitVec.ofNat 64 newCap) data ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 len) (newCap - len) ∗
      block newPtr newCap ∗
      heap (physAvail + freePhysRefund cap - reallocPhysCost newCap)
        (slotsAvail - reallocSlotsCost newCap)
/-- `BytesMut::reserve_inner` unique `KIND_ARC` fast reclamation (`refCnt = 1#64`,
`off + len + additional ≤ vecCap`): updates `self.cap := len + additional`, returns `w0 = 1`. -/
@[expose] def bytesMutReserveInnerArcUniqueReclaimSpec
    (selfPtr sharedPtr vecPtr ptr vecLen origRepr : BitVec 64)
    (off len cap additional vecCap : Nat) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 additional ∧
      selfPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sharedPtr.getLsbD 0 = false ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
      ptr = vecPtr + BitVec.ofNat 64 off ∧
      off + len + additional ≤ vecCap ∧ vecPtr.toNat + vecCap ≤ 2 ^ 64 ∧ vecCap < 2 ^ 64⌝ ∗
    BytesMutValOwn selfPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap) sharedPtr ∗
    BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr 1#64
  post := fun _ rb' =>
    ⌜rb'.x0 = 1#64⌝ ∗
    BytesMutValOwn selfPtr ptr (BitVec.ofNat 64 len)
      (BitVec.ofNat 64 (len + additional)) sharedPtr ∗
    BytesMutSharedHeaderOwn sharedPtr (BitVec.ofNat 64 vecCap) vecPtr vecLen origRepr 1#64
/-- `BytesMut::reserve_inner` shared `KIND_ARC` copy-on-write (`refCnt ≠ 1#64`, `origRepr = 0#64`,
`allocate = true`, `1 ≤ len`, `len + additional ≤ MAX_MALLOC_REQ`): allocates fresh buffer,
copies `bs`, decrements `refCnt`, converts `self` to `KIND_VEC`, returns `w0 = 1`. -/
@[expose] def bytesMutReserveInnerArcSharedCowSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (selfPtr sharedPtr vecCap vecPtr ptr vecLen refCnt : BitVec 64)
    (dqSrc : Dfrac) (bs : List (BitVec 8))
    (cap additional physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let len := bs.length
    let newCap := len + additional
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 additional ∧
      (rb.x2.truncate 32).getLsbD 0 = true ∧
      selfPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sharedPtr.getLsbD 0 = false ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 40 ≤ 2 ^ 64 ∧
      refCnt ≠ 1#64 ∧
      1 ≤ len ∧ newCap ≤ MAX_MALLOC_REQ ∧ ptr.toNat + len ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧
      mallocPhysCost newCap ≤ physAvail ∧ mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    BytesMutValOwn selfPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap) sharedPtr ∗
    BytesMutSharedHeaderOwn sharedPtr vecCap vecPtr vecLen 0#64 refCnt ∗
    ptsTo ptr dqSrc bs ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    let len := bs.length
    let newCap := len + additional
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 1#64 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      BytesMutSharedHeaderOwn sharedPtr vecCap vecPtr vecLen 0#64 (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 len) additional ∗
      block newPtr newCap ∗
      BytesMutValOwn selfPtr newPtr (BitVec.ofNat 64 len) (BitVec.ofNat 64 newCap) 1#64 ∗
      heap (physAvail - mallocPhysCost newCap) (slotsAvail - mallocSlotsCost newCap)

/-! ## 4b. `AbiSpec` Definitions for Internal `STATIC_VTABLE` & `bytes::SHARED_VTABLE` Slots -/
/-- `bytes::static_clone` (`STATIC_VTABLE` `+0x00`): writes `Bytes(STATIC_VTABLE, ptr, len, 0)` to `sretPtr`. -/
@[expose] def staticCloneSpec (pl : LinkPlacement)
    (ptr len sretPtr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1 = ptr ∧ rb.x2 = len ∧ rb.x8 = sretPtr ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    BytesValOwn sretPtr
      (pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom.id) ptr len 0#64
/-- `bytes::static_is_unique` (`STATIC_VTABLE` `+0x18`): always returns `w0 = 0` (`false`). -/
@[expose] def staticIsUniqueSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝
/-- `bytes::static_drop` (`STATIC_VTABLE` `+0x20`): single-`ret` no-op freeing zero heap memory. -/
@[expose] def staticDropSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp
/-- `bytes::shared_clone` (`bytes::SHARED_VTABLE` `+0x00`): atomically increments `refCnt` (`< 2^63`)
at `sharedPtr + 16` and writes `Bytes(bytes::SHARED_VTABLE, ptr, len, sharedPtr)` to `sretPtr`. -/
@[expose] def sharedCloneSpec (pl : LinkPlacement)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = ptr ∧ rb.x2 = len ∧ rb.x8 = sretPtr ∧
      dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      refCnt.toNat < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 16#64) .full (refCnt + 1#64) ∗
    BytesValOwn sretPtr
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13SHARED_VTABLEAtom.id)
      ptr len sharedPtr
/-- `bytes::shared_to_vec` (`bytes::SHARED_VTABLE` `+0x08`) when `refCnt = 1#64`:
CAS-takes unique ownership, deallocates 24B `sharedPtr`, `memmove`s slice to `bufPtr`, returns `Vec<u8>`. -/
@[expose] def sharedToVecUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
    (off len physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    let cap := bufBs.length
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 len ∧ rb.x8 = sretPtr ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off + len ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr.toNat + cap ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗
    ptsTo bufPtr .full bufBs ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let cap := bufBs.length
    let moved := (bufBs.drop off).take len ++ bufBs.drop len
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsTo bufPtr .full moved ∗
    VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 len) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail
/-- `bytes::shared_to_vec` (`bytes::SHARED_VTABLE` `+0x08`) when `refCnt ≠ 1#64` (`1 ≤ bs.length ≤ MAX_MALLOC_REQ`):
allocates fresh buffer, copies `bs`, decrements `refCnt` at `+16`, returns `Vec<u8>(n, newPtr, n)`. -/
@[expose] def sharedToVecSharedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
      1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧
      ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
    ptsTo ptr dqSrc bs ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗
      ptsTo newPtr .full bs ∗
      block newPtr n ∗
      VecU8HeaderOwn sretPtr .full (BitVec.ofNat 64 n) newPtr (BitVec.ofNat 64 n) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n)
/-- `bytes::shared_to_mut` (`bytes::SHARED_VTABLE` `+0x10`) when `refCnt = 1#64` (`off < 2^59`):
deallocates 24B `sharedPtr` and converts in-place to inline `KIND_VEC` `BytesMut`. -/
@[expose] def sharedToMutUniqueSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sharedPtr bufPtr ptr sretPtr : BitVec 64)
    (off len cap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 len ∧ rb.x8 = sretPtr ∧
      sharedPtr ≠ 0#64 ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ptr = bufPtr + BitVec.ofNat 64 off ∧ off < 2 ^ 59 ∧
      off + len ≤ cap ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ cap < 2 ^ 64 ∧
      sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    block sharedPtr 24 ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    BytesMutValOwn sretPtr ptr (BitVec.ofNat 64 len) (BitVec.ofNat 64 (cap - off))
      (bytesMutInlineData (BitVec.ofNat 64 off) (BitVec.ofNat 64 cap)) ∗
    heap (physAvail + freePhysRefund 24) slotsAvail
/-- `bytes::shared_to_mut` (`bytes::SHARED_VTABLE` `+0x10`) when `refCnt ≠ 1#64` (`1 ≤ bs.length ≤ MAX_MALLOC_REQ`):
allocates fresh buffer, copies `bs`, decrements `refCnt` at `+16`, returns inline `BytesMut`. -/
@[expose] def sharedToMutSharedSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + allocStackNeed
  pre := fun rb =>
    let n := bs.length
    ⌜rb.x0 = sharedPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 n ∧ rb.x8 = sretPtr ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧ refCnt ≠ 1#64 ∧
      1 ≤ n ∧ n ≤ MAX_MALLOC_REQ ∧
      ptr.toNat + n ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      mallocPhysCost n ≤ physAvail ∧ mallocSlotsCost n ≤ slotsAvail⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 16#64) .full refCnt ∗
    ptsTo ptr dqSrc bs ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let n := bs.length
    let nBv := BitVec.ofNat 64 n
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + n ≤ USER_VA_LIMIT ∧ newPtr.toNat + n ≤ 2 ^ 64⌝ ∗
      ptsToU8 lseAddr dqLse lseFlag ∗
      ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64) ∗
      ptsTo ptr dqSrc bs ∗
      ptsTo newPtr .full bs ∗
      block newPtr n ∗
      BytesMutValOwn sretPtr newPtr nBv nBv (bytesMutInlineData 0#64 nBv) ∗
      heap (physAvail - mallocPhysCost n) (slotsAvail - mallocSlotsCost n)
/-- `bytes::shared_is_unique` (`bytes::SHARED_VTABLE` `+0x18`, `x0 = dataPtr : &AtomicPtr<Shared>`). -/
@[expose] def sharedIsUniqueSpec
    (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ dataPtr.toNat % 8 = 0 ∧ dataPtr.toNat + 8 ≤ 2 ^ 64 ∧
      sharedPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 16#64) dqRc refCnt
  post := fun _ rb' =>
    ⌜rb'.x0 = (if refCnt == 1#64 then 1#64 else 0#64)⌝ ∗
    ptsToU64 dataPtr dqData sharedPtr ∗
    ptsToU64 (sharedPtr + 16#64) dqRc refCnt
/-- `bytes::shared_drop` (`bytes::SHARED_VTABLE` `+0x20`) when `refCnt ≠ 1#64`: decrements `refCnt` at `+16`. -/
@[expose] def sharedDropDecSpec
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr refCnt : BitVec 64) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = sharedPtr ∧ sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      refCnt ≠ 1#64⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 16#64) .full refCnt
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (sharedPtr + 16#64) .full (refCnt - 1#64)
/-- `bytes::shared_drop` (`bytes::SHARED_VTABLE` `+0x20`) on the last reference (`refCnt = 1#64`):
deallocates both `(bufPtr, cap)` and the 24-byte `bytes::Shared` header. -/
@[expose] def sharedDropLastSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (sharedPtr bufPtr : BitVec 64) (cap physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sharedPtr ∧ sharedPtr ≠ 0#64 ∧
      sharedPtr.toNat % 8 = 0 ∧ sharedPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ 1 ≤ cap ∧ cap < 2 ^ 63⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    BytesSharedHeaderOwn sharedPtr bufPtr (BitVec.ofNat 64 cap) 1#64 ∗
    ptsToUninit bufPtr cap ∗
    block bufPtr cap ∗
    block sharedPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    heap (physAvail + freePhysRefund cap + freePhysRefund 24) slotsAvail

/-! ## 5. Complete 23-Export `WireBytesContracts` Bundle -/
/-- Complete verified contract bundle for all 23 `bytes` exports in `GeneratedLean.WireAtoms`. -/
structure WireBytesContracts (pl : LinkPlacement) : Prop where
  placement : WireBytesPlacement pl
  promotable_even_vtable_ok : WireBytesLoadedCtx pl ⊢ PromotableEvenVtableLoaded pl
  promotable_odd_vtable_ok : WireBytesLoadedCtx pl ⊢ PromotableOddVtableLoaded pl
  bytes_mut_shared_vtable_ok : WireBytesLoadedCtx pl ⊢ BytesMutSharedVtableLoaded pl
  abort_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (fmtStack : Nat) (P : SepProp),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (divergeSpec fmtStack P) →
      AbiCallOk onExit (pl.symAddr bytesAbortSym) ctx (divergeSpec (16 + fmtStack) P)
  panic_advance_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (fmtStack : Nat) (P : SepProp),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (divergeSpec fmtStack P) →
      AbiCallOk onExit (pl.symAddr bytesPanicAdvanceSym) ctx (divergeSpec (48 + fmtStack) P)
  from_vec_empty_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (vecPtr bufPtr sretPtr : BitVec 64) (dq : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecEmptySpec pl vecPtr bufPtr sretPtr dq)
  from_vec_even_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecEvenSpec pl vecPtr bufPtr sretPtr len dq)
  from_vec_odd_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecOddSpec pl vecPtr bufPtr sretPtr len dq)
  from_vec_shared_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (vecPtr bufPtr sretPtr cap len : BitVec 64) (dq : Dfrac)
      (physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
        (bytesFromVecSharedSpec pl heap block vecPtr bufPtr sretPtr cap len dq
          physAvail slotsAvail allocStackNeed)
  static_to_vec_empty_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (sretPtr : BitVec 64),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr bytesStaticToVecSym) ctx (staticToVecEmptySpec sretPtr)
  static_to_vec_nonempty_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
      (physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) →
      AbiCallOk onExit (pl.symAddr bytesStaticToVecSym) ctx
        (staticToVecNonemptySpec heap block srcPtr sretPtr dq bs
          physAvail slotsAvail allocStackNeed)
  static_to_mut_empty_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (sretPtr : BitVec 64),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr bytesStaticToMutSym) ctx (staticToMutEmptySpec sretPtr)
  static_to_mut_nonempty_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (srcPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
      (physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs) →
      AbiCallOk onExit (pl.symAddr bytesStaticToMutSym) ctx
        (staticToMutNonemptySpec heap block srcPtr sretPtr dq bs
          physAvail slotsAvail allocStackNeed)
  promotable_is_unique_inline_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dataPtr dataVal : BitVec 64) (dq : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr promotableIsUniqueSym) ctx
        (promotableIsUniqueInlineSpec dataPtr dataVal dq)
  promotable_is_unique_arc_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr promotableIsUniqueSym) ctx
        (promotableIsUniqueArcSpec dataPtr sharedPtr refCnt dqData dqRc)
  promotable_odd_drop_inline_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (dataVal slicePtr : BitVec 64) (off len physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block dataVal (off + len) physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr promotableOddDropSym) ctx
        (promotableDropInlineSpec false heap block dataVal slicePtr off len
          physAvail slotsAvail freeStackNeed)
  promotable_odd_drop_arc_dec_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr refCnt : BitVec 64),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr promotableOddDropSym) ctx
        (promotableDropArcDecSpec lseAddr dqLse lseFlag sharedPtr refCnt)
  promotable_odd_drop_arc_last_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr bufPtr : BitVec 64) (cap physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block bufPtr cap physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24
          (physAvail + freePhysRefund cap) slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr promotableOddDropSym) ctx
        (promotableDropArcLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
          cap physAvail slotsAvail freeStackNeed)
  promotable_even_drop_inline_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (dataVal slicePtr : BitVec 64) (off len physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block (dataVal &&& 0xfffffffffffffffe#64) (off + len)
          physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
        (promotableDropInlineSpec true heap block dataVal slicePtr off len
          physAvail slotsAvail freeStackNeed)
  promotable_even_drop_arc_dec_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr refCnt : BitVec 64),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
        (promotableDropArcDecSpec lseAddr dqLse lseFlag sharedPtr refCnt)
  promotable_even_drop_arc_last_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr bufPtr : BitVec 64) (cap physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block bufPtr cap physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24
          (physAvail + freePhysRefund cap) slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
        (promotableDropArcLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
          cap physAvail slotsAvail freeStackNeed)
  promotable_odd_clone_arc_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr promotableOddCloneSym) ctx
        (promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
          refCnt dqData)
  promotable_odd_clone_inline_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (dataPtr dataVal ptr sretPtr : BitVec 64)
      (off len physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
        (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal) →
      AbiCallOk onExit (pl.symAddr promotableOddCloneSym) ctx
        (promotableCloneInlineSpec false pl heap block lseAddr dqLse lseFlag
          dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed)
  promotable_even_clone_arc_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr promotableEvenCloneSym) ctx
        (promotableCloneArcSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
          refCnt dqData)
  promotable_even_clone_inline_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (dataPtr dataVal ptr sretPtr : BitVec 64)
      (off len physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
        (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag dataVal) →
      AbiCallOk onExit (pl.symAddr promotableEvenCloneSym) ctx
        (promotableCloneInlineSpec true pl heap block lseAddr dqLse lseFlag
          dataPtr dataVal ptr sretPtr off len physAvail slotsAvail allocStackNeed)
  promotable_odd_to_vec_inline_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dataVal ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8)) (off len : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec dataVal bufBs 0 off) →
      AbiCallOk onExit (pl.symAddr promotableOddToVecSym) ctx
        (promotableToVecInlineSpec false dataVal ptr sretPtr bufBs off len)
  promotable_odd_to_vec_arc_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
      (off len physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
        (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec bufPtr bufBs 0 off) →
      AbiCallOk onExit (pl.symAddr promotableOddToVecSym) ctx
        (promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
          sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed)
  promotable_even_to_vec_inline_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dataVal ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8)) (off len : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec (dataVal &&& 0xfffffffffffffffe#64) bufBs 0 off) →
      AbiCallOk onExit (pl.symAddr promotableEvenToVecSym) ctx
        (promotableToVecInlineSpec true dataVal ptr sretPtr bufBs off len)
  promotable_even_to_vec_arc_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
      (off len physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
        (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec bufPtr bufBs 0 off) →
      AbiCallOk onExit (pl.symAddr promotableEvenToVecSym) ctx
        (promotableToVecArcUniqueSpec heap block lseAddr dqLse lseFlag
          sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed)
  promotable_odd_to_mut_inline_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dataVal ptr sretPtr : BitVec 64) (off len : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr promotableOddToMutSym) ctx
        (promotableToMutInlineSpec false dataVal ptr sretPtr off len)
  promotable_odd_to_mut_arc_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (sharedPtr bufPtr ptr sretPtr : BitVec 64)
      (off len cap physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr promotableOddToMutSym) ctx
        (promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
          off len cap physAvail slotsAvail freeStackNeed)
  promotable_even_to_mut_inline_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dataVal ptr sretPtr : BitVec 64) (off len : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr promotableEvenToMutSym) ctx
        (promotableToMutInlineSpec true dataVal ptr sretPtr off len)
  promotable_even_to_mut_arc_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (sharedPtr bufPtr ptr sretPtr : BitVec 64)
      (off len cap physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr promotableEvenToMutSym) ctx
        (promotableToMutArcUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
          off len cap physAvail slotsAvail freeStackNeed)
  shared_v_is_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr sharedVIsUniqueSym) ctx
        (sharedVIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc)
  shared_v_drop_dec_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr refCnt : BitVec 64),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr sharedVDropSym) ctx
        (sharedVDropDecSpec lseAddr dqLse lseFlag sharedPtr refCnt)
  shared_v_drop_last_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr vecPtr vecLen origRepr : BitVec 64)
      (vecCap physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block vecPtr vecCap physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 40
          (physAvail + freePhysRefund vecCap) slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr sharedVDropSym) ctx
        (sharedVDropLastSpec heap block lseAddr dqLse lseFlag sharedPtr vecPtr vecLen origRepr
          vecCap physAvail slotsAvail freeStackNeed)
  shared_v_clone_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr sharedVCloneSym) ctx
        (sharedVCloneSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
          refCnt dqData)
  shared_v_to_mut_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (sharedPtr vecPtr ptr vecLen origRepr sretPtr : BitVec 64) (off len vecCap : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr sharedVToMutSym) ctx
        (sharedVToMutUniqueSpec sharedPtr vecPtr ptr vecLen origRepr sretPtr off len vecCap)
  shared_v_to_mut_shared_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
      (physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs) →
      AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr sharedVToMutSym) ctx
        (sharedVToMutSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
          dqSrc bs physAvail slotsAvail allocStackNeed)
  shared_v_to_vec_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr vecPtr ptr vecLen origRepr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
      (off len physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 40 physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec vecPtr bufBs 0 off) →
      AbiCallOk onExit (pl.symAddr sharedVToVecSym) ctx
        (sharedVToVecUniqueSpec heap block lseAddr dqLse lseFlag sharedPtr vecPtr ptr vecLen
          origRepr sretPtr bufBs off len physAvail slotsAvail freeStackNeed)
  shared_v_to_vec_shared_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
      (physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs) →
      AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr sharedVToVecSym) ctx
        (sharedVToVecSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
          dqSrc bs physAvail slotsAvail allocStackNeed)
  reserve_inner_inline_reclaim_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (selfPtr origPtr ptr data : BitVec 64) (bs : List (BitVec 8)) (off cap additional : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full bs) →
      AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
        (bytesMutReserveInnerInlineReclaimSpec selfPtr origPtr ptr data bs off cap additional)
  reserve_inner_inline_grow_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (selfPtr origPtr data : BitVec 64) (bs : List (BitVec 8))
      (cap additional physAvail slotsAvail reallocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → (∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
          (rdlReallocGrowSpec heap block origPtr bs oldReq physAvail slotsAvail reallocStackNeed)) →
      AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
        (bytesMutReserveInnerInlineGrowSpec heap block selfPtr origPtr data bs
          cap additional physAvail slotsAvail reallocStackNeed)
  reserve_inner_arc_unique_reclaim_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (selfPtr sharedPtr vecPtr ptr vecLen origRepr : BitVec 64)
      (off len cap additional vecCap : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
        (bytesMutReserveInnerArcUniqueReclaimSpec selfPtr sharedPtr vecPtr ptr vecLen origRepr
          off len cap additional vecCap)
  reserve_inner_arc_shared_cow_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (selfPtr sharedPtr vecCap vecPtr ptr vecLen refCnt : BitVec 64)
      (dqSrc : Dfrac) (bs : List (BitVec 8))
      (cap additional physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) → AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs) →
      AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr bytesMutReserveInnerSym) ctx
        (bytesMutReserveInnerArcSharedCowSpec heap block lseAddr dqLse lseFlag
          selfPtr sharedPtr vecCap vecPtr ptr vecLen refCnt dqSrc bs
          cap additional physAvail slotsAvail allocStackNeed)
  static_vtable_ok : WireBytesLoadedCtx pl ⊢ StaticVtableLoaded pl
  bytes_shared_vtable_ok : WireBytesLoadedCtx pl ⊢ BytesSharedVtableLoaded pl
  static_clone_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (ptr len sretPtr : BitVec 64),
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes12static_cloneAtom.id) ctx
        (staticCloneSpec pl ptr len sretPtr)
  static_is_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx],
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes16static_is_uniqueAtom.id) ctx
        staticIsUniqueSpec
  static_drop_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx],
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id) ctx
        staticDropSpec
  shared_clone_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (dataPtr sharedPtr ptr len sretPtr refCnt : BitVec 64) (dqData : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr ldadd8RelaxSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes12shared_cloneAtom.id) ctx
        (sharedCloneSpec pl lseAddr dqLse lseFlag dataPtr sharedPtr ptr len sretPtr
          refCnt dqData)
  shared_to_vec_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr bufPtr ptr sretPtr : BitVec 64) (bufBs : List (BitVec 8))
      (off len physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
        (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag 1#64) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec bufPtr bufBs 0 off) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id) ctx
        (sharedToVecUniqueSpec heap block lseAddr dqLse lseFlag
          sharedPtr bufPtr ptr sretPtr bufBs off len physAvail slotsAvail freeStackNeed)
  shared_to_vec_shared_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
      (physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr cas8AcqRelSym) ctx
        (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs) →
      AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_vecAtom.id) ctx
        (sharedToVecSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
          dqSrc bs physAvail slotsAvail allocStackNeed)
  shared_to_mut_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (sharedPtr bufPtr ptr sretPtr : BitVec 64)
      (off len cap physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24 physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id) ctx
        (sharedToMutUniqueSpec heap block sharedPtr bufPtr ptr sretPtr
          off len cap physAvail slotsAvail freeStackNeed)
  shared_to_mut_shared_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr ptr sretPtr refCnt : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
      (physAvail slotsAvail allocStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed) →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc bs) →
      AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes13shared_to_mutAtom.id) ctx
        (sharedToMutSharedSpec heap block lseAddr dqLse lseFlag sharedPtr ptr sretPtr refCnt
          dqSrc bs physAvail slotsAvail allocStackNeed)
  shared_is_unique_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dataPtr sharedPtr refCnt : BitVec 64) (dqData dqRc : Dfrac),
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes16shared_is_uniqueAtom.id) ctx
        (sharedIsUniqueSpec dataPtr sharedPtr refCnt dqData dqRc)
  shared_drop_dec_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr refCnt : BitVec 64),
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag refCnt) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id) ctx
        (sharedDropDecSpec lseAddr dqLse lseFlag sharedPtr refCnt)
  shared_drop_last_ok : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
      (sharedPtr bufPtr : BitVec 64) (cap physAvail slotsAvail freeStackNeed : Nat),
      (ctx ⊢ WireBytesLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr ldadd8RelSym) ctx
        (aarch64Ldadd8Spec lseAddr dqLse lseFlag 1#64) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block bufPtr cap physAvail slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec heap block sharedPtr 24
          (physAvail + freePhysRefund cap) slotsAvail freeStackNeed) →
      AbiCallOk onExit (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11shared_dropAtom.id) ctx
        (sharedDropLastSpec heap block lseAddr dqLse lseFlag sharedPtr bufPtr
          cap physAvail slotsAvail freeStackNeed)

end LibsignalBinary.Proofs.Wire.BytesDefs
