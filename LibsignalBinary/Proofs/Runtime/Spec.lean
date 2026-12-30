/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd.Proofs.Rt.PanicAbort
public import LibsignalBinary.Proofs.Runtime.Defs
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import

/-!
# `libsignal-cli` Runtime Supplement Subsystem Specification (`LibsignalBinary.Proofs.Runtime.Spec`)

Defines `RuntimePlacement`, `RuntimeLoadedCtx`, and `RuntimeSatisfiesModule`
for the `RuntimeAtoms` supplement ([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.Spec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk CodeAtomLoaded RODataAtomLoaded
  GotSlotFrozen ptsTo)
open AtomSep.ObjLink (LinkPlacement TargetRef)
open VerifiedLibraries.MuslRust (syscall_cpAtom syscall_cp_cAtom syscall_retAtom errno_locationAtom
  memcpyAtom raiseSigabrtSpec abortSpec)
open VerifiedLibraries.Mallocng (MallocngIface freeBudgetSpec freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rustReallocSym rustAllocZeroedSym
  rustNoAllocShimSym rdlAllocSym rdlDeallocSym rdlReallocSym rdlAllocZeroedSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec rdlAllocZeroedSpec callocNonOomSpec
  rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom
  rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom
  RustStdPanicAbortLinked RustStdPanicAbortCtx divergeSpec
  stdProcessAbortSpec rustAbortSpec rustStartPanicSpec rustPanicSpec)
open LibsignalBinary.Generated.Runtime (
  openAtom closeAtom aio_closeAtom bcmpAtom memcmpAtom strlenAtom
  aarch64_cas8_acq_relAtom aarch64_ldadd8_relAtom aarch64_ldadd8_relaxAtom
  rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom
  rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom
  rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom
  rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom
  rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2Atom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom
  rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
  rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom
  rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom
  cst16_off30Atom
  rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom
  rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom
  rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom
  rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom
  rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom
  rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom
  rNvNtCs2kXltWtc1W_4core9panicking5panicAtom
  rNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_checkAtom
  rNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_failAtom
  rNvNtCs2kXltWtc1W_4core6option13unwrap_failedAtom
  rNvNtCs2kXltWtc1W_4core6result13unwrap_failedAtom
  rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom
  rINvNtCs2kXltWtc1W_4core9panicking13assert_failedjjEB4Atom
  rINvNtCs2kXltWtc1W_4core9panicking13assert_failedyyEB4Atom
  rNvNtCs2kXltWtc1W_4core9panicking19assert_failed_innerAtom
  lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_relAtom
  lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_286Atom
  oUTLINED_FUNCTION_0Atom
  rNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failedAtom
  alloc_cli_oUTLINED_FUNCTION_0Atom
  rNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_mul_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_neg_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_shl_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumedAtom)
open LibsignalBinary.Proofs.Runtime.Defs (
  growOneU8Sym growOneVecU8Sym growOneStringSym stringCloneSym
  fromUtf8Sym durationSinceSym systemTimeAddSym
  stdProcessAbortSym rustAbortSym rustStartPanicSym rustPanicSym panicWithHookSym
  endShortBacktraceSym rustBeginUnwindSym panicFmtSym panicSym
  panicBoundsCheckSym sliceIndexFailSym optionUnwrapFailedSym resultUnwrapFailedSym
  optionExpectFailedSym assertFailedU32Sym assertFailedUsizeSym assertFailedInnerSym
  vecRemoveAssertFailedSym capacityOverflowSym
  panicConstAddSym panicConstMulSym panicConstNegSym panicConstShlSym panicConstSubSym
  panicConstAsyncSym fmtDisplayUsizeSym fmtDisplayArgumentsSym fmtDisplayU32Sym
  finishGrowU8FreshSpec finishGrowU8ReallocSpec
  rawVecGrowOneU8FreshSpec rawVecGrowOneU8ReallocSpec
  rawVecGrowOne24FreshSpec rawVecGrowOne24ReallocSpec
  stringCloneEmptySpec stringCloneNonemptySpec
  bcmpSpec strlenPaddedSpec
  aioCloseNoopSpec muslCloseSpec muslOpenRdonlySpec muslOpenEnoentSpec
  muslOpenWronlyCreatTruncSpec
  aarch64Cas8AcqRelSpec aarch64Ldadd8Spec
  fromUtf8Spec TimespecVal subTimespecOkSpec subTimespecSpec
  durationSinceOkSpec durationSinceSpec systemTimeAddSpec
  assertFailedInnerSpec rustBeginUnwindSpec)

/-- Static symbol-to-atom, alignment, and veneer-absence invariants for the `RuntimeAtoms`
supplement (every field defaults to `:= by decide`). -/
structure RuntimePlacement (pl : LinkPlacement) : Prop where
  -- Preserved initial fields:
  sym_open : pl.symAddr "open" = pl.atomAddr openAtom.id := by decide
  sym_close : pl.symAddr "close" = pl.atomAddr closeAtom.id := by decide
  sym_bcmp : pl.symAddr "bcmp" = pl.atomAddr bcmpAtom.id := by decide
  sym_memcmp : pl.symAddr "memcmp" = pl.atomAddr memcmpAtom.id := by decide
  sym_strlen : pl.symAddr "strlen" = pl.atomAddr strlenAtom.id := by decide
  panicAbort : RustStdPanicAbortLinked pl := by exact {}
  sym_rust_alloc :
    pl.symAddr rustAllocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom.id := by decide
  sym_rust_alloc_zeroed :
    pl.symAddr rustAllocZeroedSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom.id := by decide
  -- AllocShims, `RawVec::grow_one`, and `String::clone`:
  sym_rust_dealloc :
    pl.symAddr rustDeallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom.id := by decide
  sym_rust_realloc :
    pl.symAddr rustReallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom.id := by decide
  sym_rust_no_alloc_shim :
    pl.symAddr rustNoAllocShimSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2Atom.id := by decide
  sym_rdl_alloc :
    pl.symAddr rdlAllocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id := by decide
  sym_rdl_dealloc :
    pl.symAddr rdlDeallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id := by decide
  sym_rdl_realloc :
    pl.symAddr rdlReallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id := by decide
  sym_rdl_alloc_zeroed :
    pl.symAddr rdlAllocZeroedSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id := by decide
  alias_finish_grow_std :
    pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id =
      pl.atomAddr VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id := by decide
  sym_grow_one_u8 :
    pl.symAddr growOneU8Sym =
      pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom.id := by decide
  sym_grow_one_vec_u8 :
    pl.symAddr growOneVecU8Sym =
      pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id := by decide
  sym_grow_one_string :
    pl.symAddr growOneStringSym =
      pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id := by decide
  sym_string_clone :
    pl.symAddr stringCloneSym =
      pl.atomAddr rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id := by decide
  sym_memcpy :
    pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  ven_rust_alloc :
    pl.veneerAt rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom.id 0x0 = none := by decide
  ven_rust_dealloc :
    pl.veneerAt rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom.id 0x0 = none := by decide
  ven_rust_realloc :
    pl.veneerAt rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom.id 0x0 = none := by decide
  ven_rust_alloc_zeroed :
    pl.veneerAt rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom.id 0x0 = none := by decide
  ven_rdl_alloc :
    pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none := by decide
  ven_rdl_dealloc :
    pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none := by decide
  ven_rdl_realloc :
    pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none := by decide
  ven_rdl_alloc_zeroed :
    pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none := by decide
  ven_finish_grow_b7_realloc :
    pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x28 = none := by decide
  ven_finish_grow_b7_shim :
    pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x54 = none := by decide
  ven_finish_grow_b7_alloc :
    pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x60 = none := by decide
  ven_finish_grow_std_realloc :
    pl.veneerAt VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x58 = none := by decide
  ven_finish_grow_std_shim :
    pl.veneerAt VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x68 = none := by decide
  ven_finish_grow_std_alloc :
    pl.veneerAt VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id 0x74 = none := by decide
  ven_grow_one_u8_fg :
    pl.veneerAt rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom.id 0x30 = none := by decide
  ven_grow_one_std_fg :
    pl.veneerAt rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id 0x38 = none := by decide
  ven_string_clone_shim :
    pl.veneerAt rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id 0x20 = none := by decide
  ven_string_clone_alloc :
    pl.veneerAt rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id 0x2c = none := by decide
  ven_string_clone_memcpy :
    pl.veneerAt rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.id 0x40 = none := by decide
  -- MemcmpStrlen:
  ven_bcmp : pl.veneerAt bcmpAtom.id 0x0 = none := by decide
  -- FileIo:
  sym_aio_close : pl.symAddr "__aio_close" = pl.atomAddr aio_closeAtom.id := by decide
  ndef_aio_close : pl.undefWeak "__aio_close" = false := by decide
  sym_syscall_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by decide
  sym_syscall_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by decide
  ndef_syscall_cp_c : pl.undefWeak "__syscall_cp_c" = false := by decide
  sym_syscall_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  sym_errno_location : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  ven_syscall_cp : pl.veneerAt syscall_cpAtom.id 0x0 = none := by decide
  ven_syscall_ret_errno : pl.veneerAt syscall_retAtom.id 0x24 = none := by decide
  ven_close_aio : pl.veneerAt closeAtom.id 0x8 = none := by decide
  ven_close_sccp : pl.veneerAt closeAtom.id 0x28 = none := by decide
  ven_close_ret : pl.veneerAt closeAtom.id 0x38 = none := by decide
  ven_open_sccp : pl.veneerAt openAtom.id 0x64 = none := by decide
  ven_open_ret : pl.veneerAt openAtom.id 0x8c = none := by decide
  -- Atomics:
  sym_cas8_acq_rel :
    pl.symAddr "__aarch64_cas8_acq_rel" = pl.atomAddr aarch64_cas8_acq_relAtom.id := by decide
  sym_ldadd8_rel :
    pl.symAddr "__aarch64_ldadd8_rel" = pl.atomAddr aarch64_ldadd8_relAtom.id := by decide
  sym_ldadd8_relax :
    pl.symAddr "__aarch64_ldadd8_relax" = pl.atomAddr aarch64_ldadd8_relaxAtom.id := by decide
  -- Utf8Time:
  sym_from_utf8 :
    pl.symAddr fromUtf8Sym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id := by decide
  utf8_table_bound :
    (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id).toNat + 256 ≤ 2 ^ 64 := by decide
  cst16_off30_align :
    (pl.atomAddr cst16_off30Atom.id).toNat % 16 = 0 := by decide
  cst16_off30_bound :
    (pl.atomAddr cst16_off30Atom.id).toNat + 16 ≤ 2 ^ 64 := by decide
  sym_duration_since :
    pl.symAddr durationSinceSym =
      pl.atomAddr rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom.id := by decide
  ven_duration_since_sub :
    pl.veneerAt rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom.id 0x2c = none := by decide
  sym_system_time_add :
    pl.symAddr systemTimeAddSym =
      pl.atomAddr rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom.id := by decide
  -- PanicWrappers:
  sym_end_short_backtrace :
    pl.symAddr endShortBacktraceSym =
      pl.atomAddr rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom.id := by decide
  sym_rust_begin_unwind :
    pl.symAddr rustBeginUnwindSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom.id := by decide
  sym_panic_fmt :
    pl.symAddr panicFmtSym =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom.id := by decide
  sym_panic :
    pl.symAddr panicSym =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core9panicking5panicAtom.id := by decide
  sym_panic_bounds_check :
    pl.symAddr panicBoundsCheckSym =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_checkAtom.id := by decide
  sym_slice_index_fail :
    pl.symAddr sliceIndexFailSym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_failAtom.id := by decide
  sym_option_unwrap_failed :
    pl.symAddr optionUnwrapFailedSym =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core6option13unwrap_failedAtom.id := by decide
  sym_result_unwrap_failed :
    pl.symAddr resultUnwrapFailedSym =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core6result13unwrap_failedAtom.id := by decide
  sym_option_expect_failed :
    pl.symAddr optionExpectFailedSym =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom.id := by decide
  sym_assert_failed_u32 :
    pl.symAddr assertFailedU32Sym =
      pl.atomAddr rINvNtCs2kXltWtc1W_4core9panicking13assert_failedjjEB4Atom.id := by decide
  sym_assert_failed_usize :
    pl.symAddr assertFailedUsizeSym =
      pl.atomAddr rINvNtCs2kXltWtc1W_4core9panicking13assert_failedyyEB4Atom.id := by decide
  sym_assert_failed_inner :
    pl.symAddr assertFailedInnerSym =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core9panicking19assert_failed_innerAtom.id := by decide
  sym_vec_remove_assert_failed :
    pl.symAddr vecRemoveAssertFailedSym =
      pl.atomAddr rNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failedAtom.id := by decide
  sym_capacity_overflow :
    pl.symAddr capacityOverflowSym =
      pl.atomAddr rNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflowAtom.id := by decide
  sym_panic_const_add :
    pl.symAddr panicConstAddSym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom.id := by decide
  sym_panic_const_mul :
    pl.symAddr panicConstMulSym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_mul_overflowAtom.id := by decide
  sym_panic_const_neg :
    pl.symAddr panicConstNegSym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_neg_overflowAtom.id := by decide
  sym_panic_const_shl :
    pl.symAddr panicConstShlSym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_shl_overflowAtom.id := by decide
  sym_panic_const_sub :
    pl.symAddr panicConstSubSym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom.id := by decide
  sym_panic_const_async :
    pl.symAddr panicConstAsyncSym =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumedAtom.id := by decide
  switch_rel_align :
    (pl.atomAddr lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_relAtom.id).toNat % 4 = 0 := by decide
  switch_rel_bound :
    (pl.atomAddr lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_relAtom.id).toNat + 12 ≤ 2 ^ 64 := by decide
  switch_286_align :
    (pl.atomAddr lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_286Atom.id).toNat % 8 = 0 := by decide
  switch_286_bound :
    (pl.atomAddr lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_286Atom.id).toNat + 24 ≤ 2 ^ 64 := by decide
  ven_panic_handler_hook1 :
    pl.veneerAt rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id 0x40 = none := by decide
  ven_panic_handler_hook2 :
    pl.veneerAt rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom.id 0x6c = none := by decide
  ven_end_short_backtrace :
    pl.veneerAt rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom.id 0x8 = none := by decide
  ven_rust_begin_unwind :
    pl.veneerAt rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom.id 0x1c = none := by decide
  ven_panic_fmt :
    pl.veneerAt rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom.id 0x24 = none := by decide
  ven_panic :
    pl.veneerAt rNvNtCs2kXltWtc1W_4core9panicking5panicAtom.id 0x10 = none := by decide
  ven_panic_bounds_check :
    pl.veneerAt rNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_checkAtom.id 0x34 = none := by decide
  ven_slice_index_fail_1 :
    pl.veneerAt rNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_failAtom.id 0x40 = none := by decide
  ven_slice_index_fail_2 :
    pl.veneerAt rNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_failAtom.id 0x80 = none := by decide
  ven_slice_index_fail_3 :
    pl.veneerAt rNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_failAtom.id 0xb0 = none := by decide
  ven_option_unwrap_failed :
    pl.veneerAt rNvNtCs2kXltWtc1W_4core6option13unwrap_failedAtom.id 0x18 = none := by decide
  ven_result_unwrap_failed :
    pl.veneerAt rNvNtCs2kXltWtc1W_4core6result13unwrap_failedAtom.id 0x48 = none := by decide
  ven_option_expect_failed :
    pl.veneerAt rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom.id 0x2c = none := by decide
  ven_assert_failed_u32 :
    pl.veneerAt rINvNtCs2kXltWtc1W_4core9panicking13assert_failedjjEB4Atom.id 0x18 = none := by decide
  ven_assert_failed_usize :
    pl.veneerAt rINvNtCs2kXltWtc1W_4core9panicking13assert_failedyyEB4Atom.id 0x18 = none := by decide
  ven_assert_failed_inner :
    pl.veneerAt rNvNtCs2kXltWtc1W_4core9panicking19assert_failed_innerAtom.id 0xbc = none := by decide
  ven_outlined_0 :
    pl.veneerAt oUTLINED_FUNCTION_0Atom.id 0x18 = none := by decide
  ven_vec_remove_assert_failed :
    pl.veneerAt rNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failedAtom.id 0x24 = none := by decide
  ven_alloc_outlined_0 :
    pl.veneerAt alloc_cli_oUTLINED_FUNCTION_0Atom.id 0x10 = none := by decide
  ven_capacity_overflow :
    pl.veneerAt rNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflowAtom.id 0x1c = none := by decide
  ven_panic_const_add :
    pl.veneerAt rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom.id 0x18 = none := by decide
  ven_panic_const_mul :
    pl.veneerAt rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_mul_overflowAtom.id 0x18 = none := by decide
  ven_panic_const_neg :
    pl.veneerAt rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_neg_overflowAtom.id 0x18 = none := by decide
  ven_panic_const_shl :
    pl.veneerAt rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_shl_overflowAtom.id 0x18 = none := by decide
  ven_panic_const_sub :
    pl.veneerAt rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom.id 0x18 = none := by decide
  ven_panic_const_async :
    pl.veneerAt rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumedAtom.id 0x18 = none := by decide

/-- Persistent code, `.rodata`, and GOT atoms loaded by the `RuntimeAtoms` supplement (all carved
in `libsignalCliBinStaticConfig.entries`). -/
@[expose] def RuntimeLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded openAtom pl ∗
  CodeAtomLoaded closeAtom pl ∗
  CodeAtomLoaded bcmpAtom pl ∗
  CodeAtomLoaded memcmpAtom pl ∗
  CodeAtomLoaded strlenAtom pl ∗
  RustStdPanicAbortCtx pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2Atom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl ∗
  CodeAtomLoaded rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom pl ∗
  CodeAtomLoaded rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded aio_closeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl ∗
  CodeAtomLoaded aarch64_cas8_acq_relAtom pl ∗
  CodeAtomLoaded aarch64_ldadd8_relAtom pl ∗
  CodeAtomLoaded aarch64_ldadd8_relaxAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl ∗
  RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl ∗
  CodeAtomLoaded rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTime14duration_sinceAtom pl ∗
  CodeAtomLoaded rNvXs6_NtCsiKaSbYLw9fL_3std4timeNtB5_10SystemTimeINtNtNtCs2kXltWtc1W_4core3ops5arith3AddNtNtBS_4time8DurationE3addAtom pl ∗
  CodeAtomLoaded rNCNvNtCsiKaSbYLw9fL_3std9panicking13panic_handler0B5Atom pl ∗
  CodeAtomLoaded rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace26_rust_end_short_backtraceNCNvNtB6_9panicking13panic_handler0zEB6Atom pl ∗
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc17rust_begin_unwindAtom pl ∗
  CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking9panic_fmtAtom pl ∗
  CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking5panicAtom pl ∗
  CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_checkAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice5index16slice_index_failAtom pl ∗
  CodeAtomLoaded rNvNtCs2kXltWtc1W_4core6option13unwrap_failedAtom pl ∗
  CodeAtomLoaded rNvNtCs2kXltWtc1W_4core6result13unwrap_failedAtom pl ∗
  CodeAtomLoaded rNvNtCs2kXltWtc1W_4core6option13expect_failedAtom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core9panicking13assert_failedjjEB4Atom pl ∗
  CodeAtomLoaded rINvNtCs2kXltWtc1W_4core9panicking13assert_failedyyEB4Atom pl ∗
  CodeAtomLoaded rNvNtCs2kXltWtc1W_4core9panicking19assert_failed_innerAtom pl ∗
  RODataAtomLoaded lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_relAtom pl ∗
  RODataAtomLoaded lswitch_table_RNvNtCs2kXltWtc1W_4core9panicking19assert_failed_inner_286Atom pl ∗
  CodeAtomLoaded oUTLINED_FUNCTION_0Atom pl ∗
  CodeAtomLoaded rNvNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB6_3VecppE6remove13assert_failedAtom pl ∗
  CodeAtomLoaded alloc_cli_oUTLINED_FUNCTION_0Atom pl ∗
  CodeAtomLoaded rNvNtCshlmZ2E5RoO1_5alloc7raw_vec17capacity_overflowAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflowAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_mul_overflowAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_neg_overflowAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_shl_overflowAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom pl ∗
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumedAtom pl ∗
  GotSlotFrozen pl (TargetRef.sym fmtDisplayUsizeSym false) ∗
  GotSlotFrozen pl (TargetRef.sym fmtDisplayArgumentsSym false) ∗
  GotSlotFrozen pl (TargetRef.sym fmtDisplayU32Sym false)

set_option synthInstance.maxSize 1024 in
instance instSepPersistentRuntimeLoadedCtx (pl : LinkPlacement) :
    SepPersistent (RuntimeLoadedCtx pl) := by
  unfold RuntimeLoadedCtx
  infer_instance

/-- Direct `raise(SIGABRT)`, `abort`, `std::process::abort`, `__rust_abort`,
`__rust_start_panic`, and `rust_panic` `.Signaled 6#7` contracts from
`VerifiedLibraries.{MuslRust,RustStd}` (`0-sorry`). -/
structure DirectAbortContracts (pl : LinkPlacement) : Prop where
  raise_sigabrt_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (tp : BitVec 64) (dqTid dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64)
      (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "raise") ctx
        (raiseSigabrtSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries)
  musl_abort_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (tp : BitVec 64) (dqTid dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64)
      (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "abort") ctx
        (abortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries)
  std_process_abort_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (tp : BitVec 64) (dqTid dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64)
      (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr stdProcessAbortSym) ctx
        (stdProcessAbortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries)
  rust_abort_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (tp : BitVec 64) (dqTid dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64)
      (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr rustAbortSym) ctx
        (rustAbortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries)
  rust_start_panic_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (tp : BitVec 64) (dqTid dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64)
      (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr rustStartPanicSym) ctx
        (rustStartPanicSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries)
  rust_panic_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (tp : BitVec 64) (dqTid dqFs : Dfrac) (acts : BitVec 32 → SigAction) (mask : BitVec 64)
      (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr rustPanicSym) ctx
        (rustPanicSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries)

/-- Rust `core::panicking` / `std::panicking` / `alloc` abort wrapper contracts proved up to
`std::panicking::panic_with_hook`. -/
structure RustPanicWrapperContracts (pl : LinkPlacement) : Prop where
  rust_begin_unwind_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (infoPtr argsPtr : BitVec 64) (dqInfo dqArgs : Dfrac)
      (infoBytes argsBytes : List (BitVec 8)) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr rustBeginUnwindSym) ctx
        (rustBeginUnwindSpec hookStack infoPtr argsPtr dqInfo dqArgs infoBytes argsBytes P)
  panic_fmt_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr panicFmtSym) ctx (divergeSpec (192 + hookStack) P)
  panic_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec (208 + hookStack) P)
  panic_bounds_check_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr panicBoundsCheckSym) ctx (divergeSpec (256 + hookStack) P)
  slice_index_fail_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr sliceIndexFailSym) ctx (divergeSpec (256 + hookStack) P)
  option_unwrap_failed_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr optionUnwrapFailedSym) ctx (divergeSpec (224 + hookStack) P)
  result_unwrap_failed_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr resultUnwrapFailedSym) ctx (divergeSpec (272 + hookStack) P)
  option_expect_failed_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx (divergeSpec (240 + hookStack) P)
  assert_failed_inner_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr assertFailedInnerSym) ctx
        (assertFailedInnerSpec (336 + hookStack) P)
  assert_failed_u32_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr assertFailedU32Sym) ctx
        (assertFailedInnerSpec (368 + hookStack) P)
  assert_failed_usize_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr assertFailedUsizeSym) ctx
        (assertFailedInnerSpec (368 + hookStack) P)
  vec_remove_assert_failed_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr vecRemoveAssertFailedSym) ctx (divergeSpec (256 + hookStack) P)
  capacity_overflow_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr capacityOverflowSym) ctx (divergeSpec (208 + hookStack) P)
  panic_const_add_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx (divergeSpec (208 + hookStack) P)
  panic_const_mul_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr panicConstMulSym) ctx (divergeSpec (208 + hookStack) P)
  panic_const_neg_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr panicConstNegSym) ctx (divergeSpec (208 + hookStack) P)
  panic_const_shl_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr panicConstShlSym) ctx (divergeSpec (208 + hookStack) P)
  panic_const_sub_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr panicConstSubSym) ctx (divergeSpec (208 + hookStack) P)
  panic_const_async_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (hookStack : Nat) (P : SepProp),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec hookStack P) →
      AbiCallOk onExit (pl.symAddr panicConstAsyncSym) ctx (divergeSpec (208 + hookStack) P)

/-- Composed `SatisfiesModule` contract bundle for the `RuntimeAtoms` supplement
([LibsignalBinary](../../../README.md)). -/
structure RuntimeSatisfiesModule (pl : LinkPlacement) : Prop where
  placement : RuntimePlacement pl
  -- 1. AllocShims, `RawVec::grow_one`, and `String::clone`:
  rust_no_alloc_shim_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx],
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  rust_alloc_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed)
  rust_dealloc_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed)
  rust_dealloc_block_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed)
  rust_realloc_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
      (oldReq physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
          (Nat.max 64 m.reallocStackNeed))
  rust_alloc_zeroed_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
      (maxReq physAvail slotsAvail callocStack : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "calloc") ctx
        (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack) →
      AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
        (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack))
  finish_grow_u8_fresh_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit
        (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
        ctx (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed)
  finish_grow_u8_realloc_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
      (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit
        (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
        ctx
        (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
          (Nat.max 64 m.reallocStackNeed))
  grow_one_u8_fresh_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr growOneU8Sym) ctx
        (rawVecGrowOneU8FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
          m.mallocStackNeed)
  grow_one_u8_realloc_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
      (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr growOneU8Sym) ctx
        (rawVecGrowOneU8ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
          (Nat.max 64 m.reallocStackNeed))
  grow_one_vec_u8_fresh_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
        (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
          m.mallocStackNeed)
  grow_one_vec_u8_realloc_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
      (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
        (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
          (Nat.max 64 m.reallocStackNeed))
  grow_one_string_fresh_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr growOneStringSym) ctx
        (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
          m.mallocStackNeed)
  grow_one_string_realloc_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
      (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr growOneStringSym) ctx
        (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
          (Nat.max 64 m.reallocStackNeed))
  string_clone_empty_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (srcPtr sretPtr : BitVec 64) (dqHdr : Dfrac),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr stringCloneSym) ctx
        (stringCloneEmptySpec srcPtr sretPtr dqHdr)
  string_clone_nonempty_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (m : MallocngIface onExit pl) (srcPtr srcBufPtr sretPtr : BitVec 64)
      (dqHdr dqBuf : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ m.Ctx) →
      AbiCallOk onExit (pl.symAddr stringCloneSym) ctx
        (stringCloneNonemptySpec m.Heap m.Block srcPtr srcBufPtr sretPtr dqHdr dqBuf bs
          physAvail slotsAvail m.mallocStackNeed)
  -- 2. `memcmp`, `bcmp`, and `strlen`:
  memcmp_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "memcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)
  bcmp_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2)
  strlen_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr dq s pad)
  -- 3. Musl `close` and `open`:
  aio_close_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx],
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "__aio_close") ctx aioCloseNoopSpec
  musl_close_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (fd : BitVec 64) (entry : FdEntry),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "close") ctx (muslCloseSpec fd entry)
  musl_open_rdonly_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (tree : FsTree)
      (pathBytes content : List (BitVec 8)),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "open") ctx
        (muslOpenRdonlySpec pathPtr dqFs dqPath tree pathBytes content)
  musl_open_enoent_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (pathPtr : BitVec 64) (dqFs dqPath : Dfrac) (tree : FsTree)
      (pathBytes : List (BitVec 8)),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "open") ctx
        (muslOpenEnoentSpec pathPtr dqFs dqPath tree pathBytes)
  musl_open_wronly_creat_trunc_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (pathPtr : BitVec 64) (dqPath : Dfrac) (tree : FsTree)
      (pathBytes outBs errBs : List (BitVec 8)),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr "open") ctx
        (muslOpenWronlyCreatTruncSpec pathPtr dqPath tree pathBytes outBs errBs)
  -- 4. Out-of-line atomics:
  cas8_acq_rel_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) →
      AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq_rel") ctx
        (aarch64Cas8AcqRelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0)
  ldadd8_rel_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) →
      AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_rel") ctx
        (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0)
  ldadd8_relax_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (dqLse : Dfrac) (lseFlag : BitVec 8) (old0 : BitVec 64),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ VerifiedLibraries.RustStd.lseFlagGuard lseFlag) →
      AbiCallOk onExit (pl.symAddr "__aarch64_ldadd8_relax") ctx
        (aarch64Ldadd8Spec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag old0)
  -- 5. UTF-8 validation & `SystemTime`:
  from_utf8_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (slicePtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr fromUtf8Sym) ctx (fromUtf8Spec slicePtr sretPtr dq bs)
  sub_timespec_ok_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (sretPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
      (tSelf tOther : TimespecVal),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit
        (pl.atomAddr rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom.id)
        ctx (subTimespecOkSpec sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther)
  sub_timespec_full_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (sretPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
      (tSelf tOther : TimespecVal),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded cst16_off30Atom.bytes) →
      AbiCallOk onExit
        (pl.atomAddr rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix4timeNtB2_8Timespec12sub_timespecAtom.id)
        ctx (subTimespecSpec sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther)
  duration_since_ok_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (selfPtr sretPtr : BitVec 64) (dqSelf : Dfrac) (tSelf tEarlier : TimespecVal),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr durationSinceSym) ctx
        (durationSinceOkSpec selfPtr sretPtr dqSelf tSelf tEarlier)
  duration_since_full_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (selfPtr sretPtr : BitVec 64) (dqSelf : Dfrac) (tSelf tEarlier : TimespecVal),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      (ctx ⊢ ptsTo (pl.atomAddr cst16_off30Atom.id) .discarded cst16_off30Atom.bytes) →
      AbiCallOk onExit (pl.symAddr durationSinceSym) ctx
        (durationSinceSpec selfPtr sretPtr dqSelf tSelf tEarlier)
  system_time_add_ok :
    ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
      (t : TimespecVal) (durSecs : BitVec 64) (durNanos : BitVec 32),
      (ctx ⊢ RuntimeLoadedCtx pl) →
      AbiCallOk onExit (pl.symAddr systemTimeAddSym) ctx (systemTimeAddSpec t durSecs durNanos)
  -- 6. Abort & Rust panic entry wrappers:
  direct_abort_ok : DirectAbortContracts pl
  rust_panic_wrappers_ok : RustPanicWrapperContracts pl

end LibsignalBinary.Proofs.Runtime.Spec
