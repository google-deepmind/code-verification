/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Proofs.Runtime.Defs
public import GeneratedLean.PanicHookAtoms -- proof-setup: allow-public-import

/-!
# Location-Aware `std::panicking::panic_with_hook` Seam (`Runtime.PanicHookSpec`)

Defines `PanicHookPlacement`, `PanicHookLoadedCtx`, `PanicHookWritableInit`, `panicBannerBytes`,
`PanicLocationAt`, `StaticStrAt`, `PanicConstLocationCtx`, `OptionExpectCtx`, `panicConstLocSpec`,
`optionExpectLocSpec`, and `CliPanicLocContracts` over `GeneratedLean.PanicHookAtoms` and
`VerifiedLibraries.RustStd` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.PanicHookSpec

open Arm64
open Arm64.Process (ProcessOutcome bytesOfString)
open CryptoVerification.SignalSession (cliAbortStderrBanners)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent ptsTo ptsToU32 ptsToU64 emp
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded GotSlotFrozen
  RWDataAtomInit BssDataAtomInit
)
open LibsignalBinary.Proofs.Runtime.Defs (
  panicConstAddSym panicConstSubSym optionExpectFailedSym
)

/-- Static symbol-to-atom, alignment, weak-undef, and no-veneer invariants for `PanicHookAtoms`. -/
structure PanicHookPlacement (pl : LinkPlacement) : Prop where
  sym_ph_0 : pl.symAddr "getenv" = pl.atomAddr LibsignalBinary.Generated.PanicHook.getenvAtom.id := by decide
  sym_ph_1 : pl.symAddr "__strchrnul" = pl.atomAddr LibsignalBinary.Generated.PanicHook.strchrnulAtom.id := by decide
  sym_ph_2 : pl.symAddr "strchrnul" = pl.atomAddr LibsignalBinary.Generated.PanicHook.strchrnulAtom.id := by decide
  sym_ph_3 : pl.symAddr "strncmp" = pl.atomAddr LibsignalBinary.Generated.PanicHook.strncmpAtom.id := by decide
  sym_ph_4 : pl.symAddr "__aarch64_ldadd4_rel" = pl.atomAddr LibsignalBinary.Generated.PanicHook.aarch64_ldadd4_relAtom.id := by decide
  sym_ph_5 : pl.symAddr "__aarch64_swp1_relax" = pl.atomAddr LibsignalBinary.Generated.PanicHook.aarch64_swp1_relaxAtom.id := by decide
  sym_ph_6 : pl.symAddr "__aarch64_cas1_relax" = pl.atomAddr LibsignalBinary.Generated.PanicHook.aarch64_cas1_relaxAtom.id := by decide
  sym_ph_7 : pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom.id := by decide
  sym_ph_8 : pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hook" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom.id := by decide
  sym_ph_9 : pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lockAtom.id := by decide
  sym_ph_10 : pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking12default_hook" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking12default_hookAtom.id := by decide
  sym_ph_11 : pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_style" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom.id := by decide
  sym_ph_12 : pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_str" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom.id := by decide
  sym_ph_13 : pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio22try_set_output_capture" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std2io5stdio22try_set_output_captureAtom.id := by decide
  sym_ph_14 : pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increase" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increaseAtom.id := by decide
  sym_ph_15 : pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id := by decide
  sym_ph_16 : pl.symAddr "_RNvXs0_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_19FormatStringPayloadNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvXs0_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_19FormatStringPayloadNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id := by decide
  sym_ph_17 : pl.symAddr "_RNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload8take_box" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload8take_boxAtom.id := by decide
  sym_ph_18 : pl.symAddr "_RNvXs2_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvXs2_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom.id := by decide
  sym_ph_19 : pl.symAddr "_RNvXs3_NtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unixNtB5_6StderrNtNtBb_2io5Write14write_vectored" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvXs3_NtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unixNtB5_6StderrNtNtBb_2io5Write14write_vectoredAtom.id := by decide
  sym_ph_20 : pl.symAddr "_RNvXs3_NtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unixNtB5_6StderrNtNtBb_2io5Write5write" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvXs3_NtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unixNtB5_6StderrNtNtBb_2io5Write5writeAtom.id := by decide
  sym_ph_21 : pl.symAddr "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3get" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom.id := by decide
  sym_ph_22 : pl.symAddr "_RNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload8take_box" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload8take_boxAtom.id := by decide
  sym_ph_23 : pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17is_zero_slow_path" = pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17is_zero_slow_pathAtom.id := by decide
  sym_os_functions : pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" = pl.atomAddr VerifiedLibraries.RustStd.rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom.id := by decide
  sym_global_panic_count : pl.symAddr "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" = pl.atomAddr VerifiedLibraries.RustStd.rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom.id := by decide
  sym_fmt_write : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" = pl.atomAddr VerifiedLibraries.RustStd.rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id := by decide
  sym_pad_integral : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" = pl.atomAddr VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id := by decide
  sym_fmt_inner : pl.symAddr "_RNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_inner" = pl.atomAddr VerifiedLibraries.RustStd.rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id := by decide
  sym_display_usize : pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" = pl.atomAddr VerifiedLibraries.RustStd.rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id := by decide
  sym_stderr_write_fmt : pl.symAddr "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBa_" = pl.atomAddr VerifiedLibraries.RustStd.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom.id := by decide
  sym_stderr_write_all : pl.symAddr "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBa_" = pl.atomAddr VerifiedLibraries.RustStd.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom.id := by decide
  sym_gettid_zero : pl.symAddr "gettid" = 0#64 := by decide
  undef_gettid : pl.undefWeak "gettid" = true := by decide
  hook_align : (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id).toNat % 8 = 0 := by decide
  hook_bound : (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom.id).toNat + 24 ≤ 2 ^ 64 := by decide
  panic_count_align : (pl.atomAddr VerifiedLibraries.RustStd.rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom.id).toNat % 8 = 0 := by decide
  panic_count_bound : (pl.atomAddr VerifiedLibraries.RustStd.rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom.id).toNat + 8 ≤ 2 ^ 64 := by decide
  first_panic_bound : (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom.id).toNat + 1 ≤ 2 ^ 64 := by decide
  should_capture_align : (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id).toNat % 4 = 0 := by decide
  should_capture_bound : (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom.id).toNat + 4 ≤ 2 ^ 64 := by decide
  output_capture_bound : (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom.id).toNat + 1 ≤ 2 ^ 64 := by decide
  bt_lock_align : (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id).toNat % 4 = 0 := by decide
  bt_lock_bound : (pl.atomAddr LibsignalBinary.Generated.PanicHook.rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom.id).toNat + 8 ≤ 2 ^ 64 := by decide
  no_veneers : ∀ id off, pl.veneerAt id off = none := by intro _ _; rfl

@[expose] def PanicHookChunk0 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtCshlmZ2E5RoO1_5alloc4sync3ArcINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex5MutexINtNtBF_3vec3VechEEEEB1hAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutex10MutexGuardINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBJAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std4sync9nonpoison6rwlock15RwLockReadGuardNtNtBJ_9panicking4HookEEBJAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCshlmZ2E5RoO1_5alloc6string6StringECsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rINvNtNtNtNtCsiKaSbYLw9fL_3std3sys12thread_local6native5eager7destroyINtNtCs2kXltWtc1W_4core4cell4CellINtNtB1a_6option6OptionINtNtCshlmZ2E5RoO1_5alloc4sync3ArcINtNtNtNtBa_4sync6poison5mutex5MutexINtNtB24_3vec3VechEEEEEEBaAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNCINvNtNtCsiKaSbYLw9fL_3std6thread7current17with_current_nameNCNCNvNtB8_9panicking12default_hook00uE0B8Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook0B5Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNCNvNtNtNtCsiKaSbYLw9fL_3std3sys3env4unix6getenv0B9Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvMs5_NtNtNtCsiKaSbYLw9fL_3std4sync6poison5mutexINtB5_5MutexINtNtCshlmZ2E5RoO1_5alloc3vec3VechEE4lockBbAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std5panic19get_backtrace_styleAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking12default_hookAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking14payload_as_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking15panic_with_hookAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std2io5stdio22try_set_output_captureAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lockAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count8increaseAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXNtCs2kXltWtc1W_4core3anyNtNtCshlmZ2E5RoO1_5alloc6string6StringNtB2_3Any7type_idCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShEENtNtB15_3fmt5Write9write_strB6Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs0_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_19FormatStringPayloadNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs1_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload8take_boxAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtB8_5panic8location8LocationNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs1j_NtCs2kXltWtc1W_4core3fmtQDNtNtB8_5panic12PanicPayloadEL_NtB6_7Display3fmtCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs2_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB5_16StaticStrPayloadNtNtCs2kXltWtc1W_4core3fmt7Display3fmtAtom pl
instance instSepPersistentPanicHookChunk0 (pl : LinkPlacement) :
    SepPersistent (PanicHookChunk0 pl) := by
  unfold PanicHookChunk0; infer_instance

@[expose] def PanicHookChunk1 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs3_NtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unixNtB5_6StderrNtNtBb_2io5Write14write_vectoredAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs3_NtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unixNtB5_6StderrNtNtBb_2io5Write17is_write_vectoredAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs3_NtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unixNtB5_6StderrNtNtBb_2io5Write5flushAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs3_NtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unixNtB5_6StderrNtNtBb_2io5Write5writeAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs9_NtNtCsiKaSbYLw9fL_3std2io5implsINtNtCshlmZ2E5RoO1_5alloc3vec3VechENtB7_5Write14write_vectoredB9Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs9_NtNtCsiKaSbYLw9fL_3std2io5implsINtNtCshlmZ2E5RoO1_5alloc3vec3VechENtB7_5Write17is_write_vectoredB9Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs9_NtNtCsiKaSbYLw9fL_3std2io5implsINtNtCshlmZ2E5RoO1_5alloc3vec3VechENtB7_5Write18write_all_vectoredB9Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs9_NtNtCsiKaSbYLw9fL_3std2io5implsINtNtCshlmZ2E5RoO1_5alloc3vec3VechENtB7_5Write5flushB9Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs9_NtNtCsiKaSbYLw9fL_3std2io5implsINtNtCshlmZ2E5RoO1_5alloc3vec3VechENtB7_5Write5writeB9Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs9_NtNtCsiKaSbYLw9fL_3std2io5implsINtNtCshlmZ2E5RoO1_5alloc3vec3VechENtB7_5Write9write_allB9Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write10write_charAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload3getAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvXs_NvNtCsiKaSbYLw9fL_3std9panicking13panic_handlerNtB4_19FormatStringPayloadNtNtCs2kXltWtc1W_4core5panic12PanicPayload8take_boxAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvYINtNtCshlmZ2E5RoO1_5alloc3vec3VechENtNtCsiKaSbYLw9fL_3std2io5Write9write_fmtBFAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvYINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShENtNtCsiKaSbYLw9fL_3std2io5Write9write_fmtBQAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShEENtNtB12_3fmt5Write10write_charB9Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterINtNtNtCs2kXltWtc1W_4core2io6cursor6CursorQShEENtNtB12_3fmt5Write9write_fmtB9Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvYNtNtCshlmZ2E5RoO1_5alloc6string6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write18write_all_vectoredBaAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.oUTLINED_FUNCTION_20Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.oUTLINED_FUNCTION_24Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.oUTLINED_FUNCTION_40Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.oUTLINED_FUNCTION_48Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.oUTLINED_FUNCTION_59Atom pl
instance instSepPersistentPanicHookChunk1 (pl : LinkPlacement) :
    SepPersistent (PanicHookChunk1 pl) := by
  unfold PanicHookChunk1; infer_instance

@[expose] def PanicHookChunk2 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count17is_zero_slow_pathAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.oUTLINED_FUNCTION_61Atom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.getenvAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.strchrnulAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.strncmpAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nulAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.aarch64_cas1_relaxAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.aarch64_swp1_relaxAtom pl ∗
  CodeAtomLoaded LibsignalBinary.Generated.PanicHook.aarch64_ldadd4_relAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.cst16_offa0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.cst16_off20Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.str1_1_off42dAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.str1_1_offe2aAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.str1_1_off454Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.str1_1_offddaAtom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.str1_1_off1090Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.str1_1_off10b2Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.str1_1_off1979Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.cst4_off0Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_73Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_91Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_123Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_267Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_293Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_296Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_360Atom pl
instance instSepPersistentPanicHookChunk2 (pl : LinkPlacement) :
    SepPersistent (PanicHookChunk2 pl) := by
  unfold PanicHookChunk2; infer_instance

@[expose] def PanicHookChunk3 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_363Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_52Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_74Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_93Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_101Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_295Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_298Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_299Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_353Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_356Atom pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.PanicHook.lanon_1699e6c0cf99637dfdb5a66151c647f0_767Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvCs1njKG4L9aB3_7_rustc18_rust_start_panicAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEEBHAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvCs1njKG4L9aB3_7_rustc10rust_panicAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvCs1njKG4L9aB3_7_rustc12_rust_abortAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvNtCsiKaSbYLw9fL_3std7process5abortAtom pl
instance instSepPersistentPanicHookChunk3 (pl : LinkPlacement) :
    SepPersistent (PanicHookChunk3 pl) := by
  unfold PanicHookChunk3; infer_instance

@[expose] def PanicHookChunk4 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14abort_internalAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterINtNtCshlmZ2E5RoO1_5alloc3vec3VechEENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtNtNtB6_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterINtNtCshlmZ2E5RoO1_5alloc3vec3VechEENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterINtNtCshlmZ2E5RoO1_5alloc3vec3VechEENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtNtNtB9_3sys5stdio4unix6StderrENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYNCNvNvMNtNtCsiKaSbYLw9fL_3std2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error17from_raw_os_error9FUNCTIONS0INtNtNtBK_3ops8function6FnOnceTlQNtNtBK_3fmt9FormatterEE9call_onceBdAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_fmtBaAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYNCNvMs5_NtNtCs2kXltWtc1W_4core2io5errorNtBa_11OsFunctions7DEFAULT0INtNtNtBe_3ops8function6FnOnceTlQNtNtBe_3fmt9FormatterEE9call_onceBeAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYNCNvMs5_NtNtCs2kXltWtc1W_4core2io5errorNtBa_11OsFunctions7DEFAULTs0_0INtNtNtBe_3ops8function6FnOnceTlEE9call_onceBeAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.rNvYNCNvMs5_NtNtCs2kXltWtc1W_4core2io5errorNtBa_11OsFunctions7DEFAULTs_0INtNtNtBe_3ops8function6FnOnceTlEE9call_onceBeAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_cas4_acqAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.aarch64_swp4_relAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.init_cpu_features_constructor_isra_0Atom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.init_have_lse_atomicsAtom pl
instance instSepPersistentPanicHookChunk4 (pl : LinkPlacement) :
    SepPersistent (PanicHookChunk4 pl) := by
  unfold PanicHookChunk4; infer_instance

@[expose] def PanicHookChunk5 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded VerifiedLibraries.RustStd.init_cpu_featuresAtom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.str1_1_off8d2Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.str1_1_off271Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.str1_1_off6e9Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.str1_1_off148cAtom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.str1_1_off0Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_50Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_245Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_380Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_472Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.s_00090Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.cb_aarch64_cpu_features_init_array_s8Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_49Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_51Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_55Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_71Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_474Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_1699e6c0cf99637dfdb5a66151c647f0_861Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_93Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_216Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_217Atom pl ∗
  RODataAtomLoaded VerifiedLibraries.RustStd.lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_240Atom pl
instance instSepPersistentPanicHookChunk5 (pl : LinkPlacement) :
    SepPersistent (PanicHookChunk5 pl) := by
  unfold PanicHookChunk5; infer_instance

@[expose] def PanicHookChunk6 (pl : LinkPlacement) : SepProp :=
  GotSlotFrozen pl (.sym "_DYNAMIC" true) ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "main" false) ∗
  GotSlotFrozen pl (.sym "__cxa_finalize" true) ∗
  GotSlotFrozen pl (.sym "__deregister_frame_info" true) ∗
  GotSlotFrozen pl (.sym "__register_frame_info" true) ∗
  GotSlotFrozen pl (.sym "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" false) ∗
  GotSlotFrozen pl (.sym "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" false) ∗
  GotSlotFrozen pl (.sym "_RNvXs8_NtNtNtCs2kXltWtc1W_4core3fmt3num3impmNtB9_7Display3fmt" false) ∗
  GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" false) ∗
  GotSlotFrozen pl (.sym "_RNvXsj_NtCs2kXltWtc1W_4core3fmtcNtB5_5Debug3fmt" false) ∗
  GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false) ∗
  GotSlotFrozen pl (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false) ∗
  GotSlotFrozen pl (.sym "gettid" true) ∗
  GotSlotFrozen pl (.sym "_RNvXNvMNtNtCsiKaSbYLw9fL_3std3sys9backtraceNtB5_13BacktraceLock5printNtB2_16DisplayBacktraceNtNtCs2kXltWtc1W_4core3fmt7Display3fmt" false) ∗
  GotSlotFrozen pl (.sym "_RNvNtCsiKaSbYLw9fL_3std9panicking4HOOK" false) ∗
  GotSlotFrozen pl (.sym "__environ" false) ∗
  GotSlotFrozen pl (.sym "__progname_full" false) ∗
  GotSlotFrozen pl (.sym "__progname" false) ∗
  GotSlotFrozen pl (.sym "__init_array_start" true) ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  GotSlotFrozen pl (.sym "_RNvXs8_NtCs2kXltWtc1W_4core3fmtNtB5_9ArgumentsNtB5_7Display3fmt" false)
instance instSepPersistentPanicHookChunk6 (pl : LinkPlacement) :
    SepPersistent (PanicHookChunk6 pl) := by
  unfold PanicHookChunk6; infer_instance

/-- Persistent code, `.rodata`, `.data.rel.ro`, and GOT context for `PanicHook` and `RustStd`. -/
@[expose] def PanicHookLoadedCtx (pl : LinkPlacement) : SepProp :=
  PanicHookChunk0 pl ∗ PanicHookChunk1 pl ∗ PanicHookChunk2 pl ∗ PanicHookChunk3 pl ∗ PanicHookChunk4 pl ∗ PanicHookChunk5 pl ∗ PanicHookChunk6 pl

instance instSepPersistentPanicHookLoadedCtx (pl : LinkPlacement) :
    SepPersistent (PanicHookLoadedCtx pl) := by
  unfold PanicHookLoadedCtx; infer_instance

/-- Writable `.data` / `.bss` globals of `PanicHookAtoms` (`FIRST_PANIC`, `SHOULD_CAPTURE`,
`HOOK`, `OUTPUT_CAPTURE_USED_0`, `backtrace::lock::LOCK`, `ON_BROKEN_PIPE_USED_0`). -/
@[expose] def PanicHookWritableInit (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit LibsignalBinary.Generated.PanicHook.rNvNCNvNtCsiKaSbYLw9fL_3std9panicking12default_hook011FIRST_PANICAtom pl ∗
  BssDataAtomInit LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std5panic14SHOULD_CAPTUREAtom pl ∗
  BssDataAtomInit LibsignalBinary.Generated.PanicHook.rNvNtCsiKaSbYLw9fL_3std9panicking4HOOKAtom pl ∗
  BssDataAtomInit LibsignalBinary.Generated.PanicHook.rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom pl ∗
  BssDataAtomInit LibsignalBinary.Generated.PanicHook.rNvNvNtNtCsiKaSbYLw9fL_3std3sys9backtrace4lock4LOCKAtom pl ∗
  BssDataAtomInit LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom pl

/-- Exact `stderr` bytes emitted by `std::panicking::default_hook` on a first panic from
`(fileBytes, line, col)` with message `msgBytes` (thread `<unnamed>`, `tid = 1`, empty `envp`). -/
@[expose] def panicBannerBytes (fileBytes : List (BitVec 8)) (line col : BitVec 32)
    (msgBytes : List (BitVec 8)) : List (BitVec 8) :=
  bytesOfString "\nthread '<unnamed>' (1) panicked at " ++
    fileBytes ++ [0x3a#8] ++ Arm64.formatDecimalNat line.toNat ++
    [0x3a#8] ++ Arm64.formatDecimalNat col.toNat ++
    bytesOfString ":\n" ++ msgBytes ++
    bytesOfString
      "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

/-- Persistent `24`-byte Rust `&'static core::panic::Location<'static>` at `locPtr` with known
file path `fileBytes`, line `line`, and column `col`:
`filePtr` (`+0`, `u64`), `fileLen` (`+8`, `u64`), `line` (`+16`, `u32`), `col` (`+20`, `u32`),
backed by `.discarded` UTF-8 bytes `fileBytes` at `filePtr`. -/
@[expose] def PanicLocationAt (locPtr : BitVec 64)
    (fileBytes : List (BitVec 8)) (line col : BitVec 32) : SepProp :=
  ∃ₛ filePtr : BitVec 64,
    ⌜locPtr ≠ 0#64 ∧ locPtr.toNat % 8 = 0 ∧ locPtr.toNat + 24 ≤ 2 ^ 64 ∧
      filePtr ≠ 0#64 ∧ filePtr.toNat + fileBytes.length ≤ 2 ^ 64 ∧ fileBytes.length < 2 ^ 31⌝ ∗
    ptsToU64 locPtr .discarded filePtr ∗
    ptsToU64 (locPtr + 8#64) .discarded (BitVec.ofNat 64 fileBytes.length) ∗
    ptsToU32 (locPtr + 16#64) .discarded line ∗
    ptsToU32 (locPtr + 20#64) .discarded col ∗
    ptsTo filePtr .discarded fileBytes

instance instSepPersistentPanicLocationAt (locPtr : BitVec 64)
    (fileBytes : List (BitVec 8)) (line col : BitVec 32) :
    SepPersistent (PanicLocationAt locPtr fileBytes line col) := by
  unfold PanicLocationAt; infer_instance

/-- Persistent `&'static str` slice `(msgPtr, msgBytes.length)` with known bytes `msgBytes`. -/
@[expose] def StaticStrAt (msgPtr : BitVec 64) (msgBytes : List (BitVec 8)) : SepProp :=
  ⌜msgPtr ≠ 0#64 ∧ msgPtr.toNat + msgBytes.length ≤ 2 ^ 64 ∧ msgBytes.length ≤ 1024⌝ ∗
  ptsTo msgPtr .discarded msgBytes

instance instSepPersistentStaticStrAt (msgPtr : BitVec 64) (msgBytes : List (BitVec 8)) :
    SepPersistent (StaticStrAt msgPtr msgBytes) := by
  unfold StaticStrAt; infer_instance

/-- Persistent location context for `panic_const_{add,sub}_overflow` whose formatted panic banner
for static message `msgBytes` belongs to `cliAbortStderrBanners`. -/
@[expose] def PanicConstLocationCtx (msgBytes : List (BitVec 8)) (locPtr : BitVec 64) : SepProp :=
  ∃ₛ (fileBytes : List (BitVec 8)) (line col : BitVec 32),
    ⌜panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners⌝ ∗
    PanicLocationAt locPtr fileBytes line col

instance instSepPersistentPanicConstLocationCtx (msgBytes : List (BitVec 8)) (locPtr : BitVec 64) :
    SepPersistent (PanicConstLocationCtx msgBytes locPtr) := by
  unfold PanicConstLocationCtx; infer_instance

/-- Persistent `(msg, loc)` context for `core::option::expect_failed` whose formatted panic banner
belongs to `cliAbortStderrBanners`. -/
@[expose] def OptionExpectCtx (msgPtr : BitVec 64) (msgLen : Nat) (locPtr : BitVec 64) : SepProp :=
  ∃ₛ (msgBytes fileBytes : List (BitVec 8)) (line col : BitVec 32),
    ⌜msgBytes.length = msgLen ∧
      panicBannerBytes fileBytes line col msgBytes ∈ cliAbortStderrBanners⌝ ∗
    StaticStrAt msgPtr msgBytes ∗ PanicLocationAt locPtr fileBytes line col

instance instSepPersistentOptionExpectCtx (msgPtr : BitVec 64) (msgLen : Nat) (locPtr : BitVec 64) :
    SepPersistent (OptionExpectCtx msgPtr msgLen locPtr) := by
  unfold OptionExpectCtx; infer_instance

/-- Stack headroom (`16384` B) sufficient for `panic_const_*` / `option::expect_failed` ->
`panic_fmt` -> `rust_begin_unwind` -> `panic_with_hook` -> `default_hook` -> `SIGABRT`. -/
@[expose] def PANIC_HOOK_STACK : Nat := 16384

/-- Heap headroom (`262144` B / `64` VMA slots) sufficient for `FormatStringPayload::get` string
formatting inside `core::option::expect_failed`. -/
@[expose] def PANIC_HOOK_HEAP_PHYS : Nat := 262144
@[expose] def PANIC_HOOK_HEAP_SLOTS : Nat := 64

/-- Location-aware `AbiSpec` for `panic_const_{add,sub}_overflow(x0 = locPtr)` diverging via `SIGABRT`
with static message `msgBytes`. -/
@[expose] def panicConstLocSpec (msgBytes : List (BitVec 8)) (stackNeed : Nat)
    (locPtr : BitVec 64) (abortPre : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed⌝ ∗
    PanicConstLocationCtx msgBytes locPtr ∗ abortPre
  post := fun _ _ => ⌜False⌝

@[simp] theorem panicConstLocSpec_frameX16 (msgBytes : List (BitVec 8)) (s : Nat)
    (locPtr : BitVec 64) (P : SepProp) :
    (panicConstLocSpec msgBytes s locPtr P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem panicConstLocSpec_frameX30 (msgBytes : List (BitVec 8)) (s : Nat)
    (locPtr : BitVec 64) (P : SepProp) :
    (panicConstLocSpec msgBytes s locPtr P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Location-aware `AbiSpec` for `core::option::expect_failed(x0 = msgPtr, x1 = msgLen, x2 = locPtr)`
diverging via `SIGABRT` (using `heap pa sa` for `FormatStringPayload` formatting). -/
@[expose] def optionExpectLocSpec (heap : Nat → Nat → SepProp) (stackNeed : Nat)
    (msgPtr : BitVec 64) (msgLen : Nat) (locPtr : BitVec 64)
    (pa sa : Nat) (abortPre : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = msgPtr ∧ rb.x1 = BitVec.ofNat 64 msgLen ∧ rb.x2 = locPtr ∧
      PANIC_HOOK_STACK ≤ stackNeed ∧ PANIC_HOOK_HEAP_PHYS ≤ pa ∧ PANIC_HOOK_HEAP_SLOTS ≤ sa⌝ ∗
    OptionExpectCtx msgPtr msgLen locPtr ∗ heap pa sa ∗ abortPre
  post := fun _ _ => ⌜False⌝

@[simp] theorem optionExpectLocSpec_frameX16 (heap : Nat → Nat → SepProp) (s : Nat)
    (msgPtr : BitVec 64) (msgLen : Nat) (locPtr : BitVec 64) (pa sa : Nat) (P : SepProp) :
    (optionExpectLocSpec heap s msgPtr msgLen locPtr pa sa P).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem optionExpectLocSpec_frameX30 (heap : Nat → Nat → SepProp) (s : Nat)
    (msgPtr : BitVec 64) (msgLen : Nat) (locPtr : BitVec 64) (pa sa : Nat) (P : SepProp) :
    (optionExpectLocSpec heap s msgPtr msgLen locPtr pa sa P).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Bundle of the three reachable Rust panic wrapper entry points in `libsignal-cli`
(`panic_const_add_overflow`, `panic_const_sub_overflow`, `core::option::expect_failed`). -/
structure CliPanicLocContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (heap : Nat → Nat → SepProp) (abortPre : SepProp) : Prop where
  panic_const_add_loc_ok : ∀ stackNeed locPtr,
    AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx
      (panicConstLocSpec (bytesOfString "attempt to add with overflow") stackNeed locPtr abortPre)
  panic_const_sub_loc_ok : ∀ stackNeed locPtr,
    AbiCallOk onExit (pl.symAddr panicConstSubSym) ctx
      (panicConstLocSpec (bytesOfString "attempt to subtract with overflow") stackNeed locPtr abortPre)
  option_expect_loc_ok : ∀ stackNeed msgPtr msgLen locPtr pa sa,
    AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
      (optionExpectLocSpec heap stackNeed msgPtr msgLen locPtr pa sa abortPre)

end LibsignalBinary.Proofs.Runtime.PanicHookSpec
