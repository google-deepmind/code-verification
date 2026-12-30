/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Runtime.MemcmpStrlen
import LibsignalBinary.Proofs.Runtime.FileIo
import LibsignalBinary.Proofs.Runtime.Atomics
import LibsignalBinary.Proofs.Runtime.Utf8Time
import LibsignalBinary.Proofs.Runtime.PanicFmt

/-!
# `libsignal-cli` Runtime Supplement Subsystem Proof Entrypoint

Discharges `RuntimeSatisfiesModule pl` for `GeneratedLean.RuntimeAtoms`
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.Top

open AtomSep (Entails AbiCallOk)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslRustAbortCtx raiseCodeCtx muslRust_raise_sigabrt_ok muslRust_abort_ok
)
open VerifiedLibraries.RustStd (
  RustStdPanicAbortCtx rustStartPanicCodeCtx rustAbortCodeCtx stdProcessAbortCodeCtx
  abortInternalCodeCtx std_process_abort_ok_of_ctx rust_abort_sym_ok rust_start_panic_sym_ok
  rust_panic_ok_of_ctx
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx RuntimeSatisfiesModule
  DirectAbortContracts)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_dealloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_alloc_zeroed_in_runtime_ctx
  finish_grow_u8_fresh_in_runtime_ctx finish_grow_u8_realloc_in_runtime_ctx
  grow_one_u8_fresh_in_runtime_ctx grow_one_u8_realloc_in_runtime_ctx
  grow_one_vec_u8_fresh_in_runtime_ctx grow_one_vec_u8_realloc_in_runtime_ctx
  grow_one_string_fresh_in_runtime_ctx grow_one_string_realloc_in_runtime_ctx
  string_clone_empty_in_runtime_ctx string_clone_nonempty_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.MemcmpStrlen (
  memcmp_in_runtime_ctx bcmp_in_runtime_ctx strlen_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.FileIo (
  aio_close_in_runtime_ctx musl_close_in_runtime_ctx
  musl_open_rdonly_in_runtime_ctx musl_open_enoent_in_runtime_ctx
  musl_open_wronly_creat_trunc_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.Atomics (
  cas8_acq_rel_in_runtime_ctx ldadd8_rel_in_runtime_ctx ldadd8_relax_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.Utf8Time (
  from_utf8_in_runtime_ctx sub_timespec_ok_in_runtime_ctx sub_timespec_full_in_runtime_ctx
  duration_since_ok_in_runtime_ctx duration_since_full_in_runtime_ctx
  system_time_add_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.PanicFmt (rust_panic_wrappers_holds)

/-- `0-sorry` discharge of `DirectAbortContracts pl` from `VerifiedLibraries.{MuslRust,RustStd}`. -/
theorem direct_abort_contracts_holds {pl : LinkPlacement} (hpl : RuntimePlacement pl) :
    DirectAbortContracts pl where
  raise_sigabrt_ok := fun tp dqTid dqFs acts mask outBytes errBytes entries hctx =>
    muslRust_raise_sigabrt_ok hpl.panicAbort.toMuslRustAbortPlacement
      (Entails.trans hctx (by
        unfold RuntimeLoadedCtx RustStdPanicAbortCtx rustStartPanicCodeCtx rustAbortCodeCtx
          stdProcessAbortCodeCtx abortInternalCodeCtx MuslRustAbortCtx raiseCodeCtx
        sep_cancel))
      tp dqTid dqFs acts mask outBytes errBytes entries
  musl_abort_ok := fun tp dqTid dqFs acts mask outBytes errBytes entries hctx =>
    muslRust_abort_ok hpl.panicAbort.toMuslRustAbortPlacement
      (Entails.trans hctx (by
        unfold RuntimeLoadedCtx RustStdPanicAbortCtx rustStartPanicCodeCtx rustAbortCodeCtx
          stdProcessAbortCodeCtx abortInternalCodeCtx MuslRustAbortCtx
        sep_cancel))
      tp dqTid dqFs acts mask outBytes errBytes entries
  std_process_abort_ok := fun tp dqTid dqFs acts mask outBytes errBytes entries hctx =>
    std_process_abort_ok_of_ctx hpl.panicAbort
      (Entails.trans hctx (by
        unfold RuntimeLoadedCtx RustStdPanicAbortCtx rustStartPanicCodeCtx rustAbortCodeCtx
          stdProcessAbortCodeCtx
        sep_cancel))
      tp dqTid dqFs acts mask outBytes errBytes entries
  rust_abort_ok := fun tp dqTid dqFs acts mask outBytes errBytes entries hctx =>
    AbiCallOk.mono_ctx
      (Entails.trans hctx (by
        unfold RuntimeLoadedCtx RustStdPanicAbortCtx rustStartPanicCodeCtx rustAbortCodeCtx
        sep_cancel))
      (rust_abort_sym_ok hpl.panicAbort tp dqTid dqFs acts mask outBytes errBytes entries)
  rust_start_panic_ok := fun tp dqTid dqFs acts mask outBytes errBytes entries hctx =>
    AbiCallOk.mono_ctx
      (Entails.trans hctx (by
        unfold RuntimeLoadedCtx RustStdPanicAbortCtx rustStartPanicCodeCtx
        sep_cancel))
      (rust_start_panic_sym_ok hpl.panicAbort tp dqTid dqFs acts mask outBytes errBytes entries)
  rust_panic_ok := fun tp dqTid dqFs acts mask outBytes errBytes entries hctx =>
    rust_panic_ok_of_ctx hpl.panicAbort
      (Entails.trans hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      tp dqTid dqFs acts mask outBytes errBytes entries

/-- Assembled `RuntimeSatisfiesModule pl` contract bundle for `GeneratedLean.RuntimeAtoms`
([LibsignalBinary](../../../README.md)). -/
theorem runtime_satisfies {pl : LinkPlacement} (hpl : RuntimePlacement pl) :
    RuntimeSatisfiesModule pl where
  placement := hpl
  -- 1. AllocShims, `RawVec::grow_one`, and `String::clone` (`0-sorry`):
  rust_no_alloc_shim_ok := fun hctx => rust_no_alloc_shim_in_runtime_ctx hpl hctx
  rust_alloc_ok := fun m physAvail slotsAvail hctx hm =>
    rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl hctx hm
  rust_dealloc_ok := fun m refund physAvail slotsAvail hctx hm =>
    rust_dealloc_in_runtime_ctx m refund physAvail slotsAvail hpl hctx hm
  rust_dealloc_block_ok := fun m ptr req physAvail slotsAvail hctx hm =>
    rust_dealloc_block_in_runtime_ctx m ptr req physAvail slotsAvail hpl hctx hm
  rust_realloc_ok := fun m ptr bs oldReq physAvail slotsAvail hctx hm =>
    rust_realloc_in_runtime_ctx m ptr bs oldReq physAvail slotsAvail hpl hctx hm
  rust_alloc_zeroed_ok := fun heap block maxReq physAvail slotsAvail callocStack hctx hcalloc =>
    rust_alloc_zeroed_in_runtime_ctx heap block maxReq physAvail slotsAvail callocStack
      hpl hctx hcalloc
  finish_grow_u8_fresh_ok := fun m outPtr physAvail slotsAvail hctx hm =>
    finish_grow_u8_fresh_in_runtime_ctx m outPtr physAvail slotsAvail hpl hctx hm
  finish_grow_u8_realloc_ok := fun m outPtr oldPtr bs physAvail slotsAvail hctx hm =>
    finish_grow_u8_realloc_in_runtime_ctx m outPtr oldPtr bs physAvail slotsAvail hpl hctx hm
  grow_one_u8_fresh_ok := fun m selfPtr oldPtr physAvail slotsAvail hctx hm =>
    grow_one_u8_fresh_in_runtime_ctx m selfPtr oldPtr physAvail slotsAvail hpl hctx hm
  grow_one_u8_realloc_ok := fun m selfPtr oldPtr oldCap bs physAvail slotsAvail hctx hm =>
    grow_one_u8_realloc_in_runtime_ctx m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hm
  grow_one_vec_u8_fresh_ok := fun m selfPtr oldPtr physAvail slotsAvail hctx hm =>
    grow_one_vec_u8_fresh_in_runtime_ctx m selfPtr oldPtr physAvail slotsAvail hpl hctx hm
  grow_one_vec_u8_realloc_ok := fun m selfPtr oldPtr oldCap bs physAvail slotsAvail hctx hm =>
    grow_one_vec_u8_realloc_in_runtime_ctx m selfPtr oldPtr oldCap bs physAvail slotsAvail
      hpl hctx hm
  grow_one_string_fresh_ok := fun m selfPtr oldPtr physAvail slotsAvail hctx hm =>
    grow_one_string_fresh_in_runtime_ctx m selfPtr oldPtr physAvail slotsAvail hpl hctx hm
  grow_one_string_realloc_ok := fun m selfPtr oldPtr oldCap bs physAvail slotsAvail hctx hm =>
    grow_one_string_realloc_in_runtime_ctx m selfPtr oldPtr oldCap bs physAvail slotsAvail
      hpl hctx hm
  string_clone_empty_ok := fun srcPtr sretPtr dqHdr hctx =>
    string_clone_empty_in_runtime_ctx srcPtr sretPtr dqHdr hpl hctx
  string_clone_nonempty_ok := fun m srcPtr srcBufPtr sretPtr dqHdr dqBuf bs physAvail slotsAvail
      hctx hm =>
    string_clone_nonempty_in_runtime_ctx m srcPtr srcBufPtr sretPtr dqHdr dqBuf bs
      physAvail slotsAvail hpl hctx hm
  -- 2. `memcmp`, `bcmp`, and `strlen` (`0-sorry`):
  memcmp_ok := fun p1 p2 dq1 dq2 bs1 bs2 hctx =>
    memcmp_in_runtime_ctx hpl hctx p1 p2 dq1 dq2 bs1 bs2
  bcmp_ok := fun p1 p2 dq1 dq2 bs1 bs2 hctx =>
    bcmp_in_runtime_ctx hpl hctx p1 p2 dq1 dq2 bs1 bs2
  strlen_ok := fun ptr dq s pad hctx =>
    strlen_in_runtime_ctx hpl hctx ptr dq s pad
  -- 3. Musl `close` and `open` (`0-sorry`):
  aio_close_ok := fun hctx => aio_close_in_runtime_ctx hpl hctx
  musl_close_ok := fun fd entry hctx => musl_close_in_runtime_ctx fd entry hpl hctx
  musl_open_rdonly_ok := fun pathPtr dqFs dqPath entries pathBytes content hctx =>
    musl_open_rdonly_in_runtime_ctx pathPtr dqFs dqPath entries pathBytes content hpl hctx
  musl_open_enoent_ok := fun pathPtr dqFs dqPath entries pathBytes hctx =>
    musl_open_enoent_in_runtime_ctx pathPtr dqFs dqPath entries pathBytes hpl hctx
  musl_open_wronly_creat_trunc_ok := fun pathPtr dqPath entries pathBytes outBs errBs hctx =>
    musl_open_wronly_creat_trunc_in_runtime_ctx pathPtr dqPath entries pathBytes outBs errBs hpl hctx
  -- 4. Out-of-line atomics (`0-sorry`):
  cas8_acq_rel_ok := fun dqLse lseFlag old0 hctx hlse =>
    cas8_acq_rel_in_runtime_ctx hpl hctx dqLse lseFlag old0 hlse
  ldadd8_rel_ok := fun dqLse lseFlag old0 hctx hlse =>
    ldadd8_rel_in_runtime_ctx hpl hctx dqLse lseFlag old0 hlse
  ldadd8_relax_ok := fun dqLse lseFlag old0 hctx hlse =>
    ldadd8_relax_in_runtime_ctx hpl hctx dqLse lseFlag old0 hlse
  -- 5. UTF-8 validation & `SystemTime` (`Utf8Time.lean`):
  from_utf8_ok := fun slicePtr sretPtr dq bs hctx =>
    from_utf8_in_runtime_ctx slicePtr sretPtr dq bs hpl hctx
  sub_timespec_ok_ok := fun sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther hctx =>
    sub_timespec_ok_in_runtime_ctx sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther hpl hctx
  sub_timespec_full_ok := fun sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther hctx hcst =>
    sub_timespec_full_in_runtime_ctx sretPtr selfPtr otherPtr dqSelf dqOther tSelf tOther
      hpl hctx hcst
  duration_since_ok_ok := fun selfPtr sretPtr dqSelf tSelf tEarlier hctx =>
    duration_since_ok_in_runtime_ctx selfPtr sretPtr dqSelf tSelf tEarlier hpl hctx
  duration_since_full_ok := fun selfPtr sretPtr dqSelf tSelf tEarlier hctx hcst =>
    duration_since_full_in_runtime_ctx selfPtr sretPtr dqSelf tSelf tEarlier hpl hctx hcst
  system_time_add_ok := fun t durSecs durNanos hctx =>
    system_time_add_in_runtime_ctx t durSecs durNanos hpl hctx
  -- 6. Direct `raise`/`abort`/`__rust_start_panic`/`rust_panic` + Rust panic wrappers (`0-sorry`):
  direct_abort_ok := direct_abort_contracts_holds hpl
  rust_panic_wrappers_ok := rust_panic_wrappers_holds hpl

end LibsignalBinary.Proofs.Runtime.Top
