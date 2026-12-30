/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd.Proofs.IfaceBase
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutBufBase
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartAt
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Leaves.AllocDepsAt
import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Acq
import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Relax
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4
import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4WpInit
import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4Wp
import VerifiedLibraries.RustStd.Proofs.Gib2Bridge.LangStartBlock20

/-!
# ProofLib V5 Granularity-Parametric & `.gib2` Relational `std::rt::lang_start_internal`

Provides placement-generic, `VaGranularity`-parametric (and `.gib2`-specialized) relational
`AbiCallOk` contracts for `std::rt::lang_start_internal` built directly on **ProofLib V5**
(`RtV4.langStart_lower_l2`, `RtV4.langStart_wpInit_to_blk20`, `langStart_wpBlock20_rel`,
`lang_start_once_init_ok`, `lang_start_once_uninit_nonnull_ok`, and
`abiCallOk_of_abiLowerSoundTermTpidrWithMin_withTpidr`).

Unifies both `STDOUT`-initialized (`StdoutInstanceReady pl m []`) and `STDOUT`-uninitialized
(`RWDataAtomInit stdoutGlobalAtom pl`) outcomes under an existential `(exitByte, outBytes,
stdoutInit, endPhys, endSlots)` postcondition, with an optional `sigMaskOwn 0#64` pass-through
variant (`lang_start_internal_rel_gib2_sigmask_sym_ok`).

Lives in dedicated sub-namespace `VerifiedLibraries.RustStd.Gib2Bridge` (opt-in; not
`public import`ed by `VerifiedLibraries.RustStd`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Gib2Bridge

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Process
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.RtV4

/-! ## 1. Public Specifications, Placement Bundle, & `LangStartMuslDepsAt` Builders -/

public section

/-- Mangled symbol name for `std::rt::lang_start_internal`. -/
abbrev langStartInternalSym : String :=
  "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"

/-- Construct `LangStartMuslDepsAt vg` from `MuslRustLeavesPlacement pl` at arbitrary
    virtual-address granularity `vg`. -/
theorem mkLangStartMuslDepsAt (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxPost : SepProp} (hpl : MuslRustLeavesPlacement pl)
    (hctx_leaves : ctxPost ⊢ MuslRustLeavesCtx pl)
    (tp auxvPtr : BitVec 64) (thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64)) (origStdin : List (BitVec 8)) :
    LangStartMuslDepsAt vg onExit pl ctxPost tp auxvPtr
      .full .discarded .discarded .full .full
      thrByte auxPairs origStdin stdioOutFdEntry stdioOutFdEntry := by
  let muslDeps := muslAllocVmaDepsIfaceAt vg onExit pl
    hpl.sym_errno hpl.sym_errno_alias hpl.sym_lock hpl.sym_unlock hpl.sym_memcpy
    hpl.sym_vw hpl.ndef_vw hpl.sym_ret hpl.sym_mmap hpl.sym_mprotect hpl.sym_munmap hpl.sym_mremap
    hpl.ven_mmap_ret hpl.ven_mmap_vw hpl.ven_mprotect_ret hpl.ven_munmap_vw hpl.ven_munmap_ret
    hpl.ven_mremap_ret hpl.ven_syscall_ret_errno
  have hctx_alloc : ctxPost ⊢ muslDeps.Ctx := by
    dsimp only [muslDeps]; rw [muslAllocVmaDepsIfaceAt_ctx]
    exact Entails.trans hctx_leaves (MuslRustLeavesCtx_allocDeps pl)
  exact
    { poll_ok := muslRust_poll_stdio_ok hpl hctx_leaves stdioUfdsBs origStdin .full .full
        stdioOutFdEntry stdioOutFdEntry
      signal_ok := fun acts => muslRust_signal_ok hpl hctx_leaves .full thrByte acts
      sysconf_ok := muslRust_sysconf_pagesize_ok hpl hctx_leaves .discarded
      sigaction_query_ok := fun acts => muslRust_sigaction_query_old_own_uninit_ok hpl hctx_leaves acts
      sigaction_set_ok := fun acts actBs =>
        muslRust_sigaction_set_null_ok hpl hctx_leaves .full .full thrByte acts actBs
      sigaltstack_query_ok := muslRust_sigaltstack_query_uoss_ok hpl hctx_leaves {}
      sigaltstack_set_ok := fun addr sz =>
        muslRust_sigaltstack_set_null_ok hpl hctx_leaves {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)
      sigaltstack_disable_ok := fun base =>
        muslRust_sigaltstack_disable_pad_ok hpl hctx_leaves
          { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
          (altStackDataSize auxPairs)
      getauxval_ok := muslRust_getauxval_ok hpl hctx_leaves auxvPtr .discarded .discarded auxPairs
      mmap_ok := AbiCallOk.mono_ctx hctx_alloc muslDeps.mmap_anon_rw_ok
      mprotect_ok := AbiCallOk.mono_ctx hctx_alloc (muslDeps.mprotect_uninit_to_protNone_ok .discarded)
      munmap_ok := fun base =>
        AbiCallOk.mono_ctx hctx_alloc
          (muslDeps.munmap_ok
            (protNoneRange base 4096 ∗
              ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
            (altStackTotalPgLen auxPairs - 4096))
      errno_ok := AbiCallOk.mono_ctx hctx_alloc (muslDeps.errno_location_ok tp) }

/-- Construct `LangStartMuslDepsAt .gib2` from `MuslRustLeavesPlacement pl`. -/
theorem mkLangStartMuslDepsGib2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxPost : SepProp} (hpl : MuslRustLeavesPlacement pl)
    (hctx_leaves : ctxPost ⊢ MuslRustLeavesCtx pl)
    (tp auxvPtr : BitVec 64) (thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64)) (origStdin : List (BitVec 8)) :
    LangStartMuslDepsAt .gib2 onExit pl ctxPost tp auxvPtr
      .full .discarded .discarded .full .full
      thrByte auxPairs origStdin stdioOutFdEntry stdioOutFdEntry :=
  mkLangStartMuslDepsAt .gib2 hpl hctx_leaves tp auxvPtr thrByte auxPairs origStdin

/-- Minimal static placement obligations for relational `lang_start_internal` covering both
    `STDOUT`-initialized (`drop_glue<LineWriter<StdoutRaw>>` + `flush_buf`) and uninitialized
    (`OnceLock<Stdout>::initialize`) cleanup paths. -/
structure LangStartRelPlacement (pl : LinkPlacement) : Prop extends
    StdoutCleanupUninitLinked pl where
  ven_drop_lw_flush : pl.veneerAt dropGlueLineWriterStdoutAtom.id 0x20 = none := by decide
  ven_drop_lw_dealloc : pl.veneerAt dropGlueLineWriterStdoutAtom.id 0x68 = none := by decide
  ven_flush_wr : pl.veneerAt stdoutFlushBufAtom.id 0x64 = none := by decide
  ven_flush_mm : pl.veneerAt stdoutFlushBufAtom.id 0xfc = none := by decide

/-- Project `LangStartRelPlacement pl` from `RustStdPlacement pl`. -/
theorem LangStartRelPlacement.ofRustStd {pl : LinkPlacement}
    (hpl : RustStdPlacement pl) : LangStartRelPlacement pl :=
  { toLangStartLinked := hpl.toLangStartLinked
    stdout_bound48 := hpl.stdout_bound48
    ven_stdout_cl_out72 := hpl.ven_stdout_cl_out72
    ven_stdout_cl_once := hpl.ven_stdout_cl_once
    ven_drop_lw_flush := hpl.ven_drop_lw_flush
    ven_drop_lw_dealloc := hpl.ven_drop_lw_dealloc
    ven_flush_wr := hpl.ven_flush_wr
    ven_flush_mm := hpl.ven_flush_mm }

/-- Relational AAPCS64 callback spec for the `&dyn Fn() -> i32` `main` closure invoked via
    `blr x8` inside `std::rt::lang_start_internal`, returning an existential exit byte
    `exitByte : BitVec 8` in `w0` (`rb'.x0.truncate 32 = exitByte.zeroExtend 32`). -/
@[expose] def langStartRelCallbackSpec (mainDataPtr : BitVec 64) (mainStack : Nat)
    (mainPre : SepProp) (mainPost : BitVec 8 → SepProp) : AbiSpec where
  stackNeed := mainStack
  pre := fun rb => ⌜rb.x0 = mainDataPtr⌝ ∗ mainPre
  post := fun _ rb' => ∃ₛ (exitByte : BitVec 8),
    ⌜rb'.x0.truncate 32 = exitByte.zeroExtend 32⌝ ∗ mainPost exitByte

#derive_abi_frames langStartRelCallbackSpec

/-- Granularity-parametric relational `std::rt::lang_start_internal` contract unifying
    `stdoutInit = true` (`StdoutInstanceReady`) and `stdoutInit = false`
    (`RWDataAtomInit stdoutGlobalAtom`). -/
@[expose] def langStartInternalRelAtSpec (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (deallocStackNeed : Nat)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack : Nat)
    (P_main : SepProp) (postMainRest : BitVec 8 → List (BitVec 8) → Bool → SepProp) : AbiSpec where
  stackNeed :=
    256 + Nat.max 544 (Nat.max mainStack (192 + Nat.max (48 + Nat.max 144 deallocStackNeed) 304))
  pre := fun rb =>
    langStartEntryPreAt vg pl rb tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
      dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
      lseFlag thrByte auxPairs stdinBytes e1 e2 P_main
  post := fun _ rb' =>
    ∃ₛ (exitByte : BitVec 8) (outBytes : List (BitVec 8)) (stdoutInit : Bool)
       (endPhys endSlots : Nat) (base : BitVec 64),
      langStartExitPostAtCommon pl rb' tp auxvPtr vtablePtr mainFnAddr argcVal argvVal base
        (exitByte.zeroExtend 32)
        .full dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison
        lseFlag thrByte auxPairs
        (stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
          ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
          m.HeapCore endPhys endSlots ∗ stdoutStream outBytes ∗
          postMainRest exitByte outBytes stdoutInit)

#derive_abi_frames langStartInternalRelAtSpec

/-- `.gib2`-specialized relational `std::rt::lang_start_internal` contract. -/
@[expose] def langStartInternalRelGib2Spec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (deallocStackNeed : Nat)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack : Nat)
    (P_main : SepProp) (postMainRest : BitVec 8 → List (BitVec 8) → Bool → SepProp) : AbiSpec :=
  langStartInternalRelAtSpec .gib2 pl m deallocStackNeed
    tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal
    dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2
    lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack P_main postMainRest

#derive_abi_frames langStartInternalRelGib2Spec

end -- public section

/-! ## 2. Private V5 Callee `V4CallSpec` Definitions & `FnSpecAt` Lifters -/

private theorem unix_off_mod8 {u : BitVec 64} (hal : u.toNat % 8 = 0)
    (hbnd : u.toNat + 124 ≤ 2 ^ 64) (off : Nat) (hoff8 : off % 8 = 0) (hoffLe : off ≤ 112) :
    (u + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hlt : u.toNat + off < 2 ^ 64 := by omega
  have hof : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hof, Nat.mod_eq_of_lt hlt]; omega

private theorem validPpollStdioBuf_stdioUfdsBs : ValidPpollStdioBuf 3 stdioUfdsBs := by
  refine ⟨by decide, fun i hi => ?_⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

private theorem ppollClearRevents_stdioUfdsBs : ppollClearRevents stdioUfdsBs = stdioUfdsBs := by decide
private theorem stdioUfdsBs_eq_concat : stdioUfdsBs = leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64 := by decide

private theorem updateSigActions_preserves_ne (acts : BitVec 32 → SigAction)
    (s1 s2 : BitVec 32) (sa : SigAction) (hne : s2 ≠ s1) :
    updateSigActions acts s1 sa s2 = acts s2 := by
  unfold updateSigActions; simp [hne]

private def v4Cas8Spec (pl : LinkPlacement) (off newVal : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) : V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 3 1) 3 1
    (fun xs => match xs with
      | [exp, newV, ptr] => ⌜exp = 0#64 ∧ newV = newVal ∧ ptr = unixGlobalsAddr pl + off⌝ ∗
          ptsTo (unixGlobalsAddr pl + off) .full (leBytes64 0#64) ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [exp, newV, ptr], [rv] => ⌜rv = 0#64⌝ ∗
          ptsTo ptr .full (leBytes64 (if (0#64 == exp) = true then newV else 0#64)) ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag
      | _, _ => ⌜False⌝)

private def v4PollSpec (stdinBytes : List (BitVec 8)) (dq1 dq2 : Dfrac) (e1 e2 : FdEntry) : V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 3 1) 3 1
    (fun xs => match xs with
      | [ufds, nfds, timeout] => ⌜nfds = 3#64 ∧ timeout = 0#64 ∧ ufds.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsTo ufds .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64) ∗
          stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [ufds, _, _], [rv] => ⌜rv = 0#64⌝ ∗ ptsTo ufds .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64) ∗
          stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2
      | _, _ => ⌜False⌝)

private def v4SignalSpec (pl : LinkPlacement) (dqThr : Dfrac) (thrByte : BitVec 8) : V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 2 1) 2 1
    (fun xs => match xs with
      | [sig, handler] => ⌜sig = 13#64 ∧ handler = 1#64⌝ ∗ sigActionsOwn (fun _ => {}) ∗
          sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [sig, _], [rv] => ⌜rv = 0#64⌝ ∗
          (∃ₛ newSa : SigAction, sigActionsOwn (updateSigActions (fun _ => {}) (sig.truncate 32) newSa)) ∗
          sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
      | _, _ => ⌜False⌝)

private def v4SysconfSpec (pl : LinkPlacement) (dqLibc : Dfrac) : V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 1 1) 1 1
    (fun xs => match xs with | [n] => ⌜n = 30#64⌝ ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 | _ => ⌜False⌝)
    (fun _ rs => match rs with | [rv] => ⌜rv = 4096#64⌝ ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 | _ => ⌜False⌝)

private def v4MakeHandlerSpec (vg : VaGranularity) (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (dqLibc dqAuxv : Dfrac) (auxPairs : List (BitVec 64 × BitVec 64)) : V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 1 1) 1 1
    (fun xs => match xs with
      | [mt] => ⌜mt = 1#64⌝ ∗ ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [rv] => ∃ₛ base : BitVec 64,
          ⌜rv = base + 4096#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
            base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn ∗ altStackInstalled base auxPairs
      | _ => ⌜False⌝)

private def v4OnceSpec (pl : LinkPlacement) (ab0 : BitVec 64) (dqLse dqCleanupVtab : Dfrac)
    (lseFlag : BitVec 8) (bodyPre bodyPost : SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 5 0) 5 0
    (fun xs => match xs with
      | [x0, _, x2, x3, _] => ⌜x0 = cleanupGlobalAddr pl ∧ x2 = ab0 ∧ x3 = cleanupVtableAddr pl⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
          ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
          ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗ bodyPre
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
      ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
      ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗ bodyPost)

private def v4ErrnoSpec (tp : BitVec 64) : V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 0 1) 0 1 (fun _ => tpidrOwn .discarded tp)
    (fun _ rs => match rs with | [rv] => ⌜rv = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp | _ => ⌜False⌝)

private def v4MainRelSpec (mainDataPtr : BitVec 64) (mainPre : SepProp) (mainPost : BitVec 8 → SepProp) :
    V4CallSpec SepProp :=
  mkV4GprSpec (ccId_gpr 1 1) 1 1
    (fun xs => match xs with | [x0] => ⌜x0 = mainDataPtr⌝ ∗ mainPre | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r] => ∃ₛ exitByte : BitVec 8, ⌜r.truncate 32 = exitByte.zeroExtend 32⌝ ∗ mainPost exitByte
      | _ => ⌜False⌝)

private theorem langStart_ab0_facts {minSp : Nat} (hMin : 257 ≤ minSp) (hMax : minSp ≤ 0xfffffffffffffff0)
    {ab : AllocaId → BitVec 64} (hLay : FrameChunksAbLayoutMin minSp 256 langStartChunks ab) :
    (ab 0).toNat % 16 = 0 ∧ ab 0 ≠ 0#64 := by
  have hNe : ab 0 ≠ 0#64 := hLay.ab_ne_zero (by decide) (by omega) hMax
  rcases hLay.toLayout with ⟨sp0, hsp16, rfl⟩
  have h0 : frameChunksAb sp0 256 langStartChunks 0 = sp0 + BitVec.ofInt 64 (-256) := rfl
  have hc : (BitVec.ofInt 64 (-256)).toNat = 2 ^ 64 - 256 := by decide
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  exact ⟨by rw [h0, BitVec.toNat_add, hc]; omega, hNe⟩

/-! ## 3. Unified V5 Core Proof & Exported Relational Theorems -/

private theorem lang_start_internal_rel_at_sym_ok_core (passSigMask : Bool) (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {appCtx : SepProp} [SepPersistent appCtx]
    (m : MallocngIface onExit pl) (deallocStackNeed : Nat)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack : Nat)
    (P_main : SepProp) (postMainRest : BitVec 8 → List (BitVec 8) → Bool → SepProp)
    (hpl : LangStartRelPlacement pl)
    (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hst_code : appCtx ⊢ stdoutCleanupUninitCodeCtx pl)
    (hlse : appCtx ⊢ lseFlagGuard lseFlag)
    (hcode_drop_lw : appCtx ⊢ CodeAtomLoaded dropGlueLineWriterStdoutAtom pl)
    (hcode_flush_buf : appCtx ⊢ CodeAtomLoaded stdoutFlushBufAtom pl)
    (hwrite_full : ∀ (s prev : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") appCtx (muslStdoutWriteSpec .full s prev))
    (hmemmove_full : AbiCallOk onExit (pl.symAddr "memmove") appCtx (memmoveSpec .full [] []))
    (hdealloc : ∀ (ptr : BitVec 64) (physAvail slotsAvail : Nat), ptr ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") appCtx
        (freeBlockBudgetSpec m.Heap m.Block ptr 1024 physAvail slotsAvail deallocStackNeed))
    (hdeps : LangStartMuslDepsAt vg onExit pl appCtx tp auxvPtr
      dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx
      (langStartRelCallbackSpec mainDataPtr mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2
          lseFlag stdinBytes e1 e2 (if passSigMask then sigMaskOwn 0#64 ∗ P_main else P_main))
        (fun exitByte =>
          ∃ₛ (outBytes : List (BitVec 8)) (stdoutInit : Bool) (endPhys endSlots : Nat),
            ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
            ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
            tpidrOwn .discarded tp ∗
            ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
            ErrnoOwn ∗ m.HeapCore endPhys endSlots ∗ stdoutStream outBytes ∗
            (if stdoutInit then StdoutInstanceReady pl m []
             else RWDataAtomInit stdoutGlobalAtom pl) ∗
            (if passSigMask then sigMaskOwn 0#64 ∗ postMainRest exitByte outBytes stdoutInit
             else postMainRest exitByte outBytes stdoutInit)))) :
    AbiCallOk onExit (pl.symAddr langStartInternalSym) appCtx
      (langStartInternalRelAtSpec vg pl m deallocStackNeed tp auxvPtr mainDataPtr vtablePtr
        mainFnAddr argcVal argvVal dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
        dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
        P_main postMainRest) := by
  rw [hpl.sym_lang_start]
  let dropGlueStack := 48 + Nat.max 144 deallocStackNeed
  let cleanupBodyStack := 96 + Nat.max dropGlueStack 304
  let mainPreSep := langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2
    lseFlag stdinBytes e1 e2 (if passSigMask then sigMaskOwn 0#64 ∗ P_main else P_main)
  let mainPostSep : BitVec 8 → SepProp := fun exitByte =>
    ∃ₛ (outBytes : List (BitVec 8)) (stdoutInit : Bool) (endPhys endSlots : Nat),
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
      ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
      tpidrOwn .discarded tp ∗
      ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ErrnoOwn ∗ m.HeapCore endPhys endSlots ∗ stdoutStream outBytes ∗
      (if stdoutInit then StdoutInstanceReady pl m []
       else RWDataAtomInit stdoutGlobalAtom pl) ∗
      (if passSigMask then sigMaskOwn 0#64 ∗ postMainRest exitByte outBytes stdoutInit
       else postMainRest exitByte outBytes stdoutInit)
  let Pacts1 : (BitVec 32 → SigAction) → Prop :=
    fun acts => acts LINUX_SIGSEGV = {} ∧ acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}
  let Pacts2 : (BitVec 32 → SigAction) → Prop :=
    fun acts => acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}
  let Pacts3 : (BitVec 32 → SigAction) → Prop :=
    fun acts => acts LINUX_SIGABRT = {}
  let auxvEnv : SepProp :=
    ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs)
  let onceBodyCore (base : BitVec 64) : SepProp :=
    tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
    ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗ auxvEnv ∗
    ErrnoOwn ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison
  let onceBodyPre (base : BitVec 64) (stdoutInit : Bool) (endPhys endSlots : Nat) (outBytes : List (BitVec 8)) : SepProp :=
    onceBodyCore base ∗ altStackInstalled base auxPairs ∗
    (if stdoutInit then
      stdoutReentrantLockUnlocked pl ∗ StdoutLineWriterReady pl m [] ∗
      m.HeapCore endPhys endSlots ∗ stdoutStream outBytes ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32
    else ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ StdoutPayloadZero pl)
  let onceBodyPost (base : BitVec 64) (stdoutInit : Bool) (endPhys endSlots : Nat) (outBytes : List (BitVec 8)) : SepProp :=
    onceBodyCore base ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (altStackTotalPgLen auxPairs - 4096) ∗ stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗
    ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
    (if stdoutInit then m.HeapCore endPhys endSlots ∗ stdoutStream outBytes else emp)
  let onceV4Spec (ab0 base : BitVec 64) (stdoutInit : Bool) (endPhys endSlots : Nat) (outBytes : List (BitVec 8)) :=
    v4OnceSpec pl ab0 dqLse dqCleanupVtab lseFlag
      (onceBodyPre base stdoutInit endPhys endSlots outBytes)
      (onceBodyPost base stdoutInit endPhys endSlots outBytes)
  let targetSpec := langStartInternalRelAtSpec vg pl m deallocStackNeed tp auxvPtr mainDataPtr
    vtablePtr mainFnAddr argcVal argvVal dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
    dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack P_main postMainRest
  have hPureTop : AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) appCtx
      { stackNeed := targetSpec.stackNeed
        pre := fun rb =>
          ⌜(tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
            (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
            (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
            (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          targetSpec.pre rb
        post := targetSpec.post } := by
    refine abiCallOk_pure_pre fun ⟨htls_al, he1, he2, haux_vg, haux_nz, haux_bnd⟩ => ?_
    have haux_51 := Nat.le_trans haux_vg (altStackAuxBound_le_pow35 vg)
    have hcl_code : appCtx ⊢ langStartCleanupCodeCtx pl := Entails.trans hcode (by unfold langStartCodeCtx; sep_frame)
    have hcas_relax := AbiCallOk.mono_ctx
      (ctx_with_lseFlagGuard (Entails.trans hcode (by unfold langStartCodeCtx; sep_frame)) hlse)
      (aarch64_cas8_relax_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hpl.sym_cas8_relax)
    have hcas_acq := AbiCallOk.mono_ctx
      (ctx_with_lseFlagGuard (Entails.trans hcl_code (by unfold langStartCleanupCodeCtx; sep_frame)) hlse)
      (aarch64_cas8_acq_sym_ok (onExit := onExit) dqLse lseFlag 0#64 hpl.sym_cas8_acq)
    have hmake := AbiCallOk.mono_ctx
      (Entails.trans (Entails.of_eq (pers_dup appCtx))
        (sepConj_mono (Entails.trans hcode (by unfold langStartCodeCtx; sep_frame)) Entails.rfl))
      (make_handler_main_at_ok_of_deps vg onExit pl appCtx (pl.symAddr "__libc") auxvPtr
        .full .full dqLibc dqAuxv auxPairs hdeps.sigaltstack_query_ok hdeps.getauxval_ok
        hdeps.mmap_ok hdeps.mprotect_ok hdeps.sigaltstack_set_ok
        hpl.ven_mk_c8 hpl.ven_mk_dc hpl.ven_mk_110 hpl.ven_mk_128 hpl.ven_mk_148)
    let sigR : SepProp := sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
    let envCtx : Arm64EnvCtx :=
      { symAddr := langStartSymAddr pl
        calls := fun sym cc spec =>
          (sym = 0 ∧ cc = ccId_gpr 3 1 ∧ spec = v4Cas8Spec pl 96#64 1#64 dqLse lseFlag) ∨
          (sym = 1 ∧ cc = ccId_gpr 3 1 ∧ spec = v4PollSpec stdinBytes dq1 dq2 e1 e2) ∨
          (sym = 2 ∧ cc = ccId_gpr 2 1 ∧ spec = v4SignalSpec pl dqThr thrByte) ∨
          (sym = 3 ∧ cc = ccId_gpr 1 1 ∧ spec = v4SysconfSpec pl dqLibc) ∨
          (sym = 4 ∧ cc = ccId_gpr 3 1 ∧
            (spec = v4SigactionQuerySpec 11#64 Pacts1 sigR ∨ spec = v4SigactionSetSpec pl dqThr thrByte 11#64 Pacts1 Pacts2 ∨
             spec = v4SigactionQuerySpec 7#64 Pacts2 sigR ∨ spec = v4SigactionSetSpec pl dqThr thrByte 7#64 Pacts2 Pacts3)) ∨
          (sym = 5 ∧ cc = ccId_gpr 1 1 ∧ spec = v4MakeHandlerSpec vg pl auxvPtr dqLibc dqAuxv auxPairs) ∨
          (sym = 6 ∧ cc = ccId_gpr 5 0 ∧
            ∃ (ab0 base : BitVec 64) (stdoutInit : Bool) (endPhys endSlots : Nat) (outBytes : List (BitVec 8)),
              ab0.toNat % 8 = 0 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
              base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
              spec = onceV4Spec ab0 base stdoutInit endPhys endSlots outBytes) ∨
          (sym = 7 ∧ cc = ccId_gpr 0 1 ∧ spec = v4ErrnoSpec tp) ∨
          (sym = 8 ∧ cc = ccId_gpr 3 1 ∧ spec = v4Cas8Spec pl 104#64 (tp - 0xa4#64) dqLse lseFlag)
        callsInd := fun fnPtr cc spec =>
          fnPtr = mainFnAddr ∧ cc = ccId_gpr 1 1 ∧ spec = v4MainRelSpec mainDataPtr mainPreSep mainPostSep }
    have hCodeLs : appCtx ⊢ CodeAtomLoaded langStartInternalAtom pl :=
      Entails.trans hcl_code (by unfold langStartCleanupCodeCtx; sep_frame)
    have hLower := langStart_lower_l2 (onExit := onExit) (pl := pl) (ctx := appCtx) (envCtx := envCtx)
      mainStack cleanupBodyStack hCodeLs
      hpl.ven_ls_7c hpl.ven_ls_b4 hpl.ven_ls_248 hpl.ven_ls_258 hpl.ven_ls_290
      hpl.ven_ls_2d8 hpl.ven_ls_308 hpl.ven_ls_318 hpl.ven_ls_374 hpl.ven_ls_560
      hpl.ven_ls_3a8 hpl.ven_ls_3c0 rfl rfl rfl rfl rfl rfl
      (fun spec h => by -- Call 0: __aarch64_cas8_relax
        rcases h with ⟨_, _, rfl⟩ | h | h | h | h | h | h | h | h <;> try (cases h.1)
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0) (Nat.le_refl _)
          (fun rb => by
            dsimp only [aarch64Cas8RelaxSpec, aapcs64GprVals, ptsToU64]
            refine pure_sepConj_elim_left fun ⟨_, _, h2⟩ => pure_sepConj_intro_left
              (by rw [h2]; exact unix_off_mod8 hpl.unix_align hpl.unix_bound_124 96 (by decide) (by decide))
              (by rw [h2]; sep_perm))
          (fun _ _ => by
            dsimp only [aarch64Cas8RelaxSpec, aapcs64GprVals, ptsToU64]
            exact pure_sepConj_elim_left fun ⟨hrv, _⟩ => pure_sepConj_intro_left hrv (by sep_perm))
          hcas_relax)
      (fun spec h => by -- Call 1: poll
        rcases h with h | ⟨_, _, rfl⟩ | h | h | h | h | h | h | h <;> try (cases h.1)
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 64) (Nat.le_refl _)
          (fun rb => by
            dsimp only [pollStdioSpec, aapcs64GprVals]
            refine pure_sepConj_elim_left fun ⟨h1, h2, hnw⟩ => ?_
            rw [← stdioUfdsBs_eq_concat]
            exact pure_sepConj_intro_left ⟨by rw [h1]; decide, by rw [h1]; decide, by rw [h1]; exact hnw,
              by rw [h1]; exact validPpollStdioBuf_stdioUfdsBs, by rw [h2]; rfl, he1, he2⟩ (by sep_perm))
          (fun _ _ => by dsimp only [pollStdioSpec, aapcs64GprVals]; rw [ppollClearRevents_stdioUfdsBs, stdioUfdsBs_eq_concat]; exact Entails.rfl)
          hdeps.poll_ok)
      (fun spec h => by -- Call 2: signal
        rcases h with h | h | ⟨_, _, rfl⟩ | h | h | h | h | h | h <;> try (cases h.1)
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 1) (stackNeed := 544) (Nat.le_refl _)
          (fun rb => by
            dsimp only [signalSpec, aapcs64GprVals]
            exact pure_sepConj_elim_left fun ⟨h0, h1⟩ =>
              pure_sepConj_intro_left ⟨by rw [h0]; unfold ValidMuslSignum; decide, Or.inr (Or.inl h1)⟩ (by sep_perm))
          (fun _ _ => Entails.rfl) (hdeps.signal_ok (fun _ => {})))
      (fun spec h => by -- Call 3: sysconf
        rcases h with h | h | h | ⟨_, _, rfl⟩ | h | h | h | h | h <;> try (cases h.1)
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := 400) (Nat.le_refl _)
          (fun rb => by dsimp only [sysconfPagesizeSpec, aapcs64GprVals]; exact pure_sepConj_elim_left fun h0 => pure_sepConj_intro_left (by rw [h0]; rfl) Entails.rfl)
          (fun _ _ => Entails.rfl) hdeps.sysconf_ok)
      (fun spec h => by -- Call 4: sigaction (4 variants)
        rcases h with h | h | h | h | ⟨_, _, h4⟩ | h | h | h | h <;> try (cases h.1)
        rcases h4 with rfl | rfl | rfl | rfl
        · exact fnSpecAt_sigactionQuery 11#64 Pacts1 sigR (by unfold ValidMuslSignum; decide) hdeps.sigaction_query_ok
        · exact fnSpecAt_sigactionSet dqThr thrByte 11#64 Pacts1 Pacts2 (by unfold ValidMuslSignum; decide) (Or.inl rfl)
            (fun _ _ ⟨_, h7, h6⟩ => ⟨by rw [updateSigActions_preserves_ne _ _ _ _ (by decide)]; exact h7,
              by rw [updateSigActions_preserves_ne _ _ _ _ (by decide)]; exact h6⟩) hdeps.sigaction_set_ok
        · exact fnSpecAt_sigactionQuery 7#64 Pacts2 sigR (by unfold ValidMuslSignum; decide) hdeps.sigaction_query_ok
        · exact fnSpecAt_sigactionSet dqThr thrByte 7#64 Pacts2 Pacts3 (by unfold ValidMuslSignum; decide) (Or.inr rfl)
            (fun _ _ ⟨_, h6⟩ => by dsimp only [Pacts3]; rw [updateSigActions_preserves_ne _ _ _ _ (by decide)]; exact h6)
            hdeps.sigaction_set_ok)
      (fun spec h => by -- Call 5: make_handler
        rcases h with h | h | h | h | h | ⟨_, _, rfl⟩ | h | h | h <;> try (cases h.1)
        have hunix96 : (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 := Nat.le_trans (by omega) hpl.unix_bound_124
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := 208) (Nat.le_refl _)
          (fun rb => by
            dsimp only [makeHandlerMainSpecAt, aapcs64GprVals]
            exact pure_sepConj_elim_left fun h0 =>
              pure_sepConj_intro_left ⟨by rw [h0]; rfl, hpl.unix_align, hunix96, haux_vg, haux_nz, haux_bnd⟩ (by sep_perm))
          (fun _ _ => by
            dsimp only [makeHandlerMainSpecAt, aapcs64GprVals, altStackInstalled]
            refine sepExists_elim fun base => pure_sepConj_elim_left fun ⟨hrv, _, hmin, hpg, hlim⟩ => ?_
            refine Entails.trans ?_ (sepExists_intro _ base)
            exact pure_sepConj_intro_left ⟨hrv, hmin, hpg, hlim⟩ (by sep_perm))
          hmake)
      (fun spec h => by -- Call 6: Once::call (unified `stdoutInit = true` / `false`)
        rcases h with h | h | h | h | h | h | ⟨_, _, ab0, base, stdoutInit, endPhys, endSlots, outBytes,
            hab0_al, hbase_min, hbase_pg, hbase_lim, rfl⟩ | h | h <;> try (cases h.1)
        cases stdoutInit with
        | true =>
          have hdrop_raw := drop_glue_line_writer_stdout_custom_dealloc_atom_ok m endPhys endSlots deallocStackNeed
            [] outBytes hpl.stdout_align hpl.stdout_bound hcode_drop_lw hcode_flush_buf
            hpl.ven_drop_lw_flush hpl.ven_drop_lw_dealloc hpl.ven_flush_wr hpl.ven_flush_mm
            (hwrite_full [] outBytes) hmemmove_full (fun ptr hne => hdealloc ptr endPhys endSlots hne)
          have hdrop : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) appCtx
              (dropGlueLineWriterStdoutSpec pl dropGlueStack
                (ErrnoOwn ∗ (StdoutLineWriterReady pl m [] ∗ m.HeapCore endPhys endSlots ∗ stdoutStream outBytes))
                (ErrnoOwn ∗ (m.HeapCore endPhys endSlots ∗ stdoutStream outBytes))) :=
            hdrop_raw.conseq (by dsimp only [dropGlueLineWriterStdoutSpec, dropGlueStack]; omega)
              (fun _ => by
                dsimp only [dropGlueLineWriterStdoutSpec]
                refine pure_sepConj_elim_left fun hx0 => pure_sepConj_intro_left hx0 ?_
                refine Entails.trans (Q := (ErrnoOwn ∗ m.HeapCore endPhys endSlots) ∗ _) (by sep_perm) ?_
                exact Entails.trans (sepConj_mono (m.join_errno endPhys endSlots) Entails.rfl) (by sep_perm))
              (fun _ _ => by
                dsimp only [dropGlueLineWriterStdoutSpec]; rw [List.append_nil]
                refine Entails.trans (Q := m.Heap endPhys endSlots ∗ _) (by sep_perm) ?_
                exact Entails.trans (sepConj_mono (m.split_errno endPhys endSlots) Entails.rfl) (by sep_perm))
          have honce := lang_start_once_init_ok onExit pl appCtx ab0 tp auxvPtr base
            .full dqLse dqCleanupVtab .full dqPanic dqRoot dqPoison dqLibc dqAuxv lseFlag auxPairs dropGlueStack _ _
            hpl.toLangStartCleanupLinked hcl_code hlse hab0_al htls_al hbase_min hbase_pg hbase_lim haux_51 haux_nz haux_bnd
            hdrop hdeps.getauxval_ok (hdeps.sigaltstack_disable_ok base) (hdeps.munmap_ok base) hdeps.errno_ok
          exact fnSpecAt_of_abiCallOk_gpr (nArgs := 5) (nRets := 0) (stackNeed := 96 + cleanupBodyStack)
            (by dsimp only [onceCallIncompleteSpec, cleanupBodyStack]; omega)
            (fun _ => by
              dsimp only [onceCallIncompleteSpec, aapcs64GprVals, onceBodyPre, onceBodyCore, auxvEnv, Pure.ONCE_INCOMPLETE]
              simp only [↓reduceIte]
              refine pure_sepConj_elim_left fun ⟨hx0, hx2, hx3⟩ => pure_sepConj_intro_left ⟨hx0, hpl.cleanup_align, hx2, hx3⟩ ?_
              rw [ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag]; sep_perm)
            (fun _ _ => by
              dsimp only [onceCallIncompleteSpec, aapcs64GprVals, onceBodyPost, onceBodyCore, auxvEnv, Pure.ONCE_COMPLETE]
              simp only [↓reduceIte]
              rw [ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag]; sep_perm)
            honce
        | false =>
          have honce := AbiCallOk.frame (ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64)
            (lang_start_once_uninit_nonnull_ok onExit pl appCtx ab0 tp auxvPtr base
              dqLse dqCleanupVtab dqPanic dqRoot dqPoison dqLibc dqAuxv lseFlag auxPairs
              hpl.toStdoutCleanupUninitLinked hcl_code hst_code hlse hab0_al hbase_min hbase_pg hbase_lim
              haux_51 haux_nz haux_bnd hdeps.getauxval_ok (hdeps.sigaltstack_disable_ok base)
              (hdeps.munmap_ok base) hdeps.errno_ok)
          exact fnSpecAt_of_abiCallOk_gpr (nArgs := 5) (nRets := 0) (stackNeed := 96 + cleanupBodyStack)
            (by dsimp only [AbiSpec.frame, onceCallIncompleteSpec, cleanupBodyStack, dropGlueStack]
                have : 304 ≤ Nat.max (48 + Nat.max 144 deallocStackNeed) 304 := Nat.le_max_right _ _
                have : Nat.max 160 304 = 304 := by decide
                omega)
            (fun _ => by
              dsimp only [AbiSpec.frame, onceCallIncompleteSpec, aapcs64GprVals, onceBodyPre, onceBodyCore, auxvEnv, Pure.ONCE_INCOMPLETE]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine pure_sepConj_elim_left fun ⟨hx0, hx2, hx3⟩ =>
                Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨hx0, hpl.cleanup_align, hx2, hx3⟩ Entails.rfl) Entails.rfl)
              rw [ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag]; sep_perm)
            (fun _ _ => by
              dsimp only [AbiSpec.frame, onceCallIncompleteSpec, aapcs64GprVals, onceBodyPost, onceBodyCore, auxvEnv, Pure.ONCE_COMPLETE]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag]
              refine Entails.trans (Q := StdoutPayloadDummy pl ∗ _) (by sep_perm)
                (Entails.trans (sepConj_mono (stdoutPayloadDummy_to_cleaned pl) Entails.rfl)
                  (Entails.trans (Q := _ ∗ emp) (Entails.of_eq (sepConj_emp _).symm) (by sep_perm))))
            honce)
      (fun spec h => by -- Call 7: __errno_location
        rcases h with h | h | h | h | h | h | h | ⟨_, _, rfl⟩ | h <;> try (cases h.1)
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 0) (nRets := 1) (stackNeed := 0) (Nat.le_refl _)
          (fun _ => Entails.rfl) (fun _ rb' => by
            change tpidrOwn .discarded tp ∗ ⌜rb'.x0 = tp - 0xa4#64⌝ ⊢ ⌜rb'.x0 = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp; sep_perm)
          hdeps.errno_ok)
      (fun spec h => by -- Call 8: __aarch64_cas8_acq
        rcases h with h | h | h | h | h | h | h | h | ⟨_, _, rfl⟩ <;> try (cases h.1)
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (stackNeed := 0) (Nat.le_refl _)
          (fun rb => by
            dsimp only [aarch64Cas8AcqSpec, aapcs64GprVals, ptsToU64]
            refine pure_sepConj_elim_left fun ⟨_, _, h2⟩ => pure_sepConj_intro_left
              (by rw [h2]; exact unix_off_mod8 hpl.unix_align hpl.unix_bound_124 104 (by decide) (by decide))
              (by rw [h2]; sep_perm))
          (fun _ _ => by
            dsimp only [aarch64Cas8AcqSpec, aapcs64GprVals, ptsToU64]
            exact pure_sepConj_elim_left fun ⟨hrv, _⟩ => pure_sepConj_intro_left hrv (by sep_perm))
          hcas_acq)
      (fun _ spec h => by -- Indirect call: main
        rcases h with ⟨rfl, _, rfl⟩
        exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 1) (stackNeed := mainStack) (Nat.le_refl _)
          (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmain)
    let totalStack := 256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack))
    have hStackEq : totalStack = targetSpec.stackNeed := by
      dsimp only [targetSpec, langStartInternalRelAtSpec, totalStack, cleanupBodyStack, dropGlueStack]
      rw [Nat.add_assoc 96 96]
    by_cases hCapLe : totalStack ≤ 0xfffffffffffffff0
    · let commonGlobals : SepProp :=
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        auxvEnv ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
        ErrnoOwn ∗ sigMaskOwn 0#64
      let topV4Spec : V4CallSpec SepProp :=
        mkV4GprSpec (ccId_gpr 5 1) 5 1
          (fun xs => match xs with
            | [x0, x1, x2, x3, x4] =>
              ⌜x0 = mainDataPtr ∧ x1 = vtablePtr ∧ x2 = argcVal ∧ x3 = argvVal ∧
                x4.truncate 32 = 0#32 ∧ (vtablePtr + 40#64).toNat % 8 = 0⌝ ∗
              ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗ commonGlobals ∗
              langStartUnixInitGlobals pl dqPanic dqRoot dqPoison ∗
              ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
              stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
              sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗
              physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2 ∗ P_main
            | _ => ⌜False⌝)
          (fun _ rs => match rs with
            | [r] =>
              ∃ₛ (exitByte : BitVec 8) (outBytes : List (BitVec 8)) (stdoutInit : Bool)
                 (endPhys endSlots : Nat) (base : BitVec 64),
                ⌜r = (exitByte.zeroExtend 32).signExtend 64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
                  base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
                ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗ commonGlobals ∗
                langStartUnixPostGlobals pl tp base argcVal argvVal dqPanic dqRoot dqPoison ∗
                ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗ langStartSigActionsPost ∗
                sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
                physMem (altStackTotalPgLen auxPairs - 4096) ∗
                stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗
                ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
                ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
                m.HeapCore endPhys endSlots ∗ stdoutStream outBytes ∗ postMainRest exitByte outBytes stdoutInit
            | _ => ⌜False⌝)
      have hTopOk := abiCallOk_of_abiLowerSoundTermTpidrWithMin_withTpidr tp topV4Spec hLower ?_
      · refine AbiCallOk.conseq (hok := hTopOk)
          (by dsimp only; rw [← hStackEq]; exact Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
        · dsimp only [targetSpec, langStartInternalRelAtSpec, langStartEntryPreAt]
          have hA : readCallConvArgs cc5_1 rb =
              [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
          rw [hA]; dsimp only [topV4Spec, commonGlobals, auxvEnv, mkV4GprSpec, matchGprList]
          refine pure_sepConj_elim_left fun hp =>
            Entails.trans ?_ (sepConj_mono Entails.rfl
              (pure_sepConj_intro_left ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩ Entails.rfl))
          sep_perm
        · dsimp only [targetSpec, langStartInternalRelAtSpec, langStartExitPostAtCommon]
          have hA : readCallConvArgs cc5_1 rb =
              [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
          have hR : readCallConvRets cc5_1 rb' = [.int .w64 rb'.x0] := rfl
          rw [hA, hR]; dsimp only [topV4Spec, commonGlobals, auxvEnv, mkV4GprSpec, matchGprList]
          rw [sepExists_sepConj_right]; refine sepExists_elim fun exitByte => ?_
          rw [sepExists_sepConj_right]; refine sepExists_elim fun outBytes => ?_
          rw [sepExists_sepConj_right]; refine sepExists_elim fun stdoutInit => ?_
          rw [sepExists_sepConj_right]; refine sepExists_elim fun endPhys => ?_
          rw [sepExists_sepConj_right]; refine sepExists_elim fun endSlots => ?_
          rw [sepExists_sepConj_right]; refine sepExists_elim fun base => ?_
          refine Entails.trans ?_ (sepExists_intro _ exitByte); refine Entails.trans ?_ (sepExists_intro _ outBytes)
          refine Entails.trans ?_ (sepExists_intro _ stdoutInit); refine Entails.trans ?_ (sepExists_intro _ endPhys)
          refine Entails.trans ?_ (sepExists_intro _ endSlots); refine Entails.trans ?_ (sepExists_intro _ base); sep_perm
      · intro args ab hLay
        have hMin257 : 257 ≤ totalStack := by
          dsimp only [totalStack]; have : 544 ≤ Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack)) := Nat.le_max_left _ _; omega
        rcases langStart_ab0_facts hMin257 hCapLe hLay with ⟨hAb0Al, hAb0Ne⟩
        refine matchGprList_sep_elim 5 args _ (tpidrOwn .discarded tp ∗ allocaRes langStart_l2.allocas ab)
          (fun a => wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } langStart_l2 ab
            (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ topV4Spec.post a rets))
            (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ topV4Spec.post a rets))
            (fun out _ => onExit out) a) fun xs hxs => ?_
        rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hxs)
        dsimp only [List.map]; rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, _hvAl⟩ => ?_
        subst x0 x1 x2 x3
        have hAllocaEq : allocaRes langStart_l2.allocas ab = (⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160 ∗ emp) := by
          change allocaRes [{ size := 160, align := 16 }] ab = _; exact allocaRes_singleton _ _
        refine Entails.trans (Q := ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160 ∗ _)
          (by rw [hAllocaEq]; sep_perm) (pure_sepConj_elim_left fun hAbNw => ?_)
        have hAb24 : (ab 0).toNat + 24 ≤ 2 ^ 64 := by omega
        have hAb152 : (ab 0).toNat + 152 ≤ 2 ^ 64 := by omega
        have hSaQPost : ∀ (sn : BitVec 64) (Pa : (BitVec 32 → SigAction) → Prop) (retVals : List Val),
            (v4SigactionQuerySpec sn Pa sigR).post [.int .w64 sn, .int .w64 0#64, .int .w64 (ab 0)] retVals ⊢
            ∃ₛ (mid fl tail : List (BitVec 8)),
              ⌜retVals = [.int .w64 0#64] ∧ mid.length = 128 ∧ fl.length = 4 ∧ tail.length = 12⌝ ∗
              ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 8#64) .full mid ∗
              ptsTo (ab 0 + 136#64) .full fl ∗ ptsTo (ab 0 + 140#64) .full tail ∗
              ((∃ₛ acts, ⌜Pa acts⌝ ∗ sigActionsOwn acts) ∗ sigR) := fun sn Pa retVals => by
          dsimp only [v4SigactionQuerySpec, mkV4GprSpec, matchGprList]
          refine Entails.trans (v4Post1_eq fun _ => Entails.rfl) (pure_sepConj_elim_left fun hRet => ?_)
          rw [sepExists_sepConj_left]; refine sepExists_elim fun m => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun f => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun t => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hm, hf, ht⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ m); refine Entails.trans ?_ (sepExists_intro _ f)
          refine Entails.trans ?_ (sepExists_intro _ t); exact pure_sepConj_intro_left ⟨hRet, hm, hf, ht⟩ (by sep_perm)
        have hSaSPre : ∀ (sn : BitVec 64) (Pa Pb : (BitVec 32 → SigAction) → Prop)
            (mid tail : List (BitVec 8)), mid.length = 128 → tail.length = 12 →
            ptsTo (ab 0) .full (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid ++ leBytes32 0x08000004#32 ++ tail) ∗
              ((∃ₛ acts, ⌜Pa acts⌝ ∗ sigActionsOwn acts) ∗ sigR) ∗ emp ⊢
            (v4SigactionSetSpec pl dqThr thrByte sn Pa Pb).pre [.int .w64 sn, .int .w64 (ab 0), .int .w64 0#64] :=
          fun sn Pa Pb mid tail hm ht => by
            dsimp only [v4SigactionSetSpec, mkV4GprSpec, matchGprList, sigR]
            refine pure_sepConj_intro_left ⟨rfl, rfl, hAb0Ne, hAb152⟩ ?_
            refine Entails.trans (Q := ptsTo (ab 0) .full (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid ++ leBytes32 0x08000004#32 ++ tail) ∗
              ((∃ₛ acts, ⌜Pa acts⌝ ∗ sigActionsOwn acts) ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte])) (by sep_perm) ?_
            refine sepConj_mono ?_ Entails.rfl
            refine Entails.trans ?_ (sepExists_intro _ mid); refine Entails.trans ?_ (sepExists_intro _ tail)
            exact pure_sepConj_intro_left ⟨hm, ht⟩ Entails.rfl
        have hSaSPost : ∀ (sn : BitVec 64) (Pa Pb : (BitVec 32 → SigAction) → Prop) (retVals : List Val),
            (v4SigactionSetSpec pl dqThr thrByte sn Pa Pb).post [.int .w64 sn, .int .w64 (ab 0), .int .w64 0#64] retVals ⊢
            ∃ₛ (rv : BitVec 64) (bs : List (BitVec 8)), ⌜retVals = [.int .w64 rv] ∧ bs.length = 152⌝ ∗
              ptsTo (ab 0) .full bs ∗ ((∃ₛ acts, ⌜Pb acts⌝ ∗ sigActionsOwn acts) ∗ sigR) := fun sn Pa Pb retVals => by
          dsimp only [v4SigactionSetSpec, mkV4GprSpec, matchGprList, sigR]
          refine Entails.trans (v4Post1_eq fun _ => Entails.rfl) (pure_sepConj_elim_left fun hRet => ?_)
          rw [sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hlen => ?_
          refine Entails.trans ?_ (sepExists_intro _ 0#64); refine Entails.trans ?_ (sepExists_intro _ bs)
          exact pure_sepConj_intro_left ⟨hRet, hlen⟩ (by sep_perm)
        -- Step BLK 0 → BLK 20 via `langStart_wpInit_to_blk20`
        refine Entails.trans ?_
          (langStart_wpInit_to_blk20 (envCtx := envCtx) (ab := ab) (tp := tp)
            (tlsOff := currentThreadIdTlsOff pl) (unixBase := unixGlobalsAddr pl)
            (sigHandlerAddr := pl.atomAddr signalHandlerAtomId)
            (mainDataPtr := mainDataPtr) (vtablePtr := vtablePtr) (argcVal := argcVal) (argvVal := argvVal) (sigpipeVal := x4)
            (casPost := ptsTo (unixGlobalsAddr pl + 96#64) .full (leBytes64 1#64) ∗
              ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag)
            (sigPost := (∃ₛ acts, ⌜Pacts1 acts⌝ ∗ sigActionsOwn acts) ∗ sigR)
            (sysPost := ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64)
            (saQ11Pre := emp) (saQ11Post := (∃ₛ acts, ⌜Pacts1 acts⌝ ∗ sigActionsOwn acts) ∗ sigR)
            (mkPre := auxvEnv ∗ ErrnoOwn ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2)
            (mkPost := fun mainAltStackPtr =>
              ∃ₛ base : BitVec 64,
                ⌜mainAltStackPtr = base + 4096#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
                  base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
                auxvEnv ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
                ErrnoOwn ∗ altStackInstalled base auxPairs)
            (saS11Pre := emp) (saS11Post := (∃ₛ acts, ⌜Pacts2 acts⌝ ∗ sigActionsOwn acts) ∗ sigR)
            (saQ7Pre := emp) (saQ7Post := (∃ₛ acts, ⌜Pacts2 acts⌝ ∗ sigActionsOwn acts) ∗ sigR)
            (saS7Pre := emp) (saS7Post := (∃ₛ acts, ⌜Pacts3 acts⌝ ∗ sigActionsOwn acts) ∗ sigR)
            (frame :=
              tpidrOwn .discarded tp ∗ ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
              ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
              ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
              ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
              ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗ P_main)
            (casSpec := v4Cas8Spec pl 96#64 1#64 dqLse lseFlag)
            (pollSpec := v4PollSpec stdinBytes dq1 dq2 e1 e2) (sigSpec := v4SignalSpec pl dqThr thrByte)
            (sysSpec := v4SysconfSpec pl dqLibc) (saQ11Spec := v4SigactionQuerySpec 11#64 Pacts1 sigR)
            (mkSpec := v4MakeHandlerSpec vg pl auxvPtr dqLibc dqAuxv auxPairs)
            (saS11Spec := v4SigactionSetSpec pl dqThr thrByte 11#64 Pacts1 Pacts2)
            (saQ7Spec := v4SigactionQuerySpec 7#64 Pacts2 sigR)
            (saS7Spec := v4SigactionSetSpec pl dqThr thrByte 7#64 Pacts2 Pacts3)
            rfl rfl rfl hx4 hAb0Al
            (Or.inl ⟨rfl, rfl, rfl⟩)
            (by dsimp only [v4Cas8Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl)
            (fun _ => by dsimp only [v4Cas8Spec, mkV4GprSpec, matchGprList]; exact v4Post1_eq fun _ => by simp only [beq_self_eq_true, ↓reduceIte]; exact Entails.rfl)
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            (by dsimp only [v4PollSpec, mkV4GprSpec, matchGprList]; exact pure_sepConj_intro_left ⟨rfl, rfl, hAb24⟩ Entails.rfl)
            (fun _ => by
              dsimp only [v4PollSpec, mkV4GprSpec, matchGprList]
              refine Entails.trans (v4Post1_eq fun _ => Entails.rfl) (pure_sepConj_elim_left fun hRet => ?_)
              refine Entails.trans ?_ (sepExists_intro _ 0#64); exact pure_sepConj_intro_left ⟨hRet, by decide⟩ Entails.rfl)
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            (by dsimp only [v4SignalSpec, mkV4GprSpec, matchGprList]; exact pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl)
            (fun _ => by
              dsimp only [v4SignalSpec, mkV4GprSpec, matchGprList]
              refine Entails.trans (v4Post1_eq fun _ => Entails.rfl) (pure_sepConj_elim_left fun hRet => ?_)
              refine Entails.trans ?_ (sepExists_intro _ 0#64); refine pure_sepConj_intro_left ⟨hRet, by decide⟩ ?_
              rw [sepExists_sepConj_left]; refine sepExists_elim fun newSa => sepConj_mono ?_ Entails.rfl
              refine Entails.trans ?_ (sepExists_intro _ (updateSigActions (fun _ => {}) 13#32 newSa))
              exact pure_sepConj_intro_left ⟨by rw [updateSigActions_preserves_ne _ _ _ _ (by decide)],
                by rw [updateSigActions_preserves_ne _ _ _ _ (by decide)],
                by rw [updateSigActions_preserves_ne _ _ _ _ (by decide)]⟩ Entails.rfl)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
            (by dsimp only [v4SysconfSpec, mkV4GprSpec, matchGprList]; exact pure_sepConj_intro_left rfl Entails.rfl)
            (fun _ => by dsimp only [v4SysconfSpec, mkV4GprSpec, matchGprList]; exact v4Post1_eq fun _ => Entails.rfl)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)))))
            (by dsimp only [v4SigactionQuerySpec, mkV4GprSpec, matchGprList]
                refine pure_sepConj_intro_left ⟨rfl, rfl, hAb0Ne, hAb152⟩ ?_
                refine Entails.trans (Q := ptsTo (ab 0) .full (List.replicate 152 0#8) ∗ ((∃ₛ acts, ⌜Pacts1 acts⌝ ∗ sigActionsOwn acts) ∗ sigR))
                  (by sep_perm) (sepConj_mono (Entails.trans (pure_sepConj_intro_left (by simp) Entails.rfl)
                    (sepExists_intro (fun bs => ⌜bs.length = 152⌝ ∗ ptsTo (ab 0) .full bs) (List.replicate 152 0#8))) ?_)
                rw [sepExists_sepConj_left]; refine sepExists_elim fun acts => ?_
                rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hP1 => sepConj_mono ?_ Entails.rfl
                exact Entails.trans (pure_sepConj_intro_left ⟨hP1, hP1.1⟩ Entails.rfl)
                  (sepExists_intro (fun a => ⌜Pacts1 a ∧ a (BitVec.truncate 32 11#64) = {}⌝ ∗ sigActionsOwn a) acts))
            (hSaQPost 11#64 Pacts1)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
            (by dsimp only [v4MakeHandlerSpec, auxvEnv, mkV4GprSpec, matchGprList, ptsToU8, ptsToU64]
                exact pure_sepConj_intro_left rfl (by sep_perm))
            (fun _ => by
              dsimp only [v4MakeHandlerSpec, auxvEnv, mkV4GprSpec, matchGprList, ptsToU8, ptsToU64]
              refine Entails.trans matchGprList_1_elim (sepExists_elim fun rv => pure_sepConj_elim_left fun hRet =>
                sepExists_elim fun base => pure_sepConj_elim_left fun ⟨hrv, hmin, hpg, hlim⟩ => ?_)
              refine Entails.trans ?_ (sepExists_intro _ rv); refine pure_sepConj_intro_left hRet ?_
              refine Entails.trans (Q := ptsTo (unixGlobalsAddr pl + 4#64) .full [1#8] ∗
                ptsTo (unixGlobalsAddr pl + 88#64) .full (leBytes64 4096#64) ∗ _) (by sep_perm) ?_
              refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (Entails.trans ?_ (sepExists_intro _ base)))
              exact pure_sepConj_intro_left ⟨hrv, hmin, hpg, hlim⟩ (by sep_perm))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩)))))
            (hSaSPre 11#64 Pacts1 Pacts2) (hSaSPost 11#64 Pacts1 Pacts2)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))))
            (fun bsS11 hlen => by
              dsimp only [v4SigactionQuerySpec, mkV4GprSpec, matchGprList]
              refine pure_sepConj_intro_left ⟨rfl, rfl, hAb0Ne, hAb152⟩ ?_
              refine Entails.trans (Q := ptsTo (ab 0) .full bsS11 ∗ ((∃ₛ acts, ⌜Pacts2 acts⌝ ∗ sigActionsOwn acts) ∗ sigR))
                (by sep_perm) (sepConj_mono (Entails.trans (pure_sepConj_intro_left hlen Entails.rfl)
                  (sepExists_intro (fun bs => ⌜bs.length = 152⌝ ∗ ptsTo (ab 0) .full bs) bsS11)) ?_)
              rw [sepExists_sepConj_left]; refine sepExists_elim fun acts => ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hP2 => sepConj_mono ?_ Entails.rfl
              exact Entails.trans (pure_sepConj_intro_left ⟨hP2, hP2.1⟩ Entails.rfl)
                (sepExists_intro (fun a => ⌜Pacts2 a ∧ a (BitVec.truncate 32 7#64) = {}⌝ ∗ sigActionsOwn a) acts))
            (hSaQPost 7#64 Pacts2)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr rfl))⟩)))))
            (hSaSPre 7#64 Pacts2 Pacts3) (hSaSPost 7#64 Pacts2 Pacts3)
            -- BLK 20 continuation via `langStart_wpBlock20_rel`
            (fun mainAltStackPtr actBs hActLen => by
              refine Entails.trans (Q := (∃ₛ base : BitVec 64,
                ⌜mainAltStackPtr = base + 4096#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
                  base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
                auxvEnv ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
                ErrnoOwn ∗ altStackInstalled base auxPairs) ∗ _) (by sep_perm) ?_
              rw [sepExists_sepConj_left]; refine sepExists_elim fun base => ?_
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hPtrEq, hbase_min, hbase_pg, hbase_lim⟩ => ?_
              subst mainAltStackPtr
              have hab0_al8 : (ab 0).toNat % 8 = 0 := by omega
              let threadInfoTail : SepProp :=
                ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗ ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
                ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64
              let envTail : SepProp :=
                ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
                ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
                ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗ auxvEnv ∗ altStackInstalled base auxPairs
              let blk20MainFrame : SepProp := threadInfoTail ∗ ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗ envTail
              let blk20MainPre : SepProp :=
                tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
                ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
                ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
                ErrnoOwn ∗ stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
                (if passSigMask then sigMaskOwn 0#64 ∗ P_main else P_main) ∗
                ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗ envTail
              let blk20MainPost (a : BitVec 8 × List (BitVec 8) × Bool × Nat × Nat) : SepProp :=
                ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
                tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
                ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
                ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
                ErrnoOwn ∗ m.HeapCore a.2.2.2.1 a.2.2.2.2 ∗ stdoutStream a.2.1 ∗
                (if a.2.2.1 then StdoutInstanceReady pl m [] else RWDataAtomInit stdoutGlobalAtom pl) ∗
                (if passSigMask then sigMaskOwn 0#64 ∗ postMainRest a.1 a.2.1 a.2.2.1 else postMainRest a.1 a.2.1 a.2.2.1)
              let blk20CleanupPre (a : BitVec 8 × List (BitVec 8) × Bool × Nat × Nat) : SepProp :=
                onceBodyCore base ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
                ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ altStackInstalled base auxPairs ∗
                m.HeapCore a.2.2.2.1 a.2.2.2.2 ∗ stdoutStream a.2.1 ∗
                (if a.2.2.1 then StdoutInstanceReady pl m [] else RWDataAtomInit stdoutGlobalAtom pl) ∗
                (if passSigMask then sigMaskOwn 0#64 ∗ postMainRest a.1 a.2.1 a.2.2.1 else postMainRest a.1 a.2.1 a.2.2.1)
              let blk20OnceFrame (a : BitVec 8 × List (BitVec 8) × Bool × Nat × Nat) : SepProp :=
                ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
                ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
                (if a.2.2.1 then emp else m.HeapCore a.2.2.2.1 a.2.2.2.2 ∗ stdoutStream a.2.1) ∗
                (if passSigMask then sigMaskOwn 0#64 ∗ postMainRest a.1 a.2.1 a.2.2.1 else postMainRest a.1 a.2.1 a.2.2.1)
              let blk20CleanupPost (a : BitVec 8 × List (BitVec 8) × Bool × Nat × Nat) : SepProp :=
                ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
                ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
                onceBodyPost base a.2.2.1 a.2.2.2.1 a.2.2.2.2 a.2.1
              let blk20PostCleanupFrame (a : BitVec 8 × List (BitVec 8) × Bool × Nat × Nat) : SepProp :=
                ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
                ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
                ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗ auxvEnv ∗
                ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ ErrnoOwn ∗
                sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
                physMem (altStackTotalPgLen auxPairs - 4096) ∗ langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
                ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
                ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
                stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗
                ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗
                ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
                m.HeapCore a.2.2.2.1 a.2.2.2.2 ∗ stdoutStream a.2.1 ∗
                (if passSigMask then sigMaskOwn 0#64 ∗ postMainRest a.1 a.2.1 a.2.2.1 else postMainRest a.1 a.2.1 a.2.2.1)
              let blk20Frame : SepProp :=
                ptsTo (unixGlobalsAddr pl + 4#64) .full [1#8] ∗ ptsTo (unixGlobalsAddr pl + 16#64) .full (leBytes64 1#64) ∗
                ptsTo (unixGlobalsAddr pl + 96#64) .full (leBytes64 1#64) ∗ (∃ₛ acts, ⌜Pacts3 acts⌝ ∗ sigActionsOwn acts) ∗
                MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                (if passSigMask then emp else sigMaskOwn 0#64)
              refine Entails.trans ?_
                (langStart_wpBlock20_rel (α := BitVec 8 × List (BitVec 8) × Bool × Nat × Nat)
                  (envCtx := envCtx) (cfg := { tlsBase := tp }) (ab := ab) (unixBase := unixGlobalsAddr pl)
                  (cleanupAddr := cleanupGlobalAddr pl) (cleanupVtabAddr := cleanupVtableAddr pl)
                  (cleanupPanicLocAddr := pl.atomAddr cleanupPanicLocAtomId)
                  (mainDataPtr := mainDataPtr) (argvVal := argvVal) (vtablePtr := vtablePtr) (argcVal := argcVal)
                  (mainFnAddr := mainFnAddr) (errnoPtr := tp - 0xa4#64) (retCode := fun a => a.1.zeroExtend 32)
                  (dqVt := dqVt) (actBs := actBs) (mainPre := blk20MainPre) (mainFrame := blk20MainFrame)
                  (mainPost := blk20MainPost) (cleanupPre := blk20CleanupPre) (onceFrame := blk20OnceFrame)
                  (cleanupPost := blk20CleanupPost) (errnoPre := tpidrOwn .discarded tp) (errnoPost := tpidrOwn .discarded tp)
                  (casPre := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag)
                  (casPost := ptsTo (unixGlobalsAddr pl + 104#64) .full (leBytes64 (tp - 0xa4#64)) ∗
                    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag)
                  (postCleanupFrame := blk20PostCleanupFrame) (frame := blk20Frame)
                  (mainSpec := v4MainRelSpec mainDataPtr mainPreSep mainPostSep)
                  (onceSpec := fun a => onceV4Spec (ab 0) base a.2.2.1 a.2.2.2.1 a.2.2.2.2 a.2.1)
                  (errnoSpec := v4ErrnoSpec tp) (cas8AcqSpec := v4Cas8Spec pl 104#64 (tp - 0xa4#64) dqLse lseFlag)
                  rfl rfl rfl rfl hpl.cleanup_align hActLen hAbNw ⟨rfl, rfl, rfl⟩
                  (by dsimp only [v4MainRelSpec, mkV4GprSpec, matchGprList, mainPreSep, blk20MainPre,
                        blk20MainFrame, threadInfoTail, envTail, langStartMainArgsEnvPre,
                        langStartMainEnvPre, ptsToU64, langStartThreadInfoGlobals]
                      exact Entails.trans (by sep_perm) (sepConj_mono (pure_sepConj_intro_left rfl Entails.rfl) Entails.rfl))
                  (fun _ => by
                    dsimp only [v4MainRelSpec, mkV4GprSpec, matchGprList, mainPostSep, blk20MainPost]
                    refine Entails.trans matchGprList_1_elim (sepExists_elim fun r => pure_sepConj_elim_left fun hRet =>
                      sepExists_elim fun exitByte => pure_sepConj_elim_left fun hTr =>
                      sepExists_elim fun outBytes => sepExists_elim fun stdoutInit =>
                      sepExists_elim fun endPhys => sepExists_elim fun endSlots => ?_)
                    refine Entails.trans ?_ (sepExists_intro _ r)
                    refine Entails.trans ?_ (sepExists_intro _ (exitByte, outBytes, stdoutInit, endPhys, endSlots))
                    exact pure_sepConj_intro_left ⟨hRet, hTr⟩ Entails.rfl)
                  (fun _ => by
                    dsimp only [blk20MainPost, blk20MainFrame, blk20CleanupPre, onceBodyCore, threadInfoTail,
                      envTail, langStartThreadInfoGlobals, ptsToU64, ptsToU32]; sep_perm)
                  (fun ⟨_, outBytes, stdoutInit, endPhys, endSlots⟩ =>
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨rfl, rfl, ab 0, base, stdoutInit, endPhys, endSlots, outBytes,
                       hab0_al8, hbase_min, hbase_pg, hbase_lim, rfl⟩)))))))
                  (fun ⟨_, _, stdoutInit, _, _⟩ => by
                    dsimp only [onceV4Spec, v4OnceSpec, mkV4GprSpec, matchGprList, onceBodyPre, blk20CleanupPre, blk20OnceFrame]
                    cases stdoutInit with
                    | true =>
                      simp only [↓reduceIte]
                      refine Entails.trans (Q := StdoutInstanceReady pl m [] ∗ _) (by sep_perm)
                        (Entails.trans (sepConj_mono (stdoutReady_to_cleanup pl m []) Entails.rfl) ?_)
                      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ =>
                        Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left (by simp) Entails.rfl) Entails.rfl)
                      dsimp only [ptsToU64, ptsToU32, ptsToU8]; sep_perm
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      refine Entails.trans (Q := RWDataAtomInit stdoutGlobalAtom pl ∗ _) (by sep_perm)
                        (Entails.trans (sepConj_mono (stdoutGlobal_rwInit_split pl) Entails.rfl) ?_)
                      dsimp only; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ =>
                        Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left (by simp) Entails.rfl) Entails.rfl)
                      dsimp only [ptsToU64, ptsToU32, ptsToU8]; sep_perm)
                  (fun _ _ => by
                    dsimp only [onceV4Spec, v4OnceSpec, mkV4GprSpec, matchGprList, blk20CleanupPost, ptsToU64, ptsToU32, ptsToU8]
                    exact Entails.trans matchGprList_0_elim (pure_sepConj_elim_left fun hRet => pure_sepConj_intro_left hRet (by sep_perm)))
                  (fun ⟨_, _, stdoutInit, _, _⟩ => by
                    dsimp only [blk20CleanupPost, blk20OnceFrame, blk20PostCleanupFrame, onceBodyPost, onceBodyCore]
                    cases stdoutInit with
                    | true => simp only [↓reduceIte]; sep_perm
                    | false => simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
                  (by dsimp only [v4ErrnoSpec, mkV4GprSpec, matchGprList]; exact Entails.rfl)
                  (fun _ => by dsimp only [v4ErrnoSpec, mkV4GprSpec, matchGprList]; exact v4Post1_eq fun _ => Entails.rfl)
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))))))
                  (by dsimp only [v4Cas8Spec, mkV4GprSpec, matchGprList]; exact pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ Entails.rfl)
                  (fun _ => by dsimp only [v4Cas8Spec, mkV4GprSpec, matchGprList]; exact v4Post1_eq fun _ => by simp only [beq_self_eq_true, ↓reduceIte]; exact Entails.rfl)
                  (fun ⟨exitByte, outBytes, stdoutInit, endPhys, endSlots⟩ => by
                    dsimp only [topV4Spec, commonGlobals, mkV4GprSpec, matchGprList, langStartUnixPostGlobals,
                      blk20PostCleanupFrame, blk20Frame, ptsToU64, ptsToU8]
                    refine Entails.trans ?_ (sepExists_intro _ exitByte); refine Entails.trans ?_ (sepExists_intro _ outBytes)
                    refine Entails.trans ?_ (sepExists_intro _ stdoutInit); refine Entails.trans ?_ (sepExists_intro _ endPhys)
                    refine Entails.trans ?_ (sepExists_intro _ endSlots); refine Entails.trans ?_ (sepExists_intro _ base)
                    refine pure_sepConj_intro_left ⟨rfl, hbase_min, hbase_pg, hbase_lim⟩ ?_
                    rw [langStartSigActionsPost_def]
                    cases passSigMask with
                    | true => simp only [↓reduceIte]; sep_frame
                    | false => simp only [Bool.false_eq_true, ↓reduceIte]; sep_frame))
              dsimp only [blk20MainPre, blk20Frame, envTail, sigR, ptsToU64, ptsToU8]
              cases passSigMask with
              | true => simp only [↓reduceIte]; sep_perm
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm))
        dsimp only [commonGlobals, auxvEnv, langStartUnixInitGlobals, ptsToU64, ptsToU8]; sep_perm
    · rw [AbiCallOk.def_iff]
      intro rb cap hsp hcap
      rw [← hStackEq] at hcap
      refine Reaches.assert_pure (φ := cap ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame) fun hLe => ?_
      have hLt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt; omega
  refine abiCallOk_conseq_pre hPureTop fun rb => ?_
  dsimp only [targetSpec, langStartInternalRelAtSpec, langStartEntryPreAt]
  refine pure_sepConj_elim_left fun hp =>
    pure_sepConj_intro_left ⟨hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩
      (pure_sepConj_intro_left hp Entails.rfl)

public section

/-- Granularity-parametric relational `std::rt::lang_start_internal` theorem at arbitrary
    `vg : VaGranularity`, unifying `stdoutInit = true` and `stdoutInit = false`. -/
theorem lang_start_internal_rel_at_sym_ok (vg : VaGranularity)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {appCtx : SepProp} [SepPersistent appCtx]
    (m : MallocngIface onExit pl) (deallocStackNeed : Nat)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack : Nat)
    (P_main : SepProp) (postMainRest : BitVec 8 → List (BitVec 8) → Bool → SepProp)
    (hpl : LangStartRelPlacement pl)
    (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hst_code : appCtx ⊢ stdoutCleanupUninitCodeCtx pl)
    (hlse : appCtx ⊢ lseFlagGuard lseFlag)
    (hcode_drop_lw : appCtx ⊢ CodeAtomLoaded dropGlueLineWriterStdoutAtom pl)
    (hcode_flush_buf : appCtx ⊢ CodeAtomLoaded stdoutFlushBufAtom pl)
    (hwrite_full : ∀ (s prev : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") appCtx (muslStdoutWriteSpec .full s prev))
    (hmemmove_full : AbiCallOk onExit (pl.symAddr "memmove") appCtx (memmoveSpec .full [] []))
    (hdealloc : ∀ (ptr : BitVec 64) (physAvail slotsAvail : Nat), ptr ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") appCtx
        (freeBlockBudgetSpec m.Heap m.Block ptr 1024 physAvail slotsAvail deallocStackNeed))
    (hdeps : LangStartMuslDepsAt vg onExit pl appCtx tp auxvPtr
      dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx
      (langStartRelCallbackSpec mainDataPtr mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2
          lseFlag stdinBytes e1 e2 P_main)
        (fun exitByte =>
          ∃ₛ (outBytes : List (BitVec 8)) (stdoutInit : Bool) (endPhys endSlots : Nat),
            ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
            ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
            tpidrOwn .discarded tp ∗
            ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
            ErrnoOwn ∗ m.HeapCore endPhys endSlots ∗ stdoutStream outBytes ∗
            (if stdoutInit then StdoutInstanceReady pl m []
             else RWDataAtomInit stdoutGlobalAtom pl) ∗
            postMainRest exitByte outBytes stdoutInit))) :
    AbiCallOk onExit (pl.symAddr langStartInternalSym) appCtx
      (langStartInternalRelAtSpec vg pl m deallocStackNeed tp auxvPtr mainDataPtr vtablePtr
        mainFnAddr argcVal argvVal dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
        dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
        P_main postMainRest) :=
  lang_start_internal_rel_at_sym_ok_core false vg m deallocStackNeed tp auxvPtr mainDataPtr
    vtablePtr mainFnAddr argcVal argvVal dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
    dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
    P_main postMainRest hpl hcode hst_code hlse hcode_drop_lw hcode_flush_buf
    hwrite_full hmemmove_full hdealloc hdeps hmain

/-- `.gib2`-specialized relational `std::rt::lang_start_internal` theorem. -/
theorem lang_start_internal_rel_gib2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {appCtx : SepProp} [SepPersistent appCtx]
    (m : MallocngIface onExit pl) (deallocStackNeed : Nat)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack : Nat)
    (P_main : SepProp) (postMainRest : BitVec 8 → List (BitVec 8) → Bool → SepProp)
    (hpl : LangStartRelPlacement pl)
    (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hst_code : appCtx ⊢ stdoutCleanupUninitCodeCtx pl)
    (hlse : appCtx ⊢ lseFlagGuard lseFlag)
    (hcode_drop_lw : appCtx ⊢ CodeAtomLoaded dropGlueLineWriterStdoutAtom pl)
    (hcode_flush_buf : appCtx ⊢ CodeAtomLoaded stdoutFlushBufAtom pl)
    (hwrite_full : ∀ (s prev : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") appCtx (muslStdoutWriteSpec .full s prev))
    (hmemmove_full : AbiCallOk onExit (pl.symAddr "memmove") appCtx (memmoveSpec .full [] []))
    (hdealloc : ∀ (ptr : BitVec 64) (physAvail slotsAvail : Nat), ptr ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") appCtx
        (freeBlockBudgetSpec m.Heap m.Block ptr 1024 physAvail slotsAvail deallocStackNeed))
    (hdeps : LangStartMuslDepsAt .gib2 onExit pl appCtx tp auxvPtr
      dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx
      (langStartRelCallbackSpec mainDataPtr mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2
          lseFlag stdinBytes e1 e2 P_main)
        (fun exitByte =>
          ∃ₛ (outBytes : List (BitVec 8)) (stdoutInit : Bool) (endPhys endSlots : Nat),
            ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
            ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
            tpidrOwn .discarded tp ∗
            ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
            ErrnoOwn ∗ m.HeapCore endPhys endSlots ∗ stdoutStream outBytes ∗
            (if stdoutInit then StdoutInstanceReady pl m []
             else RWDataAtomInit stdoutGlobalAtom pl) ∗
            postMainRest exitByte outBytes stdoutInit))) :
    AbiCallOk onExit (pl.symAddr langStartInternalSym) appCtx
      (langStartInternalRelGib2Spec pl m deallocStackNeed tp auxvPtr mainDataPtr vtablePtr
        mainFnAddr argcVal argvVal dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
        dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
        P_main postMainRest) :=
  lang_start_internal_rel_at_sym_ok .gib2 m deallocStackNeed tp auxvPtr mainDataPtr vtablePtr
    mainFnAddr argcVal argvVal dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
    dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
    P_main postMainRest hpl hcode hst_code hlse hcode_drop_lw hcode_flush_buf
    hwrite_full hmemmove_full hdealloc hdeps hmain

/-- Variant of `lang_start_internal_rel_gib2_sym_ok` that threads `sigMaskOwn 0#64` through
    the user `main` callback (so `main` may invoke musl `pthread_key_delete` / `__block_all_sigs`). -/
theorem lang_start_internal_rel_gib2_sigmask_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {appCtx : SepProp} [SepPersistent appCtx]
    (m : MallocngIface onExit pl) (deallocStackNeed : Nat)
    (tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dqPanic dqRoot dqPoison dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (mainStack : Nat)
    (P_main : SepProp) (postMainRest : BitVec 8 → List (BitVec 8) → Bool → SepProp)
    (hpl : LangStartRelPlacement pl)
    (hcode : appCtx ⊢ langStartCodeCtx pl)
    (hst_code : appCtx ⊢ stdoutCleanupUninitCodeCtx pl)
    (hlse : appCtx ⊢ lseFlagGuard lseFlag)
    (hcode_drop_lw : appCtx ⊢ CodeAtomLoaded dropGlueLineWriterStdoutAtom pl)
    (hcode_flush_buf : appCtx ⊢ CodeAtomLoaded stdoutFlushBufAtom pl)
    (hwrite_full : ∀ (s prev : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") appCtx (muslStdoutWriteSpec .full s prev))
    (hmemmove_full : AbiCallOk onExit (pl.symAddr "memmove") appCtx (memmoveSpec .full [] []))
    (hdealloc : ∀ (ptr : BitVec 64) (physAvail slotsAvail : Nat), ptr ≠ 0#64 →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") appCtx
        (freeBlockBudgetSpec m.Heap m.Block ptr 1024 physAvail slotsAvail deallocStackNeed))
    (hdeps : LangStartMuslDepsAt .gib2 onExit pl appCtx tp auxvPtr
      dqThr dqLibc dqAuxv dq1 dq2 thrByte auxPairs stdinBytes e1 e2)
    (hmain : AbiCallOk onExit mainFnAddr appCtx
      (langStartRelCallbackSpec mainDataPtr mainStack
        (langStartMainArgsEnvPre pl tp argcVal argvVal dqLse dqPanic dqLibc dq1 dq2
          lseFlag stdinBytes e1 e2 (sigMaskOwn 0#64 ∗ P_main))
        (fun exitByte =>
          ∃ₛ (outBytes : List (BitVec 8)) (stdoutInit : Bool) (endPhys endSlots : Nat),
            ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
            ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
            tpidrOwn .discarded tp ∗
            ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
            ErrnoOwn ∗ m.HeapCore endPhys endSlots ∗ stdoutStream outBytes ∗
            (if stdoutInit then StdoutInstanceReady pl m []
             else RWDataAtomInit stdoutGlobalAtom pl) ∗
            (sigMaskOwn 0#64 ∗ postMainRest exitByte outBytes stdoutInit)))) :
    AbiCallOk onExit (pl.symAddr langStartInternalSym) appCtx
      (langStartInternalRelGib2Spec pl m deallocStackNeed tp auxvPtr mainDataPtr vtablePtr
        mainFnAddr argcVal argvVal dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
        dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
        P_main postMainRest) :=
  lang_start_internal_rel_at_sym_ok_core true .gib2 m deallocStackNeed tp auxvPtr mainDataPtr
    vtablePtr mainFnAddr argcVal argvVal dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab
    dqPanic dqRoot dqPoison dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 mainStack
    P_main postMainRest hpl hcode hst_code hlse hcode_drop_lw hcode_flush_buf
    hwrite_full hmemmove_full hdealloc hdeps hmain

end -- public section

end VerifiedLibraries.RustStd.Gib2Bridge
