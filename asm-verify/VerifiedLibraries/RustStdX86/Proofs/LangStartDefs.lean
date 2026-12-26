/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec

/-!
# Verified `std::rt::lang_start_internal` (`RustStdX86.Proofs.LangStart`)

Placement-generic `FnSpecAt` proof for `std::rt::lang_start_internal`
(`rNvNtCsiaXzZB6mOEP_3std2rt19lang_start_internalAtom`, 1,449 bytes) on `x86_64-unknown-linux-musl`.

Parameterized over:
- Abstract `FnSpecAt` contracts for the runtime callees (`poll`, `signal`, `sysconf`,
  `sigaction`, `make_handler`, `Once::call`, `__errno_location`, and the user's `main`
  closure at `[mainVtable + 0x28]`), and
- An explicit `TlsGdSliceSpec` hypothesis for the 16-byte TLSGD-to-LE static relaxation
  at `[0x23..0x33)` (`std::thread::current::id::ID`), which can be discharged directly
  from the linker's static TLSGD relaxation theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. Public Atom Aliases, TLSGD Hypothesis, & Runtime Dependency Bundle -/

/-- Code atom for `std::rt::lang_start_internal` (1,449 bytes). -/
public abbrev langStartInternalAtom : CodeAtom :=
  rNvNtCsiaXzZB6mOEP_3std2rt19lang_start_internalAtom

/-- Read-only 16-byte constant `{fd=1,0,0; fd=2,0,0}` used to initialize `pollfd[1..2]`. -/
public abbrev langStartPollConstAtom : ObjDataAtom := std_cst16_offf0Atom

/-- Read-only 16-byte `.pc32` jump table for `sigpipe ∈ 0..3` dispatch in `lang_start_internal`. -/
public abbrev langStartSigpipeJtblAtom : ObjDataAtom :=
  std_rNvNtCsiaXzZB6mOEP_3std2rt19lang_start_internalAtom

/-- Global `AtomId`s touched by `std::rt::lang_start_internal`. -/
public abbrev lsCounterAtomId : AtomId :=
  rNvNvMNtNtCsiaXzZB6mOEP_3std6thread2idNtB4_8ThreadId3new7COUNTERAtomId
public abbrev lsMainTidAtomId : AtomId :=
  rNvNtNtCsiaXzZB6mOEP_3std6thread11main_thread4MAIN_0AtomId
public abbrev lsPageSizeAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp9PAGE_SIZE_0AtomId
public abbrev lsNeedAltstackAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp13NEED_ALTSTACK_0AtomId
public abbrev lsMainAltstackAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp13MAIN_ALTSTACK_0AtomId
public abbrev lsMakeHandlerAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtomId
public abbrev lsSignalHandlerAtomId : AtomId :=
  rNvNtNtNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14stack_overflow3imp14signal_handlerAtomId
public abbrev lsArgcAtomId : AtomId :=
  rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys4args4unix3imp4ARGC_0AtomId
public abbrev lsArgvAtomId : AtomId :=
  rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys4args4unix3imp4ARGV_0AtomId
public abbrev lsCleanupAtomId : AtomId :=
  rNvNvNtCsiaXzZB6mOEP_3std2rt7cleanup7CLEANUPAtomId
public abbrev lsExitingTidAtomId : AtomId :=
  rNvNvNtNtCsiaXzZB6mOEP_3std3sys4exit18unique_thread_exit17EXITING_THREAD_IDAtomId
public abbrev lsCleanupFnAnonAtomId : AtomId :=
  lanon_0563f8ce440dee261f897387ebbb08db_10AtomId
public abbrev lsCleanupLocAnonAtomId : AtomId :=
  lanon_0563f8ce440dee261f897387ebbb08db_343AtomId

/-- Symbol name for `std::sys::sync::once::futex::Once::call`. -/
public abbrev lsOnceCallSym : String :=
  "_RNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4call"

/-- Abstract contract for the 16-byte TLSGD-to-LE static relaxation slice at
    `[base + 0x23 .. base + 0x33)` computing `rax := &std::thread::current::id::ID`
    while preserving callee-saved registers, `rsp`, `rflags.df = false`, and `tlsInv`. -/
public structure TlsGdSliceSpec (runCfg : RunCfg) (pl : LinkPlacement)
    (ctx : X86.SepProp) (tls : Option (BitVec 64)) (tlsInv : X86.SepProp)
    (tlsIdSlotAddr : BitVec 64) : Prop where
  step :
    ∀ (rb : X86Regs),
      rb.rflags.df = false →
      X86.Reaches runCfg (pl.atomAddr langStartInternalAtom.id + 0x23#64)
        (ctx ∗ tlsRes tls ∗ tlsInv ∗ X86.regsOwn rb)
        (fun pc' =>
          ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x33#64⌝ ∗
          ∃ₛ rb' : X86Regs,
            ⌜rb'.readReg64 .rax = tlsIdSlotAddr ∧
             rb'.rflags.df = false ∧
             (∀ reg : Reg64,
                reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
                rb'.readReg64 reg = rb.readReg64 reg)⌝ ∗
            tlsInv ∗ X86.regsOwn rb')

/-- `FnSpec` for the user's `main` closure invoked via `call QWORD [mainVtable + 0x28]` with
    `rdi = mainData`, returning `exitCode32` in `eax`. -/
@[expose] public def langStartMainFnSpec (mainData : BitVec 64) (exitCode32 : BitVec 32)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = mainData⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] => ⌜r0.truncate 32 = exitCode32⌝ ∗ Q
        | _ => ⌜False⌝ }

/-- `FnSpec` for `poll(fds, 3, 0)` succeeding with `ret32 ≠ -1` and leaving all three
    `pollfd[i].revents` free of `POLLNVAL` (`0x20`). -/
@[expose] public def lsPollFnSpec (fdsAddr : BitVec 64) (pollRet32 : BitVec 32)
    (b0 b1 b2 : BitVec 8) (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
          ⌜a0 = fdsAddr ∧ a1 = 3#64 ∧ a2 = 0#64⌝ ∗
          X86.ptsToU64 fdsAddr .full 0#64 ∗
          X86.ptsTo (fdsAddr + 8#64) .full langStartPollConstAtom.bytes ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
          ⌜r0.truncate 32 = pollRet32 ∧ pollRet32 ≠ 0xffffffff#32 ∧
           (b0 &&& 0x20#8) = 0#8 ∧ (b1 &&& 0x20#8) = 0#8 ∧ (b2 &&& 0x20#8) = 0#8⌝ ∗
          X86.ptsTo fdsAddr .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, b0, 0#8] ∗
          X86.ptsTo (fdsAddr + 8#64) .full [1#8, 0#8, 0#8, 0#8, 0#8, 0#8, b1, 0#8] ∗
          X86.ptsTo (fdsAddr + 16#64) .full [2#8, 0#8, 0#8, 0#8, 0#8, 0#8, b2, 0#8] ∗ Q
        | _ => ⌜False⌝ }

/-- `FnSpec` for `signal(13, 1)` (`SIGPIPE`, `SIG_IGN`) returning `ret ≠ -1`. -/
@[expose] public def lsSignalFnSpec (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ => ⌜a0 = 0xd#64 ∧ a1 = 1#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] => ⌜r0 ≠ 0xffffffffffffffff#64⌝ ∗ Q
        | _ => ⌜False⌝ }

/-- `FnSpec` for `sysconf(0x1e)` (`_SC_PAGESIZE`) returning `pageSize`. -/
@[expose] public def lsSysconfFnSpec (pageSize : BitVec 64) (P Q : X86.SepProp) (stackNeed : Nat)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = 0x1e#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 pageSize]⌝ ∗ Q }

/-- `FnSpec` for `sigaction(signum, NULL, oldBuf)` querying the previous handler into `oldBuf`. -/
@[expose] public def lsSigactionQueryFnSpec (signum oldBuf oldHandler : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
          ⌜a0 = signum ∧ a1 = 0#64 ∧ a2 = oldBuf ∧ oldBuf ≠ 0#64⌝ ∗
          X86.ptsToUninit oldBuf 152 ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 oldBuf .full oldHandler ∗
        X86.ptsToUninit (oldBuf + 8#64) 128 ∗
        X86.ptsToUninit (oldBuf + 136#64) 4 ∗
        X86.ptsToUninit (oldBuf + 140#64) 12 ∗ Q }

/-- `FnSpec` for `sigaction(signum, actBuf, NULL)` installing a handler from `actBuf`. -/
@[expose] public def lsSigactionInstallFnSpec (signum actBuf handlerAddr : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: _ =>
          ⌜a0 = signum ∧ a1 = actBuf ∧ a2 = 0#64 ∧ actBuf ≠ 0#64⌝ ∗
          X86.ptsToU64 actBuf .full handlerAddr ∗
          X86.ptsToUninit (actBuf + 8#64) 128 ∗
          X86.ptsToU32 (actBuf + 136#64) .full 0x8000004#32 ∗
          X86.ptsToUninit (actBuf + 140#64) 12 ∗ P
        | _ => ⌜False⌝
      post := fun _ _ => X86.ptsToUninit actBuf 152 ∗ Q }

/-- `FnSpec` for `stack_overflow::imp::make_handler(true)` returning an existentially
    quantified `altstackPtr` inside `post`. -/
@[expose] public def lsMakeHandlerFnSpec (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = 1#64⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ altstackPtr : BitVec 64, ⌜rets = [.int .w64 altstackPtr]⌝ ∗ Q altstackPtr }

/-- `FnSpec` for `Once::call(&CLEANUP, false, argPtr, &anon_10, &anon_343)`. -/
@[expose] public def lsOnceCallFnSpec (pl : LinkPlacement) (argPtr flagPtr : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: .int .w64 a3 :: .int .w64 a4 :: _ =>
          ⌜a0 = pl.atomAddr lsCleanupAtomId ∧ a1 = 0#64 ∧ a2 = argPtr ∧
           a3 = pl.atomAddr lsCleanupFnAnonAtomId ∧ a4 = pl.atomAddr lsCleanupLocAnonAtomId⌝ ∗
          X86.ptsToU64 argPtr .full flagPtr ∗ X86.ptsTo flagPtr .full [1#8] ∗ P
        | _ => ⌜False⌝
      post := fun _ _ => X86.ptsToUninit argPtr 8 ∗ X86.ptsToUninit flagPtr 1 ∗ Q }

/-- `FnSpec` for `__errno_location()` returning `errnoAddr`. -/
@[expose] public def lsErrnoLocFnSpec (errnoAddr : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun _ => P
      post := fun _ rets => ⌜rets = [.int .w64 errnoAddr]⌝ ∗ Q }

/-- Initial writable runtime globals owned by `std::rt::lang_start_internal`. -/
@[expose] public def lsGlobalsPre (pl : LinkPlacement)
    (tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 : BitVec 64)
    (needAlt0 : BitVec 8) (mainAlt0 argc0 argv0 : BitVec 64)
    (cleanup0 : BitVec 32) : X86.SepProp :=
  X86.ptsToU64 tlsIdSlotAddr .full tid0 ∗
  X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full counter0 ∗
  X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full mainTid0 ∗
  X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize0 ∗
  X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAlt0] ∗
  X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAlt0 ∗
  X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc0 ∗
  X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv0 ∗
  X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
  X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64

/-- Final writable runtime globals after `std::rt::lang_start_internal` returns. -/
@[expose] public def lsGlobalsPost (pl : LinkPlacement)
    (tlsIdSlotAddr tidFin counterFin pageSize : BitVec 64)
    (needAltFin : BitVec 8) (mainAltFin argc argv : BitVec 64)
    (cleanupFin : BitVec 32) (errnoAddr : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
  X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full counterFin ∗
  X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full tidFin ∗
  X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
  X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltFin] ∗
  X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltFin ∗
  X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc ∗
  X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv ∗
  X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanupFin ∗
  X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full errnoAddr

/-- Runtime resources shared with `main` and `rt::cleanup` during Stage 5 of
    `lang_start_internal` (preserved across Stage 5). -/
@[expose] public def lsStage5Shared (pl : LinkPlacement) (tlsInv : X86.SepProp)
    (tlsIdSlotAddr tidFin pageSize mainAltFin : BitVec 64) : X86.SepProp :=
  tlsInv ∗
  X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
  X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗
  X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltFin

/-- `ARGC`/`ARGV` runtime global slots populated by `lang_start_internal` before calling `main`
    and preserved across `main` (needed by binaries invoking `std::env::args_os()`). -/
@[expose] public def lsStage5Args (pl : LinkPlacement) (argc argv : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc ∗
  X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv

/-- Parameterized placement, GOT, ROData, TLSGD, and callee contract bundle for
    `std::rt::lang_start_internal` (with `sigpipe = 0#64` = `SIG_IGN`). -/
public structure LangStartDeps (runCfg : RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    (tls : Option (BitVec 64)) (tlsInv : X86.SepProp)
    (mainData mainVtable mainFnPtr : BitVec 64) (qVtable : Dfrac)
    (argc argv : BitVec 64) (exitCode32 : BitVec 32)
    (tlsIdSlotAddr tid0 counter0 pageSize : BitVec 64)
    (needAlt0 : BitVec 8) (mainAlt0 : BitVec 64)
    (oldSegv oldBus : BitVec 64) (cleanup0 cleanupFin : BitVec 32)
    (errnoAddr : BitVec 64)
    (P0 P1 P2 P3 P4 : X86.SepProp)
    (P4Post P5Pre P5 P6 P7 P8 Q : BitVec 64 → X86.SepProp)
    (calleeStackNeed : Nat) : Prop where
  hAddr : pl.symAddr langStartInternalSym = pl.atomAddr langStartInternalAtom.id
  hCode : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl
  hRoPoll : ctx ⊢ RODataAtomLoaded langStartPollConstAtom pl
  hRoJtbl : ctx ⊢ RODataAtomLoaded langStartSigpipeJtblAtom pl
  hGotPoll : ctx ⊢ GotSlotFrozen pl (.sym "poll" false)
  hGotErrno : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false)
  hGotSignal : ctx ⊢ GotSlotFrozen pl (.sym "signal" false)
  hGotSysconf : ctx ⊢ GotSlotFrozen pl (.sym "sysconf" false)
  hGotSigaction : ctx ⊢ GotSlotFrozen pl (.sym "sigaction" false)
  hGotOnceCall : ctx ⊢ GotSlotFrozen pl (.sym lsOnceCallSym false)
  hDefPoll : pl.isUndefWeakTarget (.sym "poll" false) = false
  hDefErrno : pl.isUndefWeakTarget (.sym "__errno_location" false) = false
  hDefSignal : pl.isUndefWeakTarget (.sym "signal" false) = false
  hDefSysconf : pl.isUndefWeakTarget (.sym "sysconf" false) = false
  hDefSigaction : pl.isUndefWeakTarget (.sym "sigaction" false) = false
  hDefOnceCall : pl.isUndefWeakTarget (.sym lsOnceCallSym false) = false
  hNoExt : ∀ pc, runCfg.prog.externAt? pc = none
  hCounterNe : tid0 = 0#64 → counter0 ≠ 0xffffffffffffffff#64
  hTlsGd : TlsGdSliceSpec runCfg pl ctx tls tlsInv tlsIdSlotAddr
  hPoll :
    ∀ (fdsAddr : BitVec 64), ∃ pollRet32 b0 b1 b2,
      FnSpecAt runCfg (pl.symAddr "poll") ctx
        (lsPollFnSpec fdsAddr pollRet32 b0 b1 b2 P0 P1 calleeStackNeed tls)
  hSignal :
    FnSpecAt runCfg (pl.symAddr "signal") ctx
      (lsSignalFnSpec P1 P2 calleeStackNeed tls)
  hSysconf :
    FnSpecAt runCfg (pl.symAddr "sysconf") ctx
      (lsSysconfFnSpec pageSize P2 P3 calleeStackNeed tls)
  hSigactionSegvQuery :
    ∀ (buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionQueryFnSpec 0xb#64 buf oldSegv P3 P4 calleeStackNeed tls)
  hMakeHandlerSegv :
    oldSegv = 0#64 → needAlt0 = 0#8 →
    FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
      (lsMakeHandlerFnSpec
        (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4)
        (fun altstackPtr =>
         X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4Post altstackPtr)
        calleeStackNeed tls)
  hNoMakeHandlerSegv :
    ¬ (oldSegv = 0#64 ∧ needAlt0 = 0#8) → P4 ⊢ P4Post mainAlt0
  hSigactionSegvInstall :
    oldSegv = 0#64 →
    ∀ (mainAlt1 buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionInstallFnSpec 0xb#64 buf (pl.atomAddr lsSignalHandlerAtomId)
          (P4Post mainAlt1) (P4Post mainAlt1) calleeStackNeed tls)
  hSigactionBusQuery :
    ∀ (mainAlt1 buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionQueryFnSpec 0x7#64 buf oldBus (P4Post mainAlt1) (P5Pre mainAlt1) calleeStackNeed tls)
  hMakeHandlerBus :
    oldBus = 0#64 → oldSegv ≠ 0#64 → needAlt0 = 0#8 →
    FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
      (lsMakeHandlerFnSpec
        (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5Pre mainAlt0)
        (fun altstackPtr =>
         X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5 altstackPtr)
        calleeStackNeed tls)
  hNoMakeHandlerBus :
    ∀ (mainAlt1 : BitVec 64), ¬ (oldBus = 0#64 ∧ oldSegv ≠ 0#64 ∧ needAlt0 = 0#8) →
    P5Pre mainAlt1 ⊢ P5 mainAlt1
  hSigactionBusInstall :
    oldBus = 0#64 →
    ∀ (mainAltFin buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionInstallFnSpec 0x7#64 buf (pl.atomAddr lsSignalHandlerAtomId)
          (P5 mainAltFin) (P5 mainAltFin) calleeStackNeed tls)
  hMain :
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    ∀ (mainAltFin : BitVec 64),
      FnSpecAt runCfg mainFnPtr ctx
        (langStartMainFnSpec mainData exitCode32
          (lsStage5Shared pl tlsInv tlsIdSlotAddr tidFin pageSize mainAltFin ∗ P5 mainAltFin)
          (lsStage5Shared pl tlsInv tlsIdSlotAddr tidFin pageSize mainAltFin ∗ P6 mainAltFin)
          calleeStackNeed tls)
  hOnceCall :
    cleanup0 ≠ 0#32 →
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    ∀ (mainAltFin argPtr flagPtr : BitVec 64),
      FnSpecAt runCfg (pl.symAddr lsOnceCallSym) ctx
        (lsOnceCallFnSpec pl argPtr flagPtr
          (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
           lsStage5Shared pl tlsInv tlsIdSlotAddr tidFin pageSize mainAltFin ∗ P6 mainAltFin)
          (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanupFin ∗
           lsStage5Shared pl tlsInv tlsIdSlotAddr tidFin pageSize mainAltFin ∗ P7 mainAltFin)
          calleeStackNeed tls)
  hCleanupZero : cleanup0 = 0#32 → cleanupFin = 0#32 ∧ ∀ (mainAltFin : BitVec 64), P6 mainAltFin ⊢ P7 mainAltFin
  hErrnoLoc :
    ∀ (mainAltFin : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
        (lsErrnoLocFnSpec errnoAddr (P7 mainAltFin) (P8 mainAltFin) calleeStackNeed tls)
  hPostEq : ∀ (mainAltFin : BitVec 64), P8 mainAltFin ⊢ Q mainAltFin

/-- Parameterized placement, GOT, ROData, TLSGD, and callee contract bundle for
    `std::rt::lang_start_internal` (`sigpipe = 0#64` = `SIG_IGN`) exposing `lsStage5Args`
    (`ARGC`/`ARGV`) to `hMain` across Stage 5. -/
public structure LangStartWithArgsDeps (runCfg : RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    (tls : Option (BitVec 64)) (tlsInv : X86.SepProp)
    (mainData mainVtable mainFnPtr : BitVec 64) (qVtable : Dfrac)
    (argc argv : BitVec 64) (exitCode32 : BitVec 32)
    (tlsIdSlotAddr tid0 counter0 pageSize : BitVec 64)
    (needAlt0 : BitVec 8) (mainAlt0 : BitVec 64)
    (oldSegv oldBus : BitVec 64) (cleanup0 cleanupFin : BitVec 32)
    (errnoAddr : BitVec 64)
    (P0 P1 P2 P3 P4 : X86.SepProp)
    (P4Post P5Pre P5 P6 P7 P8 Q : BitVec 64 → X86.SepProp)
    (calleeStackNeed : Nat) : Prop where
  hAddr : pl.symAddr langStartInternalSym = pl.atomAddr langStartInternalAtom.id
  hCode : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl
  hRoPoll : ctx ⊢ RODataAtomLoaded langStartPollConstAtom pl
  hRoJtbl : ctx ⊢ RODataAtomLoaded langStartSigpipeJtblAtom pl
  hGotPoll : ctx ⊢ GotSlotFrozen pl (.sym "poll" false)
  hGotErrno : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false)
  hGotSignal : ctx ⊢ GotSlotFrozen pl (.sym "signal" false)
  hGotSysconf : ctx ⊢ GotSlotFrozen pl (.sym "sysconf" false)
  hGotSigaction : ctx ⊢ GotSlotFrozen pl (.sym "sigaction" false)
  hGotOnceCall : ctx ⊢ GotSlotFrozen pl (.sym lsOnceCallSym false)
  hDefPoll : pl.isUndefWeakTarget (.sym "poll" false) = false
  hDefErrno : pl.isUndefWeakTarget (.sym "__errno_location" false) = false
  hDefSignal : pl.isUndefWeakTarget (.sym "signal" false) = false
  hDefSysconf : pl.isUndefWeakTarget (.sym "sysconf" false) = false
  hDefSigaction : pl.isUndefWeakTarget (.sym "sigaction" false) = false
  hDefOnceCall : pl.isUndefWeakTarget (.sym lsOnceCallSym false) = false
  hNoExt : ∀ pc, runCfg.prog.externAt? pc = none
  hCounterNe : tid0 = 0#64 → counter0 ≠ 0xffffffffffffffff#64
  hTlsGd : TlsGdSliceSpec runCfg pl ctx tls tlsInv tlsIdSlotAddr
  hPoll :
    ∀ (fdsAddr : BitVec 64), ∃ pollRet32 b0 b1 b2,
      FnSpecAt runCfg (pl.symAddr "poll") ctx
        (lsPollFnSpec fdsAddr pollRet32 b0 b1 b2 P0 P1 calleeStackNeed tls)
  hSignal :
    FnSpecAt runCfg (pl.symAddr "signal") ctx
      (lsSignalFnSpec P1 P2 calleeStackNeed tls)
  hSysconf :
    FnSpecAt runCfg (pl.symAddr "sysconf") ctx
      (lsSysconfFnSpec pageSize P2 P3 calleeStackNeed tls)
  hSigactionSegvQuery :
    ∀ (buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionQueryFnSpec 0xb#64 buf oldSegv P3 P4 calleeStackNeed tls)
  hMakeHandlerSegv :
    oldSegv = 0#64 → needAlt0 = 0#8 →
    FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
      (lsMakeHandlerFnSpec
        (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4)
        (fun altstackPtr =>
         X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P4Post altstackPtr)
        calleeStackNeed tls)
  hNoMakeHandlerSegv :
    ¬ (oldSegv = 0#64 ∧ needAlt0 = 0#8) → P4 ⊢ P4Post mainAlt0
  hSigactionSegvInstall :
    oldSegv = 0#64 →
    ∀ (mainAlt1 buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionInstallFnSpec 0xb#64 buf (pl.atomAddr lsSignalHandlerAtomId)
          (P4Post mainAlt1) (P4Post mainAlt1) calleeStackNeed tls)
  hSigactionBusQuery :
    ∀ (mainAlt1 buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionQueryFnSpec 0x7#64 buf oldBus (P4Post mainAlt1) (P5Pre mainAlt1) calleeStackNeed tls)
  hMakeHandlerBus :
    oldBus = 0#64 → oldSegv ≠ 0#64 → needAlt0 = 0#8 →
    FnSpecAt runCfg (pl.atomAddr lsMakeHandlerAtomId) ctx
      (lsMakeHandlerFnSpec
        (X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5Pre mainAlt0)
        (fun altstackPtr =>
         X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [1#8] ∗
         X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize ∗ P5 altstackPtr)
        calleeStackNeed tls)
  hNoMakeHandlerBus :
    ∀ (mainAlt1 : BitVec 64), ¬ (oldBus = 0#64 ∧ oldSegv ≠ 0#64 ∧ needAlt0 = 0#8) →
    P5Pre mainAlt1 ⊢ P5 mainAlt1
  hSigactionBusInstall :
    oldBus = 0#64 →
    ∀ (mainAltFin buf : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "sigaction") ctx
        (lsSigactionInstallFnSpec 0x7#64 buf (pl.atomAddr lsSignalHandlerAtomId)
          (P5 mainAltFin) (P5 mainAltFin) calleeStackNeed tls)
  hMain :
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    ∀ (mainAltFin : BitVec 64),
      FnSpecAt runCfg mainFnPtr ctx
        (langStartMainFnSpec mainData exitCode32
          (lsStage5Shared pl tlsInv tlsIdSlotAddr tidFin pageSize mainAltFin ∗
           lsStage5Args pl argc argv ∗ P5 mainAltFin)
          (lsStage5Shared pl tlsInv tlsIdSlotAddr tidFin pageSize mainAltFin ∗
           lsStage5Args pl argc argv ∗ P6 mainAltFin)
          calleeStackNeed tls)
  hOnceCall :
    cleanup0 ≠ 0#32 →
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    ∀ (mainAltFin argPtr flagPtr : BitVec 64),
      FnSpecAt runCfg (pl.symAddr lsOnceCallSym) ctx
        (lsOnceCallFnSpec pl argPtr flagPtr
          (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
           lsStage5Shared pl tlsInv tlsIdSlotAddr tidFin pageSize mainAltFin ∗ P6 mainAltFin)
          (X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanupFin ∗
           lsStage5Shared pl tlsInv tlsIdSlotAddr tidFin pageSize mainAltFin ∗ P7 mainAltFin)
          calleeStackNeed tls)
  hCleanupZero : cleanup0 = 0#32 → cleanupFin = 0#32 ∧ ∀ (mainAltFin : BitVec 64), P6 mainAltFin ⊢ P7 mainAltFin
  hErrnoLoc :
    ∀ (mainAltFin : BitVec 64),
      FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
        (lsErrnoLocFnSpec errnoAddr (P7 mainAltFin) (P8 mainAltFin) calleeStackNeed tls)
  hPostEq : ∀ (mainAltFin : BitVec 64), P8 mainAltFin ⊢ Q mainAltFin


/-- TLS-parameterized `FnSpec` for `std::rt::lang_start_internal` (definitionally equal to
    `Spec.langStartInternalFnSpec` when `tls = none`). -/
@[expose] public def langStartInternalFnSpecTls
    (mainData mainVtable argc argv sigpipe exitCode : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: .int .w64 a3 :: .int .w64 a4 :: _ =>
          ⌜a0 = mainData ∧ a1 = mainVtable ∧ a2 = argc ∧ a3 = argv ∧ a4 = sigpipe⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 exitCode]⌝ ∗ Q }


end VerifiedLibraries.RustStdX86
