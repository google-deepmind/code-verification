/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.LinkIo
public import CaseStudies.Hashbrown.Proofs.X86.Main
public import VerifiedLibraries.MuslRustX86.Proofs.Syscall
public import VerifiedLibraries.MuslRustX86.Proofs.Sigaction
public import VerifiedLibraries.MuslRustX86.Proofs.Signals
public import VerifiedLibraries.MuslRustX86.Proofs.IoOracles
public import VerifiedLibraries.RustStdX86.Proofs.MakeHandler

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.Turnkey
import VerifiedLibraries.MuslRustX86.Proofs.SysconfStdio
import VerifiedLibraries.MuslRustX86.Proofs.RustIoGlue
import VerifiedLibraries.MuslRustX86.Proofs.RustCrtGlue
import VerifiedLibraries.RustStdX86.Proofs.LangStart
import VerifiedLibraries.RustStdX86.Proofs.DropHandler
import VerifiedLibraries.RustStdX86.Proofs.LangStartDeps

/-!
# Whole-Binary x86-64 `main` / `std::rt::lang_start_internal` Linking (`CaseStudies.Hashbrown.Proofs.X86.LinkCrt`)

Composes `CaseStudies.Hashbrown.X86.main_fnSpecAt`, `VerifiedLibraries.RustStdX86.lang_start_internal_end_to_end_fnSpecAt`,
`MakeHandler.makeHandler_install_fnSpecAt`, `DropHandler.dropHandler_fnSpecAt`,
`VerifiedLibraries.MuslRustX86` CRT syscall wrappers (`RustCrtGlue`),
`CaseStudies.Hashbrown.X86.hashbrownCli_closure_fnSpecAt`, and
`CaseStudies.Hashbrown.X86.hashbrownCli_warm_drop_glue_fnSpecAt` to deliver a turnkey
`FnSpecAt` contract for C `main` over `hashbrown_cli_x86_64.elf`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac Qp VaGranularity)
open AsmCore AsmCore.Process _root_.X86 _root_.X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open CaseStudies.Hashbrown
open VerifiedLibraries.MuslRustX86 (MuslRustX86PollSyscallPlacement MuslRustX86SigactionPlacement
  MuslRustX86VmPlacement MuslSigactionGlobals pollSyscallCodeBundle sysvSignalCodeBundle
  sigactionCodeBundle sysconfCodeBundle sigaltstackCodeBundle vmCodeBundle
  getauxvalAtom getauxvalAtomId errno_locationAtom errno_locationAtomId
  sigaltstackAtomId syscall_retAtomId sysv_signalAtomId sigactionAtomId sysconfAtomId
  mmapAtomId mremapAtomId memcpyAtomId unlockAtomId
  LibcPostInitCtx AuxvMem TlsSelfPtr auxvLookup)
open VerifiedLibraries.MallocngX86 (MallocngX86Placement MallocngX86CoreLinkHyps
  MallocngX86CoreLoadedAtoms MallocngX86RodataLoadedAtoms MallocngX86CoreTurnkeyCtx
  MallocngX86LibcAuxvCtx PoolInitHeap PoolInitHeapCore PoolModeHeap PoolModeHeapCore
  malloc_contextAtomId malloc_lockAtomId X86_MAX_HEAP_PHYS_INIT
  mkPoolMallocngX86Iface mkPoolMallocngX86Iface_Ctx mkPoolMallocngX86Iface_init_heapCore0
  PoolInitHeap_eq_errno_sep PoolModeHeap_eq_errno_sep)
open VerifiedLibraries.RustStdX86 (langStartInternalSym langStartInternalAtom
  langStartPollConstAtom langStartSigpipeJtblAtom
  onceCallAtom onceCallJumpTableAtom rtCleanupVtableAtom rtCleanupClosureAtom
  dropHandlerAtom onceLockInitCleanupAtom stdoutCleanupInitClosureAtom stdoutCleanupVtableAtom
  dropGlueLineWriterStdoutAtom dropGlueLineWriterStdoutFnSpec
  lsOnceCallSym lsMakeHandlerAtomId lsSignalHandlerAtomId lsNeedAltstackAtomId
  lsPageSizeAtomId lsMainAltstackAtomId
  optionUnwrapFailedSym globalPanicCountSym threadCurrentIdSym
  MakeHandlerGotCtx lsGlobalsPre lsGlobalsPost lsStage5Shared
  rtCleanupStdoutPre rtCleanupStdoutPost dropHandlerGlobals
  stdoutGlobalAddr outputCaptureUsedAddr stdoutBufMem
  lang_start_internal_end_to_end_fnSpecAt makeHandler_install_fnSpecAt)
open scoped _root_.X86.SepNotation

private theorem reaches_exists_sep_elim_crt {cfg : X86.RunCfg} {pc : BitVec 64} {α : Type}
    {P : α → X86.SepProp} {R : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : ∀ x : α, X86.Reaches cfg pc (P x ∗ R) Q) :
    X86.Reaches cfg pc ((∃ₛ x : α, P x) ∗ R) Q := by
  rw [X86.sepExists_sepConj_left]
  exact X86.reaches_exists_elim h

private theorem sepExists_sep_elim_crt {α : Type} {P : α → X86.SepProp} {R Q : X86.SepProp}
    (h : ∀ x : α, (P x ∗ R) ⊢ Q) :
    ((∃ₛ x : α, P x) ∗ R) ⊢ Q := by
  rw [X86.sepExists_sepConj_left]
  exact X86.sepExists_elim h

private theorem pers_sepConj_intro {C P Q : X86.SepProp} [X86.SepPersistent C]
    (h1 : C ⊢ P) (h2 : C ⊢ Q) : C ⊢ P ∗ Q :=
  X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup C)) (X86.sepConj_mono h1 h2)

private theorem errnoOwn_musl_eq_mallocng (tp : BitVec 64) :
    VerifiedLibraries.MuslRustX86.ErrnoOwn tp = VerifiedLibraries.MallocngX86.ErrnoOwn tp := by
  unfold VerifiedLibraries.MuslRustX86.ErrnoOwn VerifiedLibraries.MallocngX86.ErrnoOwn
    VerifiedLibraries.MuslRustX86.TlsSelfPtr VerifiedLibraries.MallocngX86.TlsSelfPtr
    VerifiedLibraries.MuslRustX86.ErrnoSlot VerifiedLibraries.MallocngX86.ErrnoSlot
  rfl

private theorem ptsToU64_split_half_crt (addr val : BitVec 64) :
    X86.ptsToU64 addr .full val =
      (X86.ptsToU64 addr (.own Qp.half) val ∗ X86.ptsToU64 addr (.own Qp.half) val) := by
  change X86.ptsTo addr (.own Qp.full) (AsmCore.leBytes64 val) = _
  rw [Qp.full_eq_half_add_half]
  exact X86.ptsTo_frac_add addr Qp.half Qp.half (AsmCore.leBytes64 val)

private theorem physMemOwn_split_le {a b : Nat} (h : a ≤ b) :
    X86.physMemOwn b ⊢ X86.physMemOwn a ∗ X86.physMemOwn (b - a) := by
  have hEq : b = a + (b - a) := by omega
  conv => lhs; rw [hEq]
  exact X86.Entails.of_eq (X86.physMemOwn_add a (b - a))

private theorem vaSlotsAt_split_le {g : VaGranularity} {a b : Nat} (h : a ≤ b) :
    X86.vaSlotsAt g b ⊢ X86.vaSlotsAt g a ∗ X86.vaSlotsAt g (b - a) := by
  have hEq : b = a + (b - a) := by omega
  conv => lhs; rw [hEq]
  exact X86.Entails.of_eq (X86.vaSlotsAt_add g a (b - a))

private theorem physMemOwn_weaken {a b : Nat} (h : a ≤ b) :
    X86.physMemOwn b ⊢ X86.physMemOwn a :=
  X86.Entails.trans (physMemOwn_split_le h) (X86.sepConj_elim_left _ _)

private theorem sigStateOwn_unfold (acts : BitVec 32 → AsmCore.SigAction)
    (alt : AsmCore.SigAltStack) (mask pend : BitVec 64) :
    X86.sigStateOwn acts alt mask pend =
      (X86.sigActionsOwn acts ∗ X86.sigAltStackOwn alt ∗
       X86.sigMaskOwn mask ∗ X86.sigPendingOwn pend) := rfl

private theorem pageAlignUp_ge (n : Nat) : n ≤ AsmCore.pageAlignUp n := by
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega

private theorem pageAlignUp_le_528384 {n : Nat} (h : n ≤ 528384) :
    AsmCore.pageAlignUp n ≤ 528384 := by
  unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega

private theorem altstack_not_zero {mmapPtr : BitVec 64} {allocSz : Nat}
    (hLo : AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat)
    (hHi : mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat)
    (hSz : 4096 ≤ allocSz) :
    mmapPtr + 4096#64 ≠ 0#64 := by
  have hMin : AsmCore.MMAP_MIN_ADDR = 0x10000 := rfl
  have hLim : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 47 := by decide
  intro hEq
  have hToNat : (mmapPtr + 4096#64).toNat = 0 := by rw [hEq]; rfl
  rw [BitVec.toNat_add] at hToNat
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl
  omega

/-- Dynamic persistent context delivered by `__init_libc` and `ExecveStackLayout` to `main`. -/
@[expose] public def HashbrownMainDynCtx (pl : LinkPlacement) (tp auxvPtr randPtr : BitVec 64)
    (auxvPairs : List (BitVec 64 × BitVec 64)) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) : X86.SepProp :=
  LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte ∗
  AuxvMem auxvPtr auxvPairs ∗
  X86.ptsTo randPtr .discarded rand16 ∗
  TlsSelfPtr tp ∗
  X86.fsBaseOwnAt .discarded tp ∗
  X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8]

public instance sepPersistent_hashbrownMainDynCtx (pl : LinkPlacement)
    (tp auxvPtr randPtr : BitVec 64) (auxvPairs : List (BitVec 64 × BitVec 64))
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    X86.SepPersistent (HashbrownMainDynCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte) := by
  unfold HashbrownMainDynCtx
  refine @X86.sepPersistent_sepConj _ _
    (VerifiedLibraries.MuslRustX86.sepPersistent_libcPostInitCtx _ _ _) ?_
  refine @X86.sepPersistent_sepConj _ _
    (VerifiedLibraries.MuslRustX86.sepPersistent_auxvMem _ _) ?_
  refine @X86.sepPersistent_sepConj _ _ (X86.sepPersistent_ptsTo_discarded _ _) ?_
  refine @X86.sepPersistent_sepConj _ _ (VerifiedLibraries.MuslRustX86.sepPersistent_tlsSelfPtr _) ?_
  exact @X86.sepPersistent_sepConj _ _ (X86.sepPersistent_fsBaseOwnAt_discarded _)
    (X86.sepPersistent_ptsTo_discarded _ _)

/-- Placement and persistent code/ROData/GOT environment required to close C `main` via
    `lang_start_internal_end_to_end_fnSpecAt`, `MakeHandler`, `DropHandler`, `LinkAlloc`, and
    `LinkIo`. -/
public structure HashbrownCrtEnv (onExit : ProcessOutcome → Prop) (oom : X86.State → Prop)
    (onFault : String → Prop) (pl : LinkPlacement) (ctx : X86.SepProp) : Prop where
  ioEnv : HashbrownIoEnv onExit oom onFault pl ctx
  -- Allocator placement & code
  hAllocPl : MallocngX86Placement pl
  hAllocLh : MallocngX86CoreLinkHyps pl
  hVmPl : MuslRustX86VmPlacement pl
  hMmapSym : pl.symAddr "mmap" = pl.atomAddr mmapAtomId
  hMremapSym : pl.symAddr "mremap" = pl.atomAddr mremapAtomId
  hMemcpySym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId
  hErrnoSym : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtomId
  hUnlockSym : pl.symAddr "__unlock" = pl.atomAddr unlockAtomId
  hAllocDepsCode : ctx ⊢ mallocngDepsCodeBundle pl
  hAllocCoreAtoms : ctx ⊢ MallocngX86CoreLoadedAtoms pl
  hAllocRodataAtoms : ctx ⊢ MallocngX86RodataLoadedAtoms pl
  -- CRT syscall placement & code
  hPollPl : MuslRustX86PollSyscallPlacement pl
  hSigPl : MuslRustX86SigactionPlacement pl
  hSignalSym : pl.symAddr "signal" = pl.atomAddr sysv_signalAtomId
  hSigactionSym : pl.symAddr "sigaction" = pl.atomAddr sigactionAtomId
  hSysconfSym : pl.symAddr "sysconf" = pl.atomAddr sysconfAtomId
  hGetauxvalSym : pl.symAddr "getauxval" = pl.atomAddr getauxvalAtomId
  hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false
  hErrnoSym3 : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtomId
  hErrnoDef3 : pl.isUndefWeakTarget (.sym "___errno_location" false) = false
  hSigaltSym : pl.symAddr "sigaltstack" = pl.atomAddr sigaltstackAtomId
  hRetSym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtomId
  hRetDef : pl.isUndefWeakTarget (.sym "__syscall_ret" false) = false
  hPollCode : ctx ⊢ pollSyscallCodeBundle pl
  hSysvSigCode : ctx ⊢ sysvSignalCodeBundle pl
  hSigCode : ctx ⊢ sigactionCodeBundle pl
  hSysconfCode : ctx ⊢ sysconfCodeBundle pl
  hGetauxvalCode : ctx ⊢ CodeAtomLoaded getauxvalAtom pl
  hErrnoCode : ctx ⊢ CodeAtomLoaded errno_locationAtom pl
  hSigaltCode : ctx ⊢ sigaltstackCodeBundle pl
  hVmCode : ctx ⊢ vmCodeBundle pl
  -- Rust `main` + `lang_start_internal` + `make_handler` + `drop_handler`
  hMainAddr : pl.symAddr "main" = pl.atomAddr mainAtom.id
  hCodeMain : ctx ⊢ CodeAtomLoaded mainAtom pl
  hVtableRo : ctx ⊢ RODataAtomLoaded vtableAtom pl
  hMainDef : pl.isUndefWeakTarget (.sym rustMainSym false) = false
  hRustMainSym : pl.symAddr rustMainSym = pl.atomAddr rustMainAtom.id
  hLangStartIntDef : pl.isUndefWeakTarget (.sym langStartInternalSym false) = false
  hLangStartIntAddr : pl.symAddr langStartInternalSym = pl.atomAddr langStartInternalAtom.id
  hOnceCallAddr : pl.symAddr lsOnceCallSym = pl.atomAddr onceCallAtom.id
  hCodeLs : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl
  hRoPoll : ctx ⊢ RODataAtomLoaded langStartPollConstAtom pl
  hRoJtbl : ctx ⊢ RODataAtomLoaded langStartSigpipeJtblAtom pl
  hCodeOnceCall : ctx ⊢ CodeAtomLoaded onceCallAtom pl
  hJtblOnceCall : ctx ⊢ RODataAtomLoaded onceCallJumpTableAtom pl
  hVtableRt : ctx ⊢ RODataAtomLoaded rtCleanupVtableAtom pl
  hCodeRt : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl
  hCodeDrop : ctx ⊢ CodeAtomLoaded dropHandlerAtom pl
  hCodeInit : ctx ⊢ CodeAtomLoaded onceLockInitCleanupAtom pl
  hCodeInitClo : ctx ⊢ CodeAtomLoaded stdoutCleanupInitClosureAtom pl
  hVtableInit : ctx ⊢ RODataAtomLoaded stdoutCleanupVtableAtom pl
  hGotPoll : ctx ⊢ GotSlotFrozen pl (.sym "poll" false)
  hGotErrno : ctx ⊢ GotSlotFrozen pl (.sym "__errno_location" false)
  hGotSignal : ctx ⊢ GotSlotFrozen pl (.sym "signal" false)
  hGotSysconf : ctx ⊢ GotSlotFrozen pl (.sym "sysconf" false)
  hGotSigaction : ctx ⊢ GotSlotFrozen pl (.sym "sigaction" false)
  hGotOnceCall : ctx ⊢ GotSlotFrozen pl (.sym lsOnceCallSym false)
  hGotSyscall : ctx ⊢ GotSlotFrozen pl (.sym "syscall" false)
  hGotUnwrap : ctx ⊢ GotSlotFrozen pl (.sym optionUnwrapFailedSym false)
  hGotGetauxval : ctx ⊢ GotSlotFrozen pl (.sym "getauxval" false)
  hGotSigaltstack : ctx ⊢ GotSlotFrozen pl (.sym "sigaltstack" false)
  hGotMunmap : ctx ⊢ GotSlotFrozen pl (.sym "munmap" false)
  hDefPoll : pl.isUndefWeakTarget (.sym "poll" false) = false
  hDefErrno : pl.isUndefWeakTarget (.sym "__errno_location" false) = false
  hDefSignal : pl.isUndefWeakTarget (.sym "signal" false) = false
  hDefSysconf : pl.isUndefWeakTarget (.sym "sysconf" false) = false
  hDefSigaction : pl.isUndefWeakTarget (.sym "sigaction" false) = false
  hDefOnceCall : pl.isUndefWeakTarget (.sym lsOnceCallSym false) = false
  hDefSyscall : pl.isUndefWeakTarget (.sym "syscall" false) = false
  hDefUnwrap : pl.isUndefWeakTarget (.sym optionUnwrapFailedSym false) = false
  hDefId : pl.isUndefWeakTarget (.sym threadCurrentIdSym false) = false
  hDefGetauxval : pl.isUndefWeakTarget (.sym "getauxval" false) = false
  hDefSigaltstack : pl.isUndefWeakTarget (.sym "sigaltstack" false) = false
  hDefMunmap : pl.isUndefWeakTarget (.sym "munmap" false) = false
  hMhGot : MakeHandlerGotCtx pl ctx

/-- Writable globals owned by Rust `std` + `mallocng` + `musl` sigaction + `hashbrown-cli`
    consumed by C `main`. -/
@[expose] public def HashbrownMainWritable (pl : LinkPlacement) (tp : BitVec 64) : X86.SepProp :=
  lsGlobalsPre pl (tp + pl.symAddr threadCurrentIdSym) 0#64 0#64 0#64 0#64 0#8 0#64 0#64 0#64 3#32 ∗
  X86.ptsToU64 (pl.symAddr globalPanicCountSym) .full 0#64 ∗
  X86.ptsToU32 (pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoLockAtomId) .full 0#32 ∗
  X86.ptsTo (pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoLockAtomId + 4#64) .full [0#8] ∗
  X86.ptsToU64 (pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoSpinAtomId) .full 0#64 ∗
  X86.ptsToU64 (pl.atomAddr VerifiedLibraries.RustStdX86.threadInfoRootAtomId) .full 0#64 ∗
  X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
  RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom pl ∗
  RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ∗
  StderrLockUnlocked (pl.symAddr stderrInstanceSym) ∗
  X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full
    (List.replicate VerifiedLibraries.Mallocng.Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
  X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
  MuslSigactionGlobals pl

private theorem le_sub_of_add4_le {a b c d e : Nat} (h : a + b + c + d ≤ e) :
    b + c + d ≤ e - a := by omega

private theorem le_of_add4_left {a b c d e : Nat} (h : a + b + c + d ≤ e) :
    a ≤ e := by omega

private theorem mallocng_auxvLookup_mem {k : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {v : BitVec 64} (h : VerifiedLibraries.MallocngX86.auxvLookup k pairs = some v) :
    (k, v) ∈ pairs := by
  induction pairs with
  | nil => simp [VerifiedLibraries.MallocngX86.auxvLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [VerifiedLibraries.MallocngX86.auxvLookup] at h
    split at h
    · rename_i heq
      have hv : v' = v := Option.some.inj h
      subst heq; subst hv; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- Turnkey C `main` `FnSpecAt` for `hashbrown_cli_x86_64.elf`. -/
public theorem hashbrownCli_c_main_fnSpecAt
    {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (env : HashbrownCrtEnv onExit oom onFault pl ctx)
    (tp brk0 auxvPtr randPtr argc argv : BitVec 64)
    (auxvPairs : List (BitVec 64 × BitVec 64)) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) (stdinBs : List (BitVec 8)) (physAvail : Nat)
    (hDyn : ctx ⊢ HashbrownMainDynCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte)
    (hStdinMax : stdinBs.length ≤ HashbrownCliMaxStdin)
    (hPhysBud : 8 * 2 ^ 20 + 8 * stdinBs.length ≤ physAvail)
    (hBrkMin : VerifiedLibraries.Mallocng.Pure.PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hBrkLim : brk0.toNat + 2 ^ 40 ≤ X86_USER_VA_LIMIT.toNat)
    (hRandLen : rand16.length = 16)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (hMinLe : ((auxvLookup 51#64 auxvPairs).getD 0#64).toNat ≤ 524288) :
    let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
    let lines := splitLines stdinBs
    let tooLong := lines.any (·.length > MaxLineLen)
    let exitCode32 : BitVec 32 := if tooLong then 1#32 else 0#32
    let outExp := if tooLong then [] else (evalLines lines).1
    let errExp := if tooLong then bytesOfString "error: line too long\n" else (evalLines lines).2
    FnSpecAt cfg (pl.symAddr "main") ctx
      (cMainFnSpec argc argv (exitCode32.signExtend 64)
        (HashbrownMainWritable pl tp ∗
         VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
         X86.brkOwn brk0 brk0 ∗ X86.physMemOwn physAvail ∗
         X86.vaSlotsAt .gib64 (X86.x86VaInitSupply .gib64) ∗
         X86.sigStateOwn (fun _ => {}) {} 0#64 0#64 ∗
         X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [])
        (X86.stdoutOwn outExp ∗ X86.stderrOwn errExp)
        (16416 + 240) (some tp)) := by
  intro cfg lines tooLong exitCode32 outExp errExp
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hLibcAuxCtx : ctx ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte ∗
      AuxvMem auxvPtr auxvPairs := by
    refine X86.Entails.trans hDyn ?_
    dsimp only [HashbrownMainDynCtx]
    exact X86.Entails.trans
      (by sep_perm : _ ⊢ (LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte ∗
        AuxvMem auxvPtr auxvPairs) ∗ _) (X86.sepConj_elim_left _ _)
  have hThreadedCtx : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] := by
    refine X86.Entails.trans hDyn ?_
    dsimp only [HashbrownMainDynCtx]
    exact X86.Entails.trans
      (by sep_perm : _ ⊢ X86.ptsTo (pl.symAddr "__libc" + 1#64) .discarded [0#8] ∗ _)
      (X86.sepConj_elim_left _ _)
  have hSelfCtx : ctx ⊢ TlsSelfPtr tp := by
    refine X86.Entails.trans hDyn ?_
    dsimp only [HashbrownMainDynCtx]
    exact X86.Entails.trans (by sep_perm : _ ⊢ TlsSelfPtr tp ∗ _) (X86.sepConj_elim_left _ _)
  have hTlsDiscCtx : ctx ⊢ tlsRes (some tp) := by
    refine X86.Entails.trans hDyn ?_
    dsimp only [HashbrownMainDynCtx, tlsRes]
    exact X86.Entails.trans (by sep_perm : _ ⊢ X86.fsBaseOwnAt .discarded tp ∗ _)
      (X86.sepConj_elim_left _ _)
  -- 1. Altstack + allocator physical/VA budget arithmetic
  let minSigStkSz : BitVec 64 := (auxvLookup 51#64 auxvPairs).getD 0#64
  let ssSize : BitVec 64 := if (8193#64).ule minSigStkSz then minSigStkSz else 8192#64
  have hSsLo : 8192 ≤ ssSize.toNat := by
    dsimp only [ssSize]; split
    · rename_i hUle
      have hLe : (8193#64 : BitVec 64).toNat ≤ minSigStkSz.toNat := BitVec.ule_iff_le.mp hUle
      change 8193 ≤ minSigStkSz.toNat at hLe; omega
    · decide
  have hSsHi : ssSize.toNat ≤ 524288 := by
    dsimp only [ssSize]; split
    · exact hMinLe
    · decide
  let reqBytes : Nat := ssSize.toNat + 4096
  let allocSz : Nat := AsmCore.pageAlignUp reqBytes
  let totalLen : BitVec 64 := ssSize + 4096#64
  have hTotNat : totalLen.toNat = reqBytes := by
    dsimp only [totalLen, reqBytes]; rw [BitVec.toNat_add]
    have h4096 : (4096#64 : BitVec 64).toNat = 4096 := rfl; omega
  have hReqPos : 0 < reqBytes := by dsimp only [reqBytes]; omega
  have hAllocLo : 4096 ≤ allocSz := by
    have := pageAlignUp_ge reqBytes; dsimp only [allocSz, reqBytes] at *; omega
  have hAllocLe528 : allocSz ≤ 528384 := pageAlignUp_le_528384 (by dsimp only [reqBytes]; omega)
  have hAllocMax : allocSz ≤ VaGranularity.gib64.maxVmaBytes := by
    change allocSz ≤ 2 ^ 36; omega
  have hAllocLt : allocSz < 2 ^ 64 := by omega
  have hSsLeBuf : ssSize.toNat ≤ allocSz - 4096 := by
    have := pageAlignUp_ge reqBytes; dsimp only [allocSz, reqBytes] at *; omega
  have hPhysB := hb_physInit_budget_bounds (N := stdinBs.length) (physAvail := physAvail)
    (altRes := allocSz) hStdinMax hPhysBud hAllocLe528
  let physInit : Nat := min (physAvail - allocSz) X86_MAX_HEAP_PHYS_INIT
  have hPhysInitLeAvail : physInit ≤ physAvail - allocSz := Nat.min_le_left _ _
  have hPhysInitLeMax : physInit ≤ X86_MAX_HEAP_PHYS_INIT := hPhysB.1
  have hPhysInitGeNeed :
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost 8192 +
      Pure.hashbrownStdinPhysBound stdinBs.length +
      (VerifiedLibraries.Mallocng.Pure.HASHBROWN_POOL_OVERHEAD +
       Pure.hashbrownNetBudget stdinBs.length) ≤ physInit := by
    rw [Nat.add_assoc]
    exact hPhysB.2
  let slotsInit : Nat := X86.x86VaInitSupply .gib64 - 2
  have hSlotsGeNeed :
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 8192 + 800 + 1000 ≤ slotsInit :=
    le_sub_of_add4_le hb_slots_budget_bounds
  have hSlotsGe2 : 2 ≤ X86.x86VaInitSupply .gib64 :=
    le_of_add4_left hb_slots_budget_bounds
  -- 2. Turnkey allocator deps + context entailment
  let td := mkCoreTurnkeyDeps (onExit := onExit) (oom := oom) (onFault := onFault)
    (vg := .gib64) (pl := pl) (tp := tp)
    env.hVmPl env.hMmapSym env.hMremapSym env.hMemcpySym env.hErrnoSym env.hUnlockSym
  have hUnlock0 : td.unlockStack = 0 :=
    mkCoreTurnkeyDeps_unlockStack env.hVmPl env.hMmapSym env.hMremapSym env.hMemcpySym
      env.hErrnoSym env.hUnlockSym
  have hCtxM : ∀ γm γh : X86.GName,
      ctx ⊢ (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (rand16 := rand16)
        (secureByte := secureByte) env.hAllocPl env.hAllocLh hRandUnique td γm γh).Ctx := by
    intro γm γh
    rw [mkPoolMallocngX86Iface_Ctx]
    dsimp only [MallocngX86CoreTurnkeyCtx]
    rw [mkCoreTurnkeyDeps_Ctx]
    have hLibcM : ctx ⊢ VerifiedLibraries.MallocngX86.LibcPostInitCtx (pl.symAddr "__libc") auxvPtr secureByte :=
      X86.Entails.trans hLibcAuxCtx (X86.Entails.trans (X86.sepConj_elim_left _ _)
        (muslLibcPostInitCtx_to_mallocng _ _ _))
    have hAuxvM : ctx ⊢ VerifiedLibraries.MallocngX86.AuxvMem auxvPtr auxvPairs :=
      X86.Entails.trans hLibcAuxCtx (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (muslAuxvMem_to_mallocng _ _))
    have hRandM : ctx ⊢ X86.ptsTo randPtr .discarded rand16 := by
      refine X86.Entails.trans hDyn ?_
      dsimp only [HashbrownMainDynCtx]
      exact X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo randPtr .discarded rand16 ∗ _)
        (X86.sepConj_elim_left _ _)
    have hRandBranch :
        ctx ⊢ match VerifiedLibraries.MallocngX86.auxvLookup 25#64 auxvPairs with
              | some p =>
                ⌜p = randPtr ∧ rand16.length = 16 ∧ randPtr.toNat + 16 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                  X86.ptsTo randPtr .discarded rand16
              | none => X86.emp := by
      cases hLk : VerifiedLibraries.MallocngX86.auxvLookup 25#64 auxvPairs with
      | none =>
        exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp ctx).symm)
          (X86.sepConj_elim_right _ _)
      | some p =>
        have hpEq : p = randPtr := hRandUnique p (mallocng_auxvLookup_mem hLk)
        have hVa := X86.extract_pers (X86.ptsTo_va_bound (addr := randPtr) (q := .discarded)
          (bs := rand16) (List.ne_nil_of_length_pos (by omega)))
        refine X86.Entails.trans hRandM (X86.Entails.trans hVa ?_)
        refine X86.pure_sepConj_elim_left fun hBd => ?_
        rw [hRandLen] at hBd
        exact X86.pure_sepConj_intro_left ⟨hpEq, hRandLen, hBd⟩ X86.Entails.rfl
    have hLibcAuxvM : ctx ⊢ MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte := by
      dsimp only [MallocngX86LibcAuxvCtx]
      exact pers_sepConj_intro hLibcM (pers_sepConj_intro hAuxvM hRandBranch)
    exact pers_sepConj_intro env.hAllocCoreAtoms
      (pers_sepConj_intro env.hAllocRodataAtoms
        (pers_sepConj_intro hLibcAuxvM
          (pers_sepConj_intro hTlsDiscCtx env.hAllocDepsCode)))
  -- 3. `main` entry via `main_fnSpecAt`
  rw [env.hMainAddr]
  refine main_fnSpecAt (runCfg := cfg) (tls := some tp) (pl := pl) (ctx := ctx)
    argc argv (exitCode32.signExtend 64) _ _ (16416 + 240)
    env.hCodeMain hNoExt env.hMainDef env.hLangStartIntDef
    (fun mainSlot => ?_)
  let argcExt := (argc.truncate 32).signExtend 64
  let PActsSig : (BitVec 32 → AsmCore.SigAction) → Prop :=
    fun acts => (acts 7#32).handler = 0#64
  have hPActsInit : ∀ newSa : AsmCore.SigAction,
      PActsSig (AtomSep.updateSigActions (fun _ => {}) 13#32 newSa) := by
    intro newSa; dsimp only [PActsSig, AtomSep.updateSigActions]; simp
  have hPActsSegv : ∀ acts newSa, PActsSig acts →
      PActsSig (AtomSep.updateSigActions acts ((0xb#64 : BitVec 64).truncate 32) newSa) := by
    intro acts newSa hP; dsimp only [PActsSig, AtomSep.updateSigActions] at hP ⊢; simp [hP]
  let PActsAny : (BitVec 32 → AsmCore.SigAction) → Prop := fun _ => True
  let StaticBody : X86.SepProp :=
    X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
    X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
    dropHandlerGlobals pl (.own Qp.half) .full .full 0#8 ∗
    X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
    RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom pl ∗
    RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ∗
    StderrLockUnlocked (pl.symAddr stderrInstanceSym) ∗
    X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full
      (List.replicate VerifiedLibraries.Mallocng.Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
    X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
    X86.brkOwn brk0 brk0 ∗
    X86.physMemOwn physInit ∗
    X86.vaSlotsAt .gib64 slotsInit
  let AltMemPre : X86.SepProp :=
    X86.sigAltStackOwn {} ∗ X86.physMemOwn allocSz ∗ X86.vaSlotsAt .gib64 2
  let altstackPost (mainAltFin : BitVec 64) : X86.SepProp :=
    let mmapPtr := mainAltFin - 4096#64
    ⌜mainAltFin ≠ 0#64 ∧
     AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧
     mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
     mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
    X86.sigAltStackOwn { sp := mainAltFin, size := ssSize, ssFlags := 0#32 } ∗
    X86.protNoneRange mmapPtr 4096 ∗
    X86.ptsToUninit mainAltFin (allocSz - 4096) ∗
    X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗
    X86.vmaTokenAt .gib64 mmapPtr allocSz
  let P0 : X86.SepProp :=
    X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
    X86.sigActionsOwn (fun _ => {}) ∗ X86.sigMaskOwn 0#64 ∗ X86.sigPendingOwn 0#64 ∗
    MuslSigactionGlobals pl ∗ AltMemPre ∗
    VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ StaticBody
  let P1 : X86.SepProp := P0
  let P2 : X86.SepProp :=
    (∃ₛ newSa : AsmCore.SigAction,
      X86.sigActionsOwn (AtomSep.updateSigActions (fun _ => {}) 13#32 newSa)) ∗
    X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ AltMemPre ∗
    VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
    X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody
  let P3 : X86.SepProp := P2
  let P4 : X86.SepProp :=
    (∃ₛ acts, ⌜PActsSig acts⌝ ∗ X86.sigActionsOwn acts) ∗
    X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ AltMemPre ∗
    VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
    X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody
  let P4Post (mainAlt1 : BitVec 64) : X86.SepProp :=
    (∃ₛ acts, ⌜PActsSig acts⌝ ∗ X86.sigActionsOwn acts) ∗
    X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ altstackPost mainAlt1 ∗
    VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
    X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody
  let P5Pre (mainAlt1 : BitVec 64) : X86.SepProp :=
    (∃ₛ acts, ⌜PActsAny acts⌝ ∗ X86.sigActionsOwn acts) ∗
    X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ altstackPost mainAlt1 ∗
    VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
    X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody
  let P5 (mainAltFin : BitVec 64) : X86.SepProp := P5Pre mainAltFin
  let P6 (mainAltFin stdoutBufPtr : BitVec 64) : X86.SepProp :=
    altstackPost mainAltFin ∗
    X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
    X86.stdoutOwn outExp ∗ X86.stderrOwn errExp ∗
    (∃ₛ γm γh : X86.GName,
      (if outExp.isEmpty then X86.emp
       else ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024) ∗
      (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd))
  let PFlushPost (mainAltFin : BitVec 64) : X86.SepProp :=
    altstackPost mainAltFin ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
    X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
    X86.stdoutOwn outExp ∗ X86.stderrOwn errExp
  let PDrop1 (mainAltFin : BitVec 64) : X86.SepProp := PFlushPost mainAltFin
  let PDrop2 (mainAltFin : BitVec 64) : X86.SepProp :=
    let mmapPtr := mainAltFin - 4096#64
    ⌜mainAltFin ≠ 0#64 ∧
     AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧
     mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
     mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
    X86.protNoneRange mmapPtr 4096 ∗
    X86.ptsToUninit mainAltFin (allocSz - 4096) ∗
    X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗
    X86.vmaTokenAt .gib64 mmapPtr allocSz ∗
    VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
    X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
    X86.stdoutOwn outExp ∗ X86.stderrOwn errExp
  let PDrop3 (_ : BitVec 64) : X86.SepProp :=
    VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
    X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
    X86.stdoutOwn outExp ∗ X86.stderrOwn errExp
  let PDrop4 (mainAltFin : BitVec 64) : X86.SepProp := PDrop3 mainAltFin
  let P8 (_ : BitVec 64) : X86.SepProp :=
    rtCleanupStdoutPost pl ∗ dropHandlerGlobals pl (.own Qp.half) .full .full 0#8 ∗
    VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
    X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
    X86.stdoutOwn outExp ∗ X86.stderrOwn errExp
  let QEnd (_ : BitVec 64) : X86.SepProp :=
    X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
    X86.stdoutOwn outExp ∗ X86.stderrOwn errExp
  -- 4. Instantiate `lang_start_internal_end_to_end_fnSpecAt`
  have hLs := lang_start_internal_end_to_end_fnSpecAt
    (runCfg := cfg) (pl := pl) (ctx := ctx)
    (tp := tp) (qSelf := .discarded) (qVtable := .discarded)
    (qPanic := .own Qp.half) (qPoison := .full) (qRoot := .full)
    (mainData := mainSlot) (mainVtable := pl.atomAddr vtableAtom.id)
    (mainFnPtr := pl.atomAddr langStartClosureAtom.id)
    (argc := argcExt) (argv := argv) (argc0 := 0#64) (argv0 := 0#64)
    (exitCode32 := exitCode32)
    (tid0 := 0#64) (counter0 := 0#64) (mainTid0 := 0#64)
    (pageSize0 := 0#64) (pageSize := 4096#64)
    (needAlt0 := 0#8) (mainAlt0 := 0#64) (oldSegv := 0#64) (oldBus := 0#64)
    (errnoAddr := tp + 0x34#64)
    (stdoutOnceVal := if outExp.isEmpty then 3#32 else 0#32)
    (stdoutCap := 0x400#64) (stdoutPad7 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8])
    (minSigStkSz := minSigStkSz) (ssSize := ssSize) (dropErrnoAddr := tp + 0x34#64)
    (poisonByte := 0#8)
    (P0 := P0) (P1 := P1) (P2 := P2) (P3 := P3) (P4 := P4)
    (P4Post := P4Post) (P5Pre := P5Pre) (P5 := P5) (P6 := P6)
    (PFlushPost := PFlushPost) (PDrop1 := PDrop1) (PDrop2 := PDrop2)
    (PDrop3 := PDrop3) (PDrop4 := PDrop4) (P8 := P8) (Q := QEnd)
    (calleeStackNeed := 16416) (dropSubStackNeed := 256)
    env.hLangStartIntAddr env.hOnceCallAddr
    env.hCodeLs env.hRoPoll env.hRoJtbl
    env.hCodeOnceCall env.hJtblOnceCall env.hVtableRt env.hCodeRt env.hCodeDrop
    env.hCodeInit env.hCodeInitClo env.hVtableInit
    env.hGotPoll env.hGotErrno env.hGotSignal env.hGotSysconf env.hGotSigaction
    env.hGotOnceCall env.hGotSyscall env.hGotUnwrap env.ioEnv.hPanicGot
    env.hDefPoll env.hDefErrno env.hDefSignal env.hDefSysconf env.hDefSigaction
    env.hDefOnceCall env.hDefSyscall env.hDefUnwrap env.ioEnv.hPanicDef env.hDefId
    hNoExt (fun _ => by decide)
    (by cases outExp.isEmpty <;> simp) (by decide)
    -- `hPoll`
    (fun fdsAddr => ⟨0#32, 0#8, 0#8, 0#8,
      VerifiedLibraries.MuslRustX86.poll_stdio_split8_fnSpecAt
        (onExit := onExit) (oom := oom) (onFault := onFault)
        env.hPollPl env.hPollCode tp fdsAddr
        langStartPollConstAtom.bytes (by decide) stdinBs [] []
        (X86.sigActionsOwn (fun _ => {}) ∗ X86.sigMaskOwn 0#64 ∗ X86.sigPendingOwn 0#64 ∗
         MuslSigactionGlobals pl ∗ AltMemPre ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ StaticBody)
        16416 (by decide)⟩)
    -- `hSignal`
    (by
      have hS := VerifiedLibraries.MuslRustX86.signal_sigpipe_ign_fnSpecAt
        (onExit := onExit) (oom := oom) (onFault := onFault)
        env.hSigPl env.hSignalSym env.hSysvSigCode hThreadedCtx tp
        (AltMemPre ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
         X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody)
        16416 (by decide)
      refine FnSpec.weaken (Nat.le_refl 16416) (fun args => ?_) (fun _ rets => ?_) hS
      · dsimp only [VerifiedLibraries.RustStdX86.lsSignalFnSpec, P1, P0]
        split
        · dsimp only; sep_perm
        · exact X86.pure_elim False.elim
      · dsimp only [VerifiedLibraries.RustStdX86.lsSignalFnSpec, P2]
        split
        · dsimp only; sep_perm
        · exact X86.pure_elim False.elim)
    -- `hSysconf`
    (VerifiedLibraries.MuslRustX86.sysconf_pagesize_framed_fnSpecAt
      (onExit := onExit) (oom := oom) (onFault := onFault)
      env.hSysconfSym env.hSysconfCode tp P2 16416 (by decide))
    -- `hSigactionSegvQuery`
    (fun buf => by
      have hValid : VerifiedLibraries.MuslRustX86.ValidMuslSignum ((0xb#64 : BitVec 64).truncate 32) :=
        VerifiedLibraries.MuslRustX86.validMuslSignum_of_lt32 _ (by decide) (by decide) (by decide)
          (by decide) (by decide)
      intro rb retAddr stkCap hAl hDf hCap
      dsimp only [VerifiedLibraries.RustStdX86.lsSigactionQueryFnSpec, P3, P2]
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc,
        VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (∃ₛ newSa : AsmCore.SigAction,
              X86.sigActionsOwn (AtomSep.updateSigActions (fun _ => {}) 13#32 newSa)) ∗ _) ?_
      refine reaches_exists_sep_elim_crt fun newSa => ?_
      let acts := AtomSep.updateSigActions (fun _ => {}) 13#32 newSa
      have hQ := VerifiedLibraries.MuslRustX86.sigaction_query_fields_fnSpecAt
        (onExit := onExit) (oom := oom) (onFault := onFault)
        env.hSigPl env.hSigactionSym env.hSigCode tp 0xb#64 buf acts hValid
        (X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ AltMemPre ∗
         VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
         X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody)
        16416 (by decide)
      have hRun := hQ rb retAddr stkCap hAl hDf hCap
      dsimp only [readCallConvArgs, VerifiedLibraries.MuslRustX86.sysv6Cc, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
      have hHand : (acts ((0xb#64 : BitVec 64).truncate 32)).handler = 0#64 := by
        dsimp only [acts, AtomSep.updateSigActions]; simp
      rw [hHand] at hRun
      refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      dsimp only [P4]
      refine X86.Entails.trans (by sep_perm : _ ⊢ X86.sigActionsOwn acts ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (X86.Entails.trans (X86.pure_sepConj_intro_left (hPActsInit newSa) X86.Entails.rfl)
          (X86.sepExists_intro (fun a => ⌜PActsSig a⌝ ∗ X86.sigActionsOwn a) acts))) ?_
      sep_perm)
    -- `hMakeHandlerSegv`
    (fun _ _ => by
      let oldBs := AsmCore.leBytes64 0#64 ++ AsmCore.leBytes32 2#32 ++
        AsmCore.leBytes32 0#32 ++ AsmCore.leBytes64 0#64
      let MHFrame : X86.SepProp :=
        (∃ₛ acts, ⌜PActsSig acts⌝ ∗ X86.sigActionsOwn acts) ∗
        X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
        X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody
      let MP0 : X86.SepProp :=
        X86.sigAltStackOwn {} ∗ X86.physMemOwn allocSz ∗ X86.vaSlotsAt .gib64 2 ∗
        VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ MHFrame
      let MP3 (mmapPtr : BitVec 64) : X86.SepProp :=
        ⌜AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧ mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
         mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.ptsToUninit mmapPtr allocSz ∗ X86.anonRange mmapPtr allocSz ∗
        X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗
        X86.vmaTokenAt .gib64 mmapPtr allocSz ∗
        X86.sigAltStackOwn {} ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ MHFrame
      let MP4 (mmapPtr : BitVec 64) : X86.SepProp :=
        ⌜AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧ mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
         mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.protNoneRange mmapPtr 4096 ∗
        X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096) ∗
        X86.anonRange mmapPtr allocSz ∗ X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗ X86.vmaTokenAt .gib64 mmapPtr allocSz ∗
        X86.sigAltStackOwn {} ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ MHFrame
      let MQ (mmapPtr : BitVec 64) : X86.SepProp :=
        ⌜AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧ mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
         mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.sigAltStackOwn { sp := mmapPtr + 4096#64, size := ssSize, ssFlags := 0#32 } ∗
        X86.protNoneRange mmapPtr 4096 ∗
        X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096) ∗
        X86.anonRange mmapPtr allocSz ∗ X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗ X86.vmaTokenAt .gib64 mmapPtr allocSz ∗
        VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ MHFrame
      have hMh := makeHandler_install_fnSpecAt (runCfg := cfg) (tls := some tp) (pl := pl) (ctx := ctx)
        .full .full oldBs minSigStkSz totalLen 4096#64 ssSize
        MP0 MP0 MP0 MP3 MP4 MQ 64 64 64 64 16416
        (by decide) (by decide) (by decide) (by decide) (by decide)
        VerifiedLibraries.MuslRustX86.sigaltstack_default_len
        VerifiedLibraries.MuslRustX86.sigaltstack_default_disabled
        rfl rfl env.hMhGot hNoExt
        -- `hQuery`
        (fun uoss => VerifiedLibraries.MuslRustX86.sigaltstack_query_default_fnSpecAt
          env.hSigaltSym env.hRetSym env.hRetDef env.hSigaltCode
          tp uoss (X86.physMemOwn allocSz ∗ X86.vaSlotsAt .gib64 2 ∗
            VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ MHFrame) 64 (by decide))
        -- `hAuxval`
        (by
          have hAux := VerifiedLibraries.MuslRustX86.getauxval_minSigStkSz_libc_fnSpecAt
            (onExit := onExit) (oom := oom) (onFault := onFault)
            tp auxvPtr auxvPairs secureByte
            env.hGetauxvalSym env.hLibcDef env.hErrnoSym3 env.hErrnoDef3
            env.hGetauxvalCode env.hErrnoCode hLibcAuxCtx
            (X86.sigAltStackOwn {} ∗ X86.physMemOwn allocSz ∗ X86.vaSlotsAt .gib64 2 ∗ MHFrame)
            64 (by decide)
          refine FnSpec.weaken (Nat.le_refl 64) (fun args => ?_) (fun _ rets => ?_) hAux
          · dsimp only [VerifiedLibraries.RustStdX86.mhGetauxvalFnSpec, MP0]
            split
            · dsimp only; sep_perm
            · exact X86.pure_elim False.elim
          · dsimp only [VerifiedLibraries.RustStdX86.mhGetauxvalFnSpec, MP0]; sep_perm)
        -- `hMmap`
        (by
          have hMm := VerifiedLibraries.MuslRustX86.mmap_anon_rw_altstack_fnSpecAt
            (onExit := onExit) (oom := oom) (onFault := onFault)
            env.hVmPl env.hMmapSym env.hVmCode
            tp totalLen reqBytes hTotNat hReqPos hAllocMax
            (X86.sigAltStackOwn {} ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ MHFrame)
            64 (by decide)
          refine FnSpec.weaken (Nat.le_refl 64) (fun args => ?_) (fun _ rets => ?_) hMm
          · dsimp only [VerifiedLibraries.RustStdX86.mhMmapFnSpec, MP0]
            split
            · dsimp only; sep_perm
            · exact X86.pure_elim False.elim
          · dsimp only [VerifiedLibraries.RustStdX86.mhMmapFnSpec, MP3]
            exact X86.sepExists_mono fun _ => by sep_perm)
        -- `hMprot`
        (fun mmapPtr => by
          have hMp := VerifiedLibraries.MuslRustX86.mprotect_guard_page_fnSpecAt
            (onExit := onExit) (oom := oom) (onFault := onFault)
            env.hVmPl env.hVmCode tp mmapPtr allocSz hAllocLo hAllocLt
            (X86.anonRange mmapPtr allocSz ∗ X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗ X86.vmaTokenAt .gib64 mmapPtr allocSz ∗
             X86.sigAltStackOwn {} ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ MHFrame)
            64 (by decide)
          refine FnSpec.weaken (Nat.le_refl 64) (fun args => ?_) (fun _ rets => ?_) hMp
          · dsimp only [VerifiedLibraries.RustStdX86.mhMprotectFnSpec, MP3]
            split
            · dsimp only; sep_perm
            · exact X86.pure_elim False.elim
          · dsimp only [VerifiedLibraries.RustStdX86.mhMprotectFnSpec, MP4]; sep_perm)
        -- `hSet`
        (fun mmapPtr uss pad4 => by
          have hSet := VerifiedLibraries.MuslRustX86.sigaltstack_set_fields_fnSpecAt
            (onExit := onExit) (oom := oom) (onFault := onFault)
            env.hSigaltSym env.hRetSym env.hRetDef env.hSigaltCode
            tp uss (mmapPtr + 4096#64) ssSize pad4 (by omega)
            (⌜AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧ mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
              mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
             X86.protNoneRange mmapPtr 4096 ∗
             X86.ptsToUninit (mmapPtr + 4096#64) (allocSz - 4096) ∗
             X86.anonRange mmapPtr allocSz ∗ X86.mappedPageRange (mmapPtr.toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗ X86.vmaTokenAt .gib64 mmapPtr allocSz ∗
             VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗ MHFrame)
            64 (by decide)
          refine FnSpec.weaken (Nat.le_refl 64) (fun args => ?_) (fun _ rets => ?_) hSet
          · dsimp only [VerifiedLibraries.RustStdX86.mhSigaltstackSetFnSpec, MP4]
            split
            · dsimp only; sep_perm
            · exact X86.pure_elim False.elim
          · dsimp only [VerifiedLibraries.RustStdX86.mhSigaltstackSetFnSpec, MQ]
            split
            · dsimp only; sep_perm
            · exact X86.pure_elim False.elim)
      refine FnSpec.weaken (Nat.le_refl 16416) (fun args => ?_) (fun _ rets => ?_) hMh
      · dsimp only [VerifiedLibraries.RustStdX86.lsMakeHandlerFnSpec, P4, AltMemPre, MP0, MHFrame]
        split
        · sep_perm
        · exact X86.pure_elim False.elim
      · dsimp only [VerifiedLibraries.RustStdX86.lsMakeHandlerFnSpec, P4Post, altstackPost, MQ, MHFrame]
        refine X86.sepExists_mono fun altstackPtr => ?_
        refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
        refine X86.sepExists_elim fun mmapPtr => ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ⌜altstackPtr = mmapPtr + 4096#64 ∧ mmapPtr ≠ 0xffffffffffffffff#64⌝ ∗
              ⌜AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧ mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧
               mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _) ?_
        refine X86.pure_sepConj_elim_left fun ⟨hAltEq, _⟩ =>
          X86.pure_sepConj_elim_left fun ⟨hLo, hAl, hHi⟩ => ?_
        have hMmapEq : altstackPtr - 4096#64 = mmapPtr := by rw [hAltEq]; bv_omega
        have hAltNe : altstackPtr ≠ 0#64 := by
          rw [hAltEq]; exact altstack_not_zero hLo hHi hAllocLo
        rw [hMmapEq, hAltEq]
        refine X86.Entails.trans
          (X86.pure_sepConj_intro_left
            (φ := mmapPtr + 4096#64 ≠ 0#64 ∧ AsmCore.MMAP_MIN_ADDR ≤ mmapPtr.toNat ∧
              mmapPtr.toNat % AsmCore.PAGE_SIZE = 0 ∧ mmapPtr.toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat)
            ⟨by rwa [← hAltEq], hLo, hAl, hHi⟩ X86.Entails.rfl) ?_
        exact X86.Entails.trans (by sep_perm : _ ⊢ _ ∗ X86.anonRange mmapPtr allocSz)
          (X86.sepConj_elim_left _ _))
    -- `hNoMakeHandlerSegv`
    (fun hNot => absurd ⟨rfl, rfl⟩ hNot)
    -- `hSigactionSegvInstall`
    (fun _ mainAlt1 buf =>
      VerifiedLibraries.MuslRustX86.sigaction_install_fields_fnSpecAt
        (onExit := onExit) (oom := oom) (onFault := onFault)
        env.hSigPl env.hSigactionSym env.hSigCode hThreadedCtx
        tp 0xb#64 buf (pl.atomAddr lsSignalHandlerAtomId) (Or.inl rfl) PActsSig hPActsSegv
        (altstackPost mainAlt1 ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
         X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody)
        16416 (by decide))
    -- `hSigactionBusQuery`
    (fun mainAlt1 buf => by
      have hValid : VerifiedLibraries.MuslRustX86.ValidMuslSignum ((0x7#64 : BitVec 64).truncate 32) :=
        VerifiedLibraries.MuslRustX86.validMuslSignum_of_lt32 _ (by decide) (by decide) (by decide)
          (by decide) (by decide)
      intro rb retAddr stkCap hAl hDf hCap
      dsimp only [VerifiedLibraries.RustStdX86.lsSigactionQueryFnSpec, P4Post]
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc,
        VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (∃ₛ acts, ⌜PActsSig acts⌝ ∗ X86.sigActionsOwn acts) ∗ _) ?_
      refine reaches_exists_sep_elim_crt fun acts => ?_
      refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜PActsSig acts⌝ ∗ _) ?_
      refine X86.reaches_pure_elim fun hPActs => ?_
      have hQ := VerifiedLibraries.MuslRustX86.sigaction_query_fields_fnSpecAt
        (onExit := onExit) (oom := oom) (onFault := onFault)
        env.hSigPl env.hSigactionSym env.hSigCode tp 0x7#64 buf acts hValid
        (X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ altstackPost mainAlt1 ∗
         VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
         X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody)
        16416 (by decide)
      have hRun := hQ rb retAddr stkCap hAl hDf hCap
      dsimp only [readCallConvArgs, VerifiedLibraries.MuslRustX86.sysv6Cc, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
      have hHand : (acts ((0x7#64 : BitVec 64).truncate 32)).handler = 0#64 := hPActs
      rw [hHand] at hRun
      refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      dsimp only [P5Pre]
      refine X86.Entails.trans (by sep_perm : _ ⊢ X86.sigActionsOwn acts ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (X86.Entails.trans (X86.pure_sepConj_intro_left (trivial : PActsAny acts) X86.Entails.rfl)
          (X86.sepExists_intro (fun a => ⌜PActsAny a⌝ ∗ X86.sigActionsOwn a) acts))) ?_
      sep_perm)
    -- `hMakeHandlerBus`
    (fun _ hNe _ => absurd rfl hNe)
    -- `hNoMakeHandlerBus`
    (fun _ _ => X86.Entails.rfl)
    -- `hSigactionBusInstall`
    (fun _ mainAltFin buf =>
      VerifiedLibraries.MuslRustX86.sigaction_install_fields_fnSpecAt
        (onExit := onExit) (oom := oom) (onFault := onFault)
        env.hSigPl env.hSigactionSym env.hSigCode hThreadedCtx
        tp 0x7#64 buf (pl.atomAddr lsSignalHandlerAtomId) (Or.inr rfl) PActsAny
        (fun _ _ _ => trivial)
        (altstackPost mainAltFin ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
         X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗ StaticBody)
        16416 (by decide))
    -- `hMain`: initialize `PoolInitHeap 0` and run `hashbrownCli_closure_fnSpecAt`
    (fun mainAltFin => by
      intro rb retAddr stkCap hAl hDf hCap
      dsimp only [VerifiedLibraries.RustStdX86.langStartMainFnSpec, lsStage5Shared, P5, P5Pre, StaticBody]
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc,
        VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      have hInit0 := mkPoolMallocngX86Iface_init_heapCore0 pl brk0 physInit slotsInit
        hBrkMin hBrkLim hPhysInitLeMax
      refine X86.Reaches.bupd_left
        (X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full
                 (List.replicate VerifiedLibraries.Mallocng.Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
               X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
               X86.brkOwn brk0 brk0 ∗ X86.physMemOwn physInit ∗ X86.vaSlotsAt .gib64 slotsInit) ∗ _)
          (X86.Entails.trans (X86.sepConj_mono_left _ hInit0) (X86.bupd_frame_r _ _))) ?_
      refine reaches_exists_sep_elim_crt fun γm => reaches_exists_sep_elim_crt fun γh => ?_
      have hClo := hashbrownCli_closure_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
        env.ioEnv (hPl := env.hAllocPl) (hLh := env.hAllocLh)
        (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
        hRandUnique td hUnlock0 γm γh (hCtxM γm γh)
        (tp := tp) (tid := 1#64) (mainSlot := mainSlot) (by decide)
        stdinBs hStdinMax physInit slotsInit hPhysInitGeNeed hSlotsGeNeed
      let MainFrame : X86.SepProp :=
        X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full 4096#64 ∗
        X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltFin ∗
        dropHandlerGlobals pl (.own Qp.half) .full .full 0#8 ∗
        altstackPost mainAltFin
      have hCloFr := FnSpec.frame MainFrame hClo
      have hRun := hCloFr rb retAddr stkCap hAl hDf hCap
      dsimp only [FnSpec.withFrame, VerifiedLibraries.RustStdX86.langStartMainFnSpec, MainFrame] at hRun
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc,
        VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
      refine X86.Reaches.mono_pre (by
        rw [PoolInitHeap_eq_errno_sep, errnoOwn_musl_eq_mallocng]
        exact X86.Entails.trans (by sep_perm :
          _ ⊢ (_ ∗ ((∃ₛ acts, ⌜PActsAny acts⌝ ∗ X86.sigActionsOwn acts) ∗
                     X86.sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl)))
          (X86.sepConj_elim_left _ _)) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      cases readCallConvRets
        { argLocs := [X86Loc.gpr .rdi, X86Loc.gpr .rsi, X86Loc.gpr .rdx, X86Loc.gpr .rcx,
            X86Loc.gpr .r8, X86Loc.gpr .r9],
          retLocs := [X86Loc.gpr .rax], preservedLocs := x86PreservedLocs,
          argTys := List.replicate 6 (Ty.int W.w64), retTys := [Ty.int W.w64],
          callerReturnSlot := true } rb' with
      | cons v rest =>
        cases v with
        | int w r0 =>
          cases w with
          | w64 =>
            cases rest with
            | nil =>
              dsimp only [P6]
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ (∃ₛ stdoutBufPtr : BitVec 64,
                      rtCleanupStdoutPre pl (if outExp.isEmpty then 3#32 else 0#32) 0x400#64 stdoutBufPtr
                        [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
                      (if outExp.isEmpty then X86.emp
                       else ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗
                            MBlock γh stdoutBufPtr 1024)) ∗ _) ?_
              refine sepExists_sep_elim_crt fun stdoutBufPtr => ?_
              refine X86.Entails.trans (by sep_perm :
                _ ⊢ ⌜r0.truncate 32 = exitCode32⌝ ∗
                    ((X86.ptsToU64 tp .discarded tp ∗
                      X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) .full 1#64 ∗
                      X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full 4096#64 ∗
                      X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAltFin) ∗
                     (rtCleanupStdoutPre pl (if outExp.isEmpty then 3#32 else 0#32) 0x400#64 stdoutBufPtr
                        [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
                      dropHandlerGlobals pl (.own Qp.half) .full .full 0#8 ∗
                      altstackPost mainAltFin ∗
                      X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
                      X86.stdoutOwn outExp ∗ X86.stderrOwn errExp ∗
                      ((if outExp.isEmpty then X86.emp
                        else ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗
                             MBlock γh stdoutBufPtr 1024) ∗
                       (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd)))) ∗
                    (X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
                     X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
                     StderrLockUnlocked (pl.symAddr stderrInstanceSym))) ?_
              refine X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_left _ _) ?_)
              refine X86.sepConj_mono_right _ ?_
              refine X86.Entails.trans ?_ (X86.sepExists_intro _ stdoutBufPtr)
              refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
              exact X86.Entails.trans
                (X86.sepExists_intro (fun h =>
                  (if outExp.isEmpty then X86.emp
                   else ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗
                        MBlock h stdoutBufPtr 1024) ∗
                  (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm h pl tp paEnd saEnd)) γh)
                (X86.sepExists_intro (fun m => ∃ₛ h : X86.GName,
                  (if outExp.isEmpty then X86.emp
                   else ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗
                        MBlock h stdoutBufPtr 1024) ∗
                  (∃ₛ paEnd saEnd : Nat, PoolModeHeap m h pl tp paEnd saEnd)) γm)
            | cons _ _ => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
          | _ => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
        | _ => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim)
      | nil => exact X86.Entails.trans (X86.sepConj_elim_left _ _) (X86.pure_elim False.elim))
    -- `hColdFlushEq` (`outExp.isEmpty = true`)
    (fun hCold mainAltFin stdoutBufPtr => by
      dsimp only [P6, PFlushPost]
      have hEmp : outExp.isEmpty = true := by
        cases h : outExp.isEmpty <;> simp [h] at hCold ⊢
      simp only [hEmp, ↓reduceIte, X86.emp_sepConj]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (∃ₛ γm γh : X86.GName, ∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗ _) ?_
      refine sepExists_sep_elim_crt fun γm => sepExists_sep_elim_crt fun γh =>
        sepExists_sep_elim_crt fun paEnd => sepExists_sep_elim_crt fun saEnd => ?_
      rw [PoolModeHeap_eq_errno_sep, ← errnoOwn_musl_eq_mallocng]
      exact X86.Entails.trans (by sep_perm :
        _ ⊢ (altstackPost mainAltFin ∗ VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
             X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
             X86.stdoutOwn outExp ∗ X86.stderrOwn errExp) ∗
            PoolModeHeapCore γm γh pl paEnd saEnd)
        (X86.sepConj_elim_left _ _))
    -- `hWarmDropGlue` (`outExp.isEmpty = false`)
    (fun hWarm mainAltFin stdoutBufPtr => by
      have hNotEmp : outExp.isEmpty = false := by
        cases h : outExp.isEmpty <;> simp [h] at hWarm ⊢
      intro rb retAddr stkCap hAl hDf hCap
      dsimp only [dropGlueLineWriterStdoutFnSpec, P6, PFlushPost]
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc,
        VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      simp only [hNotEmp, Bool.false_eq_true, ↓reduceIte]
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (∃ₛ γm γh : X86.GName,
              (⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024) ∗
              (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd)) ∗ _) ?_
      refine reaches_exists_sep_elim_crt fun γm => reaches_exists_sep_elim_crt fun γh => ?_
      have hW := hashbrownCli_warm_drop_glue_fnSpecAt (onExit := onExit) (oom := oom)
        (onFault := onFault) env.ioEnv (hPl := env.hAllocPl) (hLh := env.hAllocLh)
        (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
        (tp := tp) (stdoutBufPtr := stdoutBufPtr)
        hRandUnique td hUnlock0 γm γh (hCtxM γm γh)
        (dropHandlerGlobals pl (.own Qp.half) .full .full 0#8 ∗
         altstackPost mainAltFin ∗ X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
         X86.stdoutOwn outExp ∗ X86.stderrOwn errExp)
      have hRun := hW rb retAddr stkCap hAl hDf hCap
      dsimp only [dropGlueLineWriterStdoutFnSpec] at hRun
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc,
        VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
      refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      rw [← errnoOwn_musl_eq_mallocng]
      sep_perm)
    -- `hDropZeroEq`
    (by
      dsimp only [PFlushPost, altstackPost]
      exact X86.Entails.trans (X86.sepConj_elim_left _ _)
        (X86.Entails.trans (X86.sepConj_elim_left _ _)
          (X86.pure_elim fun h => absurd rfl h.1)))
    -- `hDropNonZero`
    (fun mainAltFin _ => by
      refine ⟨rfl, env.hDefGetauxval, env.hGotGetauxval,
        env.hDefSigaltstack, env.hGotSigaltstack,
        env.hDefMunmap, env.hGotMunmap, ?_, ?_, ?_⟩
      · -- `getauxval(AT_MINSIGSTKSZ)`
        have hAux := VerifiedLibraries.MuslRustX86.getauxval_minSigStkSz_libc_fnSpecAt
          (onExit := onExit) (oom := oom) (onFault := onFault)
          tp auxvPtr auxvPairs secureByte
          env.hGetauxvalSym env.hLibcDef env.hErrnoSym3 env.hErrnoDef3
          env.hGetauxvalCode env.hErrnoCode hLibcAuxCtx
          (altstackPost mainAltFin ∗ X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
           X86.stdoutOwn outExp ∗ X86.stderrOwn errExp)
          256 (by decide)
        refine FnSpec.weaken (Nat.le_refl 256) (fun args => ?_) (fun _ rets => ?_) hAux
        · dsimp only [VerifiedLibraries.RustStdX86.mhGetauxvalFnSpec, PFlushPost]
          split
          · dsimp only; sep_perm
          · exact X86.pure_elim False.elim
        · dsimp only [VerifiedLibraries.RustStdX86.mhGetauxvalFnSpec, PDrop1, PFlushPost]; sep_perm
      · -- `sigaltstack(disable)`
        intro uss
        have hDis := VerifiedLibraries.MuslRustX86.sigaltstack_disable_fields_fnSpecAt
          (onExit := onExit) (oom := oom) (onFault := onFault)
          env.hSigaltSym env.hRetSym env.hRetDef env.hSigaltCode
          tp uss mainAltFin ssSize (allocSz - 4096) hSsLeBuf (by omega)
          (⌜mainAltFin ≠ 0#64 ∧
            AsmCore.MMAP_MIN_ADDR ≤ (mainAltFin - 4096#64).toNat ∧
            (mainAltFin - 4096#64).toNat % AsmCore.PAGE_SIZE = 0 ∧
            (mainAltFin - 4096#64).toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
           X86.protNoneRange (mainAltFin - 4096#64) 4096 ∗
           X86.mappedPageRange ((mainAltFin - 4096#64).toNat / AsmCore.PAGE_SIZE) (allocSz / AsmCore.PAGE_SIZE) ∗
           X86.vmaTokenAt .gib64 (mainAltFin - 4096#64) allocSz ∗
           VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
           X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
           X86.stdoutOwn outExp ∗ X86.stderrOwn errExp)
          256 (by decide)
        refine FnSpec.weaken (Nat.le_refl 256) (fun args => ?_) (fun _ rets => ?_) hDis
        · dsimp only [VerifiedLibraries.RustStdX86.dhSigaltstackDisableFnSpec, PDrop1, PFlushPost, altstackPost]
          split
          · dsimp only; sep_perm
          · exact X86.pure_elim False.elim
        · dsimp only [VerifiedLibraries.RustStdX86.dhSigaltstackDisableFnSpec, PDrop2]; sep_perm
      · -- `munmap(mainAltFin - 4096, ssSize + 4096)`
        have hMun := VerifiedLibraries.MuslRustX86.munmap_guard_and_uninit_fnSpecAt
          (onExit := onExit) (oom := oom) (onFault := onFault)
          env.hVmPl env.hVmCode
          tp (mainAltFin - 4096#64) totalLen reqBytes hTotNat hReqPos hAllocLo hAllocLt
          (VerifiedLibraries.MuslRustX86.ErrnoOwn tp ∗
           X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
           X86.stdoutOwn outExp ∗ X86.stderrOwn errExp)
          256 (by decide)
        have hAddSub : (mainAltFin - 4096#64) + 4096#64 = mainAltFin := by bv_omega
        rw [hAddSub] at hMun
        refine FnSpec.weaken (Nat.le_refl 256) (fun args => ?_) (fun _ rets => ?_) hMun
        · dsimp only [VerifiedLibraries.RustStdX86.dhMunmapFnSpec, PDrop2, totalLen]
          split
          · dsimp only
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ⌜mainAltFin ≠ 0#64 ∧
                   AsmCore.MMAP_MIN_ADDR ≤ (mainAltFin - 4096#64).toNat ∧
                   (mainAltFin - 4096#64).toNat % AsmCore.PAGE_SIZE = 0 ∧
                   (mainAltFin - 4096#64).toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _) ?_
            refine X86.pure_sepConj_elim_left fun ⟨_, _, hAl, hHi⟩ => ?_
            refine X86.Entails.trans
              (X86.pure_sepConj_intro_left
                (φ := (mainAltFin - 4096#64).toNat % AsmCore.PAGE_SIZE = 0 ∧
                      (mainAltFin - 4096#64).toNat + allocSz ≤ X86_USER_VA_LIMIT.toNat)
                ⟨hAl, hHi⟩ X86.Entails.rfl) ?_
            sep_perm
          · exact X86.pure_elim False.elim
        · dsimp only [VerifiedLibraries.RustStdX86.dhMunmapFnSpec, PDrop3]; exact X86.Entails.rfl)
    -- `hDropErrno`
    (fun mainAltFin =>
      VerifiedLibraries.MuslRustX86.errno_location_framed_fnSpecAt
        (onExit := onExit) (oom := oom) (onFault := onFault)
        env.hErrnoSym env.hErrnoCode tp hSelfCtx (PDrop3 mainAltFin) 256)
    -- `hErrnoLoc`
    (fun mainAltFin =>
      VerifiedLibraries.MuslRustX86.errno_location_framed_fnSpecAt
        (onExit := onExit) (oom := oom) (onFault := onFault)
        env.hErrnoSym env.hErrnoCode tp hSelfCtx
        (rtCleanupStdoutPost pl ∗ dropHandlerGlobals pl (.own Qp.half) .full .full 0#8 ∗
         PDrop4 mainAltFin) 16416)
    -- `hPostEq`
    (fun _ => by
      dsimp only [P8, QEnd]
      exact X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
             X86.stdoutOwn outExp ∗ X86.stderrOwn errExp) ∗ _)
        (X86.sepConj_elim_left _ _))
  -- 5. Connect `hLs` (`langStartInternalFnSpecTls`) to `main_fnSpecAt`'s `langStartInternalFnSpec`
  have hVtableSlot : ctx ⊢
      X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x28#64) .discarded
        (pl.atomAddr langStartClosureAtom.id) :=
    X86.Entails.trans env.hVtableRo
      (X86.Entails.trans (vtable_slots_ptsTo pl)
        (X86.Entails.trans (by sep_perm :
          _ ⊢ X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x28#64) .discarded
                (pl.atomAddr langStartClosureAtom.id) ∗ _)
          (X86.sepConj_elim_left _ _)))
  intro rb retAddr stkCap hAl hDf hCap
  have hRun := hLs rb retAddr stkCap hAl hDf hCap
  dsimp only [langStartInternalFnSpec, VerifiedLibraries.RustStdX86.langStartInternalFnSpecTls] at hRun ⊢
  dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc,
    VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun ⊢
  refine X86.Reaches.mono_pre (by
    dsimp only [HashbrownMainWritable, P0, AltMemPre, StaticBody, dropHandlerGlobals]
    rw [env.hRustMainSym, ptsToU64_split_half_crt (pl.symAddr globalPanicCountSym) 0#64,
      sigStateOwn_unfold]
    have hPhysSplit : X86.physMemOwn physAvail ⊢ X86.physMemOwn allocSz ∗ X86.physMemOwn physInit :=
      X86.Entails.trans (physMemOwn_split_le (by omega))
        (X86.sepConj_mono_right _ (physMemOwn_weaken hPhysInitLeAvail))
    have hSlotsSplit : X86.vaSlotsAt .gib64 (X86.x86VaInitSupply .gib64) ⊢
        X86.vaSlotsAt .gib64 2 ∗ X86.vaSlotsAt .gib64 slotsInit :=
      vaSlotsAt_split_le hSlotsGe2
    have hCtxSelfVtable : ctx ⊢ ctx ∗ X86.ptsToU64 tp .discarded tp ∗
        X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x28#64) .discarded
          (pl.atomAddr langStartClosureAtom.id) :=
      pers_sepConj_intro X86.Entails.rfl
        (pers_sepConj_intro hSelfCtx hVtableSlot)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ctx ∗ X86.physMemOwn physAvail ∗ X86.vaSlotsAt .gib64 (X86.x86VaInitSupply .gib64) ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxSelfVtable) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hPhysSplit)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_left _ hSlotsSplit))) ?_
    sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
  refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ ?_)))
  refine X86.sepConj_mono_right _ ?_
  simp only [↓reduceIte]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ mainAltFin : BitVec 64,
          lsGlobalsPost pl (tp + pl.symAddr threadCurrentIdSym) (0#64 + 1#64) (0#64 + 1#64)
            4096#64 1#8 mainAltFin argcExt argv 0#32 (tp + 0x34#64) ∗ QEnd mainAltFin) ∗
        (X86.ptsToU64 tp .discarded tp ∗
         X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x28#64) .discarded
           (pl.atomAddr langStartClosureAtom.id))) ?_
  refine sepExists_sep_elim_crt fun mainAltFin => ?_
  dsimp only [QEnd]
  rw [env.hRustMainSym]
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
         X86.stdoutOwn outExp ∗ X86.stderrOwn errExp) ∗
        (lsGlobalsPost pl (tp + pl.symAddr threadCurrentIdSym) (0#64 + 1#64) (0#64 + 1#64)
           4096#64 1#8 mainAltFin argcExt argv 0#32 (tp + 0x34#64) ∗
         X86.ptsToU64 tp .discarded tp ∗
         X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x28#64) .discarded
           (pl.atomAddr langStartClosureAtom.id)))
    (X86.sepConj_elim_left _ _)

end CaseStudies.Hashbrown.X86
