/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.LinkAlloc
public import CaseStudies.Hashbrown.Proofs.X86.RustMainDefs
public import CaseStudies.Hashbrown.Proofs.X86.StderrUnix
public import VerifiedLibraries.MuslRustX86.Proofs.ReadWrite
public import VerifiedLibraries.RustStdX86.Proofs.StdoutPrintChain
public import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupBase
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs
public import VerifiedLibraries.RustStdX86.Proofs.StdinReadToEnd

import CaseStudies.Hashbrown.Proofs.X86.MapOps
import CaseStudies.Hashbrown.Proofs.X86.CliParseLeaf
import VerifiedLibraries.RustStdX86.Proofs.StdinDefaultRead
import CaseStudies.Hashbrown.Proofs.X86.CliParseSplitDec
import CaseStudies.Hashbrown.Proofs.X86.RustMain
import CaseStudies.Hashbrown.Proofs.X86.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Memset
import VerifiedLibraries.MuslRustX86.Proofs.SyscallCp
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
import VerifiedLibraries.RustStd.Proofs.Pure.StdinPure
import VerifiedLibraries.RustStd.Proofs.Pure.HashbrownPool
import VerifiedLibraries.RustStdX86.Proofs.OnceLockInit
import VerifiedLibraries.RustStdX86.Proofs.RawVecGrow
import VerifiedLibraries.RustStdX86.Proofs.StdoutWriteChain2
import VerifiedLibraries.RustStdX86.Proofs.RuntimeLeaves
import ProofLib.Core.ABI.RodataRelocCore
import ProofLib.X86.Sep.Tactics

/-!
# x86-64 I/O, Stdin/Stdout/Stderr, & `lang_start::{{closure}}` Linking (`CaseStudies.Hashbrown.Proofs.X86.LinkIo`)

Composes `LinkAlloc` (`PoolInitHeap` / `TablePool` / `PoolModeHeap`), `MuslRustX86` I/O & memory
operations (including clamped `write(1, ...)` for arbitrary-length chunks), `RustStdX86`
`stdin()` / `<Stdin as Read>::read_to_end` / `std::io::stdio::_print` / `drop_glue<LineWriter<StdoutRaw>>`,
and all task-local `Hashbrown` CLI/map/stderr/entry proofs into:
- `hashbrownCli_closure_fnSpecAt`: end-to-end `std::rt::lang_start::{{closure}}` contract matching
  `RustStdX86.lang_start_internal_end_to_end_fnSpecAt`'s Stage-5 `hMain` obligation, and
- `hashbrownCli_warm_drop_glue_fnSpecAt`: `drop_glue<LineWriter<StdoutRaw>>` teardown when
  `STDOUT` was initialized during execution (`¬outExp.isEmpty`).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac Qp)
open _root_.X86
open _root_.X86.ObjLink (LinkPlacement CodeAtom ObjDataAtom RelocSite
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit GotSlotFrozen
  codeAtomLoaded_bytes_noReloc roDataAtomLoaded_noRelocs x86RelocArch)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open CaseStudies.Hashbrown
open VerifiedLibraries.MuslRustX86 (MuslRustX86IoPlacement MuslRustX86MemPlacement
  ioCodeBundle memCodeBundle writeAtom writeAtomId syscall_cpAtomId syscall_cp_cAtomId
  syscall_retAtomId memsetAtom memmoveAtom memcpyAtom)
open VerifiedLibraries.MallocngX86 (MallocngX86Placement MallocngX86CoreLinkHyps
  MallocngX86CoreTurnkeyDeps TablePool TablePoolCore PoolInitHeap PoolInitHeapCore
  PoolModeHeap PoolModeHeapCore TableStdoutBorrow
  borrow_stdout_modeHeapCore return_stdout_modeHeapCore modeHeapCore_of_tablePoolCore)
open VerifiedLibraries.Mallocng.Pure (HASHBROWN_POOL_OVERHEAD)
open VerifiedLibraries.RustStdX86 (StdoutPrintBaseEnv StdoutColdInitEnv StdoutU64FmtEnv
  stdoutGlobalAddr stdinInstanceAddr outputCaptureUsedAddr threadCurrentIdSym
  globalPanicCountSym rustNoAllocShimSym rustAllocSym rustDeallocSym rustReallocSym
  rustDeallocGotSym optionUnwrapFailedSym rawVecHandleErrorSym onceCallSym customOwnerDropSym
  onceCallAtom onceLockInitStdinAtom stdoutBufMem stdoutLockReadyState stdoutLockInitFields
  stdoutLockUninitFields stdinMutexInitFields stdinMutexUninitFields
  rtCleanupStdoutPre dropGlueLineWriterStdoutAtom dropGlueLineWriterStdoutFnSpec
  stdioPrintAtom stdioPrintLitColdStack stdioPrintLitWarmStack
  stdioPrintU64ColdStack stdioPrintU64WarmStack lineWriterStepCap
  DefaultReadStream smallProbeReadOkFnSpec defaultReadToEndOkFnSpec
  bufReaderStdinReadToEndOkFnSpec stdinReadToEndRet2OkFnSpec
  cReadFd0FnSpec cMemcpyBytesFnSpec doReserveVecU8FnSpec finishGrowVecU8OkFnSpec
  rustAllocBytesOkFnSpec rustReallocBytesOkFnSpec rustNoAllocShimTlsFnSpec
  posixWriteStdoutFnSpec memcpyGenericFnSpec memmoveZeroFnSpec flushBufOkFnSpec
  rustDeallocBytesFnSpec langStartMainFnSpec
  stdinReadToEndAtom bufReaderAtom defaultReadAtom probeAtom)
open scoped _root_.X86.SepNotation

/-! ## 1. Pure Formatting & LineWriter Helpers -/

public abbrev MBlock (γh : X86.GName) (p : BitVec 64) (n : Nat) : X86.SepProp :=
  VerifiedLibraries.MallocngX86.MallocngX86Block X86.ghostNatMapOps γh p n

private theorem u64DecDigitsPos_eq_formatDecimalNat (n : Nat) (hPos : 0 < n) :
    VerifiedLibraries.RustStdX86.u64DecDigitsPos n = AsmCore.formatDecimalNat n := by
  by_cases hlt : n < 10
  · rw [VerifiedLibraries.RustStdX86.u64DecDigitsPos_ne_zero (by omega),
      show n / 10 = 0 by omega, VerifiedLibraries.RustStdX86.u64DecDigitsPos_zero,
      List.nil_append, VerifiedLibraries.RustStd.Pure.formatDecimalNat_lt_10 hlt]
    simp [VerifiedLibraries.RustStd.Pure.digitAscii, Nat.mod_eq_of_lt hlt]
  · have hge : 10 ≤ n := by omega
    rw [VerifiedLibraries.RustStdX86.u64DecDigitsPos_ne_zero (by omega),
      VerifiedLibraries.RustStd.Pure.formatDecimalNat_ge_10 hge,
      u64DecDigitsPos_eq_formatDecimalNat (n / 10) (by omega)]
    rfl
termination_by n

public theorem u64DecBytes_eq_formatDecimalNat (v : BitVec 64) :
    VerifiedLibraries.RustStdX86.u64DecBytes v = AsmCore.formatDecimalNat v.toNat := by
  unfold VerifiedLibraries.RustStdX86.u64DecBytes VerifiedLibraries.RustStdX86.u64DecDigitsNat
  by_cases hz : v.toNat = 0
  · simp [hz, VerifiedLibraries.RustStd.Pure.formatDecimalNat_lt_10 (by omega : 0 < 10),
      VerifiedLibraries.RustStd.Pure.digitAscii]
  · simp only [hz, ↓reduceIte]
    exact u64DecDigitsPos_eq_formatDecimalNat v.toNat (by omega)

private theorem lineWriterStepCap_ends_nl (outBytes bs : List (BitVec 8))
    (hFind : VerifiedLibraries.RustStdX86.findLastByte bs
      VerifiedLibraries.RustStdX86.NEWLINE_BYTE = some (bs.length - 1))
    (hPos : 0 < bs.length) :
    lineWriterStepCap 1024 outBytes [] bs = (outBytes ++ bs, []) := by
  unfold lineWriterStepCap
  rw [hFind]; dsimp only
  have hTake : bs.take (bs.length - 1 + 1) = bs := by
    rw [show bs.length - 1 + 1 = bs.length by omega, List.take_length]
  have hDrop : bs.drop (bs.length - 1 + 1) = [] := by
    rw [show bs.length - 1 + 1 = bs.length by omega, List.drop_length]
  rw [hTake, hDrop, List.append_nil]
  unfold VerifiedLibraries.RustStdX86.bufWriterStep
  simp

/-! ## 2. Clamped `write(1, ptr, len)` & `MuslRustX86` Adapters -/

private theorem ptsTo_addr_add_le_io {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)} :
    X86.ptsTo addr q bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ X86.ptsTo addr q bs := by
  cases bs with
  | nil =>
    exact X86.pure_sepConj_intro_left (by simp only [List.length_nil, Nat.add_zero]; exact Nat.le_of_lt addr.isLt)
      X86.Entails.rfl
  | cons b tl =>
    have hva := X86.extract_pers (X86.ptsTo_va_bound (addr := addr) (q := q) (bs := b :: tl) (by simp))
    refine X86.Entails.trans hva ?_
    refine X86.pure_sepConj_elim_left fun h => ?_
    have hlim : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64 := by decide
    exact X86.pure_sepConj_intro_left (by omega) X86.Entails.rfl

private theorem ptsToUninit_addr_add_le_io {addr : BitVec 64} {n : Nat} :
    X86.ptsToUninit addr n ⊢ ⌜addr.toNat + n ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit addr n := by
  cases n with
  | zero =>
    exact X86.pure_sepConj_intro_left (by simp only [Nat.add_zero]; exact Nat.le_of_lt addr.isLt)
      X86.Entails.rfl
  | succ k =>
    have hva := X86.extract_pers (X86.ptsToUninit_va_bound (addr := addr) (n := k + 1) (Nat.succ_pos k))
    refine X86.Entails.trans hva ?_
    refine X86.pure_sepConj_elim_left fun h => ?_
    have hlim : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64 := by decide
    exact X86.pure_sepConj_intro_left (by omega) X86.Entails.rfl

private theorem ptsToU64_split_half (addr v : BitVec 64) :
    X86.ptsToU64 addr .full v =
      (X86.ptsToU64 addr (.own Qp.half) v ∗ X86.ptsToU64 addr (.own Qp.half) v) := by
  change X86.ptsTo addr (.own Qp.full) (AsmCore.leBytes64 v) = _
  rw [Qp.full_eq_half_add_half]
  exact X86.ptsTo_frac_add addr Qp.half Qp.half (AsmCore.leBytes64 v)

private theorem reaches_exists_sep_elim {α : Type} {cfg : RunCfg} {pc : BitVec 64}
    {Φ : α → X86.SepProp} {R : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h : ∀ x, X86.Reaches cfg pc (Φ x ∗ R) Q) :
    X86.Reaches cfg pc ((∃ₛ x, Φ x) ∗ R) Q := by
  rw [X86.sepExists_sepConj_left]
  exact X86.reaches_exists_elim h

private theorem sepExists_sep_elim {α : Type} {Φ : α → X86.SepProp} {R Q : X86.SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [X86.sepExists_sepConj_left]
  exact X86.sepExists_elim h

/-- Clamped `write(1, ptr, chunk.length)` via `MuslRustX86.write_stdout_clamped_fnSpecAt`,
    supporting arbitrary `0 < chunk.length < 2^64` with `tlsRes (some tp)` framed across. -/
private theorem write_stdout_clamped_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (hIoPl : MuslRustX86IoPlacement pl)
    (hIoCode : ctx ⊢ ioCodeBundle pl)
    {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8))
    (hPos : 0 < chunk.length) (hLt64 : chunk.length < 2 ^ 64)
    (tp : BitVec 64) :
    let cfg := VerifiedLibraries.MuslRustX86.pureMemCfg onExit oom onFault
    FnSpecAt cfg (pl.symAddr "write") ctx
      (posixWriteStdoutFnSpec ptr (BitVec.ofNat 64 chunk.length)
        (X86.stdoutOwn outCur ∗ X86.ptsTo ptr dq chunk)
        (fun n => X86.stdoutOwn (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk)
        48 (some tp)) := by
  intro cfg
  rw [hIoPl.write_addr]
  have hBase := VerifiedLibraries.MuslRustX86.write_stdout_clamped_fnSpecAt
    (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    (buf := ptr) (q := dq) (bufBs := chunk) (oldOut := outCur) hIoPl
  have hCtx := fnSpecAt_weaken_ctx hIoCode hBase
  have hTls := fnSpecAt_lift_tls (some tp) rfl hCtx
  refine FnSpec.weaken (Nat.le_refl 48) (fun args => ?_) (fun _ rets => ?_) hTls
  · dsimp only [posixWriteStdoutFnSpec, VerifiedLibraries.MuslRustX86.writeStdoutClampedFnSpec]
    split
    · refine X86.pure_sepConj_elim_left fun ⟨hFd, hPtr, hCnt, _⟩ => ?_
      have hCntNat : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
      have hNonNil : chunk ≠ [] := fun h => by simp [h] at hPos
      refine X86.pure_sepConj_intro_left
        ⟨by rw [hFd]; decide, hPtr, by rw [hCnt]; exact hCntNat, fun h => absurd h hNonNil⟩ ?_
      sep_perm
    · exact X86.pure_elim False.elim
  · dsimp only [posixWriteStdoutFnSpec, VerifiedLibraries.MuslRustX86.writeStdoutClampedFnSpec]
    refine X86.pure_sepConj_elim_left fun hRet => ?_
    let n := Nat.min chunk.length AsmCore.MAX_RW_COUNT
    have hNLeMax : n ≤ AsmCore.MAX_RW_COUNT := Nat.min_le_right _ _
    have hNLeChunk : n ≤ chunk.length := Nat.min_le_left _ _
    have hMaxLt : AsmCore.MAX_RW_COUNT < 2 ^ 64 := by decide
    have hNPos : 1 ≤ n := by
      have : 1 ≤ AsmCore.MAX_RW_COUNT := by decide
      exact Nat.le_min.mpr ⟨hPos, this⟩
    have hNToNat : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hNLeMax hMaxLt)]
    have hLenToNat : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt64]
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (BitVec.ofNat 64 n))
    rw [hNToNat]
    refine X86.pure_sepConj_intro_left ⟨hRet, by omega, by omega⟩ ?_
    sep_perm

private theorem hb_memcpy_generic_fnSpecAt {cfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} {tls : Option (BitVec 64)}
    (hProg : cfg.prog = X86.Program.pureMem)
    (hMemPl : MuslRustX86MemPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8))
    (hEq : dstOld.length = srcBs.length) (hLt : srcBs.length < 2 ^ 64) :
    FnSpecAt cfg (pl.symAddr "memcpy") ctx
      (memcpyGenericFnSpec dst src (BitVec.ofNat 64 srcBs.length)
        (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
        (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs)
        0 tls) := by
  have hBase := VerifiedLibraries.MuslRustX86.memcpy_fnSpecAt (cfg := cfg) (pl := pl)
    dst src dq srcBs dstOld hProg
  have hCtx := fnSpecAt_weaken_ctx hCode hBase
  have hTls := fnSpecAt_lift_tls tls rfl hCtx
  rw [hMemPl.memcpy_addr]
  refine FnSpec.weaken (Nat.le_refl 0) (fun args => ?_) (fun _ _ => by
    dsimp only [memcpyGenericFnSpec, VerifiedLibraries.MuslRustX86.memcpyFnSpec]; sep_perm) hTls
  dsimp only [memcpyGenericFnSpec, VerifiedLibraries.MuslRustX86.memcpyFnSpec]
  split
  · refine X86.pure_sepConj_elim_left fun ⟨hd, hs, hlen⟩ => ?_
    refine X86.Entails.trans (X86.sepConj_mono ptsTo_addr_add_le_io ptsTo_addr_add_le_io) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜dst.toNat + dstOld.length ≤ 2 ^ 64⌝ ∗ ⌜src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs) ?_
    refine X86.pure_sepConj_elim_left fun hbdD => X86.pure_sepConj_elim_left fun hbdS => ?_
    exact X86.pure_sepConj_intro_left
      ⟨hd, hs, by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt], hEq, by omega, hbdS⟩
      (by sep_perm)
  · exact X86.pure_elim False.elim

private theorem hb_memmove_zero_fnSpecAt {cfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} {tls : Option (BitVec 64)}
    (hProg : cfg.prog = X86.Program.pureMem)
    (hMemPl : MuslRustX86MemPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
    (dst src : BitVec 64) (P : X86.SepProp) :
    FnSpecAt cfg (pl.symAddr "memmove") ctx (memmoveZeroFnSpec dst src P 0 tls) := by
  have hBase := VerifiedLibraries.MuslRustX86.memmove_fnSpecAt (cfg := cfg) (pl := pl)
    dst src .full [] [] hProg hMemPl
  have hCtx := fnSpecAt_weaken_ctx hCode hBase
  have hTls := fnSpecAt_lift_tls tls rfl hCtx
  rw [hMemPl.memmove_addr]
  refine FnSpec.weaken (Nat.le_refl 0) (fun args => ?_) (fun _ _ => ?_) (FnSpec.frame P hTls)
  · dsimp only [memmoveZeroFnSpec, FnSpec.withFrame, VerifiedLibraries.MuslRustX86.memmoveFnSpec,
      VerifiedLibraries.MuslRustX86.memcpyFnSpec]
    split
    · rename_i d s len _ _ _
      refine X86.pure_sepConj_elim_left fun ⟨hd, hs, h0⟩ => ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left
        (⟨hd, hs, by rw [h0]; rfl, rfl,
          by simp only [List.length_nil, Nat.add_zero]; exact Nat.le_of_lt dst.isLt,
          by simp only [List.length_nil, Nat.add_zero]; exact Nat.le_of_lt src.isLt⟩ :
          d = dst ∧ s = src ∧ len.toNat = ([] : List (BitVec 8)).length ∧
          ([] : List (BitVec 8)).length = ([] : List (BitVec 8)).length ∧
          dst.toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 ∧
          src.toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64)
        X86.Entails.rfl) ?_
      simp only [X86.ptsTo_nil]; sep_perm
    · exact X86.pure_elim False.elim
  · dsimp only [memmoveZeroFnSpec, FnSpec.withFrame, VerifiedLibraries.MuslRustX86.memmoveFnSpec,
      VerifiedLibraries.MuslRustX86.memcpyFnSpec]
    simp only [X86.ptsTo_nil]; sep_perm

private theorem hb_memcpy_uninit_stdin_fnSpecAt {cfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp}
    (hProg : cfg.prog = X86.Program.pureMem)
    (hMemPl : MuslRustX86MemPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hMemcpyDef : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (dst src : BitVec 64) (bs : List (BitVec 8)) (remUninit : Nat)
    (hLe : bs.length ≤ remUninit) (hLt64 : remUninit < 2 ^ 64) :
    FnSpecAt cfg (pl.codeTargetBase (.sym "memcpy" false)) ctx
      (cMemcpyBytesFnSpec dst src bs.length
        (X86.ptsTo src .full bs ∗ X86.ptsToUninit dst remUninit)
        (X86.ptsTo src .full bs ∗ X86.ptsTo dst .full bs ∗
         X86.ptsToUninit (dst + BitVec.ofNat 64 bs.length) (remUninit - bs.length))
        4608 none) := by
  have hBase := VerifiedLibraries.MuslRustX86.memcpy_uninit_fnSpecAt (cfg := cfg) (pl := pl)
    dst src .full bs hProg
  have hCtx := fnSpecAt_weaken_ctx hCode hBase
  have hAddr : pl.codeTargetBase (.sym "memcpy" false) = pl.atomAddr memcpyAtom.id := by
    simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      hMemcpyDef, hMemPl.memcpy_addr]; rfl
  rw [hAddr]
  have hFrame := FnSpec.frame
    (X86.ptsToUninit (dst + BitVec.ofNat 64 bs.length) (remUninit - bs.length)) hCtx
  refine FnSpec.weaken (by dsimp only [FnSpec.withFrame, VerifiedLibraries.MuslRustX86.memcpyUninitFnSpec]; omega)
    (fun args => ?_) (fun _ rets => ?_) hFrame
  · dsimp only [cMemcpyBytesFnSpec, FnSpec.withFrame, VerifiedLibraries.MuslRustX86.memcpyUninitFnSpec]
    split
    · refine X86.pure_sepConj_elim_left fun ⟨hd, hs, hlen⟩ => ?_
      have hSplit : X86.ptsToUninit dst remUninit =
          (X86.ptsToUninit dst bs.length ∗
           X86.ptsToUninit (dst + BitVec.ofNat 64 bs.length) (remUninit - bs.length)) := by
        have h := X86.ptsToUninit_add (addr := dst) (n := bs.length) (m := remUninit - bs.length)
          (by omega)
        rwa [Nat.add_sub_cancel' hLe] at h
      rw [hSplit]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ X86.ptsTo src .full bs ∗ X86.ptsToUninit dst bs.length ∗ _) ?_
      refine X86.Entails.trans
        (X86.sepConj_mono ptsTo_addr_add_le_io (X86.sepConj_mono ptsToUninit_addr_add_le_io X86.Entails.rfl)) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜src.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ⌜dst.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _) ?_
      refine X86.pure_sepConj_elim_left fun hbdS => X86.pure_sepConj_elim_left fun hbdD => ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo src .full bs ∗ X86.ptsToUninit dst bs.length) ∗
            X86.ptsToUninit (dst + BitVec.ofNat 64 bs.length) (remUninit - bs.length)) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.pure_sepConj_intro_left
        ⟨hd, hs, by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe hLt64)], hbdD, hbdS⟩
        (by sep_perm)
    · exact X86.pure_elim False.elim
  · dsimp only [cMemcpyBytesFnSpec, FnSpec.withFrame, VerifiedLibraries.MuslRustX86.memcpyUninitFnSpec]
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜rets = [Val.int W.w64 dst]⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun _ => by sep_perm

private theorem hb_read_stdin_uninit_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement} {ctx : X86.SepProp}
    (hIoPl : MuslRustX86IoPlacement pl)
    (hIoCode : ctx ⊢ ioCodeBundle pl)
    (hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false)
    (buf : BitVec 64) (reqLen totalUninit : Nat) (rem : List (BitVec 8))
    (PExtra : X86.SepProp) (stk : Nat)
    (hPos : 0 < reqLen) (hLe : reqLen ≤ totalUninit) (hLt64 : totalUninit < 2 ^ 64)
    (hStk : 48 ≤ stk) :
    let cfg := VerifiedLibraries.MuslRustX86.pureMemCfg onExit oom onFault
    let n := min (min reqLen AsmCore.MAX_RW_COUNT) rem.length
    FnSpecAt cfg (pl.codeTargetBase (.sym "read" false)) ctx
      (cReadFd0FnSpec buf reqLen n
        (X86.ptsToUninit buf totalUninit ∗ X86.stdinOwn rem ∗ PExtra)
        (X86.ptsTo buf .full (rem.take n) ∗
         X86.ptsToUninit (buf + BitVec.ofNat 64 n) (totalUninit - n) ∗
         X86.stdinOwn (rem.drop n) ∗ PExtra)
        stk none) := by
  intro cfg n
  have hBase := VerifiedLibraries.MuslRustX86.read_stdin_uninit_clamped_fnSpecAt
    (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    (buf := buf) (bufLen := reqLen) (rem := rem) hIoPl
  have hCtx := fnSpecAt_weaken_ctx hIoCode hBase
  have hAddr : pl.codeTargetBase (.sym "read" false) = pl.atomAddr VerifiedLibraries.MuslRustX86.readAtomId := by
    simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      hReadDef, hIoPl.read_addr]
  rw [hAddr]
  have hFrame := FnSpec.frame
    (X86.ptsToUninit (buf + BitVec.ofNat 64 reqLen) (totalUninit - reqLen) ∗ PExtra) hCtx
  refine FnSpec.weaken (by dsimp only [FnSpec.withFrame, VerifiedLibraries.MuslRustX86.readStdinUninitClampedFnSpec]; exact hStk)
    (fun args => ?_) (fun _ rets => ?_) hFrame
  · dsimp only [cReadFd0FnSpec, FnSpec.withFrame, VerifiedLibraries.MuslRustX86.readStdinUninitClampedFnSpec]
    split
    · refine X86.pure_sepConj_elim_left fun ⟨hfd, hbuf, hcnt⟩ => ?_
      have hSplit : X86.ptsToUninit buf totalUninit =
          (X86.ptsToUninit buf reqLen ∗
           X86.ptsToUninit (buf + BitVec.ofNat 64 reqLen) (totalUninit - reqLen)) := by
        have h := X86.ptsToUninit_add (addr := buf) (n := reqLen) (m := totalUninit - reqLen) (by omega)
        rwa [Nat.add_sub_cancel' hLe] at h
      rw [hSplit]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToUninit buf reqLen ∗ X86.stdinOwn rem) ∗
            (X86.ptsToUninit (buf + BitVec.ofNat 64 reqLen) (totalUninit - reqLen) ∗ PExtra)) ?_
      refine X86.sepConj_mono_left _ ?_
      refine X86.pure_sepConj_intro_left
        ⟨by rw [hfd]; rfl, hbuf,
         by rw [hcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe hLt64)],
         fun h0 => absurd h0 (by omega)⟩
        X86.Entails.rfl
    · exact X86.pure_elim False.elim
  · dsimp only [cReadFd0FnSpec, FnSpec.withFrame, VerifiedLibraries.MuslRustX86.readStdinUninitClampedFnSpec]
    have hLenEq : (rem.take (min reqLen AsmCore.MAX_RW_COUNT)).length = n := by
      simp only [List.length_take, n]
    have hTakeEq : rem.take (min reqLen AsmCore.MAX_RW_COUNT) = rem.take n := by
      have h1 : n ≤ min reqLen AsmCore.MAX_RW_COUNT := Nat.min_le_left _ _
      by_cases h2 : min reqLen AsmCore.MAX_RW_COUNT ≤ rem.length
      · have : n = min reqLen AsmCore.MAX_RW_COUNT := by dsimp only [n]; omega
        rw [this]
      · have : n = rem.length := by dsimp only [n]; omega
        rw [this, List.take_length, List.take_of_length_le (by omega)]
    rw [hLenEq, hTakeEq]
    have hJoin : (X86.ptsToUninit (buf + BitVec.ofNat 64 n) (reqLen - n) ∗
        X86.ptsToUninit (buf + BitVec.ofNat 64 reqLen) (totalUninit - reqLen)) =
        X86.ptsToUninit (buf + BitVec.ofNat 64 n) (totalUninit - n) := by
      have hNLeReq : n ≤ reqLen := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
      have h := X86.ptsToUninit_add (addr := buf + BitVec.ofNat 64 n)
        (n := reqLen - n) (m := totalUninit - reqLen) (by omega)
      rw [show (buf + BitVec.ofNat 64 n) + BitVec.ofNat 64 (reqLen - n) =
          buf + BitVec.ofNat 64 reqLen by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hNLeReq],
        show reqLen - n + (totalUninit - reqLen) = totalUninit - n by omega] at h
      exact h.symm
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
          X86.ptsTo buf .full (rem.take n) ∗
          (X86.ptsToUninit (buf + BitVec.ofNat 64 n) (reqLen - n) ∗
           X86.ptsToUninit (buf + BitVec.ofNat 64 reqLen) (totalUninit - reqLen)) ∗
          X86.stdinOwn (rem.drop n) ∗ PExtra) ?_
    rw [hJoin]; sep_perm

private theorem hb_memset_uninit_of_musl {cfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} {tls : Option (BitVec 64)}
    (hProg : cfg.prog = X86.Program.pureMem)
    (hMemPl : MuslRustX86MemPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded memsetAtom pl)
    (dst : BitVec 64) (b : BitVec 8) (n : Nat) :
    FnSpecAt cfg (pl.symAddr "memset") ctx (memsetUninitFnSpec dst b n 0 tls) := by
  have hBase := VerifiedLibraries.MuslRustX86.memset_uninit_fnSpecAt (cfg := cfg) (pl := pl)
    dst b n hProg
  have hCtx := fnSpecAt_weaken_ctx hCode hBase
  have hTls := fnSpecAt_lift_tls tls rfl hCtx
  rw [hMemPl.memset_addr]
  refine FnSpec.weaken (Nat.le_refl 0) (fun args => ?_) (fun _ _ => X86.Entails.rfl) hTls
  dsimp only [memsetUninitFnSpec, memsetUninitV4Spec, VerifiedLibraries.MuslRustX86.memsetUninitFnSpec]
  split
  · refine X86.pure_sepConj_elim_left fun ⟨hp, hc, hlen⟩ => ?_
    refine X86.Entails.trans ptsToUninit_addr_add_le_io ?_
    refine X86.pure_sepConj_elim_left fun hbd => ?_
    exact X86.pure_sepConj_intro_left ⟨hp, hc, hlen, hbd⟩ X86.Entails.rfl
  · exact X86.pure_elim False.elim

private theorem hb_memset_full_of_musl {cfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} {tls : Option (BitVec 64)}
    (hProg : cfg.prog = X86.Program.pureMem)
    (hMemPl : MuslRustX86MemPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded memsetAtom pl)
    (dst : BitVec 64) (oldBs : List (BitVec 8)) :
    FnSpecAt cfg (pl.symAddr "memset") ctx (memsetFullFnSpec dst Pure.TAG_EMPTY oldBs 0 tls) := by
  have hBase := VerifiedLibraries.MuslRustX86.memset_fnSpecAt (cfg := cfg) (pl := pl)
    dst Pure.TAG_EMPTY oldBs hProg
  have hCtx := fnSpecAt_weaken_ctx hCode hBase
  have hTls := fnSpecAt_lift_tls tls rfl hCtx
  rw [hMemPl.memset_addr]
  refine FnSpec.weaken (Nat.le_refl 0) (fun args => ?_) (fun _ _ => X86.Entails.rfl) hTls
  dsimp only [memsetFullFnSpec, memsetFullV4Spec, VerifiedLibraries.MuslRustX86.memsetFnSpec]
  split
  · refine X86.pure_sepConj_elim_left fun ⟨hp, hc, hlen⟩ => ?_
    refine X86.Entails.trans ptsTo_addr_add_le_io ?_
    refine X86.pure_sepConj_elim_left fun hbd => ?_
    exact X86.pure_sepConj_intro_left ⟨hp, hc, hlen, hbd⟩ X86.Entails.rfl
  · exact X86.pure_elim False.elim

private theorem hb_memmove_disjoint_of_musl {cfg : X86.RunCfg} {pl : LinkPlacement}
    {ctx : X86.SepProp} {tls : Option (BitVec 64)}
    (hProg : cfg.prog = X86.Program.pureMem)
    (hMemPl : MuslRustX86MemPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
    (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8)) :
    FnSpecAt cfg (pl.symAddr "memmove") ctx (memmoveDisjointFnSpec dst src dstOld srcBs 0 tls) := by
  have hBase := VerifiedLibraries.MuslRustX86.memmove_fnSpecAt (cfg := cfg) (pl := pl)
    dst src .full srcBs dstOld hProg hMemPl
  have hCtx := fnSpecAt_weaken_ctx hCode hBase
  have hTls := fnSpecAt_lift_tls tls rfl hCtx
  rw [hMemPl.memmove_addr]
  refine FnSpec.weaken (Nat.le_refl 0) (fun args => ?_) (fun _ _ => X86.Entails.rfl) hTls
  dsimp only [memmoveDisjointFnSpec, memmoveDisjointV4Spec,
    VerifiedLibraries.MuslRustX86.memmoveFnSpec, VerifiedLibraries.MuslRustX86.memcpyFnSpec]
  split
  · refine X86.pure_sepConj_elim_left fun ⟨hd, hs, hlen, hdl⟩ => ?_
    refine X86.Entails.trans (X86.sepConj_mono ptsTo_addr_add_le_io ptsTo_addr_add_le_io) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜dst.toNat + dstOld.length ≤ 2 ^ 64⌝ ∗ ⌜src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          X86.ptsTo dst .full dstOld ∗ X86.ptsTo src .full srcBs) ?_
    refine X86.pure_sepConj_elim_left fun hbdDst => X86.pure_sepConj_elim_left fun hbdSrc => ?_
    exact X86.pure_sepConj_intro_left ⟨hd, hs, hlen, hdl, by omega, hbdSrc⟩ X86.Entails.rfl
  · exact X86.pure_elim False.elim

private theorem hb_rust_no_alloc_shim_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hSym : pl.symAddr rustNoAllocShimSym = pl.atomAddr rustNoAllocShimAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimFnSpec tls) := by
  rw [hSym]
  intro rb retAddr cap _ _ _
  have hBytes : rustNoAllocShimAtom.bytes = [0xC3#8] := by decide
  have hNoRel : rustNoAllocShimAtom.relocs = [] := by decide
  have hCodeAt : ctx ⊢ X86.codeAt (pl.atomAddr rustNoAllocShimAtom.id) [0xC3#8] := by
    rw [← hBytes]
    exact X86.Entails.trans hCode (codeAtomLoaded_bytes_noReloc hNoRel)
  have hStep := X86.step_ret (cfg := runCfg) (pc := pl.atomAddr rustNoAllocShimAtom.id)
    (retAddr := retAddr) (rb := rb) (q := .full) (hNoExt _)
  have hFramed := X86.reaches_frame
    (tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.stackBytes (rb.readReg64 .rsp) cap) hStep
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.mono_post (fun pc' => ?_) hFramed)
  · dsimp only [rustNoAllocShimFnSpec, rustNoAllocShimV4Spec, X86.retSlot]
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCodeAt) ?_
    sep_perm
  · dsimp only [rustNoAllocShimFnSpec, rustNoAllocShimV4Spec, X86.retSlot]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜pc' = retAddr⌝ ∗
        (X86.regsOwn (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) ∗
          X86.ptsToU64 (rb.readReg64 .rsp) .full retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (tlsRes tls ∗ x86V4Arch.ditInv .erased))) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)))
    have hPres : SysvPreserved sysv6Cc rb (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) := by
      refine ⟨rfl, rfl, fun loc hmem => ?_⟩
      simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine X86.pure_sepConj_intro_left hPres ?_
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_elim_left _ _))) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
    refine X86.Entails.trans
      (X86.pure_sepConj_intro_left
        (⟨_, rfl⟩ : ∃ v, readCallConvRets sysv6Cc
          (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) = [v])
        X86.Entails.rfl) ?_
    sep_perm

private theorem hb_rust_no_alloc_shim_tls_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hSym : pl.symAddr rustNoAllocShimSym = pl.atomAddr rustNoAllocShimAtom.id)
    (hCode : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimTlsFnSpec 0 tls) := by
  have hBase := hb_rust_no_alloc_shim_fnSpecAt (runCfg := runCfg) (tls := tls) hSym hCode hNoExt
  refine FnSpec.weaken (Nat.le_refl 0) (fun _ => X86.Entails.rfl) (fun _ _ => ?_) hBase
  dsimp only [rustNoAllocShimFnSpec, rustNoAllocShimV4Spec, rustNoAllocShimTlsFnSpec]
  exact X86.pure_elim fun _ => X86.Entails.rfl

/-- Materialize `X86.ptsToUninit p 1024` into `stdoutBufMem p 1024 []` in a `rustAllocBytesOkFnSpec`
    postcondition via `X86.ptsToUninit_to_ptsTo`, preserving `⌜p ≠ 0#64⌝`. -/
private theorem rustAlloc_1024_to_stdoutBufMem {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx P : X86.SepProp} {Q : BitVec 64 → X86.SepProp} {stk : Nat} {tls : Option (BitVec 64)}
    (hAlloc : FnSpecAt runCfg addr ctx
      (rustAllocBytesOkFnSpec 1024 P
        (fun p => ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 1024 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsToUninit p 1024 ∗ Q p) stk tls)) :
    FnSpecAt runCfg addr ctx
      (rustAllocBytesOkFnSpec 1024 P (fun p => stdoutBufMem p 1024 [] ∗ ⌜p ≠ 0#64⌝ ∗ Q p) stk tls) := by
  intro rb retAddr cap hAl hDf hCap
  have hRun := hAlloc rb retAddr cap hAl hDf hCap
  dsimp only [rustAllocBytesOkFnSpec] at hRun ⊢
  refine X86.Reaches.bind_at hRun ?_
  refine X86.reaches_exists_elim fun rb' => ?_
  refine X86.reaches_pure_elim fun hPres => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (∃ₛ p : BitVec 64,
          ⌜readCallConvRets VerifiedLibraries.RustStdX86.sysv6Cc rb' = [.int .w64 p] ∧ p ≠ 0#64⌝ ∗
          ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 1024 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsToUninit p 1024 ∗ Q p) ∗ _) ?_
  refine reaches_exists_sep_elim fun p => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜readCallConvRets VerifiedLibraries.RustStdX86.sysv6Cc rb' = [.int .w64 p] ∧ p ≠ 0#64⌝ ∗
        ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 1024 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        X86.ptsToUninit p 1024 ∗ _) ?_
  refine X86.reaches_pure_elim fun hRet => X86.reaches_pure_elim fun ⟨hNe, _, _⟩ => ?_
  refine X86.Reaches.ptsToUninit_to_ptsTo p 1024 fun raw hRawLen => ?_
  refine X86.Reaches.mono_pre ?_ (X86.Reaches.refl runCfg retAddr _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.pure_sepConj_intro_left hPres ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        (X86.ptsTo p .full raw ∗ Q p)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ p)
  refine X86.pure_sepConj_intro_left hRet ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.pure_sepConj_intro_left hNe X86.Entails.rfl)) ?_
  refine X86.sepConj_mono_left _ ?_
  dsimp only [stdoutBufMem]
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ raw)
  exact X86.pure_sepConj_intro_left ⟨hRawLen, rfl⟩ X86.Entails.rfl

/-! ## 3. Bundled I/O + Task-Local Link Environment (`HashbrownIoEnv`) -/

/-- Bundled persistent code, read-only data, GOT, and placement hypotheses required to link
    `hashbrown_cli::main`, `std::rt::lang_start::{{closure}}`, and `drop_glue<LineWriter<StdoutRaw>>`. -/
public structure HashbrownIoEnv
    (onExit : AsmCore.Process.ProcessOutcome → Prop) (oom : X86.State → Prop)
    (onFault : String → Prop) (pl : LinkPlacement) (ctx : X86.SepProp) : Prop where
  allocEnv : HbRustAllocEnv pl ctx
  stdoutBase : StdoutPrintBaseEnv (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl ctx
  stdoutCold : StdoutColdInitEnv pl ctx
  stdoutU64 : StdoutU64FmtEnv pl ctx .discarded
  hIoPl : MuslRustX86IoPlacement pl
  hMemPl : MuslRustX86MemPlacement pl
  hIoCode : ctx ⊢ ioCodeBundle pl
  hMemCode : ctx ⊢ memCodeBundle pl
  hCodeMemset : ctx ⊢ CodeAtomLoaded memsetAtom pl
  -- Stdin + RawVec growth atoms, symbols, & GOT
  hStdinAddr : pl.symAddr stdinSym =
    pl.atomAddr VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtomId
  hStdinReadToEndAddr : pl.symAddr stdinReadToEndSym = pl.atomAddr stdinReadToEndAtom.id
  hStdinNe : stdinInstanceAddr pl ≠ 0#64
  hCodeStdin : ctx ⊢ CodeAtomLoaded
    VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtom pl
  hCodeStdinInit : ctx ⊢ CodeAtomLoaded onceLockInitStdinAtom pl
  hCodeStdinClosure : ctx ⊢ CodeAtomLoaded
    VerifiedLibraries.RustStdX86.rNCINvMs0_NtNtCsiaXzZB6mOEP_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtNtBa_6poison5mutex5MutexINtNtNtNtBc_2io8buffered9bufreader9BufReaderNtNtB2g_5stdio8StdinRawEEE10initializeNCINvB1a_11get_or_initNCNvB2T_5stdin0E0zE0E0BcAtom pl
  hVtableStdin : ctx ⊢ RODataAtomLoaded
    VerifiedLibraries.RustStdX86.lanon_0563f8ce440dee261f897387ebbb08db_7Atom pl
  hCodeStdinReadToEnd : ctx ⊢ CodeAtomLoaded stdinReadToEndAtom pl
  hCodeBufReader : ctx ⊢ CodeAtomLoaded bufReaderAtom pl
  hCodeDefaultRead : ctx ⊢ CodeAtomLoaded defaultReadAtom pl
  hCodeProbe : ctx ⊢ CodeAtomLoaded probeAtom pl
  hCodeDoReserve : ctx ⊢ CodeAtomLoaded
    VerifiedLibraries.RustStdX86.rINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3stdAtom pl
  hCodeFinishGrow : ctx ⊢ CodeAtomLoaded
    VerifiedLibraries.RustStdX86.rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtom pl
  hPanicDef : pl.isUndefWeakTarget (.sym globalPanicCountSym false) = false
  hPanicGot : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false)
  hReadDef : pl.isUndefWeakTarget (.sym "read" false) = false
  hReadGot : ctx ⊢ GotSlotFrozen pl (.sym "read" false)
  hReallocDef : pl.isUndefWeakTarget (.sym rustReallocSym false) = false
  hReallocGot : ctx ⊢ GotSlotFrozen pl (.sym rustReallocSym false)
  -- `drop_glue<LineWriter<StdoutRaw>>`
  hCodeDropGlue : ctx ⊢ CodeAtomLoaded dropGlueLineWriterStdoutAtom pl
  hDeallocGotDef : pl.isUndefWeakTarget (.sym rustDeallocGotSym false) = false
  hDeallocGot : ctx ⊢ GotSlotFrozen pl (.sym rustDeallocGotSym false)
  -- Task-local `Hashbrown` symbol-to-atom bindings
  hSymNoAllocShim : pl.symAddr rustNoAllocShimSym = pl.atomAddr rustNoAllocShimAtom.id
  hCodeNoAllocShim : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl
  hSymPrint : pl.symAddr printSym = pl.atomAddr stdioPrintAtom.id
  hSymDispUsize : pl.symAddr displayUsizeSym =
    pl.atomAddr VerifiedLibraries.RustStdX86.rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtomId
  hSymNew : pl.symAddr "hashbrown_new" = pl.atomAddr hbNewAtom.id
  hSymLen : pl.symAddr "hashbrown_len" = pl.atomAddr hbLenAtom.id
  hSymIsEmpty : pl.symAddr "hashbrown_is_empty" = pl.atomAddr hbIsEmptyAtom.id
  hSymClear : pl.symAddr "hashbrown_clear" = pl.atomAddr hbClearAtom.id
  hSymDrop : pl.symAddr "hashbrown_drop" = pl.atomAddr hbDropAtom.id
  hSymWithCap : pl.symAddr "hashbrown_with_capacity" = pl.atomAddr hbWithCapacityAtom.id
  hSymContains : pl.symAddr "hashbrown_contains_key" = pl.atomAddr hbContainsKeyAtom.id
  hSymGet : pl.symAddr "hashbrown_get" = pl.atomAddr hbGetAtom.id
  hSymRemove : pl.symAddr "hashbrown_remove" = pl.atomAddr hbRemoveAtom.id
  hSymInsert : pl.symAddr "hashbrown_insert" = pl.atomAddr hbInsertAtom.id
  hSymRR : pl.symAddr reserveRehashSym = pl.atomAddr reserveRehashAtom.id
  hSymStderrW : pl.symAddr stderrWriteAllSym = pl.atomAddr stderrWriteAllAtom.id
  hSymStderrRefW : pl.symAddr stderrRefWriteAllSym = pl.atomAddr stderrRefWriteAllAtom.id
  -- Task-local code atoms
  hCodeNew : ctx ⊢ CodeAtomLoaded hbNewAtom pl
  hCodeLen : ctx ⊢ CodeAtomLoaded hbLenAtom pl
  hCodeIsEmpty : ctx ⊢ CodeAtomLoaded hbIsEmptyAtom pl
  hCodeClear : ctx ⊢ CodeAtomLoaded hbClearAtom pl
  hCodeDrop : ctx ⊢ CodeAtomLoaded hbDropAtom pl
  hCodeWithCap : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl
  hCodeContains : ctx ⊢ CodeAtomLoaded hbContainsKeyAtom pl
  hCodeGet : ctx ⊢ CodeAtomLoaded hbGetAtom pl
  hCodeRemove : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl
  hCodeInsert : ctx ⊢ CodeAtomLoaded hbInsertAtom pl
  hCodeRR : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl
  hCodeParseCmd : ctx ⊢ CodeAtomLoaded parseCommandAtom pl
  hCodeStripPrefix : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl
  hCodeBytesEq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl
  hCodeSplitOnce : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl
  hCodeParseU64 : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl
  hCodePrintU64 : ctx ⊢ CodeAtomLoaded printU64Atom pl
  hCodePrintBool : ctx ⊢ CodeAtomLoaded printBoolAtom pl
  hCodeStderrW : ctx ⊢ CodeAtomLoaded stderrWriteAllAtom pl
  hCodeStderrRefW : ctx ⊢ CodeAtomLoaded stderrRefWriteAllAtom pl
  hCodeUnixStderrW : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl
  hCodeRustMain : ctx ⊢ CodeAtomLoaded rustMainAtom pl
  hCodeBacktrace : ctx ⊢ CodeAtomLoaded backtraceAtom pl
  hCodeLangStartClosure : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl
  -- Task-local read-only data atoms, alignment, & GOT
  hTmplDef : pl.isUndefWeakTarget (.atom hbNewTemplateDataAtom.id 0) = false
  hTmplRo : ctx ⊢ RODataAtomLoaded hbNewTemplateDataAtom pl
  hEmptyCtrlDef : pl.isUndefWeakTarget (.atom hbEmptyCtrlDataAtom.id 0) = false
  hEmptyCtrlRo : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl
  hCtrlNe : pl.atomAddr hbEmptyCtrlDataAtom.id ≠ 0#64
  hCtrlAl : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat % 16 = 0
  hCtrlBd : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat + 16 ≤ 2 ^ 64
  hCstDef : pl.isUndefWeakTarget (.atom cst16_off0AtomId 0) = false
  hCstRo : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl
  hCstAlign : (pl.atomAddr cst16_off0AtomId).toNat % 16 = 0
  hSwitchTable : ctx ⊢ RODataAtomLoaded rustMainSwitchTableAtom pl
  hPrintU64Str : ctx ⊢ RODataAtomLoaded printU64StrAtom pl
  hTrueStrRo : ctx ⊢ RODataAtomLoaded cliTrueStrDataAtom pl
  hFalseStrRo : ctx ⊢ RODataAtomLoaded cliFalseStrDataAtom pl
  hNoneStrRo : ctx ⊢ RODataAtomLoaded cliNoneStrAtom pl
  hInvalidCmdStrRo : ctx ⊢ RODataAtomLoaded cliInvalidCmdStrAtom pl
  hTooLongStrRo : ctx ⊢ RODataAtomLoaded cliLineTooLongStrAtom pl
  hInvCmdVa : (pl.atomAddr cliInvalidCmdStrAtom.id).toNat + 23 ≤ X86_USER_VA_LIMIT.toNat
  hTooLongVa : (pl.atomAddr cliLineTooLongStrAtom.id).toNat + 21 ≤ X86_USER_VA_LIMIT.toNat
  hCmdStrings : CliCmdStringsCtx pl ctx
  hRRDef : pl.isUndefWeakTarget (.sym reserveRehashSym false) = false
  hCapOvfDef : pl.isUndefWeakTarget (.sym hbCapOverflowSym false) = false
  hAllocErrDef : pl.isUndefWeakTarget (.sym hbAllocErrSym false) = false
  hDeallocDef : pl.isUndefWeakTarget (.sym rustDeallocSym false) = false
  hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false
  hMemsetGot : ctx ⊢ GotSlotFrozen pl (.sym "memset" false)
  hTrueDef : pl.isUndefWeakTarget (.atom cliTrueStrDataAtom.id 0) = false
  hFalseDef : pl.isUndefWeakTarget (.atom cliFalseStrDataAtom.id 0) = false
  hPrintDef : pl.isUndefWeakTarget (.sym printSym false) = false
  hDispDef : pl.isUndefWeakTarget (.sym displayUsizeSym false) = false
  hStderrRefDef : pl.isUndefWeakTarget (.sym stderrRefWriteAllSym false) = false
  hStderrRefGot : ctx ⊢ GotSlotFrozen pl (.sym stderrRefWriteAllSym false)
  hStdinDef : pl.isUndefWeakTarget (.sym stdinSym false) = false
  hReadToEndDef : pl.isUndefWeakTarget (.sym stdinReadToEndSym false) = false
  hErrDropDef : pl.isUndefWeakTarget (.sym ioErrCustomDropSym false) = false
  hNewDef : pl.isUndefWeakTarget (.sym "hashbrown_new" false) = false
  hRemoveDef : pl.isUndefWeakTarget (.sym "hashbrown_remove" false) = false
  hStderrWDef : pl.isUndefWeakTarget (.sym stderrWriteAllSym false) = false
  hContainsDef : pl.isUndefWeakTarget (.sym "hashbrown_contains_key" false) = false
  hGetDef : pl.isUndefWeakTarget (.sym "hashbrown_get" false) = false
  hIsEmptyDef : pl.isUndefWeakTarget (.sym "hashbrown_is_empty" false) = false
  hInsertDef : pl.isUndefWeakTarget (.sym "hashbrown_insert" false) = false
  hDropDef : pl.isUndefWeakTarget (.sym "hashbrown_drop" false) = false
  hWithCapDef : pl.isUndefWeakTarget (.sym "hashbrown_with_capacity" false) = false
  hLenDef : pl.isUndefWeakTarget (.sym "hashbrown_len" false) = false
  hClearDef : pl.isUndefWeakTarget (.sym "hashbrown_clear" false) = false
  hStderrInstDef : pl.isUndefWeakTarget (.sym stderrInstanceSym false) = false

/-! ## 4. `DefaultReadStream` over `PoolInitHeap` (`k = 1 → 2`) -/

/-- Absorb `s.tls = some tp` into the precondition/postcondition so a `tls := none` caller
    carrying `tlsRes (some tp)` in its frame can call a `tls := some tp` callee. -/
private theorem fnSpecAt_tls_to_pre {runCfg : X86.RunCfg} {addr tp : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hTls : s.tls = some tp)
    (h : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx
      { cc := s.cc, stackNeed := s.stackNeed, lm := s.lm, tls := none
        spec := { cc := s.spec.cc
                  pre := fun args => tlsRes (some tp) ∗ s.spec.pre args
                  post := fun args rets => tlsRes (some tp) ∗ s.spec.post args rets } } := by
  intro rb retAddr cap hAl hDf hCap
  dsimp only [] at hCap ⊢
  have hRun := X86.reaches_frame (tlsRes (some tp)) (h rb retAddr cap hAl hDf hCap)
  rw [hTls] at hRun
  have hDup : tlsRes (some tp) ⊢ tlsRes (some tp) ∗ tlsRes (some tp) :=
    X86.Entails.of_eq (X86.pers_dup (X86.fsBaseOwnAt .discarded tp))
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm : _ ⊢ tlsRes (some tp) ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hDup) ?_
    dsimp only [tlsRes]; sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ⌜pc' = retAddr⌝ ∗
        (∃ₛ rb' : X86Regs,
          ⌜SysvPreserved s.cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
          X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb')) ∗
        tlsRes (some tp)) ?_
  refine X86.sepConj_mono_right _ ?_
  rw [X86.sepExists_sepConj_left]
  exact X86.sepExists_mono fun rb' => by sep_perm

private def hbStdinStreamInv (γm γh : X86.GName) (pl : LinkPlacement) (tp : BitVec 64)
    (stdinLen pa1 sa1 : Nat) (cap : Nat) (bufPtr : BitVec 64)
    (acc rem : List (BitVec 8)) : X86.SepProp :=
  tlsRes (some tp) ∗
  if cap = 0 then
    ⌜acc = [] ∧ rem.length = stdinLen⌝ ∗
    X86.stdinOwn rem ∗
    PoolInitHeap γm γh pl tp 1 pa1 sa1
  else
    ∃ₛ fuel pa sa : Nat,
      ⌜acc.length + rem.length = stdinLen ∧
       8 ≤ cap ∧ (rem ≠ [] → 32 ≤ cap) ∧
       stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
       VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
         (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
       VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
       bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
       bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      X86.stdinOwn rem ∗
      MBlock γh bufPtr cap ∗
      PoolInitHeap γm γh pl tp 2 pa sa

private theorem hbStdinStreamInv_pos_elim {cfg : RunCfg} {pc : BitVec 64}
    {γm γh : X86.GName} {pl : LinkPlacement} {tp : BitVec 64}
    {stdinLen pa1 sa1 cap : Nat} {bufPtr : BitVec 64} {acc rem : List (BitVec 8)}
    {R : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (hc0 : cap ≠ 0)
    (h : ∀ fuel pa sa : Nat,
      X86.Reaches cfg pc
        ((⌜acc.length + rem.length = stdinLen ∧
           8 ≤ cap ∧ (rem ≠ [] → 32 ≤ cap) ∧
           stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
           VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
             (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
           VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
           bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
           bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          tlsRes (some tp) ∗ X86.stdinOwn rem ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa) ∗ R) Q) :
    X86.Reaches cfg pc (hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc rem ∗ R) Q := by
  unfold hbStdinStreamInv
  simp only [hc0, ↓reduceIte]
  refine X86.Reaches.mono_pre (by
    rw [X86.sepConj_assoc]
    exact X86.Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ fuel pa sa : Nat,
            ⌜acc.length + rem.length = stdinLen ∧
             8 ≤ cap ∧ (rem ≠ [] → 32 ≤ cap) ∧
             stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
             VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
               (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
             VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
             bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
             bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            X86.stdinOwn rem ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa) ∗
          (tlsRes (some tp) ∗ R)) X86.Entails.rfl) ?_
  exact reaches_exists_sep_elim fun fuel =>
    reaches_exists_sep_elim fun pa =>
      reaches_exists_sep_elim fun sa => X86.Reaches.mono_pre (by sep_perm) (h fuel pa sa)

private def hb_mkDefaultReadStream
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (env : HashbrownIoEnv onExit oom onFault pl ctx)
    {hPl : MallocngX86Placement pl} {hLh : MallocngX86CoreLinkHyps pl}
    {hRandUnique : ∀ v, (25#64, v) ∈ ([] : List (BitVec 64 × BitVec 64)) → True}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {auxvPtr randPtr tp : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hRandU : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : X86.GName)
    (hCtxM : ctx ⊢ (VerifiedLibraries.MallocngX86.mkPoolMallocngX86Iface
      (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandU td γm γh).Ctx)
    (vecPtr : BitVec 64) (stdinLen pa1 sa1 : Nat)
    (hStdinMax : stdinLen ≤ Pure.PureMaxStdin)
    (hPa1 : VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound stdinLen +
      (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa1)
    (hSa1 : 800 + 1000 ≤ sa1) :
    let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
    DefaultReadStream cfg pl ctx vecPtr 4720 := by
  intro cfg
  have _ := hRandUnique
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hReadMem : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    X86.Entails.trans env.hMemCode (by unfold memCodeBundle; sep_perm)
  have hShim : FnSpecAt cfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimTlsFnSpec 0 none) :=
    hb_rust_no_alloc_shim_tls_fnSpecAt env.hSymNoAllocShim env.hCodeNoAllocShim hNoExt
  have hZero32ToUninit : ∀ (bufPtr : BitVec 64),
      (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128) ⊢ |==>
        X86.ptsToUninit bufPtr 32 := fun bufPtr => by
    have h1 : X86.ptsToU128 bufPtr .full 0#128 ⊢ |==> X86.ptsToUninit bufPtr 16 :=
      X86.ptsTo_to_uninit (addr := bufPtr) (bs := AsmCore.leBytes128 0#128)
    have h2 : X86.ptsToU128 (bufPtr + 16#64) .full 0#128 ⊢ |==> X86.ptsToUninit (bufPtr + 16#64) 16 :=
      X86.ptsTo_to_uninit (addr := bufPtr + 16#64) (bs := AsmCore.leBytes128 0#128)
    refine X86.Entails.trans (X86.sepConj_mono h1 h2) (X86.Entails.trans (X86.bupd_sepConj _ _) ?_)
    exact X86.bupd_mono (X86.Entails.of_eq (X86.ptsToUninit_add (addr := bufPtr) (n := 16) (m := 16) (by decide)).symm)
  have hProbeReadWrap : ∀ (bufPtr : BitVec 64) (rem : List (BitVec 8)) (PExtra : X86.SepProp),
      FnSpecAt cfg (pl.codeTargetBase (.sym "read" false)) ctx
        (cReadFd0FnSpec bufPtr 32 (min 32 rem.length)
          (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128 ∗
            X86.stdinOwn rem ∗ PExtra)
          (X86.ptsTo bufPtr .full (rem.take (min 32 rem.length)) ∗
            X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (min 32 rem.length)) (32 - min 32 rem.length) ∗
            X86.stdinOwn (rem.drop (min 32 rem.length)) ∗ PExtra)
          4608 none) := fun bufPtr rem PExtra => by
    have hMin : min (min 32 AsmCore.MAX_RW_COUNT) rem.length = min 32 rem.length := by
      have : 32 ≤ AsmCore.MAX_RW_COUNT := by decide
      omega
    have hR := hb_read_stdin_uninit_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      env.hIoPl env.hIoCode env.hReadDef bufPtr 32 32 rem PExtra 4608
      (by decide) (by decide) (by decide) (by decide)
    rw [hMin] at hR
    intro rb retAddr cap hAl hDf hCap
    have hRun := hR rb retAddr cap hAl hDf hCap
    dsimp only [cReadFd0FnSpec, readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc,
      mkX86Cc, x86LocEnv, List.map] at hRun ⊢
    refine X86.Reaches.bupd_left
      (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128) ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ (hZero32ToUninit bufPtr)) (X86.bupd_frame_r _ _))) ?_
    exact X86.Reaches.mono_pre (by sep_perm) hRun
  refine
    { inv := hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1
      probe_eof := fun cap bufPtr acc hAccLe hCapLt => ?_
      probe_step := fun cap bufPtr acc rem hAccLe hCapLt hRemNe hTotBd => ?_
      finish_grow := fun sretPtr oldCap oldPtr acc rem hAccEq hOldCapLt hNewCapLt => ?_
      read_eof := fun cap bufPtr acc reqLen hAccLt hCapLt hReqPos hReqLe => ?_
      read_step := fun cap bufPtr acc rem reqLen hAccLt hCapLt hReqPos hReqLe hRemNe => ?_ }
  -- 1. `probe_eof`
  · have hSmall := VerifiedLibraries.RustStdX86.smallProbeRead_fnSpecAt
      (runCfg := cfg) (pl := pl) (ctx := ctx)
      (vecPtr := vecPtr) (oldCap := cap) (oldPtr := bufPtr) (bsOld := acc) (chunk := [])
      (newCap := cap)
      (P := hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc [])
      (Q := fun np => hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap np acc [])
      (R1 := hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc [])
      (calleeStack := 4608)
      env.hCodeProbe (fun _ _ => rfl) env.hReadDef env.hReadGot
      env.stdoutBase.hMemcpyDef env.stdoutBase.hMemcpyGot
      hAccLe hCapLt (by decide) (by simpa using hAccLe) hCapLt (fun _ => rfl)
      (fun stackBuf => by
        by_cases hc0 : cap = 0
        · subst hc0
          have hR := hProbeReadWrap stackBuf []
            (tlsRes (some tp) ∗ ⌜acc = [] ∧ ([] : List (BitVec 8)).length = stdinLen⌝ ∗ PoolInitHeap γm γh pl tp 1 pa1 sa1)
          refine FnSpec.weaken (Nat.le_refl _) (fun args => ?_) (fun _ _ => ?_) hR
          · dsimp only [cReadFd0FnSpec, hbStdinStreamInv]; simp only [↓reduceIte]
            split <;> first | sep_perm | exact X86.Entails.rfl
          · dsimp only [cReadFd0FnSpec, hbStdinStreamInv]; simp only [↓reduceIte, List.length_nil, Nat.min_zero, List.take_nil, List.drop_nil, BitVec.add_zero, Nat.sub_zero]
            sep_perm
        · intro rb retAddr stkCap hAl hDf hCap
          dsimp only [cReadFd0FnSpec]
          dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
          refine X86.Reaches.mono_pre (by sep_perm :
            _ ⊢ hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc [] ∗ _) ?_
          refine hbStdinStreamInv_pos_elim hc0 fun fuel pa sa => ?_
          have hR := hProbeReadWrap stackBuf []
            (⌜acc.length + ([] : List (BitVec 8)).length = stdinLen ∧
              8 ≤ cap ∧ (([] : List (BitVec 8)) ≠ [] → 32 ≤ cap) ∧
              stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
              VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
                (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
              VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
              bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
              bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
             tlsRes (some tp) ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa)
          have hRun := hR rb retAddr stkCap hAl hDf hCap
          dsimp only [cReadFd0FnSpec] at hRun
          dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
          refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
          refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))))
          dsimp only [hbStdinStreamInv]
          simp only [hc0, ↓reduceIte, List.length_nil, Nat.min_zero, List.take_nil, List.drop_nil, BitVec.add_zero, Nat.sub_zero]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ X86.ptsTo stackBuf .full [] ∗ X86.ptsToUninit stackBuf 32 ∗
                tlsRes (some tp) ∗ _) ?_
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ fuel)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ pa)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ sa)
          sep_perm)
      (fun hGt => by simp at hGt)
      (fun _ => X86.Entails.rfl)
      (fun _ _ hGt => by simp at hGt)
    exact hSmall
  -- 2. `probe_step`
  · let n := min 32 rem.length
    have hNPos : 0 < n := by
      have : 0 < rem.length := List.length_pos_iff.mpr hRemNe
      dsimp only [n]; omega
    have hNLe32 : n ≤ 32 := Nat.min_le_left _ _
    have hNLeRem : n ≤ rem.length := Nat.min_le_right _ _
    have hTakeLen : (rem.take n).length = n := List.length_take_of_le hNLeRem
    by_cases hc0 : cap = 0
    · -- First allocation: `cap = 0 → cap0 ∈ [8..32]`, `PoolInitHeap 1 → 2`
      subst hc0
      let cap0 := VerifiedLibraries.RustStdX86.rawVecU8NextCap 0 acc.length n
      have hCap0Ge8 : 8 ≤ cap0 := by dsimp only [cap0, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega
      have hCap0Lt64 : cap0 < 2 ^ 64 := by
        dsimp only [cap0, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega
      refine ⟨n, cap0, hNPos, Nat.le_refl _, by dsimp only [cap0, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega, hCap0Lt64, ?_⟩
      -- Note: when `cap = 0`, `hbStdinStreamInv` forces `acc = []` and `rem.length = stdinLen`,
      -- so `cap0 = max n 8 ∈ [8..32]`!
      by_cases hAccNil : acc = []
      · subst hAccNil
        have hCap0Le32 : cap0 ≤ 32 := by
          dsimp only [cap0, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; simp; omega
        have hSmall := VerifiedLibraries.RustStdX86.smallProbeRead_fnSpecAt
          (runCfg := cfg) (pl := pl) (ctx := ctx)
          (vecPtr := vecPtr) (oldCap := 0) (oldPtr := bufPtr) (bsOld := []) (chunk := rem.take n)
          (newCap := cap0)
          (P := hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 0 bufPtr [] rem)
          (Q := fun np => hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap0 np (rem.take n) (rem.drop n))
          (R1 := tlsRes (some tp) ∗ ⌜rem.length = stdinLen⌝ ∗ X86.stdinOwn (rem.drop n) ∗ PoolInitHeap γm γh pl tp 1 pa1 sa1)
          (calleeStack := 4608)
          env.hCodeProbe (fun _ _ => rfl) env.hReadDef env.hReadGot
          env.stdoutBase.hMemcpyDef env.stdoutBase.hMemcpyGot
          (Nat.le_refl 0) (by decide) (by omega)
          (by rw [List.length_nil, Nat.zero_add, hTakeLen]; dsimp only [cap0, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega)
          hCap0Lt64 (fun hLe => by omega)
          (fun stackBuf => by
            have hR := hProbeReadWrap stackBuf rem
              (tlsRes (some tp) ∗ ⌜rem.length = stdinLen⌝ ∗ PoolInitHeap γm γh pl tp 1 pa1 sa1)
            rw [hTakeLen]
            refine FnSpec.weaken (Nat.le_refl _) (fun args => ?_) (fun _ _ => ?_) hR
            · dsimp only [cReadFd0FnSpec, hbStdinStreamInv]; simp only [↓reduceIte]
              split
              · refine X86.Entails.trans (by sep_perm :
                  _ ⊢ ⌜True ∧ rem.length = stdinLen⌝ ∗ _) ?_
                refine X86.pure_sepConj_elim_left fun ⟨_, hRemEq⟩ => ?_
                exact X86.Entails.trans (X86.pure_sepConj_intro_left hRemEq X86.Entails.rfl) (by sep_perm)
              · exact X86.Entails.rfl
            · dsimp only [cReadFd0FnSpec]; dsimp only [n]; sep_perm)
          (fun _ => by
            rw [hTakeLen]
            have hCap0Eq : cap0 = max n 8 := by
              dsimp only [cap0, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega
            have hCap0EqGrow : cap0 = VerifiedLibraries.RustStd.Pure.rawVecGrowCap 0 n := by
              rw [hCap0Eq]
              unfold VerifiedLibraries.RustStd.Pure.rawVecGrowCap VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
              rw [show n.max (2 * 0) = n by simp]
            have hDoRes := VerifiedLibraries.RustStdX86.doReserveVecU8_end_to_end_fnSpecAt
              (runCfg := cfg) (tls := none) (pl := pl) (ctx := ctx)
              vecPtr 0 bufPtr 0 n
              (X86.ptsTo bufPtr .full [] ∗ X86.ptsToUninit (bufPtr + 0#64) 0 ∗
               tlsRes (some tp) ∗ ⌜rem.length = stdinLen⌝ ∗ X86.stdinOwn (rem.drop n) ∗ PoolInitHeap γm γh pl tp 1 pa1 sa1)
              (fun np => X86.ptsTo np .full [] ∗ X86.ptsToUninit (np + 0#64) cap0 ∗
               hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap0 np (rem.take n) (rem.drop n))
              752 976 0
              (by omega) (by decide) (by change cap0 + 1 ≤ 0x8000000000000000; omega)
              (by decide) (by decide) (by decide)
              env.hCodeDoReserve env.hCodeFinishGrow hNoExt
              env.stdoutCold.hErrDef env.stdoutCold.hErrGot
              env.hReallocDef env.hReallocGot
              env.stdoutCold.hShimDef env.stdoutCold.hShimGot
              env.stdoutCold.hAllocDef env.stdoutCold.hAllocGot
              (fun hne => absurd rfl hne)
              (fun _ => hShim)
              (fun _ => by
                have hPhysTot := VerifiedLibraries.RustStd.Pure.stdin_probe_and_loop_hashbrown_budget
                  (n0 := n) (L := stdinLen) hNPos hNLe32
                have hSlotsTot := hb_stdin_probe_and_loop_slots_le_800 (n0 := n) (L := stdinLen)
                  hNLe32 hStdinMax
                have hFuelDef : VerifiedLibraries.RustStd.Pure.STDIN_GROW_FUEL = 32 := rfl
                dsimp only at hPhysTot hSlotsTot
                rw [← hCap0EqGrow, hFuelDef] at hPhysTot hSlotsTot
                have hA := hb_rust_alloc_init_step_fnSpecAt (onExit := onExit) (oom := oom)
                  (onFault := onFault) env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM
                  1 cap0 pa1 sa1 (by decide) (by omega)
                  (by change cap0 ≤ 20 * 2 ^ 30; omega) (by omega) (by omega)
                have hANoTls := fnSpecAt_tls_to_pre rfl hA
                have hAFr := FnSpec.frame
                  (⌜rem.length = stdinLen⌝ ∗ X86.stdinOwn (rem.drop n)) hANoTls
                refine FnSpec.weaken (Nat.le_refl 752) (fun args => ?_) (fun _ rets => ?_) hAFr
                · dsimp only [rustAllocBytesOkFnSpec, FnSpec.withFrame]
                  split
                  · simp only [X86.ptsTo_nil, X86.ptsToUninit_zero]; sep_perm
                  · exact X86.pure_elim False.elim
                · dsimp only [rustAllocBytesOkFnSpec, FnSpec.withFrame, hbStdinStreamInv]
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (∃ₛ np : BitVec 64,
                          ⌜rets = [.int .w64 np] ∧ np ≠ 0#64⌝ ∗
                          ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ np.toNat + cap0 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                          X86.ptsToUninit np cap0 ∗ MBlock γh np cap0 ∗
                          PoolInitHeap γm γh pl tp 2
                            (pa1 - VerifiedLibraries.Mallocng.Pure.mallocPhysCost cap0)
                            (sa1 - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost cap0)) ∗ _) ?_
                  refine sepExists_sep_elim fun np => ?_
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ np)
                  simp only [show cap0 ≠ 0 by omega, ↓reduceIte, X86.ptsTo_nil, X86.emp_sepConj, BitVec.add_zero]
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ ⌜rets = [.int .w64 np] ∧ np ≠ 0#64⌝ ∗
                        ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ np.toNat + cap0 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                        ⌜rem.length = stdinLen⌝ ∗ _) ?_
                  refine X86.pure_sepConj_elim_left fun hRet =>
                    X86.pure_sepConj_elim_left fun ⟨hNe, hAl16, hVa⟩ =>
                    X86.pure_sepConj_elim_left fun hRemLen => ?_
                  refine X86.pure_sepConj_intro_left hRet ?_
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ X86.ptsToUninit np cap0 ∗ tlsRes (some tp) ∗
                        (X86.stdinOwn (rem.drop n) ∗ MBlock γh np cap0 ∗
                         PoolInitHeap γm γh pl tp 2
                           (pa1 - VerifiedLibraries.Mallocng.Pure.mallocPhysCost cap0)
                           (sa1 - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost cap0))) ?_
                  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 32)
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _
                    (pa1 - VerifiedLibraries.Mallocng.Pure.mallocPhysCost cap0))
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _
                    (sa1 - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost cap0))
                  have hFuel32 := VerifiedLibraries.RustStd.Pure.stdin_grow_fuel_init hCap0Ge8 hStdinMax
                  rw [hFuelDef] at hFuel32
                  have hRem32 : rem.drop n ≠ [] → 32 ≤ cap0 := by
                    intro hDropNe
                    have hGt32 : 32 < rem.length := by
                      by_cases hLe32 : rem.length ≤ 32
                      · exact absurd (List.drop_eq_nil_of_le (by dsimp only [n]; omega)) hDropNe
                      · omega
                    have hN32 : n = 32 := by dsimp only [n]; omega
                    dsimp only [cap0, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega
                  have hSumLen : (rem.take n).length + (rem.drop n).length = stdinLen := by
                    rw [← List.length_append, List.take_append_drop]; exact hRemLen
                  exact X86.pure_sepConj_intro_left
                    ⟨hSumLen, hCap0Ge8, hRem32, hFuel32, Nat.le_refl 32, by omega, by omega,
                     hNe, hAl16, hVa⟩
                    X86.Entails.rfl)
            simp only [List.length_nil, Nat.sub_zero]
            exact hDoRes)
          (fun hLe => by omega)
          (fun np srcPtr _ => by
            rw [hTakeLen]
            have hM := hb_memcpy_uninit_stdin_fnSpecAt (cfg := cfg) (pl := pl) (ctx := ctx)
              rfl env.hMemPl hReadMem env.stdoutBase.hMemcpyDef
              (np + 0#64) srcPtr (rem.take n) cap0 (by dsimp only [cap0, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega) hCap0Lt64
            simpa [hTakeLen, BitVec.add_zero] using hM)
        simpa [List.nil_append] using hSmall
      · -- Vacuous when `acc ≠ []` and `cap = 0` (`hbStdinStreamInv` contains `⌜acc = []⌝`)
        intro rb retAddr stkCap _ _ _
        dsimp only [smallProbeReadOkFnSpec, hbStdinStreamInv]
        simp only [↓reduceIte]
        dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Ret2Cc, sysv6Ret2Cc, mkX86Cc, x86LocEnv, List.map]
        refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜acc = [] ∧ rem.length = stdinLen⌝ ∗ _) ?_
        exact X86.reaches_pure_elim fun ⟨hEq, _⟩ => absurd hEq hAccNil
    · -- `cap > 0`: either fits in spare capacity (`n ≤ cap - acc.length`, no alloc) or doubles (`2 * cap`)
      by_cases hFits : n ≤ cap - acc.length
      · refine ⟨n, cap, hNPos, Nat.le_refl _, by omega, hCapLt, ?_⟩
        refine VerifiedLibraries.RustStdX86.smallProbeRead_fnSpecAt
          (runCfg := cfg) (pl := pl) (ctx := ctx)
          (vecPtr := vecPtr) (oldCap := cap) (oldPtr := bufPtr) (bsOld := acc) (chunk := rem.take n)
          (newCap := cap)
          (P := hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc rem)
          (Q := fun np => hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap np (acc ++ rem.take n) (rem.drop n))
          (R1 := hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr (acc ++ rem.take n) (rem.drop n))
          (calleeStack := 4608)
          env.hCodeProbe (fun _ _ => rfl) env.hReadDef env.hReadGot
          env.stdoutBase.hMemcpyDef env.stdoutBase.hMemcpyGot
          hAccLe hCapLt (by omega) (by omega) hCapLt (fun _ => rfl)
          (fun stackBuf => by
            intro rb retAddr stkCap hAl hDf hCap
            dsimp only [cReadFd0FnSpec]
            dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
            refine X86.Reaches.mono_pre (by sep_perm :
              _ ⊢ hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc rem ∗ _) ?_
            refine hbStdinStreamInv_pos_elim hc0 fun fuel pa sa => ?_
            have hR := hProbeReadWrap stackBuf rem
              (⌜acc.length + rem.length = stdinLen ∧
                8 ≤ cap ∧ (rem ≠ [] → 32 ≤ cap) ∧
                stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
                VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
                  (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
                VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
                bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
               tlsRes (some tp) ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa)
            have hRun := hR rb retAddr stkCap hAl hDf hCap
            dsimp only [cReadFd0FnSpec] at hRun
            dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
            rw [hTakeLen]
            refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
            refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
            refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))))
            dsimp only [hbStdinStreamInv]; simp only [hc0, ↓reduceIte]
            dsimp only [n] at *
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ X86.ptsTo stackBuf .full (rem.take (min 32 rem.length)) ∗
                  X86.ptsToUninit (stackBuf + BitVec.ofNat 64 (min 32 rem.length)) (32 - min 32 rem.length) ∗
                  tlsRes (some tp) ∗
                  ⌜acc.length + rem.length = stdinLen ∧
                   8 ≤ cap ∧ (rem ≠ [] → 32 ≤ cap) ∧
                   stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
                   VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
                     (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
                   VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
                   bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                   bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                  (X86.stdinOwn (rem.drop (min 32 rem.length)) ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa)) ?_
            refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
            refine X86.pure_sepConj_elim_left fun ⟨hSum, hGe8, hRem32, hFuel, hF32, hP, hS, hNe, hAl16, hVa⟩ => ?_
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ fuel)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ pa)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ sa)
            have hSum' : (acc ++ rem.take (min 32 rem.length)).length + (rem.drop (min 32 rem.length)).length = stdinLen := by
              rw [List.length_append, Nat.add_assoc, ← List.length_append, List.take_append_drop]
              exact hSum
            exact X86.pure_sepConj_intro_left
              ⟨hSum', hGe8, fun _ => hRem32 hRemNe, hFuel, hF32, hP, hS, hNe, hAl16, hVa⟩
              X86.Entails.rfl)
          (fun hGt => by omega)
          (fun _ => X86.Entails.rfl)
          (fun np srcPtr _ => by
            rw [hTakeLen]
            have hM := hb_memcpy_uninit_stdin_fnSpecAt (cfg := cfg) (pl := pl) (ctx := ctx)
              rfl env.hMemPl hReadMem env.stdoutBase.hMemcpyDef
              (np + BitVec.ofNat 64 acc.length) srcPtr (rem.take n) (cap - acc.length)
              (by omega) (by omega)
            rw [show np + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 (rem.take n).length =
                np + BitVec.ofNat 64 (acc.length + n) by
              rw [hTakeLen, BitVec.add_assoc, ← BitVec.ofNat_add],
              show cap - acc.length - (rem.take n).length = cap - (acc.length + n) by omega] at hM
            simpa [hTakeLen] using hM)
      · -- Needs growth (`n > cap - acc.length`), `rem ≠ []`, so `32 ≤ cap`, `newCap = 2 * cap = defaultReadGrowCap cap`!
        let newCap := VerifiedLibraries.RustStdX86.rawVecU8NextCap cap acc.length n
        have hNewCapLt : newCap < 2 ^ 64 := by
          dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap]
          have : cap < acc.length + n := by omega
          omega
        refine ⟨n, newCap, hNPos, Nat.le_refl _, by dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega, hNewCapLt, ?_⟩
        refine VerifiedLibraries.RustStdX86.smallProbeRead_fnSpecAt
          (runCfg := cfg) (pl := pl) (ctx := ctx)
          (vecPtr := vecPtr) (oldCap := cap) (oldPtr := bufPtr) (bsOld := acc) (chunk := rem.take n)
          (newCap := newCap)
          (P := hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc rem)
          (Q := fun np => hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 newCap np (acc ++ rem.take n) (rem.drop n))
          (R1 := ∃ₛ fuel pa sa : Nat,
            ⌜acc.length + rem.length = stdinLen ∧
             8 ≤ cap ∧ 32 ≤ cap ∧
             stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
             VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
               (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
             VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
             bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
             bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            tlsRes (some tp) ∗ X86.stdinOwn (rem.drop n) ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa)
          (calleeStack := 4608)
          env.hCodeProbe (fun _ _ => rfl) env.hReadDef env.hReadGot
          env.stdoutBase.hMemcpyDef env.stdoutBase.hMemcpyGot
          hAccLe hCapLt (by omega)
          (by rw [hTakeLen]; dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega)
          hNewCapLt (fun hLe => by omega)
          (fun stackBuf => by
            intro rb retAddr stkCap hAl hDf hCap
            dsimp only [cReadFd0FnSpec]
            dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
            refine X86.Reaches.mono_pre (by sep_perm :
              _ ⊢ hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc rem ∗ _) ?_
            refine hbStdinStreamInv_pos_elim hc0 fun fuel pa sa => ?_
            have hR := hProbeReadWrap stackBuf rem
              (⌜acc.length + rem.length = stdinLen ∧
                8 ≤ cap ∧ (rem ≠ [] → 32 ≤ cap) ∧
                stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
                VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
                  (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
                VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
                bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
               tlsRes (some tp) ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa)
            have hRun := hR rb retAddr stkCap hAl hDf hCap
            dsimp only [cReadFd0FnSpec] at hRun
            dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
            rw [hTakeLen]
            refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
            refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
            refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
              (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))))
            dsimp only [n] at *
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ X86.ptsTo stackBuf .full (rem.take (min 32 rem.length)) ∗
                  X86.ptsToUninit (stackBuf + BitVec.ofNat 64 (min 32 rem.length)) (32 - min 32 rem.length) ∗
                  ⌜acc.length + rem.length = stdinLen ∧
                   8 ≤ cap ∧ (rem ≠ [] → 32 ≤ cap) ∧
                   stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
                   VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
                     (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
                   VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
                   bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                   bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _) ?_
            refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
            refine X86.pure_sepConj_elim_left fun ⟨hSum, hGe8, hRem32, hFuel, hF32, hP, hS, hNe, hAl16, hVa⟩ => ?_
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ fuel)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ pa)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ sa)
            exact X86.pure_sepConj_intro_left
              ⟨hSum, hGe8, hRem32 hRemNe, hFuel, hF32, hP, hS, hNe, hAl16, hVa⟩
              (by sep_perm))
          (fun _ => by
            rw [hTakeLen]
            intro rb retAddr stkCap hAl hDf hCap
            dsimp only [doReserveVecU8FnSpec]
            dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
            refine X86.Reaches.mono_pre (by sep_perm :
              _ ⊢ (∃ₛ fuel : Nat, ∃ₛ pa : Nat, ∃ₛ sa : Nat,
                    ⌜acc.length + rem.length = stdinLen ∧
                     8 ≤ cap ∧ 32 ≤ cap ∧
                     stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
                     VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
                       (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
                     VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
                     bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                     bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                    tlsRes (some tp) ∗ X86.stdinOwn (rem.drop n) ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa) ∗ _) ?_
            refine reaches_exists_sep_elim fun fuel => reaches_exists_sep_elim fun pa =>
              reaches_exists_sep_elim fun sa => ?_
            refine X86.Reaches.mono_pre (by sep_perm :
              _ ⊢ ⌜acc.length + rem.length = stdinLen ∧
                   8 ≤ cap ∧ 32 ≤ cap ∧
                   stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
                   VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
                     (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
                   VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
                   bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                   bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _) ?_
            refine X86.reaches_pure_elim fun ⟨hSum, hGe8, hGe32, hFuel, hF32, hP, hS, hNe, hAl16, hVa⟩ => ?_
            have hCapLeStdin : cap ≤ stdinLen := by omega
            have hFuelPos : 0 < fuel := by
              cases fuel with
              | zero => simp at hFuel; omega
              | succ _ => exact Nat.succ_pos _
            obtain ⟨f', hf'⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
            subst hf'
            have hNewEqGrow : newCap = VerifiedLibraries.RustStd.Pure.defaultReadGrowCap cap := by
              dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap,
                VerifiedLibraries.RustStd.Pure.defaultReadGrowCap]
              simp only [Nat.max_def]
              repeat (split <;> try omega)
            have hNewMax : newCap ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
              rw [hNewEqGrow]
              exact VerifiedLibraries.RustStd.Pure.defaultReadGrowCap_le_max_malloc_req hCapLeStdin hStdinMax
            have hPhysStep := VerifiedLibraries.RustStd.Pure.growLoopPhysNeed_step_slack hCapLeStdin hP
            have hSlotsStep := VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed_step_slack hCapLeStdin hS
            rw [← hNewEqGrow] at hPhysStep hSlotsStep
            have hFuelNext := VerifiedLibraries.RustStd.Pure.defaultReadGrowCap_fuel_step hFuel
            rw [← hNewEqGrow] at hFuelNext
            have hDoRes := VerifiedLibraries.RustStdX86.doReserveVecU8_end_to_end_fnSpecAt
              (runCfg := cfg) (tls := none) (pl := pl) (ctx := ctx)
              vecPtr cap bufPtr acc.length n
              (X86.ptsTo bufPtr .full acc ∗
               X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
               tlsRes (some tp) ∗ X86.stdinOwn (rem.drop n) ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa)
              (fun np => X86.ptsTo np .full acc ∗
               X86.ptsToUninit (np + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
               hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 newCap np (acc ++ rem.take n) (rem.drop n))
              752 976 0
              (by omega) (by omega)
              (by change newCap + 1 ≤ 0x8000000000000000; have : VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega)
              (by decide) (by decide) (by decide)
              env.hCodeDoReserve env.hCodeFinishGrow hNoExt
              env.stdoutCold.hErrDef env.stdoutCold.hErrGot
              env.hReallocDef env.hReallocGot
              env.stdoutCold.hShimDef env.stdoutCold.hShimGot
              env.stdoutCold.hAllocDef env.stdoutCold.hAllocGot
              (fun _ => by
                have hRe := hb_rust_realloc_init2_fnSpecAt (onExit := onExit) (oom := oom)
                  (onFault := onFault) env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM
                  bufPtr acc cap newCap pa sa hNe hAccLe
                  (by dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega)
                  (by dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega)
                  hNewMax hPhysStep.1 hSlotsStep.1
                have hReNoTls := fnSpecAt_tls_to_pre rfl hRe
                have hReFr := FnSpec.frame (X86.stdinOwn (rem.drop n)) hReNoTls
                refine FnSpec.weaken (Nat.le_refl 976) (fun args => ?_) (fun _ rets => ?_) hReFr
                · dsimp only [rustReallocBytesOkFnSpec, FnSpec.withFrame]
                  split <;> first | sep_perm | exact X86.pure_elim False.elim
                · dsimp only [rustReallocBytesOkFnSpec, FnSpec.withFrame, hbStdinStreamInv]
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (∃ₛ np : BitVec 64,
                          ⌜rets = [.int .w64 np] ∧ np ≠ 0#64⌝ ∗
                          ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ np.toNat + newCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                          X86.ptsTo np .full acc ∗
                          X86.ptsToUninit (np + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
                          MBlock γh np newCap ∗
                          PoolInitHeap γm γh pl tp 2
                            (pa - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap +
                              VerifiedLibraries.Mallocng.Pure.freePhysRefund cap)
                            (sa - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newCap)) ∗ _) ?_
                  refine sepExists_sep_elim fun np => ?_
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ np)
                  simp only [show newCap ≠ 0 by dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega, ↓reduceIte]
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ ⌜rets = [.int .w64 np] ∧ np ≠ 0#64⌝ ∗
                        ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ np.toNat + newCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _) ?_
                  refine X86.pure_sepConj_elim_left fun hRet =>
                    X86.pure_sepConj_elim_left fun ⟨hNe', hAl', hVa'⟩ => ?_
                  refine X86.pure_sepConj_intro_left hRet ?_
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ X86.ptsTo np .full acc ∗
                        X86.ptsToUninit (np + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
                        tlsRes (some tp) ∗
                        (X86.stdinOwn (rem.drop n) ∗ MBlock γh np newCap ∗
                         PoolInitHeap γm γh pl tp 2
                           (pa - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap +
                             VerifiedLibraries.Mallocng.Pure.freePhysRefund cap)
                           (sa - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newCap))) ?_
                  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _ f')
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _
                    (pa - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap +
                      VerifiedLibraries.Mallocng.Pure.freePhysRefund cap))
                  refine X86.Entails.trans ?_ (X86.sepExists_intro _
                    (sa - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newCap))
                  have hSum' : (acc ++ rem.take n).length + (rem.drop n).length = stdinLen := by
                    rw [List.length_append, Nat.add_assoc, ← List.length_append, List.take_append_drop]
                    exact hSum
                  exact X86.pure_sepConj_intro_left
                    ⟨hSum', by dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega,
                     fun _ => by dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega,
                     hFuelNext, by omega, hPhysStep.2, hSlotsStep.2, hNe', hAl', hVa'⟩
                    X86.Entails.rfl)
              (fun h0 => absurd h0 hc0) (fun h0 => absurd h0 hc0)
            have hRun := hDoRes rb retAddr stkCap hAl hDf hCap
            dsimp only [doReserveVecU8FnSpec] at hRun
            dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
            exact X86.Reaches.mono_pre (by sep_perm) hRun)
          (fun hLe => by omega)
          (fun np srcPtr _ => by
            rw [hTakeLen]
            have hM := hb_memcpy_uninit_stdin_fnSpecAt (cfg := cfg) (pl := pl) (ctx := ctx)
              rfl env.hMemPl hReadMem env.stdoutBase.hMemcpyDef
              (np + BitVec.ofNat 64 acc.length) srcPtr (rem.take n) (newCap - acc.length)
              (by dsimp only [newCap, VerifiedLibraries.RustStdX86.rawVecU8NextCap]; omega) (by omega)
            rw [show np + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 (rem.take n).length =
                np + BitVec.ofNat 64 (acc.length + n) by
              rw [hTakeLen, BitVec.add_assoc, ← BitVec.ofNat_add],
              show newCap - acc.length - (rem.take n).length = newCap - (acc.length + n) by omega] at hM
            simpa [hTakeLen] using hM)
  -- 3. `finish_grow`
  · let newCap := max (2 * oldCap) (oldCap + 32)
    have hNewEqGrow : newCap = VerifiedLibraries.RustStd.Pure.defaultReadGrowCap oldCap := by
      dsimp only [newCap, VerifiedLibraries.RustStd.Pure.defaultReadGrowCap]; exact Nat.max_comm _ _
    by_cases hc0 : oldCap = 0
    · -- `oldCap = 0`: `acc = []`, `newCap = 32`, `PoolInitHeap 1 → 2`!
      subst hc0
      have hAccNil : acc = [] := List.eq_nil_of_length_eq_zero hAccEq
      subst hAccNil
      have hNew32 : newCap = 32 := by decide
      have hPhysTot := VerifiedLibraries.RustStd.Pure.stdin_probe_and_loop_hashbrown_budget
        (n0 := 32) (L := stdinLen) (by decide) (by decide)
      have hSlotsTot := hb_stdin_probe_and_loop_slots_le_800 (n0 := 32) (L := stdinLen)
        (by decide) hStdinMax
      have hCap32Eq : VerifiedLibraries.RustStd.Pure.rawVecGrowCap 0 32 = 32 := by
        unfold VerifiedLibraries.RustStd.Pure.rawVecGrowCap VerifiedLibraries.RustStd.Pure.MIN_NON_ZERO_CAP_U8
        decide
      have hFuelDef : VerifiedLibraries.RustStd.Pure.STDIN_GROW_FUEL = 32 := rfl
      dsimp only at hPhysTot hSlotsTot
      rw [hCap32Eq, hFuelDef] at hPhysTot hSlotsTot
      have hFg := VerifiedLibraries.RustStdX86.finishGrowVecU8_fnSpecAt
        (runCfg := cfg) (tls := none) (pl := pl) (ctx := ctx)
        sretPtr 0 oldPtr 32
        (X86.ptsTo oldPtr .full [] ∗ hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 0 oldPtr [] rem)
        (fun np => X86.ptsTo np .full [] ∗ X86.ptsToUninit (np + 0#64) 32 ∗
          hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 32 np [] rem)
        752 976 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        env.hCodeFinishGrow hNoExt
        env.hReallocDef env.hReallocGot
        env.stdoutCold.hShimDef env.stdoutCold.hShimGot
        env.stdoutCold.hAllocDef env.stdoutCold.hAllocGot
        (fun hne => absurd rfl hne) (fun _ => hShim)
        (fun _ => by
          have hA := hb_rust_alloc_init_step_fnSpecAt (onExit := onExit) (oom := oom)
            (onFault := onFault) env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM
            1 32 pa1 sa1 (by decide) (by decide) (by decide) (by omega) (by omega)
          have hANoTls := fnSpecAt_tls_to_pre rfl hA
          have hAFr := FnSpec.frame
            (⌜rem.length = stdinLen⌝ ∗ X86.stdinOwn rem) hANoTls
          refine FnSpec.weaken (Nat.le_refl 752) (fun args => ?_) (fun _ rets => ?_) hAFr
          · dsimp only [rustAllocBytesOkFnSpec, FnSpec.withFrame, hbStdinStreamInv]; simp only [↓reduceIte, X86.ptsTo_nil]
            split
            · refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜True ∧ rem.length = stdinLen⌝ ∗ _) ?_
              refine X86.pure_sepConj_elim_left fun ⟨_, hRem⟩ => ?_
              exact X86.Entails.trans (X86.pure_sepConj_intro_left hRem X86.Entails.rfl) (by sep_perm)
            · exact X86.pure_elim False.elim
          · dsimp only [rustAllocBytesOkFnSpec, FnSpec.withFrame, hbStdinStreamInv]
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (∃ₛ np : BitVec 64,
                    ⌜rets = [.int .w64 np] ∧ np ≠ 0#64⌝ ∗
                    ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ np.toNat + 32 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                    X86.ptsToUninit np 32 ∗ MBlock γh np 32 ∗
                    PoolInitHeap γm γh pl tp 2
                      (pa1 - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 32)
                      (sa1 - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 32)) ∗ _) ?_
            refine sepExists_sep_elim fun np => ?_
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ np)
            simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte, X86.ptsTo_nil, X86.emp_sepConj, BitVec.add_zero]
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ⌜rets = [.int .w64 np] ∧ np ≠ 0#64⌝ ∗
                  ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ np.toNat + 32 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                  ⌜rem.length = stdinLen⌝ ∗ _) ?_
            refine X86.pure_sepConj_elim_left fun hRet =>
              X86.pure_sepConj_elim_left fun ⟨hNe, hAl16, hVa⟩ =>
              X86.pure_sepConj_elim_left fun hRemLen => ?_
            refine X86.pure_sepConj_intro_left hRet ?_
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ X86.ptsToUninit np 32 ∗ tlsRes (some tp) ∗
                  (X86.stdinOwn rem ∗ MBlock γh np 32 ∗
                   PoolInitHeap γm γh pl tp 2
                     (pa1 - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 32)
                     (sa1 - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 32))) ?_
            refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ 32)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _
              (pa1 - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 32))
            refine X86.Entails.trans ?_ (X86.sepExists_intro _
              (sa1 - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 32))
            have hFuel32 := VerifiedLibraries.RustStd.Pure.stdin_grow_fuel_init (cap := 32) (by decide) hStdinMax
            rw [hFuelDef] at hFuel32
            exact X86.pure_sepConj_intro_left
              ⟨by simp [hRemLen], by decide, fun _ => Nat.le_refl 32, hFuel32, Nat.le_refl 32,
               by omega, by omega, hNe, hAl16, hVa⟩
              X86.Entails.rfl)
      have hFg' : FnSpecAt cfg
          (pl.atomAddr VerifiedLibraries.RustStdX86.rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtomId) ctx
          (finishGrowVecU8OkFnSpec sretPtr 0 oldPtr newCap
            (X86.ptsTo oldPtr .full [] ∗ hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 0 oldPtr [] rem)
            (fun np => X86.ptsTo np .full [] ∗ X86.ptsToUninit (np + 0#64) newCap ∗
              hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 newCap np [] rem) 4096) := by
        simpa only [hNew32] using hFg
      exact FnSpec.weaken (by dsimp only [finishGrowVecU8OkFnSpec]; decide)
        (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl) hFg'
    · -- `oldCap > 0`: `acc.length = oldCap ≤ stdinLen`, `realloc_init2`!
      intro rb retAddr stkCap hAl hDf hCap
      dsimp only [finishGrowVecU8OkFnSpec]
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 oldCap oldPtr acc rem ∗ _) ?_
      refine hbStdinStreamInv_pos_elim hc0 fun fuel pa sa => ?_
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ⌜acc.length + rem.length = stdinLen ∧
             8 ≤ oldCap ∧ (rem ≠ [] → 32 ≤ oldCap) ∧
             stdinLen < oldCap * 2 ^ fuel ∧ fuel ≤ 32 ∧
             VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel oldCap stdinLen +
               (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
             VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel oldCap stdinLen + 1000 ≤ sa ∧
             oldPtr ≠ 0#64 ∧ oldPtr.toNat % 16 = 0 ∧
             oldPtr.toNat + oldCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _) ?_
      refine X86.reaches_pure_elim fun ⟨hSum, hGe8, _, hFuel, hF32, hP, hS, hNe, hAl16, hVa⟩ => ?_
      have hCapLeStdin : oldCap ≤ stdinLen := by omega
      have hFuelPos : 0 < fuel := by
        cases fuel with
        | zero => simp at hFuel; omega
        | succ _ => exact Nat.succ_pos _
      obtain ⟨f', hf'⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      subst hf'
      have hNewMax : newCap ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ := by
        rw [hNewEqGrow]
        exact VerifiedLibraries.RustStd.Pure.defaultReadGrowCap_le_max_malloc_req hCapLeStdin hStdinMax
      have hPhysStep := VerifiedLibraries.RustStd.Pure.growLoopPhysNeed_step_slack hCapLeStdin hP
      have hSlotsStep := VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed_step_slack hCapLeStdin hS
      rw [← hNewEqGrow] at hPhysStep hSlotsStep
      have hFuelNext := VerifiedLibraries.RustStd.Pure.defaultReadGrowCap_fuel_step hFuel
      rw [← hNewEqGrow] at hFuelNext
      have hFg := VerifiedLibraries.RustStdX86.finishGrowVecU8_fnSpecAt
        (runCfg := cfg) (tls := none) (pl := pl) (ctx := ctx)
        sretPtr oldCap oldPtr newCap
        (X86.ptsTo oldPtr .full acc ∗ tlsRes (some tp) ∗ X86.stdinOwn rem ∗ MBlock γh oldPtr oldCap ∗
         PoolInitHeap γm γh pl tp 2 pa sa)
        (fun np => X86.ptsTo np .full acc ∗
          X86.ptsToUninit (np + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
          hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 newCap np acc rem)
        752 976 0 hOldCapLt (by dsimp only [newCap]; omega)
        (by change newCap + 1 ≤ 0x8000000000000000; have : VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega)
        (by decide) (by decide) (by decide)
        env.hCodeFinishGrow hNoExt
        env.hReallocDef env.hReallocGot
        env.stdoutCold.hShimDef env.stdoutCold.hShimGot
        env.stdoutCold.hAllocDef env.stdoutCold.hAllocGot
        (fun _ => by
          have hRe := hb_rust_realloc_init2_fnSpecAt (onExit := onExit) (oom := oom)
            (onFault := onFault) env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM
            oldPtr acc oldCap newCap pa sa hNe (by omega)
            (by dsimp only [newCap]; omega) (by dsimp only [newCap]; omega)
            hNewMax hPhysStep.1 hSlotsStep.1
          have hReNoTls := fnSpecAt_tls_to_pre rfl hRe
          have hReFr := FnSpec.frame (X86.stdinOwn rem) hReNoTls
          refine FnSpec.weaken (Nat.le_refl 976) (fun args => ?_) (fun _ rets => ?_) hReFr
          · dsimp only [rustReallocBytesOkFnSpec, FnSpec.withFrame]
            split
            · simp only [show oldCap - acc.length = 0 by omega, X86.ptsToUninit_zero]; sep_perm
            · exact X86.pure_elim False.elim
          · dsimp only [rustReallocBytesOkFnSpec, FnSpec.withFrame, hbStdinStreamInv]
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ (∃ₛ np : BitVec 64,
                    ⌜rets = [.int .w64 np] ∧ np ≠ 0#64⌝ ∗
                    ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ np.toNat + newCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
                    X86.ptsTo np .full acc ∗
                    X86.ptsToUninit (np + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
                    MBlock γh np newCap ∗
                    PoolInitHeap γm γh pl tp 2
                      (pa - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap +
                        VerifiedLibraries.Mallocng.Pure.freePhysRefund oldCap)
                      (sa - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newCap)) ∗ _) ?_
            refine sepExists_sep_elim fun np => ?_
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ np)
            simp only [show newCap ≠ 0 by dsimp only [newCap]; omega, ↓reduceIte]
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ ⌜rets = [.int .w64 np] ∧ np ≠ 0#64⌝ ∗
                  ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ np.toNat + newCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _) ?_
            refine X86.pure_sepConj_elim_left fun hRet =>
              X86.pure_sepConj_elim_left fun ⟨hNe', hAl', hVa'⟩ => ?_
            refine X86.pure_sepConj_intro_left hRet ?_
            refine X86.Entails.trans (by sep_perm :
              _ ⊢ X86.ptsTo np .full acc ∗
                  X86.ptsToUninit (np + BitVec.ofNat 64 acc.length) (newCap - acc.length) ∗
                  tlsRes (some tp) ∗
                  (X86.stdinOwn rem ∗ MBlock γh np newCap ∗
                   PoolInitHeap γm γh pl tp 2
                     (pa - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap +
                       VerifiedLibraries.Mallocng.Pure.freePhysRefund oldCap)
                     (sa - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newCap))) ?_
            refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ f')
            refine X86.Entails.trans ?_ (X86.sepExists_intro _
              (pa - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newCap +
                VerifiedLibraries.Mallocng.Pure.freePhysRefund oldCap))
            refine X86.Entails.trans ?_ (X86.sepExists_intro _
              (sa - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newCap))
            exact X86.pure_sepConj_intro_left
              ⟨hSum, by dsimp only [newCap]; omega, fun _ => by dsimp only [newCap]; omega,
               hFuelNext, by omega, hPhysStep.2, hSlotsStep.2, hNe', hAl', hVa'⟩
              X86.Entails.rfl)
        (fun h0 => absurd h0 hc0) (fun h0 => absurd h0 hc0)
      have hRun := hFg rb retAddr stkCap hAl hDf (by dsimp only [finishGrowVecU8OkFnSpec] at hCap ⊢; omega)
      dsimp only [finishGrowVecU8OkFnSpec] at hRun
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
      exact X86.Reaches.mono_pre (by sep_perm) hRun
  -- 4. `read_eof`
  · have hcNe : cap ≠ 0 := by omega
    intro rb retAddr stkCap hAl hDf hCap
    dsimp only [cReadFd0FnSpec]
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc [] ∗ _) ?_
    refine hbStdinStreamInv_pos_elim hcNe fun fuel pa sa => ?_
    have hR := hb_read_stdin_uninit_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      env.hIoPl env.hIoCode env.hReadDef (bufPtr + BitVec.ofNat 64 acc.length)
      reqLen (cap - acc.length) []
      (⌜acc.length + ([] : List (BitVec 8)).length = stdinLen ∧
        8 ≤ cap ∧ (([] : List (BitVec 8)) ≠ [] → 32 ≤ cap) ∧
        stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
        VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
          (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
        VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
       tlsRes (some tp) ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa)
      4720 hReqPos hReqLe (by omega) (by decide)
    have hRun := hR rb retAddr stkCap hAl hDf hCap
    dsimp only [cReadFd0FnSpec] at hRun
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
    refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    simp only [List.length_nil, Nat.min_zero, List.take_nil, List.drop_nil, X86.ptsTo_nil, BitVec.add_zero, Nat.sub_zero]
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))))
    dsimp only [hbStdinStreamInv]; simp only [hcNe, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ X86.ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
          tlsRes (some tp) ∗ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ fuel)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ pa)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ sa)
    sep_perm
  -- 5. `read_step`
  · let n := min (min reqLen AsmCore.MAX_RW_COUNT) rem.length
    have hNPos : 0 < n := by
      have h1 : 0 < AsmCore.MAX_RW_COUNT := by decide
      have h2 : 0 < rem.length := List.length_pos_iff.mpr hRemNe
      dsimp only [n]; omega
    have hNLeMin : n ≤ min reqLen rem.length := by dsimp only [n]; omega
    refine ⟨n, hNPos, hNLeMin, ?_⟩
    have hcNe : cap ≠ 0 := by omega
    intro rb retAddr stkCap hAl hDf hCap
    dsimp only [cReadFd0FnSpec]
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ hbStdinStreamInv γm γh pl tp stdinLen pa1 sa1 cap bufPtr acc rem ∗ _) ?_
    refine hbStdinStreamInv_pos_elim hcNe fun fuel pa sa => ?_
    have hR := hb_read_stdin_uninit_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      env.hIoPl env.hIoCode env.hReadDef (bufPtr + BitVec.ofNat 64 acc.length)
      reqLen (cap - acc.length) rem
      (⌜acc.length + rem.length = stdinLen ∧
        8 ≤ cap ∧ (rem ≠ [] → 32 ≤ cap) ∧
        stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
        VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
          (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
        VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
       tlsRes (some tp) ∗ MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa)
      4720 hReqPos hReqLe (by omega) (by decide)
    have hRun := hR rb retAddr stkCap hAl hDf hCap
    dsimp only [cReadFd0FnSpec] at hRun
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
    refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))))
    dsimp only [hbStdinStreamInv]; simp only [hcNe, ↓reduceIte]
    dsimp only [n] at *
    rw [show bufPtr + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 (min (min reqLen AsmCore.MAX_RW_COUNT) rem.length) =
        bufPtr + BitVec.ofNat 64 (acc.length + min (min reqLen AsmCore.MAX_RW_COUNT) rem.length) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show cap - acc.length - min (min reqLen AsmCore.MAX_RW_COUNT) rem.length =
        cap - (acc.length + min (min reqLen AsmCore.MAX_RW_COUNT) rem.length) by omega]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ X86.ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full (rem.take (min (min reqLen AsmCore.MAX_RW_COUNT) rem.length)) ∗
          X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (acc.length + min (min reqLen AsmCore.MAX_RW_COUNT) rem.length))
            (cap - (acc.length + min (min reqLen AsmCore.MAX_RW_COUNT) rem.length)) ∗
          tlsRes (some tp) ∗
          ⌜acc.length + rem.length = stdinLen ∧
           8 ≤ cap ∧ (rem ≠ [] → 32 ≤ cap) ∧
           stdinLen < cap * 2 ^ fuel ∧ fuel ≤ 32 ∧
           VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel cap stdinLen +
             (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinLen) ≤ pa ∧
           VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap stdinLen + 1000 ≤ sa ∧
           bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
           bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          (X86.stdinOwn (rem.drop (min (min reqLen AsmCore.MAX_RW_COUNT) rem.length)) ∗
           MBlock γh bufPtr cap ∗ PoolInitHeap γm γh pl tp 2 pa sa)) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.pure_sepConj_elim_left fun ⟨hSum, hGe8, hRem32, hFuel, hF32, hP, hS, hNe, hAl16, hVa⟩ => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ fuel)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ pa)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ sa)
    have hSum' : (acc ++ rem.take (min (min reqLen AsmCore.MAX_RW_COUNT) rem.length)).length +
        (rem.drop (min (min reqLen AsmCore.MAX_RW_COUNT) rem.length)).length = stdinLen := by
      rw [List.length_append, Nat.add_assoc, ← List.length_append, List.take_append_drop]
      exact hSum
    exact X86.pure_sepConj_intro_left
      ⟨hSum', hGe8, fun _ => hRem32 hRemNe, hFuel, hF32, hP, hS, hNe, hAl16, hVa⟩
      X86.Entails.rfl

/-! ## 5. `HbStdoutRes`, Cold/Warm Print Helpers, & `HbStderrRes` -/

private def HbStdoutRes (γh : X86.GName) (pl : LinkPlacement) (tp tid : BitVec 64)
    (sc : Bool) (out : List (BitVec 8)) : X86.SepProp :=
  X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
  X86.ptsToU64 tp .discarded tp ∗
  X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
  if sc then
    ⌜out = []⌝ ∗
    RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ∗
    X86.stdoutOwn []
  else
    X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
    X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
    X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8] ∗
    (∃ₛ bufPtr : BitVec 64,
      ⌜bufPtr ≠ 0#64⌝ ∗
      stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn out [] ∗
      MBlock γh bufPtr 1024)

private def HbStderrRes (pl : LinkPlacement) (tp tid : BitVec 64)
    (err : List (BitVec 8)) : X86.SepProp :=
  TlsSelfPtr tp ∗
  StderrLockUnlocked (pl.symAddr stderrInstanceSym) ∗
  X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
  X86.stderrOwn err

private theorem hb_stdoutRes_to_rtCleanup (γh : X86.GName) (pl : LinkPlacement)
    (tp tid : BitVec 64) (out : List (BitVec 8)) :
    HbStdoutRes γh pl tp tid out.isEmpty out ⊢ |==>
      (X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
       X86.ptsToU64 tp .discarded tp ∗
       X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
       (∃ₛ stdoutBufPtr : BitVec 64,
         rtCleanupStdoutPre pl (if out.isEmpty then 3#32 else 0#32) 0x400#64 stdoutBufPtr
           [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
         (if out.isEmpty then X86.emp
          else ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024)) ∗
       X86.stdoutOwn out) := by
  unfold HbStdoutRes
  cases hEmp : out.isEmpty
  · -- Warm (`out ≠ []`)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ bufPtr : BitVec 64,
            ⌜bufPtr ≠ 0#64⌝ ∗
            stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn out [] ∗
            MBlock γh bufPtr 1024) ∗ _) ?_
    refine sepExists_sep_elim fun bufPtr => ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    dsimp only [stdoutLockReadyState, VerifiedLibraries.RustStdX86.stdoutLockBufState,
      rtCleanupStdoutPre, stdoutLockInitFields]
    simp only [↓reduceIte, List.length_nil]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
           X86.ptsToU64 tp .discarded tp ∗
           X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
           (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            X86.ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
            X86.ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
            X86.ptsToU32 (stdoutGlobalAddr pl + 0xc#64) .full 0#32 ∗
            X86.ptsToU64 (stdoutGlobalAddr pl + 0x10#64) .full 0#64 ∗
            X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full 0x400#64 ∗
            X86.ptsToU64 (stdoutGlobalAddr pl + 0x20#64) .full bufPtr ∗
            X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x30#64) .full [0#8] ∗
            ⌜bufPtr ≠ 0#64⌝ ∗ stdoutBufMem bufPtr 1024 [] ∗ MBlock γh bufPtr 1024) ∗
           X86.stdoutOwn out) ∗
          X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8]) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_left _ ?_)))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ bufPtr)
    refine X86.Entails.trans
      (X86.pure_sepConj_intro_left (φ := ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 7) rfl X86.Entails.rfl) ?_
    sep_perm
  · -- Cold (`out = []`)
    have hOutNil : out = [] := List.isEmpty_iff.mp hEmp
    subst hOutNil
    simp only [↓reduceIte]
    have hSp := VerifiedLibraries.RustStdX86.rwDataInit_stdout_split pl
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hSp) (X86.Entails.trans (X86.bupd_frame_r _ _) ?_)
    refine X86.bupd_mono ?_
    dsimp only [rtCleanupStdoutPre]
    simp only [show (3#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
           X86.ptsToU64 tp .discarded tp ∗
           X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
           (X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 3#32 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            stdoutLockUninitFields (stdoutGlobalAddr pl)) ∗
           X86.stdoutOwn []) ∗
          (⌜True⌝ ∗
           X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8])) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_left _ ?_)))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0#64)
    refine X86.Entails.trans
      (X86.pure_sepConj_intro_left (φ := ([0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 7) rfl X86.Entails.rfl) ?_
    sep_perm

private theorem hb_print_lit_both_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (env : HashbrownIoEnv onExit oom onFault pl ctx)
    {hPl : MallocngX86Placement pl} {hLh : MallocngX86CoreLinkHyps pl}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {auxvPtr randPtr tp tid : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hRandU : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : X86.GName)
    (hCtxM : ctx ⊢ (VerifiedLibraries.MallocngX86.mkPoolMallocngX86Iface
      (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandU td γm γh).Ctx)
    (hTidNe : tid ≠ 0#64)
    (strPtr : BitVec 64) (bs out : List (BitVec 8))
    (hStrPts : ctx ⊢ X86.ptsTo strPtr .discarded bs)
    (hBsPos : 0 < bs.length) (hBsLt : bs.length < 2 ^ 63)
    (hFindNl : VerifiedLibraries.RustStdX86.findLastByte bs
      VerifiedLibraries.RustStdX86.NEWLINE_BYTE = some (bs.length - 1))
    (sc : Bool) (netBudget liveUsed liveTables : Nat) :
    let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
    FnSpecAt cfg (pl.symAddr printSym) ctx
      { cc := sysv6Cc
        stackNeed := stdioPrintLitColdStack 48 0 0 0 912
        tls := some tp
        spec := rustPrintLitV4Spec strPtr bs
          (HbStdoutRes γh pl tp tid sc out ∗ TablePool γm γh pl tp netBudget liveUsed liveTables sc)
          (HbStdoutRes γh pl tp tid false (out ++ bs) ∗
            TablePool γm γh pl tp netBudget liveUsed liveTables false) } := by
  intro cfg
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hCodeMemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    X86.Entails.trans env.hMemCode (by unfold memCodeBundle; sep_perm)
  have hCodeMemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl :=
    X86.Entails.trans env.hMemCode (by unfold memCodeBundle; sep_perm)
  have hTagEq : (BitVec.ofNat 64 bs.length <<< 1) ||| 1#64 = BitVec.ofNat 64 (2 * bs.length + 1) := by
    have hMul : BitVec.ofNat 64 bs.length <<< 1 = BitVec.ofNat 64 (2 * bs.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : bs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * bs.length < 2 ^ 64)]
      simp only [Nat.pow_one]
      rw [Nat.mod_eq_of_lt (by omega : bs.length * 2 < 2 ^ 64)]; omega
    rw [hMul]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      simp only [Nat.testBit_succ, show (2 * bs.length + 1) / 2 = bs.length by omega,
        show (2 * bs.length) / 2 = bs.length by omega, show (1 : Nat) / 2 = 0 by rfl,
        Nat.zero_testBit, Bool.or_false]
  rw [env.hSymPrint]
  cases sc
  · -- Warm path (`sc = false`)
    intro rb retAddr stkCap hAl hDf hCap
    dsimp only [rustPrintLitV4Spec, HbStdoutRes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (∃ₛ bufPtr : BitVec 64,
            ⌜bufPtr ≠ 0#64⌝ ∗
            stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn out [] ∗
            MBlock γh bufPtr 1024) ∗ _) ?_
    refine reaches_exists_sep_elim fun bufPtr => ?_
    have hW := VerifiedLibraries.RustStdX86.stdioPrint_lit_warm_fnSpecAt
      env.stdoutBase X86.stdoutOwn 48 0 0 tp tid 0x400#64 bufPtr strPtr
      .full .full .discarded (.own Qp.half) .discarded out [] bs
      (X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
       X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8] ∗
       ⌜bufPtr ≠ 0#64⌝ ∗ MBlock γh bufPtr 1024 ∗ TablePool γm γh pl tp netBudget liveUsed liveTables false)
      hTidNe (by simp [VerifiedLibraries.RustStdX86.LineWriterBufInv])
      (by decide) hBsLt
      (fun ptr outCur chunk hPos hLt => write_stdout_clamped_fnSpecAt env.hIoPl env.hIoCode ptr outCur chunk hPos hLt tp)
      (fun dst src dstOld srcBs hEq hLt => hb_memcpy_generic_fnSpecAt rfl env.hMemPl hCodeMemcpy dst src dstOld srcBs hEq hLt)
      (fun dst src P => hb_memmove_zero_fnSpecAt rfl env.hMemPl hCodeMemmove dst src P)
    have hStackLe : stdioPrintLitWarmStack 48 0 0 ≤ stdioPrintLitColdStack 48 0 0 0 912 := by decide
    have hRun := hW rb retAddr stkCap hAl hDf (by
      dsimp only [VerifiedLibraries.RustStdX86.stdioPrintTightFnSpec] at hCap ⊢; omega)
    dsimp only [VerifiedLibraries.RustStdX86.stdioPrintTightFnSpec] at hRun
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
    rw [hTagEq, show (0x400#64 : BitVec 64).toNat = 1024 from rfl,
      lineWriterStepCap_ends_nl out bs hFindNl hBsPos] at hRun
    refine X86.Reaches.mono_pre (by
      have hd := X86.Entails.of_eq (X86.pers_dup ctx)
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans hd (X86.sepConj_mono_right _ hStrPts))) ?_
      sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_)))
    refine X86.Entails.trans (X86.pure_sepConj_intro_left (⟨_, rfl⟩ : ∃ v, readCallConvRets sysv6Cc rb' = [v]) X86.Entails.rfl) ?_
    refine X86.sepConj_mono_right _ ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
            X86.ptsToU64 tp .discarded tp ∗
            X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
            X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8] ∗
            (⌜bufPtr ≠ 0#64⌝ ∗ stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn (out ++ bs) [] ∗
             MBlock γh bufPtr 1024)) ∗
           TablePool γm γh pl tp netBudget liveUsed liveTables false) ∗
          X86.ptsTo strPtr .discarded bs) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_left _ ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_intro (fun p => ⌜p ≠ 0#64⌝ ∗
          stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 p X86.stdoutOwn (out ++ bs) [] ∗
          MBlock γh p 1024) bufPtr))))))
  · -- Cold path (`sc = true`): borrow from `TablePool`, run `stdioPrint_lit_end_to_end_fnSpecAt`, return!
    intro rb retAddr stkCap hAl hDf hCap
    dsimp only [rustPrintLitV4Spec, HbStdoutRes, TablePool]
    simp only [↓reduceIte]
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜out = []⌝ ∗ _) ?_
    refine X86.reaches_pure_elim fun hOutNil => ?_
    subst hOutNil
    have hBorrow := borrow_stdout_modeHeapCore γm γh pl netBudget liveUsed liveTables
    refine X86.Reaches.bupd_left
      (X86.Entails.trans (by sep_perm : _ ⊢ TablePoolCore γm γh pl netBudget liveUsed liveTables true ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ hBorrow) (X86.bupd_frame_r _ _))) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun pa => ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun sa => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜VerifiedLibraries.Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧
           VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗ _) ?_
    refine X86.reaches_pure_elim fun ⟨hPa, hSa⟩ => ?_
    have hAlloc1024 := rustAlloc_1024_to_stdoutBufMem
      (hb_rust_alloc_mode_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
        env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM 1024 pa sa (by decide) (by decide) hPa hSa)
    have hCold := VerifiedLibraries.RustStdX86.stdioPrint_lit_end_to_end_fnSpecAt
      env.stdoutBase env.stdoutCold X86.stdoutOwn 48 0 0 0 912
      tp tid strPtr .full .discarded (.own Qp.half) .discarded [] bs
      (PoolModeHeap γm γh pl tp pa sa)
      (fun bufPtr => ⌜bufPtr ≠ 0#64⌝ ∗ MBlock γh bufPtr 1024 ∗
        PoolModeHeap γm γh pl tp (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 1024)
          (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 1024))
      (TableStdoutBorrow γm netBudget liveUsed liveTables pa sa)
      hTidNe hBsLt
      (hb_rust_no_alloc_shim_tls_fnSpecAt env.hSymNoAllocShim env.hCodeNoAllocShim hNoExt)
      hAlloc1024
      (fun ptr outCur chunk hPos hLt => write_stdout_clamped_fnSpecAt env.hIoPl env.hIoCode ptr outCur chunk hPos hLt tp)
      (fun dst src dstOld srcBs hEq hLt => hb_memcpy_generic_fnSpecAt rfl env.hMemPl hCodeMemcpy dst src dstOld srcBs hEq hLt)
      (fun dst src P => hb_memmove_zero_fnSpecAt rfl env.hMemPl hCodeMemmove dst src P)
    have hRun := hCold rb retAddr stkCap hAl hDf hCap
    dsimp only at hRun
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
    rw [hTagEq, lineWriterStepCap_ends_nl [] bs hFindNl hBsPos, List.nil_append] at hRun
    refine X86.Reaches.mono_pre (by
      have hd := X86.Entails.of_eq (X86.pers_dup ctx)
      refine X86.Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.trans hd (X86.sepConj_mono_right _ hStrPts))) ?_
      dsimp only [PoolModeHeap]; sep_perm) (X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hRun))
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_)) (X86.bupd_frame_l _ _)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ bufPtr : BitVec 64,
            stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn bs [] ∗
            ⌜bufPtr ≠ 0#64⌝ ∗ MBlock γh bufPtr 1024 ∗
            PoolModeHeap γm γh pl tp (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 1024)
              (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 1024)) ∗
          TableStdoutBorrow γm netBudget liveUsed liveTables pa sa ∗ _) ?_
    refine sepExists_sep_elim fun bufPtr => ?_
    have hRet := return_stdout_modeHeapCore γm γh pl netBudget liveUsed liveTables pa sa
    refine X86.Entails.trans (by
      dsimp only [PoolModeHeap]
      sep_perm : _ ⊢ (PoolModeHeapCore γm γh pl
        (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 1024)
        (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 1024) ∗
        TableStdoutBorrow γm netBudget liveUsed liveTables pa sa) ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hRet) (X86.Entails.trans (X86.bupd_frame_r _ _) ?_)
    refine X86.bupd_mono ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
           X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
           X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
           ((X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
             X86.ptsToU64 tp .discarded tp ∗
             X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
             X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
             X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
             X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8] ∗
             (⌜bufPtr ≠ 0#64⌝ ∗ stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn bs [] ∗
              MBlock γh bufPtr 1024)) ∗
            (VerifiedLibraries.MallocngX86.ErrnoOwn tp ∗
             TablePoolCore γm γh pl netBudget liveUsed liveTables false))) ∗
          X86.ptsTo strPtr .discarded bs) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_)))
    refine X86.Entails.trans (X86.pure_sepConj_intro_left
      (⟨_, rfl⟩ : ∃ v, readCallConvRets sysv6Cc rb' = [v]) X86.Entails.rfl) ?_
    refine X86.sepConj_mono_right _ ?_
    simp only [List.nil_append]
    refine X86.sepConj_mono_left _ ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_intro (fun p => ⌜p ≠ 0#64⌝ ∗
          stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 p X86.stdoutOwn bs [] ∗
          MBlock γh p 1024) bufPtr))))))

private theorem hb_print_u64_both_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (env : HashbrownIoEnv onExit oom onFault pl ctx)
    {hPl : MallocngX86Placement pl} {hLh : MallocngX86CoreLinkHyps pl}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {auxvPtr randPtr tp tid : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hRandU : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : X86.GName)
    (hCtxM : ctx ⊢ (VerifiedLibraries.MallocngX86.mkPoolMallocngX86Iface
      (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandU td γm γh).Ctx)
    (hTidNe : tid ≠ 0#64)
    (v : BitVec 64) (out : List (BitVec 8))
    (sc : Bool) (netBudget liveUsed liveTables : Nat) :
    let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
    FnSpecAt cfg (pl.atomAddr printU64Atom.id) ctx
      (printU64FnSpec v
        (HbStdoutRes γh pl tp tid sc out ∗ TablePool γm γh pl tp netBudget liveUsed liveTables sc)
        (HbStdoutRes γh pl tp tid false (out ++ AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]) ∗
          TablePool γm γh pl tp netBudget liveUsed liveTables false)
        (stdioPrintU64ColdStack 48 0 0 0 912) (some tp)) := by
  intro cfg
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hCodeMemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    X86.Entails.trans env.hMemCode (by unfold memCodeBundle; sep_perm)
  have hCodeMemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl :=
    X86.Entails.trans env.hMemCode (by unfold memCodeBundle; sep_perm)
  refine print_u64_even_fnSpecAt v _ _ (stdioPrintU64ColdStack 48 0 0 0 912)
    env.hCodePrintU64 env.hPrintU64Str hNoExt env.hDispDef env.hPrintDef fun valPtr argsPtr hArgsEven => ?_
  rw [env.hSymPrint]
  let dispFn := pl.atomAddr VerifiedLibraries.RustStdX86.rNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmtAtomId
  let pieces : List VerifiedLibraries.RustStdX86.FmtPiece :=
    [.placeholder valPtr dispFn, .lit [0x0a#8] (by decide) (by decide)]
  have hTmplEq : VerifiedLibraries.RustStdX86.encodeFmtTemplate pieces = printU64TemplateBytes := rfl
  have hArgsEq : VerifiedLibraries.RustStdX86.fmtArgsAt argsPtr 0 .full
      (VerifiedLibraries.RustStdX86.FmtPiece.argsOf pieces) =
      (X86.ptsToU64 argsPtr .full valPtr ∗ X86.ptsToU64 (argsPtr + 8#64) .full (pl.symAddr displayUsizeSym)) := by
    dsimp only [pieces, VerifiedLibraries.RustStdX86.FmtPiece.argsOf, VerifiedLibraries.RustStdX86.fmtArgsAt]
    rw [env.hSymDispUsize, show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero, X86.sepConj_emp]
  have hDecEq : VerifiedLibraries.RustStdX86.u64DecBytes v = AsmCore.formatDecimalNat v.toNat :=
    u64DecBytes_eq_formatDecimalNat v
  cases sc
  · -- Warm path (`sc = false`)
    intro rb retAddr stkCap hAl hDf hCap
    dsimp only [rustPrintU64FnSpec, HbStdoutRes]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (∃ₛ bufPtr : BitVec 64,
            ⌜bufPtr ≠ 0#64⌝ ∗
            stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn out [] ∗
            MBlock γh bufPtr 1024) ∗ _) ?_
    refine reaches_exists_sep_elim fun bufPtr => ?_
    have hW := VerifiedLibraries.RustStdX86.stdioPrint_u64_warm_fnSpecAt
      env.stdoutBase env.stdoutU64 X86.stdoutOwn 48 0 0 tp tid 0x400#64 bufPtr
      (pl.atomAddr printU64StrAtom.id) argsPtr valPtr v
      .full .full .discarded (.own Qp.half) .discarded .full .full out []
      (X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
       X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8] ∗
       ⌜bufPtr ≠ 0#64⌝ ∗ MBlock γh bufPtr 1024 ∗ TablePool γm γh pl tp netBudget liveUsed liveTables false)
      hTidNe (by simp [VerifiedLibraries.RustStdX86.LineWriterBufInv])
      (by decide) hArgsEven
      (fun ptr outCur chunk hPos hLt => write_stdout_clamped_fnSpecAt env.hIoPl env.hIoCode ptr outCur chunk hPos hLt tp)
      (fun dst src dstOld srcBs hEq hLt => hb_memcpy_generic_fnSpecAt rfl env.hMemPl hCodeMemcpy dst src dstOld srcBs hEq hLt)
      (fun dst src P => hb_memmove_zero_fnSpecAt rfl env.hMemPl hCodeMemmove dst src P)
    have hStackLe : stdioPrintU64WarmStack 48 0 0 ≤ stdioPrintU64ColdStack 48 0 0 0 912 := by decide
    have hRun := hW rb retAddr stkCap hAl hDf (by
      dsimp only [rustPrintU64FnSpec, VerifiedLibraries.RustStdX86.stdioPrintTightFnSpec] at hCap ⊢; omega)
    dsimp only [VerifiedLibraries.RustStdX86.stdioPrintTightFnSpec] at hRun
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
    rw [hTmplEq, hArgsEq, hDecEq, List.append_nil] at hRun
    refine X86.Reaches.mono_pre (by sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_)))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU64 valPtr .full v ∗
           X86.ptsToU64 argsPtr .full valPtr ∗
           X86.ptsToU64 (argsPtr + 8#64) .full (pl.symAddr displayUsizeSym) ∗
           ((X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
             X86.ptsToU64 tp .discarded tp ∗
             X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
             X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
             X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
             X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8] ∗
             (⌜bufPtr ≠ 0#64⌝ ∗ stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn
               (out ++ AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]) [] ∗
              MBlock γh bufPtr 1024)) ∗
            TablePool γm γh pl tp netBudget liveUsed liveTables false)) ∗
          X86.ptsTo (pl.atomAddr printU64StrAtom.id) .discarded printU64TemplateBytes) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_left _ ?_)))
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_intro (fun p => ⌜p ≠ 0#64⌝ ∗
          stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 p X86.stdoutOwn
            (out ++ AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]) [] ∗
          MBlock γh p 1024) bufPtr))))))
  · -- Cold path (`sc = true`)
    intro rb retAddr stkCap hAl hDf hCap
    dsimp only [rustPrintU64FnSpec, HbStdoutRes, TablePool]
    simp only [↓reduceIte]
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜out = []⌝ ∗ _) ?_
    refine X86.reaches_pure_elim fun hOutNil => ?_
    subst hOutNil
    have hBorrow := borrow_stdout_modeHeapCore γm γh pl netBudget liveUsed liveTables
    refine X86.Reaches.bupd_left
      (X86.Entails.trans (by sep_perm : _ ⊢ TablePoolCore γm γh pl netBudget liveUsed liveTables true ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ hBorrow) (X86.bupd_frame_r _ _))) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun pa => ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun sa => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜VerifiedLibraries.Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧
           VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗ _) ?_
    refine X86.reaches_pure_elim fun ⟨hPa, hSa⟩ => ?_
    have hAlloc1024 := rustAlloc_1024_to_stdoutBufMem
      (hb_rust_alloc_mode_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
        env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM 1024 pa sa (by decide) (by decide) hPa hSa)
    have hCold := VerifiedLibraries.RustStdX86.stdioPrint_u64_end_to_end_fnSpecAt
      env.stdoutBase env.stdoutCold env.stdoutU64 X86.stdoutOwn 48 0 0 0 912
      tp tid (pl.atomAddr printU64StrAtom.id) argsPtr valPtr v
      .full .discarded (.own Qp.half) .discarded .full .full []
      (PoolModeHeap γm γh pl tp pa sa)
      (fun bufPtr => ⌜bufPtr ≠ 0#64⌝ ∗ MBlock γh bufPtr 1024 ∗
        PoolModeHeap γm γh pl tp (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 1024)
          (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 1024))
      (TableStdoutBorrow γm netBudget liveUsed liveTables pa sa)
      hTidNe hArgsEven
      (hb_rust_no_alloc_shim_tls_fnSpecAt env.hSymNoAllocShim env.hCodeNoAllocShim hNoExt)
      hAlloc1024
      (fun ptr outCur chunk hPos hLt => write_stdout_clamped_fnSpecAt env.hIoPl env.hIoCode ptr outCur chunk hPos hLt tp)
      (fun dst src dstOld srcBs hEq hLt => hb_memcpy_generic_fnSpecAt rfl env.hMemPl hCodeMemcpy dst src dstOld srcBs hEq hLt)
      (fun dst src P => hb_memmove_zero_fnSpecAt rfl env.hMemPl hCodeMemmove dst src P)
    have hRun := hCold rb retAddr stkCap hAl hDf hCap
    dsimp only at hRun
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
    rw [hTmplEq, hArgsEq, hDecEq, List.nil_append] at hRun
    refine X86.Reaches.mono_pre (by
      dsimp only [PoolModeHeap]; sep_perm) (X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hRun))
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_)) (X86.bupd_frame_l _ _)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ bufPtr : BitVec 64,
            stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn
              (AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]) [] ∗
            ⌜bufPtr ≠ 0#64⌝ ∗ MBlock γh bufPtr 1024 ∗
            PoolModeHeap γm γh pl tp (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 1024)
              (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 1024)) ∗
          TableStdoutBorrow γm netBudget liveUsed liveTables pa sa ∗ _) ?_
    refine sepExists_sep_elim fun bufPtr => ?_
    have hRet := return_stdout_modeHeapCore γm γh pl netBudget liveUsed liveTables pa sa
    refine X86.Entails.trans (by
      dsimp only [PoolModeHeap]
      sep_perm : _ ⊢ (PoolModeHeapCore γm γh pl
        (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 1024)
        (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 1024) ∗
        TableStdoutBorrow γm netBudget liveUsed liveTables pa sa) ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hRet) (X86.Entails.trans (X86.bupd_frame_r _ _) ?_)
    refine X86.bupd_mono ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    simp only [List.nil_append]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
           X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
           X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
           X86.ptsToU64 valPtr .full v ∗
           X86.ptsToU64 argsPtr .full valPtr ∗
           X86.ptsToU64 (argsPtr + 8#64) .full (pl.symAddr displayUsizeSym) ∗
           ((X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
             X86.ptsToU64 tp .discarded tp ∗
             X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
             X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) .full 0#32 ∗
             X86.ptsTo (stdoutGlobalAddr pl + 0x31#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
             X86.ptsTo (stdoutGlobalAddr pl + 0x3c#64) .full [0#8, 0#8, 0#8, 0#8] ∗
             (⌜bufPtr ≠ 0#64⌝ ∗ stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 bufPtr X86.stdoutOwn
               (AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]) [] ∗
              MBlock γh bufPtr 1024)) ∗
            (VerifiedLibraries.MallocngX86.ErrnoOwn tp ∗
             TablePoolCore γm γh pl netBudget liveUsed liveTables false))) ∗
          X86.ptsTo (pl.atomAddr printU64StrAtom.id) .discarded printU64TemplateBytes) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)))))))
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepExists_intro (fun p => ⌜p ≠ 0#64⌝ ∗
          stdoutLockReadyState (stdoutGlobalAddr pl) 0x400#64 p X86.stdoutOwn
            (AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]) [] ∗
          MBlock γh p 1024) bufPtr))))))

private theorem hb_stderr_write_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (env : HashbrownIoEnv onExit oom onFault pl ctx)
    (tp tid selfPtr bufPtr bufLen : BitVec 64) (bs err : List (BitVec 8))
    (hTidNe : tid ≠ 0#64)
    (hCase :
      (bufPtr = pl.atomAddr cliInvalidCmdStrAtom.id ∧ bufLen = 23#64 ∧
        bs = AsmCore.Process.bytesOfString "error: invalid command\n") ∨
      (bufPtr = pl.atomAddr cliLineTooLongStrAtom.id ∧ bufLen = 21#64 ∧
        bs = AsmCore.Process.bytesOfString "error: line too long\n")) :
    let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
    FnSpecAt cfg (pl.symAddr stderrWriteAllSym) ctx
      (stderrWriteAllFnSpec selfPtr bufPtr bufLen
        (X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗ HbStderrRes pl tp tid err)
        (fun ret => ⌜ret = 0#64⌝ ∗
          X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗
          HbStderrRes pl tp tid (err ++ bs))
        (some tp)) := by
  intro cfg
  have hBufPts : ctx ⊢ X86.ptsTo bufPtr .discarded bs := by
    rcases hCase with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · have h := X86.Entails.trans env.hInvalidCmdStrRo (roDataAtomLoaded_noRelocs (by decide) (by decide))
      rwa [show cliInvalidCmdStrAtom.bytes = AsmCore.Process.bytesOfString "error: invalid command\n" by decide] at h
    · have h := X86.Entails.trans env.hTooLongStrRo (roDataAtomLoaded_noRelocs (by decide) (by decide))
      rwa [show cliLineTooLongStrAtom.bytes = AsmCore.Process.bytesOfString "error: line too long\n" by decide] at h
  have hBufMeta :
      bufLen ≠ 0xffffffffffffffff#64 ∧ bufLen.toNat = bs.length ∧
      BitVec.ofNat 64 bs.length = bufLen ∧
      bs.length ≤ AsmCore.MAX_RW_COUNT ∧
      bufPtr.toNat + bs.length ≤ X86_USER_VA_LIMIT.toNat := by
    rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide, by decide, env.hInvCmdVa⟩
    · exact ⟨by decide, by decide, by decide, by decide, env.hTooLongVa⟩
  have hWrite : FnSpecAt cfg (pl.symAddr writeSym) ctx
      (writeStderrGenericFnSpec bufPtr bufLen (X86.stderrOwn err) (X86.stderrOwn (err ++ bs)) 48 (some tp)) := by
    have hBase := VerifiedLibraries.MuslRustX86.write_stderr_fnSpecAt
      (onExit := onExit) (oom := oom) (onFault := onFault)
      (pl := pl) (buf := bufPtr) (q := .discarded) (bufBs := bs) (oldErr := err) env.hIoPl
    have hCtx := fnSpecAt_weaken_ctx env.hIoCode hBase
    have hTls := fnSpecAt_lift_tls (some tp) rfl hCtx
    rw [show pl.symAddr writeSym = pl.atomAddr writeAtomId from env.hIoPl.write_addr]
    intro rb retAddr cap hAlign hDf hCap
    have hRun := hTls rb retAddr cap hAlign hDf hCap
    refine X86.Reaches.mono_pre ?_ (X86.Reaches.mono_post (fun _ => ?_) hRun)
    · dsimp only [writeStderrGenericFnSpec, VerifiedLibraries.MuslRustX86.writeStderrFnSpec,
        readCallConvArgs, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine X86.Entails.trans (X86.sepConj_mono_left _
        (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx))
          (X86.sepConj_mono_right _ hBufPts))) ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜(rb.readReg64 .rdi).truncate 32 = 2#32 ∧ rb.readReg64 .rsi = bufPtr ∧ rb.readReg64 .rdx = bufLen⌝ ∗
          (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            (X86.ptsTo bufPtr .discarded bs ∗ X86.stderrOwn err))) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hfd, hptr, hcnt⟩ => ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
      exact X86.pure_sepConj_intro_left
        ⟨hfd, hptr, by rw [hcnt]; exact hBufMeta.2.1, hBufMeta.2.2.2.1, hBufMeta.2.2.2.2⟩
        X86.Entails.rfl
    · refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      dsimp only [writeStderrGenericFnSpec, VerifiedLibraries.MuslRustX86.writeStderrFnSpec,
        readCallConvRets, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine X86.pure_sepConj_elim_left fun hret => ?_
      rw [hBufMeta.2.2.1] at hret
      exact X86.pure_sepConj_intro_left hret (X86.sepConj_elim_right _ _)
  have hUnix := unixStderrWriteAll_fnSpecAt (pl := pl)
    bufPtr bufLen (X86.stderrOwn err) (X86.stderrOwn (err ++ bs))
    48 hBufMeta.1 env.hCodeUnixStderrW (fun _ => rfl) env.stdoutBase.hWriteDef env.stdoutBase.hWriteGot
    (fun h0 => by rcases hCase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases h0)
    (fun _ => hWrite)
  have hTidAddrEq : pl.codeTargetBase (.sym threadIdSym false) = pl.symAddr threadCurrentIdSym := by
    have hSymEq : threadIdSym = threadCurrentIdSym := rfl
    rw [hSymEq]
    simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
      env.stdoutBase.hDefId]
  have hRef : ∀ selfRef : BitVec 64,
      FnSpecAt cfg (pl.symAddr stderrRefWriteAllSym) ctx
        { cc := sysv6Cc
          stackNeed := 128 + 48
          tls := some tp
          spec := stderrRefWriteAllV4Spec selfRef bufPtr bufLen
            (X86.ptsTo selfRef .full (AsmCore.leBytes64 selfPtr) ∗
              X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗
              HbStderrRes pl tp tid err)
            (fun ret => X86.ptsTo selfRef .full (AsmCore.leBytes64 selfPtr) ∗
              ⌜ret = 0#64⌝ ∗
              X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗
              HbStderrRes pl tp tid (err ++ bs)) } := by
    intro selfRef
    rw [env.hSymStderrRefW]
    have hBase := stderrRefWriteAll_tidInit_fnSpecAt (pl := pl)
      selfRef selfPtr (pl.symAddr stderrInstanceSym)
      bufPtr bufLen tp tid .full .full (.own Qp.half) (X86.stderrOwn err) (X86.stderrOwn (err ++ bs))
      48 hTidNe env.hCodeStderrRefW (fun _ => rfl) hUnix
    rw [hTidAddrEq] at hBase
    refine FnSpec.weaken (Nat.le_refl _) (fun args => ?_) (fun _ rets => ?_) hBase
    · dsimp only [stderrRefWriteAllV4Spec, HbStderrRes, X86.ptsToU64]
      split <;> first | sep_perm | exact X86.Entails.rfl
    · dsimp only [stderrRefWriteAllV4Spec, HbStderrRes, X86.ptsToU64]
      refine X86.sepExists_mono fun ret => ?_; sep_perm
  rw [env.hSymStderrW]
  exact stderrWriteAll_fnSpecAt (pl := pl) selfPtr bufPtr bufLen
    (X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗ HbStderrRes pl tp tid err)
    (fun ret => ⌜ret = 0#64⌝ ∗
      X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗
      HbStderrRes pl tp tid (err ++ bs))
    (128 + 48) (by omega) env.hCodeStderrW (fun _ => rfl) env.hStderrRefDef env.hStderrRefGot hRef

/-! ## 6. Public Exports: `hashbrownCli_closure_fnSpecAt` & `hashbrownCli_warm_drop_glue_fnSpecAt` -/

private theorem le_sub_of_add3_le {a b c d : Nat} (h : a + b + c ≤ d) : c ≤ d - a := by omega

private theorem le_of_add3_left {a b c d : Nat} (h : a + b + c ≤ d) : a ≤ d := by omega

private theorem hbNewTemplate_ptsTo_io (pl : LinkPlacement) :
    RODataAtomLoaded hbNewTemplateDataAtom pl ⊢
      X86.ptsTo (pl.atomAddr hbNewTemplateDataAtom.id) .discarded
        (AsmCore.leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ AsmCore.leBytes64 0#64) ∗
      X86.ptsTo (pl.atomAddr hbNewTemplateDataAtom.id + 16#64) .discarded
        (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64) := by
  have hReal := AtomSep.ObjLink.roDataAtomLoadedG_realizes_bytes (Prop_ := X86.SepProp)
    x86RelocArch hbNewTemplateDataAtom pl (by decide)
  dsimp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.ptsTo,
    X86.ObjLink.instIpmLogicX86] at hReal
  have hBytes :
      AtomSep.ObjLink.realizeRODataBytesFor x86RelocArch hbNewTemplateDataAtom pl =
        (AsmCore.leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ AsmCore.leBytes64 0#64) ++
        (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64) := by
    dsimp only [AtomSep.ObjLink.realizeRODataBytesFor, AtomSep.ObjLink.roDataChunksFor,
      AtomSep.ObjLink.realizeDataRelocChunkFor, AtomSep.ObjLink.concatByteChunks,
      AtomSep.ObjLink.absDataRelocWidthFor, x86RelocArch,
      hbNewTemplateDataAtom,
      lanon_9f2b42248cf3c7d99ddac8b49d1cb42e_1Atom]
    simp only [X86.ObjLink.LinkPlacement.resolveTarget, X86.ObjLink.LinkPlacement.targetBase,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  rw [hBytes] at hReal
  have hSplit := X86.ptsTo_append (addr := pl.atomAddr hbNewTemplateDataAtom.id) (q := .discarded)
    (bs1 := AsmCore.leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ AsmCore.leBytes64 0#64)
    (bs2 := AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64) (by simp [AsmCore.leBytes64])
  have hLen16 :
      (AsmCore.leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ AsmCore.leBytes64 0#64).length = 16 := by
    simp [AsmCore.leBytes64]
  rw [hLen16] at hSplit
  simpa only [RODataAtomLoaded, hSplit] using hReal

/-- End-to-end `std::rt::lang_start::{{closure}}` contract matching Stage 5 of
    `VerifiedLibraries.RustStdX86.lang_start_internal_end_to_end_fnSpecAt`. -/
public theorem hashbrownCli_closure_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (env : HashbrownIoEnv onExit oom onFault pl ctx)
    {hPl : MallocngX86Placement pl} {hLh : MallocngX86CoreLinkHyps pl}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {auxvPtr randPtr tp tid mainSlot : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hRandU : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : X86.GName)
    (hCtxM : ctx ⊢ (VerifiedLibraries.MallocngX86.mkPoolMallocngX86Iface
      (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandU td γm γh).Ctx)
    (hTidNe : tid ≠ 0#64)
    (stdinBs : List (BitVec 8)) (hStdinMax : stdinBs.length ≤ Pure.PureMaxStdin)
    (paInit saInit : Nat)
    (hPaInit : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 8192 +
      VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound stdinBs.length +
      (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinBs.length) ≤ paInit)
    (hSaInit : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 8192 + 800 + 1000 ≤ saInit) :
    let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
    let lines := CaseStudies.Hashbrown.splitLines stdinBs
    let tooLong := lines.any (fun l => CaseStudies.Hashbrown.MaxLineLen < l.length)
    let exitCode32 : BitVec 32 := if tooLong then 1#32 else 0#32
    let outExp : List (BitVec 8) :=
      if tooLong then [] else (CaseStudies.Hashbrown.evalLines lines).1
    let errExp : List (BitVec 8) :=
      if tooLong then AsmCore.Process.bytesOfString "error: line too long\n"
      else (CaseStudies.Hashbrown.evalLines lines).2
    let Pre : X86.SepProp :=
      X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
      X86.ptsToU64 tp .discarded tp ∗
      X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) .full tid ∗
      X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
      X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
      RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom pl ∗
      RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtom pl ∗
      StderrLockUnlocked (pl.symAddr stderrInstanceSym) ∗
      PoolInitHeap γm γh pl tp 0 paInit saInit ∗
      X86.stdinOwn stdinBs ∗ X86.stdoutOwn [] ∗ X86.stderrOwn []
    let Post : X86.SepProp :=
      X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
      X86.ptsToU64 tp .discarded tp ∗
      X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) .full tid ∗
      X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
      X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
      StderrLockUnlocked (pl.symAddr stderrInstanceSym) ∗
      (∃ₛ stdoutBufPtr : BitVec 64,
        rtCleanupStdoutPre pl (if outExp.isEmpty then 3#32 else 0#32) 0x400#64 stdoutBufPtr
          [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        (if outExp.isEmpty then X86.emp
         else ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024)) ∗
      (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗
      X86.stdoutOwn outExp ∗ X86.stderrOwn errExp
    FnSpecAt cfg (pl.atomAddr langStartClosureAtom.id) ctx
      (langStartMainFnSpec mainSlot exitCode32 Pre Post 16416 (some tp)) := by
  intro cfg lines tooLong exitCode32 outExp errExp Pre Post
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let M : HbAllocModel := hbPoolAllocModel γm γh pl tp
  let netBudget := Pure.hashbrownNetBudget stdinBs.length
  let pa1 := paInit - VerifiedLibraries.Mallocng.Pure.mallocPhysCost 8192
  let sa1 := saInit - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 8192
  have hBudOk : HashbrownPoolBudgetOk M netBudget stdinBs.length :=
    ⟨hStdinMax, Nat.le_refl _, fun k hk2 hk30 =>
      hbPoolAllocModel_cost_le γm γh pl tp k hk2 hk30⟩
  -- 1. Build `HashbrownX86MapOps`
  have hTmpl := X86.Entails.trans env.hTmplRo (hbNewTemplate_ptsTo_io pl)
  have hEmptyCtrlPts : ctx ⊢ X86.ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded
      (List.replicate 16 Pure.TAG_EMPTY) := by
    have h := X86.Entails.trans env.hEmptyCtrlRo (roDataAtomLoaded_noRelocs (by decide) (by decide))
    rwa [show hbEmptyCtrlDataAtom.bytes = List.replicate 16 Pure.TAG_EMPTY by decide] at h
  have hCstPts : ctx ⊢ X86.ptsTo (pl.atomAddr cst16_off0AtomId) .discarded cst16_off0Atom.bytes :=
    X86.Entails.trans env.hCstRo (roDataAtomLoaded_noRelocs (by decide) (by decide))
  have hCodeMemmove : ctx ⊢ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl :=
    X86.Entails.trans env.hMemCode (by unfold memCodeBundle; sep_perm)
  let ops : HashbrownX86MapOps cfg pl ctx M (some tp) :=
    mkHashbrownX86MapOps M 752 0 0 832 hNoExt
      env.hSymNew env.hSymLen env.hSymIsEmpty env.hSymClear env.hSymDrop
      env.hSymWithCap env.hSymContains env.hSymGet env.hSymRemove env.hSymInsert env.hSymRR
      env.hCodeNew env.hCodeLen env.hCodeIsEmpty env.hCodeClear env.hCodeDrop
      env.hCodeWithCap env.hCodeContains env.hCodeGet env.hCodeRemove env.hCodeInsert env.hCodeRR
      env.hTmplDef
      (X86.Entails.trans hTmpl (X86.sepConj_elim_right _ _))
      (X86.Entails.trans hTmpl (X86.sepConj_elim_left _ _))
      env.hEmptyCtrlDef hEmptyCtrlPts env.hCtrlNe env.hCtrlAl env.hCtrlBd
      env.hCstDef hCstPts env.hCstAlign
      env.hRRDef env.hCapOvfDef env.hAllocErrDef env.stdoutCold.hShimDef
      env.stdoutCold.hAllocDef env.hDeallocDef env.hMemsetDef env.stdoutBase.hMemmoveDef
      env.hMemsetGot env.stdoutBase.hMemmoveGot
      (by decide) (by decide) (by decide) (by decide)
      (hb_rust_no_alloc_shim_fnSpecAt env.hSymNoAllocShim env.hCodeNoAllocShim hNoExt)
      (fun size align nb lu lt sc =>
        hb_rust_alloc_table_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
          env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM size align nb lu lt sc)
      (fun ptr size align nb lu lt sc =>
        hb_rust_dealloc_table_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
          env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM ptr size align nb lu lt sc)
      (fun dst b n => hb_memset_uninit_of_musl rfl env.hMemPl env.hCodeMemset dst b n)
      (fun dst oldBs => hb_memset_full_of_musl rfl env.hMemPl env.hCodeMemset dst oldBs)
      (fun dst src dstOld srcBs => hb_memmove_disjoint_of_musl rfl env.hMemPl hCodeMemmove dst src dstOld srcBs)
  -- 2. Stdin resources (`PStdin`, `PRead`, `QBuf`, `QBufPool`, `QBufExit`, `QEnd`)
  let PStdin : X86.SepProp :=
    X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
    RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom pl ∗
    PoolInitHeap γm γh pl tp 0 paInit saInit ∗
    X86.stdinOwn stdinBs
  let PRead : X86.SepProp :=
    X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
    X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full 0#32 ∗
    (∃ₛ stdinBuf : BitVec 64,
      stdinMutexInitFields (stdinInstanceAddr pl) stdinBuf ∗
      X86.ptsToUninit stdinBuf 8192 ∗ MBlock γh stdinBuf 8192) ∗
    PoolInitHeap γm γh pl tp 1 pa1 sa1 ∗
    X86.stdinOwn stdinBs
  let QBuf : Nat → BitVec 64 → X86.SepProp := fun vecCap bufPtr =>
    X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
    (if vecCap = 0 then
       ⌜stdinBs.length = 0⌝ ∗ PoolInitHeap γm γh pl tp 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000
     else
       ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
       MBlock γh bufPtr vecCap ∗
       PoolInitHeap γm γh pl tp 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000)
  let QBufPool : Nat → BitVec 64 → X86.SepProp := fun vecCap bufPtr =>
    X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
    (if vecCap = 0 then X86.emp
     else ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
       MBlock γh bufPtr vecCap)
  let QBufExit : Nat → BitVec 64 → X86.SepProp := fun vecCap bufPtr =>
    X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
    (if vecCap = 0 then
       (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd)
     else
       ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
       MBlock γh bufPtr vecCap ∗
       (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd))
  let QEnd : X86.SepProp :=
    X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
    (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd)
  have hQBufAddr : ∀ vecCap bufPtr, stdinBs.length ≤ vecCap →
      QBuf vecCap bufPtr ⊢
        ⌜(0 < stdinBs.length → bufPtr ≠ 0#64 ∧ bufPtr.toNat + stdinBs.length < 2 ^ 64)⌝ ∗
        QBuf vecCap bufPtr := by
    intro vecCap bufPtr hLe
    dsimp only [QBuf]
    by_cases h0 : vecCap = 0
    · simp only [h0, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜stdinBs.length = 0⌝ ∗ _) ?_
      refine X86.pure_sepConj_elim_left fun hNil => ?_
      refine X86.pure_sepConj_intro_left (fun hPos => absurd hPos (by omega)) ?_
      exact X86.Entails.trans (X86.pure_sepConj_intro_left hNil X86.Entails.rfl) (by sep_perm)
    · simp only [h0, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ _) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hNe, hVa⟩ => ?_
      have hLim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
      refine X86.pure_sepConj_intro_left (fun _ => ⟨hNe, by omega⟩) ?_
      exact X86.Entails.trans
        (X86.pure_sepConj_intro_left (φ := bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat)
          ⟨hNe, hVa⟩ X86.Entails.rfl) (by sep_perm)
  have hQBufToPool : ∀ vecCap bufPtr,
      QBuf vecCap bufPtr ⊢ |==> (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 true) := by
    intro vecCap bufPtr
    dsimp only [QBuf, QBufPool, M, hbPoolAllocModel, PoolInitHeap, TablePool]
    have hPoolStep := poolCore_of_initHeapCore_1000 γm γh pl netBudget
    by_cases h0 : vecCap = 0
    · simp only [h0, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (PoolInitHeapCore γm γh pl 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000 ∗
             (X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
              VerifiedLibraries.MallocngX86.ErrnoOwn tp)) ∗
            ⌜stdinBs.length = 0⌝) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hPoolStep)
        (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm)))
    · simp only [h0, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ PoolInitHeapCore γm γh pl 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000 ∗
            (X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
             ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
             MBlock γh bufPtr vecCap ∗ VerifiedLibraries.MallocngX86.ErrnoOwn tp)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hPoolStep)
        (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm)))
  have hQBufToExit : ∀ vecCap bufPtr, QBuf vecCap bufPtr ⊢ |==> QBufExit vecCap bufPtr := by
    intro vecCap bufPtr
    dsimp only [QBuf, QBufExit, PoolInitHeap]
    have hToMode := VerifiedLibraries.MallocngX86.PoolInitHeapCore_to_modeHeapCore
      γm γh pl 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000
    by_cases h0 : vecCap = 0
    · simp only [h0, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (PoolInitHeapCore γm γh pl 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000 ∗
             (X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
              VerifiedLibraries.MallocngX86.ErrnoOwn tp)) ∗ ⌜stdinBs.length = 0⌝) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hToMode) (X86.Entails.trans ?_ (X86.bupd_intro _))
      refine X86.Entails.trans (by unfold PoolModeHeap; sep_perm :
        _ ⊢ X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
            PoolModeHeap γm γh pl tp (HASHBROWN_POOL_OVERHEAD + netBudget) 1000) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.Entails.trans ?_
        (X86.sepExists_intro (fun pa => ∃ₛ sa : Nat, PoolModeHeap γm γh pl tp pa sa)
          (HASHBROWN_POOL_OVERHEAD + netBudget))
      exact X86.sepExists_intro (fun sa => PoolModeHeap γm γh pl tp (HASHBROWN_POOL_OVERHEAD + netBudget) sa) 1000
    · simp only [h0, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ PoolInitHeapCore γm γh pl 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000 ∗
            (X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
             ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
             MBlock γh bufPtr vecCap ∗ VerifiedLibraries.MallocngX86.ErrnoOwn tp)) ?_
      refine X86.Entails.trans (X86.sepConj_mono_left _ hToMode) (X86.Entails.trans ?_ (X86.bupd_intro _))
      refine X86.Entails.trans (by unfold PoolModeHeap; sep_perm :
        _ ⊢ X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
            ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            MBlock γh bufPtr vecCap ∗
            PoolModeHeap γm γh pl tp (HASHBROWN_POOL_OVERHEAD + netBudget) 1000) ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      refine X86.Entails.trans ?_
        (X86.sepExists_intro (fun pa => ∃ₛ sa : Nat, PoolModeHeap γm γh pl tp pa sa)
          (HASHBROWN_POOL_OVERHEAD + netBudget))
      exact X86.sepExists_intro (fun sa => PoolModeHeap γm γh pl tp (HASHBROWN_POOL_OVERHEAD + netBudget) sa) 1000
  have hPoolToExit : ∀ vecCap bufPtr sc,
      (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 sc) ⊢ |==> QBufExit vecCap bufPtr := by
    intro vecCap bufPtr sc
    dsimp only [QBufPool, QBufExit, M, hbPoolAllocModel, TablePool]
    have hToMode := modeHeapCore_of_tablePoolCore γm γh pl netBudget sc
    refine X86.Entails.trans (by sep_perm : _ ⊢ TablePoolCore γm γh pl netBudget 0 0 sc ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hToMode) (X86.Entails.trans (X86.bupd_frame_r _ _) ?_)
    refine X86.bupd_mono ?_
    by_cases h0 : vecCap = 0
    · simp only [h0, ↓reduceIte]
      refine X86.Entails.trans (by unfold PoolModeHeap; sep_perm :
        _ ⊢ X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
            PoolModeHeap γm γh pl tp netBudget 64) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.Entails.trans ?_
        (X86.sepExists_intro (fun pa => ∃ₛ sa : Nat, PoolModeHeap γm γh pl tp pa sa) netBudget)
      exact X86.sepExists_intro (fun sa => PoolModeHeap γm γh pl tp netBudget sa) 64
    · simp only [h0, ↓reduceIte]
      refine X86.Entails.trans (by unfold PoolModeHeap; sep_perm :
        _ ⊢ X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
            ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            MBlock γh bufPtr vecCap ∗
            PoolModeHeap γm γh pl tp netBudget 64) ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
      refine X86.Entails.trans ?_
        (X86.sepExists_intro (fun pa => ∃ₛ sa : Nat, PoolModeHeap γm γh pl tp pa sa) netBudget)
      exact X86.sepExists_intro (fun sa => PoolModeHeap γm γh pl tp netBudget sa) 64
  -- 3. `stdin()` cold init (`0 → 1`)
  have hStdin : FnSpecAt cfg (pl.symAddr stdinSym) ctx
      { cc := sysv6Cc, stackNeed := 1008, tls := some tp
        spec := rustMainStdinV4Spec (stdinInstanceAddr pl) PStdin PRead } := by
    rw [env.hStdinAddr]
    have hAllocStdin := hb_rust_alloc_init_step_fnSpecAt (onExit := onExit) (oom := oom)
      (onFault := onFault) env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM
      0 8192 paInit saInit (by decide) (by decide) (by decide)
      (le_of_add3_left hPaInit) (le_of_add3_left hSaInit)
    have hCold := VerifiedLibraries.RustStdX86.stdin_cold_end_to_end_fnSpecAt
      (runCfg := cfg) (tls := some tp) (pl := pl) (ctx := ctx)
      (PoolInitHeap γm γh pl tp 0 paInit saInit)
      (fun bufPtr => X86.ptsToUninit bufPtr 8192 ∗ MBlock γh bufPtr 8192 ∗
        PoolInitHeap γm γh pl tp 1 pa1 sa1)
      0 752 env.hStdinNe env.stdoutCold.hOnceCallAddr
      env.hCodeStdin env.hCodeStdinInit env.stdoutCold.hCodeOnceCall
      env.hCodeStdinClosure env.hVtableStdin hNoExt
      env.stdoutCold.hOnceCallDef env.stdoutCold.hOnceCallGot
      env.stdoutCold.hSysDef env.stdoutCold.hErrLocDef
      env.stdoutCold.hSysGot env.stdoutCold.hErrLocGot
      env.stdoutCold.hShimDef env.stdoutCold.hShimGot
      env.stdoutCold.hAllocDef env.stdoutCold.hAllocGot
      env.stdoutCold.hUnwrapDef env.stdoutCold.hUnwrapGot
      env.stdoutCold.hErrDef env.stdoutCold.hErrGot
      (hb_rust_no_alloc_shim_tls_fnSpecAt env.hSymNoAllocShim env.hCodeNoAllocShim hNoExt)
      (FnSpec.weaken (Nat.le_refl 752) (fun _ => X86.Entails.rfl) (fun _ rets => by
        dsimp only [rustAllocBytesOkFnSpec]
        refine X86.sepExists_mono fun p => ?_
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ⌜rets = [.int .w64 p] ∧ p ≠ 0#64⌝ ∗
              ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 8192 ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
              X86.ptsToUninit p 8192 ∗ MBlock γh p 8192 ∗ _) ?_
        refine X86.pure_sepConj_elim_left fun h1 => X86.pure_sepConj_elim_left fun _ =>
          X86.pure_sepConj_intro_left h1 (by dsimp only [pa1, sa1]; sep_perm)) hAllocStdin)
    intro rb retAddr stkCap hAl hDf hCap
    have hFr := FnSpec.frame
      (X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗ X86.stdinOwn stdinBs) hCold
    have hRun := hFr rb retAddr stkCap hAl hDf (by
      dsimp only [VerifiedLibraries.RustStdX86.stdinColdOrWarmFnSpec, FnSpec.withFrame] at hCap ⊢
      exact Nat.le_trans (by decide) hCap)
    dsimp only [rustMainStdinV4Spec, PStdin, PRead,
      VerifiedLibraries.RustStdX86.stdinColdOrWarmFnSpec, FnSpec.withFrame] at hRun ⊢
    refine X86.Reaches.bupd_left
      (X86.Entails.trans (by sep_perm :
        _ ⊢ RWDataAtomInit VerifiedLibraries.RustStdX86.rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtom pl ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ (VerifiedLibraries.RustStdX86.rwDataInit_stdin_split pl))
          (X86.bupd_frame_r _ _))) ?_
    refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
             X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
             ((X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full 3#32 ∗
               stdinMutexUninitFields (stdinInstanceAddr pl) ∗
               PoolInitHeap γm γh pl tp 0 paInit saInit) ∗
              (X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗ X86.stdinOwn stdinBs))) ∗
            (X86.ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
             X86.ptsTo (stdinInstanceAddr pl + 0x29#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
             X86.ptsTo (stdinInstanceAddr pl + 0x34#64) .full [0#8, 0#8, 0#8, 0#8])) ?_
      exact X86.sepConj_elim_left _ _) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_)))
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ bufPtr : BitVec 64,
            stdinMutexInitFields (stdinInstanceAddr pl) bufPtr ∗
            X86.ptsToUninit bufPtr 8192 ∗ MBlock γh bufPtr 8192 ∗
            PoolInitHeap γm γh pl tp 1 pa1 sa1) ∗ _) ?_
    refine sepExists_sep_elim fun bufPtr => ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (stdinInstanceAddr pl)]⌝ ∗
          X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
          X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full 0#32 ∗
          (stdinMutexInitFields (stdinInstanceAddr pl) bufPtr ∗
           X86.ptsToUninit bufPtr 8192 ∗ MBlock γh bufPtr 8192) ∗
          PoolInitHeap γm γh pl tp 1 pa1 sa1 ∗ X86.stdinOwn stdinBs) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_left _ (X86.sepExists_intro
        (fun stdinBuf => stdinMutexInitFields (stdinInstanceAddr pl) stdinBuf ∗
          X86.ptsToUninit stdinBuf 8192 ∗ MBlock γh stdinBuf 8192) bufPtr))))
  -- 4. `<Stdin as Read>::read_to_end` (`5024` B stack)
  have hReadToEnd : ∀ handlePtr vecPtr,
      FnSpecAt cfg (pl.symAddr stdinReadToEndSym) ctx
        (rustMainReadToEndFnSpec handlePtr vecPtr (stdinInstanceAddr pl) 0 1#64 [] stdinBs
          PRead QBuf 5024 (some tp)) := by
    intro handlePtr vecPtr
    rw [env.hStdinReadToEndAddr]
    let hStream := hb_mkDefaultReadStream (onExit := onExit) (oom := oom) (onFault := onFault)
      env (hPl := hPl) (hLh := hLh) (hRandUnique := fun _ _ => trivial) hRandU td hUnlock γm γh hCtxM
      vecPtr stdinBs.length pa1 sa1 hStdinMax (by dsimp only [pa1]; omega)
      (by dsimp only [sa1]; omega)
    have hDefRead := VerifiedLibraries.RustStdX86.defaultReadToEnd_fnSpecAt
      (runCfg := cfg) (pl := pl) (ctx := ctx) (vecPtr := vecPtr) (initPtr := 1#64)
      (initCap := 0) (bsInit := []) (readBytes := stdinBs)
      hStream env.hCodeDefaultRead (fun _ _ => rfl) env.hReadDef env.hReadGot
      (Nat.le_refl 0) (by decide)
      (by simp only [List.length_nil, Nat.zero_add]; have : Pure.PureMaxStdin = 10 * 2 ^ 30 := rfl; omega)
    have hPanicEq : pl.codeTargetBase (.sym globalPanicCountSym false) = pl.symAddr globalPanicCountSym := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase, env.hPanicDef]
    intro rb retAddr stkCap hAl hDf hCap
    dsimp only [rustMainReadToEndFnSpec, rustMainReadToEndV4Spec, PRead] at hCap ⊢
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Ret2Cc, sysv6Ret2Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (∃ₛ stdinBuf : BitVec 64,
            stdinMutexInitFields (stdinInstanceAddr pl) stdinBuf ∗
            X86.ptsToUninit stdinBuf 8192 ∗ MBlock γh stdinBuf 8192) ∗ _) ?_
    refine reaches_exists_sep_elim fun stdinBuf => ?_
    have hBufReader := VerifiedLibraries.RustStdX86.bufReaderStdinReadToEnd_fnSpecAt
      (runCfg := cfg) (pl := pl) (ctx := ctx)
      (bufReaderPtr := stdinInstanceAddr pl + 8#64) (vecPtr := vecPtr)
      (rawBufPtr := stdinBuf) (pos := 0#64) (initPtr := 1#64) (qBuf := .full)
      (initCap := 0) (bsInit := []) (readBytes := stdinBs)
      env.hCodeBufReader (fun _ _ => rfl) hDefRead
    have hTop := VerifiedLibraries.RustStdX86.stdinReadToEnd_fnSpecAt
      (runCfg := cfg) (pl := pl) (ctx := ctx)
      (handlePtr := handlePtr) (vecPtr := vecPtr) (stdinHandle := stdinInstanceAddr pl)
      (initPtr := 1#64) (poisonByte := 0#8) (qPanic := (.own Qp.half)) (qPoison := .full)
      (initCap := 0) (bsInit := []) (readBytes := stdinBs)
      env.hCodeStdinReadToEnd hNoExt env.hPanicDef env.hPanicGot hBufReader
    have hRun := hTop rb retAddr stkCap hAl hDf (by
      dsimp only [stdinReadToEndRet2OkFnSpec] at hCap ⊢; omega)
    dsimp only [stdinReadToEndRet2OkFnSpec, stdinMutexInitFields] at hRun
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Ret2Cc, sysv6Ret2Cc, mkX86Cc, x86LocEnv, List.map] at hRun
    rw [hPanicEq,
      show stdinInstanceAddr pl + 8#64 + 0x10#64 = stdinInstanceAddr pl + 0x18#64 by bv_omega,
      show stdinInstanceAddr pl + 8#64 + 0x18#64 = stdinInstanceAddr pl + 0x20#64 by bv_omega] at hRun
    dsimp only [hStream, hb_mkDefaultReadStream] at hRun
    refine X86.Reaches.mono_pre (by
      dsimp only [stdinMutexInitFields, hbStdinStreamInv, tlsRes]
      simp only [↓reduceIte, List.length_nil, Nat.sub_zero, X86.emp_sepConj]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (ctx ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
             X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
             ⌜rb.readReg64 .rdi = handlePtr ∧ rb.readReg64 .rsi = vecPtr⌝ ∗
             X86.ptsToU64 handlePtr .full (stdinInstanceAddr pl) ∗
             X86.ptsToU64 vecPtr .full 0#64 ∗
             X86.ptsToU64 (vecPtr + 8#64) .full 1#64 ∗
             X86.ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
             X86.ptsTo 1#64 .full [] ∗ X86.ptsToUninit (1#64 + 0#64) 0 ∗
             X86.ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
             X86.ptsTo (stdinInstanceAddr pl + 4#64) .full [0#8] ∗
             X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 8#64) .full stdinBuf ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 0x18#64) .full 0#64 ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 0x20#64) .full 0#64 ∗
             X86.fsBaseOwnAt .discarded tp ∗ X86.stdinOwn stdinBs ∗ PoolInitHeap γm γh pl tp 1 pa1 sa1) ∗
            (X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) .full 0#32 ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 0x10#64) .full 0x2000#64 ∗
             X86.ptsTo (stdinInstanceAddr pl + 0x28#64) .full [0#8] ∗
             X86.ptsToUninit stdinBuf 8192 ∗ MBlock γh stdinBuf 8192)) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (⟨trivial, trivial⟩ : True ∧ True) X86.Entails.rfl) ?_
      sep_perm) (X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hRun))
    refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_)) (X86.bupd_frame_l _ _)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ c : Nat, ∃ₛ p : BitVec 64,
            ⌜readCallConvRets sysv6Ret2Cc rb' = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 stdinBs.length)] ∧
             ([] : List (BitVec 8)).length + stdinBs.length ≤ c ∧ c < 2 ^ 64⌝ ∗
            X86.ptsToU64 handlePtr .full (stdinInstanceAddr pl) ∗
            X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 c) ∗
            X86.ptsToU64 (vecPtr + 8#64) .full p ∗
            X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (([] : List (BitVec 8)).length + stdinBs.length)) ∗
            X86.ptsTo p .full ([] ++ stdinBs) ∗
            X86.ptsToUninit (p + BitVec.ofNat 64 (([] : List (BitVec 8)).length + stdinBs.length))
              (c - (([] : List (BitVec 8)).length + stdinBs.length)) ∗
            X86.ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
            X86.ptsTo (stdinInstanceAddr pl + 4#64) .full [0#8] ∗
            X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
            X86.ptsToU64 (stdinInstanceAddr pl + 8#64) .full stdinBuf ∗
            X86.ptsToU64 (stdinInstanceAddr pl + 0x18#64) .full 0#64 ∗
            X86.ptsToU64 (stdinInstanceAddr pl + 0x20#64) .full 0#64 ∗
            hbStdinStreamInv γm γh pl tp stdinBs.length pa1 sa1 c p ([] ++ stdinBs) []) ∗ _) ?_
    refine sepExists_sep_elim fun c => sepExists_sep_elim fun p => ?_
    dsimp only [hbStdinStreamInv, QBuf]
    by_cases hc0 : c = 0
    · subst hc0
      simp only [↓reduceIte, List.nil_append, List.length_nil, Nat.zero_add]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜stdinBs = [] ∧ 0 = stdinBs.length⌝ ∗
            PoolInitHeap γm γh pl tp 1 pa1 sa1 ∗ _) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hNil, _⟩ => ?_
      have hStep12 : PoolInitHeap γm γh pl tp 1 pa1 sa1 ⊢
          PoolInitHeap γm γh pl tp 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000 := by
        rw [VerifiedLibraries.MallocngX86.PoolInitHeap_eq_errno_sep,
          VerifiedLibraries.MallocngX86.PoolInitHeap_eq_errno_sep]
        refine X86.sepConj_mono_right _ (X86.Entails.trans
          (VerifiedLibraries.MallocngX86.PoolInitHeapCore_step12 γm γh pl pa1 sa1) ?_)
        exact VerifiedLibraries.MallocngX86.PoolInitHeapCore_mono
          (le_sub_of_add3_le hPaInit) (le_sub_of_add3_le hSaInit)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hStep12) (X86.Entails.trans ?_ (X86.bupd_intro _))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      refine X86.Entails.trans (by
        dsimp only [sysv6Ret2Cc, VerifiedLibraries.RustStdX86.sysv6Ret2Cc, mkX86Cc]
        sep_perm :
        _ ⊢ (⌜SysvPreserved sysv6Ret2Cc rb rb'⌝ ∗
             X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
             X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
             (⌜readCallConvRets sysv6Ret2Cc rb' = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 stdinBs.length)] ∧
               stdinBs.length ≤ 0 ∧ (0 : Nat) < 2 ^ 64⌝ ∗
              X86.ptsToU64 handlePtr .full (stdinInstanceAddr pl) ∗
              X86.ptsToU64 vecPtr .full 0#64 ∗
              X86.ptsToU64 (vecPtr + 8#64) .full p ∗
              X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 stdinBs.length) ∗
              X86.ptsTo p .full stdinBs ∗
              X86.ptsToUninit (p + BitVec.ofNat 64 stdinBs.length) (0 - stdinBs.length) ∗
              X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
              PoolInitHeap γm γh pl tp 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000)) ∗
            (tlsRes (some tp) ∗
             X86.ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
             X86.ptsTo (stdinInstanceAddr pl + 4#64) .full [0#8] ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 8#64) .full stdinBuf ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 0x18#64) .full 0#64 ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 0x20#64) .full 0#64 ∗
             X86.stdinOwn [])) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ p)
      refine X86.Entails.trans (X86.pure_sepConj_intro_left (by simp [hNil] : stdinBs.length = 0) X86.Entails.rfl) ?_
      simp only [↓reduceIte]; sep_perm
    · simp only [hc0, ↓reduceIte, List.nil_append, List.length_nil, Nat.zero_add]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (∃ₛ fuel : Nat, ∃ₛ pa : Nat, ∃ₛ sa : Nat,
              ⌜stdinBs.length + 0 = stdinBs.length ∧
               8 ≤ c ∧ (([] : List (BitVec 8)) ≠ [] → 32 ≤ c) ∧
               stdinBs.length < c * 2 ^ fuel ∧ fuel ≤ 32 ∧
               VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel c stdinBs.length +
                 (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinBs.length) ≤ pa ∧
               VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel c stdinBs.length + 1000 ≤ sa ∧
               p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + c ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
              X86.stdinOwn [] ∗ MBlock γh p c ∗ PoolInitHeap γm γh pl tp 2 pa sa) ∗ _) ?_
      refine sepExists_sep_elim fun fuel => sepExists_sep_elim fun pa =>
        sepExists_sep_elim fun sa => ?_
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜stdinBs.length + 0 = stdinBs.length ∧
             8 ≤ c ∧ (([] : List (BitVec 8)) ≠ [] → 32 ≤ c) ∧
             stdinBs.length < c * 2 ^ fuel ∧ fuel ≤ 32 ∧
             VerifiedLibraries.RustStd.Pure.growLoopPhysNeed fuel c stdinBs.length +
               (HASHBROWN_POOL_OVERHEAD + Pure.hashbrownNetBudget stdinBs.length) ≤ pa ∧
             VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel c stdinBs.length + 1000 ≤ sa ∧
             p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + c ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            PoolInitHeap γm γh pl tp 2 pa sa ∗ _) ?_
      refine X86.pure_sepConj_elim_left fun ⟨_, _, _, _, _, hPa, hSa, hNe, _, hVa⟩ => ?_
      have hReb : PoolInitHeap γm γh pl tp 2 pa sa ⊢
          PoolInitHeap γm γh pl tp 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000 := by
        rw [VerifiedLibraries.MallocngX86.PoolInitHeap_eq_errno_sep,
          VerifiedLibraries.MallocngX86.PoolInitHeap_eq_errno_sep]
        exact X86.sepConj_mono_right _
          (VerifiedLibraries.MallocngX86.PoolInitHeapCore_mono
            (Nat.le_trans (Nat.le_add_left _ _) hPa) (Nat.le_trans (Nat.le_add_left _ _) hSa))
      refine X86.Entails.trans (X86.sepConj_mono_left _ hReb) (X86.Entails.trans ?_ (X86.bupd_intro _))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      refine X86.Entails.trans (by
        dsimp only [sysv6Ret2Cc, VerifiedLibraries.RustStdX86.sysv6Ret2Cc, mkX86Cc]
        sep_perm :
        _ ⊢ (⌜SysvPreserved sysv6Ret2Cc rb rb'⌝ ∗
             X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
             X86.stackBytes (rb.readReg64 .rsp) stkCap ∗
             (⌜readCallConvRets sysv6Ret2Cc rb' = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 stdinBs.length)] ∧
               stdinBs.length ≤ c ∧ c < 2 ^ 64⌝ ∗
              X86.ptsToU64 handlePtr .full (stdinInstanceAddr pl) ∗
              X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 c) ∗
              X86.ptsToU64 (vecPtr + 8#64) .full p ∗
              X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 stdinBs.length) ∗
              X86.ptsTo p .full stdinBs ∗
              X86.ptsToUninit (p + BitVec.ofNat 64 stdinBs.length) (c - stdinBs.length) ∗
              X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
              MBlock γh p c ∗
              PoolInitHeap γm γh pl tp 2 (HASHBROWN_POOL_OVERHEAD + netBudget) 1000)) ∗
            (tlsRes (some tp) ∗
             X86.ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
             X86.ptsTo (stdinInstanceAddr pl + 4#64) .full [0#8] ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 8#64) .full stdinBuf ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 0x18#64) .full 0#64 ∗
             X86.ptsToU64 (stdinInstanceAddr pl + 0x20#64) .full 0#64 ∗
             X86.stdinOwn [])) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ c)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ p)
      refine X86.Entails.trans
        (X86.pure_sepConj_intro_left (φ := p ≠ 0#64 ∧ p.toNat + c ≤ X86_USER_VA_LIMIT.toNat) ⟨hNe, hVa⟩ X86.Entails.rfl) ?_
      simp only [hc0, ↓reduceIte]; sep_perm
  -- 5. `Vec<u8>` buffer teardown (`__rust_dealloc` over `PoolModeHeap`)
  have hVecDealloc : ∀ bufPtr vecCap,
      FnSpecAt cfg (pl.symAddr rustDeallocSym) ctx
        { cc := sysv6Cc, stackNeed := 912, tls := some tp
          spec := rustVecDeallocV4Spec bufPtr vecCap QBufExit QEnd } := by
    intro bufPtr vecCap
    by_cases h0 : vecCap = 0
    · subst h0
      intro rb retAddr stkCap _ _ _
      dsimp only [rustVecDeallocV4Spec]
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ⌜rb.readReg64 .rdi = bufPtr ∧ rb.readReg64 .rsi = 0#64 ∧ rb.readReg64 .rdx = 1#64 ∧ 0 < 0⌝ ∗ _) ?_
      exact X86.reaches_pure_elim fun ⟨_, _, _, hPos⟩ => absurd hPos (by decide)
    · intro rb retAddr stkCap hAl hDf hCap
      dsimp only [rustVecDeallocV4Spec, QBufExit, QEnd]
      simp only [h0, ↓reduceIte]
      dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ ⌜rb.readReg64 .rdi = bufPtr ∧ rb.readReg64 .rsi = BitVec.ofNat 64 vecCap ∧
             rb.readReg64 .rdx = 1#64 ∧ 0 < vecCap⌝ ∗
            ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            (∃ₛ paEnd : Nat, ∃ₛ saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗ _) ?_
      refine X86.reaches_pure_elim fun ⟨hP, hSz, hAl1, hPos⟩ =>
        X86.reaches_pure_elim fun ⟨hNe, _⟩ =>
          reaches_exists_sep_elim fun paEnd => reaches_exists_sep_elim fun saEnd => ?_
      have hD := hb_rust_dealloc_mode_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
        env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM bufPtr vecCap paEnd saEnd
      have hFr := FnSpec.frame (X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64) hD
      have hRun := hFr rb retAddr stkCap hAl hDf hCap
      dsimp only [FnSpec.withFrame] at hRun
      dsimp only [readCallConvArgs, VerifiedLibraries.MallocngX86.sysv6Cc, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
      refine X86.Reaches.mono_pre (by
        refine X86.Entails.trans
          (X86.pure_sepConj_intro_left (φ := rb.readReg64 .rdi = bufPtr ∧ bufPtr ≠ 0#64) ⟨hP, hNe⟩ X86.Entails.rfl) ?_
        sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
      refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ ?_)))
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
            PoolModeHeap γm γh pl tp (paEnd + VerifiedLibraries.Mallocng.Pure.freePhysRefund vecCap) saEnd) ?_
      refine X86.sepConj_mono_right _ ?_
      refine X86.Entails.trans ?_
        (X86.sepExists_intro (fun pa => ∃ₛ sa : Nat, PoolModeHeap γm γh pl tp pa sa)
          (paEnd + VerifiedLibraries.Mallocng.Pure.freePhysRefund vecCap))
      exact X86.sepExists_intro (fun sa => PoolModeHeap γm γh pl tp (paEnd + VerifiedLibraries.Mallocng.Pure.freePhysRefund vecCap) sa) saEnd
  -- 6. Build `RustMainIO` and apply `hbRustMain_fnSpecAt`
  have hTruePts : ctx ⊢ X86.ptsTo (pl.atomAddr cliTrueStrDataAtom.id) .discarded
      (Pure.formatBoolOut true) := by
    have h := X86.Entails.trans env.hTrueStrRo (roDataAtomLoaded_noRelocs (by decide) (by decide))
    rwa [show cliTrueStrDataAtom.bytes = Pure.formatBoolOut true by decide] at h
  have hFalsePts : ctx ⊢ X86.ptsTo (pl.atomAddr cliFalseStrDataAtom.id) .discarded
      (Pure.formatBoolOut false) := by
    have h := X86.Entails.trans env.hFalseStrRo (roDataAtomLoaded_noRelocs (by decide) (by decide))
    rwa [show cliFalseStrDataAtom.bytes = Pure.formatBoolOut false by decide] at h
  have hNonePts : ctx ⊢ X86.ptsTo (pl.atomAddr cliNoneStrAtom.id) .discarded
      (AsmCore.Process.bytesOfString "none\n") := by
    have h := X86.Entails.trans env.hNoneStrRo (roDataAtomLoaded_noRelocs (by decide) (by decide))
    rwa [show cliNoneStrAtom.bytes = AsmCore.Process.bytesOfString "none\n" by decide] at h
  let io : RustMainIO cfg pl ctx M netBudget stdinBs (some tp) :=
    { StdoutRes := HbStdoutRes γh pl tp tid
      StderrRes := HbStderrRes pl tp tid
      PStdin := PStdin, PRead := PRead, QBuf := QBuf, QBufPool := QBufPool
      QBufExit := QBufExit, QEnd := QEnd
      stdinHandle := stdinInstanceAddr pl
      stdinStackNeed := 1008
      readToEndStackNeed := 5024
      vecDeallocStackNeed := 912
      printU64StackNeed := stdioPrintU64ColdStack 48 0 0 0 912
      printNoneStackNeed := stdioPrintLitColdStack 48 0 0 0 912
      hStdinStack := by decide
      hReadStack := by decide
      hDeallocStack := by decide
      hPrintU64Stack := by decide
      hPrintNoneStack := by decide
      hQBufAddr := hQBufAddr
      hQBufToPool := hQBufToPool
      hQBufToExit := hQBufToExit
      hPoolToExit := hPoolToExit
      hQBufExitZero := fun _ => by
        dsimp only [QBufExit, QEnd]; simp only [↓reduceIte]; exact X86.bupd_intro _
      hStdin := hStdin
      hReadToEnd := hReadToEnd
      hVecDealloc := hVecDealloc
      hParseCmd := fun outPtr linePtr line =>
        cliParseCommand_fnSpecAt outPtr linePtr .full line env.hCodeParseCmd hNoExt env.hCmdStrings
          (fun pfxPtr pfx => cliStripPrefix_fnSpecAt env.hCodeStripPrefix
            (fun aPtr aBs => cliBytesEq_fnSpecAt aPtr .full aBs pfxPtr .discarded pfx env.hCodeBytesEq hNoExt)
            hNoExt)
          (fun sretPtr bsPtr bs => cliSplitOnceSpace_fnSpecAt sretPtr bsPtr .full bs
            env.hCodeSplitOnce hNoExt)
          (fun bsPtr bs => cliParseDecimalU64_fnSpecAt bsPtr .full bs
            env.hCodeParseU64 hNoExt)
          (fun bPtr bBs => cliBytesEq_fnSpecAt linePtr .full line bPtr .discarded bBs
            env.hCodeBytesEq hNoExt)
      hStderrWrite := fun selfPtr bufPtr bufLen bs err hCase =>
        hb_stderr_write_fnSpecAt env tp tid selfPtr bufPtr bufLen bs err hTidNe hCase
      hPrintU64 := fun v out sc lu lt =>
        hb_print_u64_both_fnSpecAt env (hPl := hPl) (hLh := hLh) hRandU td hUnlock γm γh hCtxM hTidNe
          v out sc netBudget lu lt
      hPrintBool := fun b out sc lu lt =>
        cliPrintBool_fnSpecAt b _ _ (stdioPrintLitColdStack 48 0 0 0 912) (by decide)
          env.hCodePrintBool hNoExt env.hTrueDef env.hFalseDef env.hPrintDef (by
            cases b
            · exact hb_print_lit_both_fnSpecAt env (hPl := hPl) (hLh := hLh) hRandU td hUnlock γm γh hCtxM
                hTidNe (pl.atomAddr cliFalseStrDataAtom.id) (Pure.formatBoolOut false) out
                hFalsePts (by decide) (by decide) (by decide) sc netBudget lu lt
            · exact hb_print_lit_both_fnSpecAt env (hPl := hPl) (hLh := hLh) hRandU td hUnlock γm γh hCtxM
                hTidNe (pl.atomAddr cliTrueStrDataAtom.id) (Pure.formatBoolOut true) out
                hTruePts (by decide) (by decide) (by decide) sc netBudget lu lt)
      hPrintNone := fun out sc lu lt =>
        hb_print_lit_both_fnSpecAt env (hPl := hPl) (hLh := hLh) hRandU td hUnlock γm γh hCtxM
          hTidNe (pl.atomAddr cliNoneStrAtom.id) (AsmCore.Process.bytesOfString "none\n") out
          hNonePts (by decide) (by decide) (by decide) sc netBudget lu lt }
  have hOpsStacks := mkHashbrownX86MapOps_stackNeeds (runCfg := cfg) (tls := some tp) (pl := pl) (ctx := ctx)
    M 752 0 0 832 hNoExt
    env.hSymNew env.hSymLen env.hSymIsEmpty env.hSymClear env.hSymDrop
    env.hSymWithCap env.hSymContains env.hSymGet env.hSymRemove env.hSymInsert env.hSymRR
    env.hCodeNew env.hCodeLen env.hCodeIsEmpty env.hCodeClear env.hCodeDrop
    env.hCodeWithCap env.hCodeContains env.hCodeGet env.hCodeRemove env.hCodeInsert env.hCodeRR
    env.hTmplDef
    (X86.Entails.trans hTmpl (X86.sepConj_elim_right _ _))
    (X86.Entails.trans hTmpl (X86.sepConj_elim_left _ _))
    env.hEmptyCtrlDef hEmptyCtrlPts env.hCtrlNe env.hCtrlAl env.hCtrlBd
    env.hCstDef hCstPts env.hCstAlign
    env.hRRDef env.hCapOvfDef env.hAllocErrDef env.stdoutCold.hShimDef
    env.stdoutCold.hAllocDef env.hDeallocDef env.hMemsetDef env.stdoutBase.hMemmoveDef
    env.hMemsetGot env.stdoutBase.hMemmoveGot
    (by decide) (by decide) (by decide) (by decide)
    (hb_rust_no_alloc_shim_fnSpecAt env.hSymNoAllocShim env.hCodeNoAllocShim hNoExt)
    (fun size align nb lu lt sc =>
      hb_rust_alloc_table_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
        env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM size align nb lu lt sc)
    (fun ptr size align nb lu lt sc =>
      hb_rust_dealloc_table_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
        env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM ptr size align nb lu lt sc)
    (fun dst b n => hb_memset_uninit_of_musl rfl env.hMemPl env.hCodeMemset dst b n)
    (fun dst oldBs => hb_memset_full_of_musl rfl env.hMemPl env.hCodeMemset dst oldBs)
    (fun dst src dstOld srcBs => hb_memmove_disjoint_of_musl rfl env.hMemPl hCodeMemmove dst src dstOld srcBs)
  rcases hOpsStacks with ⟨hStClear, hStDrop, hStWcA, hStWcM, hStIns⟩
  have hRustMain := hbRustMain_fnSpecAt M stdinBs netBudget ops io hBudOk
    (by dsimp only [ops]; rw [hStClear]; decide)
    (by dsimp only [ops]; rw [hStDrop]; decide)
    (by dsimp only [ops]; rw [hStWcA, hStWcM]; decide)
    (by dsimp only [ops]; rw [hStIns]; decide)
    env.hCodeRustMain env.hSwitchTable hNoExt
    env.hStdinDef env.hReadToEndDef env.hErrDropDef env.hDeallocDef
    env.hNewDef env.hRemoveDef env.hStderrWDef env.hContainsDef env.hGetDef
    env.hIsEmptyDef env.hInsertDef env.hDropDef env.hWithCapDef env.hLenDef
    env.hClearDef env.hPrintDef env.hStderrInstDef
  -- 7. Wrap through `__rust_begin_short_backtrace` + `std::rt::lang_start::{{closure}}`
  let exitCode8 : BitVec 8 := if tooLong then 1#8 else 0#8
  have hBt := rust_begin_short_backtrace_fnSpecAt (pl.atomAddr rustMainAtom.id)
    (io.PStdin ∗ io.StdoutRes true [] ∗ io.StderrRes [])
    (fun rets => ∃ₛ b : BitVec 8,
      ⌜∃ v : BitVec 64, rets = [.int .w64 v] ∧ v.truncate 8 = b⌝ ∗
      (⌜b = exitCode8⌝ ∗ io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp))
    16384 env.hCodeBacktrace hNoExt
    (FnSpec.weaken (Nat.le_refl 16384) (fun _ => X86.Entails.rfl) (fun _ rets => by
      dsimp only [rustMainFnSpec]
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ exitCode8)
      refine X86.pure_sepConj_elim_left fun hEx => ?_
      refine X86.pure_sepConj_intro_left hEx ?_
      exact X86.pure_sepConj_intro_left rfl X86.Entails.rfl) hRustMain)
  have hClo := lang_start_closure_fnSpecAt mainSlot (pl.atomAddr rustMainAtom.id) .full
    (io.PStdin ∗ io.StdoutRes true [] ∗ io.StderrRes [])
    (fun b => ⌜b = exitCode8⌝ ∗ io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp)
    (16 + 16384) env.hCodeLangStartClosure hNoExt hBt
  -- Convert closure spec to `langStartMainFnSpec mainSlot exitCode32 Pre Post 16416 (some tp)`
  intro rb retAddr stkCap hAl hDf hCap
  have hRun := hClo rb retAddr stkCap hAl hDf (by dsimp only [langStartMainFnSpec] at hCap ⊢; omega)
  dsimp only [langStartMainFnSpec, rustMainFnSpec] at hRun ⊢
  dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun ⊢
  refine X86.Reaches.mono_pre (by
    dsimp only [Pre, io, PStdin, HbStdoutRes, HbStderrRes, TlsSelfPtr]
    simp only [↓reduceIte]
    have hTidSplit := ptsToU64_split_half (tp + pl.symAddr threadCurrentIdSym) tid
    have hTpDup := X86.pers_dup (X86.ptsToU64 tp .discarded tp)
    rw [hTidSplit]
    conv => lhs; rw [show X86.ptsToU64 tp .discarded tp =
      (X86.ptsToU64 tp .discarded tp ∗ X86.ptsToU64 tp .discarded tp) from hTpDup]
    refine X86.Entails.trans (X86.pure_sepConj_intro_left trivial X86.Entails.rfl) ?_
    sep_perm) (X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) hRun))
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_)) (X86.bupd_frame_l _ _)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ b : BitVec 8,
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (b.zeroExtend 64)]⌝ ∗
          X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
          (⌜b = exitCode8⌝ ∗ io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp)) ∗ _) ?_
  refine sepExists_sep_elim fun b => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (b.zeroExtend 64)]⌝ ∗ ⌜b = exitCode8⌝ ∗ _) ?_
  refine X86.pure_sepConj_elim_left fun hRetB => X86.pure_sepConj_elim_left fun hBEq => ?_
  subst hBEq
  have hExitTrunc : BitVec.truncate 32 (exitCode8.zeroExtend 64) = exitCode32 := by
    dsimp only [exitCode8, exitCode32]; cases tooLong <;> decide
  dsimp only [io, QEnd, HbStderrRes, TlsSelfPtr, Post]
  have hToRt := hb_stdoutRes_to_rtCleanup γh pl tp tid outExp
  refine X86.Entails.trans (by sep_perm : _ ⊢ HbStdoutRes γh pl tp tid outExp.isEmpty outExp ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ hToRt) (X86.Entails.trans (X86.bupd_frame_r _ _) ?_)
  refine X86.bupd_mono ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  have hRetB' :
      readCallConvRets
        { argLocs := [X86Loc.gpr .rdi, X86Loc.gpr .rsi, X86Loc.gpr .rdx, X86Loc.gpr .rcx,
            X86Loc.gpr .r8, X86Loc.gpr .r9],
          retLocs := [X86Loc.gpr .rax], preservedLocs := x86PreservedLocs,
          argTys := List.replicate 6 (Ty.int W.w64), retTys := [Ty.int W.w64],
          callerReturnSlot := true } rb' =
      [Val.int W.w64 (exitCode8.zeroExtend 64)] := hRetB
  rw [hRetB']
  dsimp only
  have hTidJoin := (ptsToU64_split_half (tp + pl.symAddr threadCurrentIdSym) tid).symm
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid ∗
          X86.ptsToU64 (tp + pl.symAddr threadCurrentIdSym) (.own Qp.half) tid) ∗
         X86.ptsToU64 tp .discarded tp ∗
         X86.ptsToU64 mainSlot .full (pl.atomAddr rustMainAtom.id) ∗
         X86.ptsToU64 (pl.symAddr globalPanicCountSym) (.own Qp.half) 0#64 ∗
         X86.ptsTo (outputCaptureUsedAddr pl) .full [0#8] ∗
         StderrLockUnlocked (pl.symAddr stderrInstanceSym) ∗
         (∃ₛ stdoutBufPtr : BitVec 64,
           rtCleanupStdoutPre pl (if outExp.isEmpty then 3#32 else 0#32) 0x400#64 stdoutBufPtr
             [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
           (if outExp.isEmpty then X86.emp
            else ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024)) ∗
         (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗
         X86.stdoutOwn outExp ∗ X86.stderrOwn errExp ∗
         ⌜SysvPreserved
            { argLocs := [X86Loc.gpr .rdi, X86Loc.gpr .rsi, X86Loc.gpr .rdx, X86Loc.gpr .rcx,
                X86Loc.gpr .r8, X86Loc.gpr .r9],
              retLocs := [X86Loc.gpr .rax], preservedLocs := x86PreservedLocs,
              argTys := List.replicate 6 (Ty.int W.w64), retTys := [Ty.int W.w64],
              callerReturnSlot := true } rb rb'⌝ ∗
         X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
         X86.stackBytes (rb.readReg64 .rsp) stkCap) ∗
        (X86.ptsToU64 tp .discarded tp ∗
         ⌜readCallConvRets sysv6Cc rb' = [.int .w64 (exitCode8.zeroExtend 64)]⌝ ∗
         ⌜exitCode8 = exitCode8⌝)) ?_
  rw [hTidJoin]
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  refine X86.Entails.trans (X86.pure_sepConj_intro_left hExitTrunc X86.Entails.rfl) ?_
  sep_perm

/-- Warm-path `drop_glue<LineWriter<StdoutRaw>>` teardown freeing the 1024-byte `STDOUT` buffer
    via `hb_rust_dealloc_mode_fnSpecAt` (used by `lang_start_internal_end_to_end_fnSpecAt` when
    `¬outExp.isEmpty`). -/
public theorem hashbrownCli_warm_drop_glue_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    (env : HashbrownIoEnv onExit oom onFault pl ctx)
    {hPl : MallocngX86Placement pl} {hLh : MallocngX86CoreLinkHyps pl}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {auxvPtr randPtr tp stdoutBufPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hRandU : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : X86.GName)
    (hCtxM : ctx ⊢ (VerifiedLibraries.MallocngX86.mkPoolMallocngX86Iface
      (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandU td γm γh).Ctx)
    (Frame : X86.SepProp) :
    let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
    FnSpecAt cfg (pl.atomAddr dropGlueLineWriterStdoutAtom.id) ctx
      (dropGlueLineWriterStdoutFnSpec (stdoutGlobalAddr pl + 0x18#64) 0x400#64 stdoutBufPtr 0#8
        (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
         ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024 ∗
         (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗ Frame)
        (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
         VerifiedLibraries.MallocngX86.ErrnoOwn tp ∗ Frame)
        8192 (some tp)) := by
  intro cfg
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hFlushEmpty : FnSpecAt cfg
      (pl.atomAddr VerifiedLibraries.RustStdX86.rNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtomId) ctx
      (flushBufOkFnSpec (stdoutGlobalAddr pl + 0x18#64)
        (X86.ptsTo (stdoutGlobalAddr pl + 0x18#64 + 0x18#64) .full [0#8] ∗
         X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full 0x400#64 ∗
         X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64 + 8#64) .full stdoutBufPtr ∗
         X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
         ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024 ∗
         (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗ Frame)
        (X86.ptsTo (stdoutGlobalAddr pl + 0x18#64 + 0x18#64) .full [0#8] ∗
         X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full 0x400#64 ∗
         X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64 + 8#64) .full stdoutBufPtr ∗
         X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
         ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024 ∗
         (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗ Frame)
        256 (some tp)) := by
    have hF := VerifiedLibraries.RustStdX86.bufWriterFlushBuf_fnSpecAt
      (runCfg := cfg) (tls := some tp) (pl := pl) (ctx := ctx)
      (stdoutGlobalAddr pl + 0x18#64) stdoutBufPtr 0#64 0#8
      (fun _ => X86.ptsToU64 (stdoutGlobalAddr pl + 0x18#64) .full 0x400#64 ∗
        ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024 ∗
        (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗ Frame)
      0 0 256 (by decide) (by decide) (by decide) (by decide)
      env.stdoutBase.hCodeFlushBuf hNoExt
      env.stdoutBase.hWriteDef env.stdoutBase.hWriteGot
      env.stdoutBase.hErrnoDef env.stdoutBase.hErrnoGot
      env.stdoutBase.hOsFnDef env.stdoutBase.hOsFnGot
      env.stdoutBase.hGetOsDef env.stdoutBase.hGetOsGot
      env.stdoutBase.hSetOsDef env.stdoutBase.hSetOsGot
      env.stdoutBase.hMemmoveDef env.stdoutBase.hMemmoveGot
      env.stdoutBase.hIdxDef env.stdoutBase.hIdxGot
      env.stdoutBase.hUnwDef env.stdoutBase.hPanDef env.stdoutBase.hPanGot
      (fun k hk => by simp at hk)
      (fun hne => absurd rfl hne)
    rw [show stdoutGlobalAddr pl + 0x18#64 + 0x10#64 = stdoutGlobalAddr pl + 0x28#64 by bv_omega] at hF
    refine FnSpec.weaken (Nat.le_refl 256) (fun args => ?_) (fun _ _ => ?_) hF
    · dsimp only [flushBufOkFnSpec]
      split <;> first | sep_perm | exact X86.Entails.rfl
    · dsimp only [flushBufOkFnSpec]; simp only [↓reduceIte]; sep_perm
  have hDealloc1024 : FnSpecAt cfg (pl.symAddr rustDeallocGotSym) ctx
      (rustDeallocBytesFnSpec stdoutBufPtr 0x400#64
        (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
         ⌜stdoutBufPtr ≠ 0#64⌝ ∗ stdoutBufMem stdoutBufPtr 1024 [] ∗ MBlock γh stdoutBufPtr 1024 ∗
         (∃ₛ paEnd saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗ Frame)
        (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
         VerifiedLibraries.MallocngX86.ErrnoOwn tp ∗ Frame)
        912 (some tp)) := by
    have hSymEq : rustDeallocGotSym = rustDeallocSym := rfl
    rw [hSymEq]
    intro rb retAddr stkCap hAl hDf hCap
    dsimp only [rustDeallocBytesFnSpec, stdoutBufMem]
    dsimp only [readCallConvArgs, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜stdoutBufPtr ≠ 0#64⌝ ∗ _) ?_
    refine X86.reaches_pure_elim fun hBufNe => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (∃ₛ raw : List (BitVec 8), ⌜raw.length = 1024 ∧ raw.take 0 = []⌝ ∗
            X86.ptsTo stdoutBufPtr .full raw) ∗ _) ?_
    refine reaches_exists_sep_elim fun raw => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜raw.length = 1024 ∧ raw.take 0 = []⌝ ∗ _) ?_
    refine X86.reaches_pure_elim fun ⟨hRawLen, _⟩ => ?_
    refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (∃ₛ paEnd : Nat, ∃ₛ saEnd : Nat, PoolModeHeap γm γh pl tp paEnd saEnd) ∗ _) ?_
    refine reaches_exists_sep_elim fun paEnd => reaches_exists_sep_elim fun saEnd => ?_
    have hToUninit : X86.ptsTo stdoutBufPtr .full raw ⊢ |==> X86.ptsToUninit stdoutBufPtr 1024 := by
      rw [← hRawLen]; exact X86.ptsTo_to_uninit stdoutBufPtr raw
    refine X86.Reaches.bupd_left
      (X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo stdoutBufPtr .full raw ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ hToUninit) (X86.bupd_frame_r _ _))) ?_
    have hD := hb_rust_dealloc_mode_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      env.allocEnv hPl hLh hRandU td hUnlock γm γh hCtxM stdoutBufPtr 1024 paEnd saEnd
    have hFr := FnSpec.frame
      (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗ Frame) hD
    have hRun := hFr rb retAddr stkCap hAl hDf hCap
    dsimp only [FnSpec.withFrame] at hRun
    dsimp only [readCallConvArgs, VerifiedLibraries.MallocngX86.sysv6Cc, VerifiedLibraries.RustStdX86.sysv6Cc, sysv6Cc, VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hRun
    refine X86.Reaches.mono_pre (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜rb.readReg64 .rdi = stdoutBufPtr ∧ rb.readReg64 .rsi = 0x400#64 ∧ rb.readReg64 .rdx = 1#64⌝ ∗ _) ?_
      refine X86.pure_sepConj_elim_left fun ⟨hP, _, _⟩ => ?_
      refine X86.Entails.trans
        (X86.pure_sepConj_intro_left (φ := rb.readReg64 .rdi = stdoutBufPtr ∧ stdoutBufPtr ≠ 0#64) ⟨hP, hBufNe⟩ X86.Entails.rfl) ?_
      sep_perm) (X86.Reaches.mono_post (fun pc' => ?_) hRun)
    refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' => ?_)
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ ?_)))
    rw [VerifiedLibraries.MallocngX86.PoolModeHeap_eq_errno_sep]
    exact X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsToU64 (stdoutGlobalAddr pl + 0x28#64) .full 0#64 ∗
           VerifiedLibraries.MallocngX86.ErrnoOwn tp ∗ Frame) ∗ _)
      (X86.sepConj_elim_left _ _)
  exact VerifiedLibraries.RustStdX86.dropGlueLineWriterStdout_fnSpecAt
    (runCfg := cfg) (tls := some tp) (pl := pl) (ctx := ctx)
    (stdoutGlobalAddr pl + 0x18#64) 0x400#64 stdoutBufPtr 0#8 _ _ _ 256 912
    (by decide) (by decide) env.hCodeDropGlue hNoExt
    env.stdoutBase.hDropDef env.stdoutBase.hDropGot env.hDeallocGotDef env.hDeallocGot
    (fun _ => hFlushEmpty) (fun hne => absurd rfl hne)
    (fun _ => hDealloc1024) (fun h0 => by cases h0)

end CaseStudies.Hashbrown.X86
