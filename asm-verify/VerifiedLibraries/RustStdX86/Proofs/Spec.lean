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

/-!
# Canonical x86-64 Rust `std` Runtime Contracts (`VerifiedLibraries.RustStdX86.Proofs.Spec`)

Defines placement predicates, canonical `ProofLib.X86.ABI.FnSpec` contracts, runtime stdio /
`RawVec` / allocator representation predicates, and the existential `RustStdX86Iface` bundle
for Rust `1.98.1` `x86_64-unknown-linux-musl` (`std`, `core`, `panic_abort`, and 128-bit
`compiler_builtins`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-! ## 1. Calling Conventions & Execution Configuration -/

/-- Standard 6-argument System V AMD64 calling convention (`rdi..r9 -> rax`, matching `ccSysv6`). -/
@[expose] def sysv6Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax]
    (List.replicate 6 (.int .w64)) [.int .w64]

/-- 6-argument System V AMD64 calling convention returning a 2-word pair `(rax, rdx)`. -/
@[expose] def sysv6Ret2Cc : CallConv X86Loc :=
  mkX86Cc [.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9] [.gpr .rax, .gpr .rdx]
    (List.replicate 6 (.int .w64)) [.int .w64, .int .w64]

theorem lookup_sysv6Cc : x86CallConvTable.lookup ccSysv6 = some sysv6Cc :=
  lookup_ccSysv6

theorem rsp_not_in_sysv6Cc_argLocs : X86Loc.gpr .rsp ∉ sysv6Cc.argLocs := by
  simp [sysv6Cc, mkX86Cc]

theorem rsp_not_in_sysv6Ret2Cc_argLocs : X86Loc.gpr .rsp ∉ sysv6Ret2Cc.argLocs := by
  simp [sysv6Ret2Cc, mkX86Cc]

/-- Standard `X86.RunCfg` for hook-free Linux x86-64 execution (`X86.Program.pureMem`). -/
@[expose] def pureMemCfg (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop := fun _ => False) : X86.RunCfg :=
  { prog := X86.Program.pureMem, onExit := onExit, oom := oom, onFault := onFault }

/-! ## 2. Canonical Mangled Symbol Names & Global Addresses (`std` hash `CsiaXzZB6mOEP`) -/

abbrev multi3Sym : String := "__multi3"
abbrev udivti3Sym : String := "__udivti3"
abbrev umodti3Sym : String := "__umodti3"
abbrev udivmodti4Sym : String := "__udivmodti4"
abbrev muloti4Sym : String := "__muloti4"

abbrev langStartInternalSym : String := "_RNvNtCsiaXzZB6mOEP_3std2rt19lang_start_internal"
abbrev onceCallSym : String := "_RNvMs0_NtNtNtNtCsiaXzZB6mOEP_3std3sys4sync4once5futexNtB5_4Once4call"
abbrev globalPanicCountSym : String := "_RNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"
abbrev argsOsSym : String := "_RNvNtCsiaXzZB6mOEP_3std3env7args_os"

abbrev rdlAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc"
abbrev rdlDeallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc"
abbrev rdlReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc"
abbrev rdlAllocZeroedSym : String := "_RNvCs1njKG4L9aB3_7___rustc18___rdl_alloc_zeroed"
abbrev rustNoAllocShimSym : String := "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
abbrev rustAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
abbrev rustDeallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
abbrev rustReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"

abbrev finishGrowSym : String :=
  "_RNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3std"
abbrev doReserveSym : String :=
  "_RINvNvMs2_NtCs8WDM7dFiV1N_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiaXzZB6mOEP_3std"

abbrev stdinSym : String := "_RNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin"
abbrev stdoutSym : String := "_RNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdout"
abbrev stdinLockSym : String := "_RNvMs1_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_5Stdin4lock"
abbrev stdinLockFillBufSym : String :=
  "_RNvXs8_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead8fill_buf"
abbrev stdinLockConsumeSym : String :=
  "_RNvXs8_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consume"
abbrev stdinReadToEndSym : String :=
  "_RNvXs3_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end"
abbrev stdoutFlushSym : String :=
  "_RNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write5flush"
abbrev stdoutWriteAllSym : String :=
  "_RNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_all"
abbrev stdoutRefFlushSym : String :=
  "_RNvXsf_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flush"
abbrev stdoutRefWriteAllSym : String :=
  "_RNvXsf_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_all"
abbrev stdoutRefWriteFmtSym : String :=
  "_RNvXsf_NtNtCsiaXzZB6mOEP_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt"
abbrev stdoutLockWriteAllSym : String :=
  "_RNvXsi_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all"
abbrev bufWriterWriteAllColdSym : String :=
  "_RNvMs_NtNtNtCsiaXzZB6mOEP_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE14write_all_coldBa_"
abbrev printSym : String := "_RNvNtNtCsiaXzZB6mOEP_3std2io5stdio6__print"

abbrev isInterruptedSym : String := "_RNvNtNtNtNtCsiaXzZB6mOEP_3std3sys2io5error4unix14is_interrupted"
abbrev decodeErrorKindSym : String := "_RNvNtNtNtNtCsiaXzZB6mOEP_3std3sys2io5error4unix17decode_error_kind"
abbrev sqrtApproxSym : String := "_RNvNtNtNtNtCs9L9tuJX2du2_4core5slice4sort6stable5drift11sqrt_approx"
abbrev formatterWriteStrSym : String := "_RNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter9write_str"
abbrev coreFmtWriteSym : String := "_RNvNtCs9L9tuJX2du2_4core3fmt5write"
abbrev displayUsizeSym : String := "_RNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmt"
abbrev memchrAlignedSym : String := "_RNvNtNtCs9L9tuJX2du2_4core5slice6memchr14memchr_aligned"
abbrev memrchrSym : String := "_RNvNtNtCs9L9tuJX2du2_4core5slice6memchr7memrchr"
abbrev strFromUtf8Sym : String := "_RNvMNtCs9L9tuJX2du2_4core3stre9from_utf8"
abbrev convertsFromUtf8Sym : String := "_RNvNtNtCs9L9tuJX2du2_4core3str8converts9from_utf8"
abbrev hashmapRandomKeysSym : String := "_RNvNtNtNtCsiaXzZB6mOEP_3std3sys6random5linux19hashmap_random_keys"

abbrev abortInternalSym : String := "_RNvNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14abort_internal"
abbrev processAbortSym : String := "_RNvNtCsiaXzZB6mOEP_3std7process5abort"
abbrev rustAbortSym : String := "_RNvCs1njKG4L9aB3_7___rustc12___rust_abort"
abbrev rustStartPanicSym : String := "_RNvCs1njKG4L9aB3_7___rustc18___rust_start_panic"
abbrev rustPanicSym : String := "_RNvCs1njKG4L9aB3_7___rustc10rust_panic"

/-- Address of `std::rt::cleanup::CLEANUP` (`Once`, 4 B `.data`, initially `3#32`). -/
@[expose] def cleanupGlobalAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNvNtCsiaXzZB6mOEP_3std2rt7cleanup7CLEANUPAtomId

/-- Address of `std::io::stdio::STDOUT` (`OnceLock<ReentrantLock<RefCell<LineWriter<StdoutRaw>>>>`, 64 B). -/
@[expose] def stdoutGlobalAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6STDOUTAtomId

/-- Address of `std::io::stdio::stdin::INSTANCE` (`OnceLock<Mutex<BufReader<StdinRaw>>>`, 56 B). -/
@[expose] def stdinInstanceAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin8INSTANCEAtomId

/-- Address of `std::io::stdio::OUTPUT_CAPTURE_USED` (1 B `.bss`). -/
@[expose] def outputCaptureUsedAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio19OUTPUT_CAPTURE_USED_0AtomId

/-- Address of `std::panicking::panic_count::GLOBAL_PANIC_COUNT` (8 B `.bss`). -/
@[expose] def globalPanicCountAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtomId

/-- Default `BufWriter<StdoutRaw>` / `LineWriter<StdoutRaw>` buffer capacity (`1024` bytes). -/
@[expose] def STDOUT_BUF_CAP : Nat := 1024

/-- Default `BufReader<StdinRaw>` buffer capacity (`8192` bytes). -/
@[expose] def STDIN_BUF_CAP : Nat := 8192

/-! ## 3. Pure Arithmetic Models (`sqrtApprox`, `mul128`) -/

/-- Exact 128-bit unsigned/two's-complement product `(aHi ++ aLo) * (bHi ++ bLo)`. -/
@[expose] def mul128 (aLo aHi bLo bHi : BitVec 64) : BitVec 128 :=
  (aHi ++ aLo) * (bHi ++ bLo)

/-- Highest set bit index of `v : BitVec 64` (matching x86-64 `bsr` for nonzero `v`). -/
@[expose] def bsr64 (v : BitVec 64) : Nat :=
  (X86.highestSetBitAux v 64).getD 0

/-- Exact 64-bit model of `core::slice::sort::stable::drift::sqrt_approx(n)`. -/
@[expose] def sqrtApprox (n : BitVec 64) : BitVec 64 :=
  let b := bsr64 (n ||| 1#64)
  let shift := (b >>> 1) + (b &&& 1)
  ((1#64 <<< shift) + (n >>> shift)) >>> 1

/-! ## 4. Runtime Representation Predicates (`AllocIface`, `Stdin`, `Stdout`, `RawVec`) -/

/-- Abstract heap/block allocator interface over `X86.SepProp`, decoupling Rust `std` contracts
    from any concrete allocator implementation (`mallocng` or bounded/OOM-allowed models). -/
structure RustAllocModel where
  Heap : Nat → X86.SepProp
  Block : BitVec 64 → Nat → X86.SepProp
  mayOom : Prop

/-- Contract for C `malloc(size)` against an abstract `RustAllocModel`. -/
@[expose] def cMallocFnSpec (alloc : RustAllocModel) (k size stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 n :: _ => ⌜n = BitVec.ofNat 64 size ∧ 1 ≤ size⌝ ∗ alloc.Heap k
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ptr] =>
          (⌜ptr = 0#64 ∧ alloc.mayOom⌝ ∗ alloc.Heap (k + 1)) ∨ₛ
          (∃ₛ cap : Nat,
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ size ≤ cap ∧
             ptr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            alloc.Heap (k + 1) ∗ alloc.Block ptr cap ∗ X86.ptsToUninit ptr cap)
        | _ => ⌜False⌝ }

/-- Contract for C `calloc(nmemb, 1)` returning a zeroed `nmemb`-byte block. -/
@[expose] def cCallocFnSpec (alloc : RustAllocModel) (k size stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 n :: .int .w64 elem :: _ =>
          ⌜n = BitVec.ofNat 64 size ∧ elem = 1#64 ∧ 1 ≤ size⌝ ∗ alloc.Heap k
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ptr] =>
          (⌜ptr = 0#64 ∧ alloc.mayOom⌝ ∗ alloc.Heap (k + 1)) ∨ₛ
          (∃ₛ cap : Nat,
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ size ≤ cap ∧
             ptr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            alloc.Heap (k + 1) ∗ alloc.Block ptr cap ∗
            X86.ptsTo ptr .full (List.replicate size 0#8) ∗
            X86.ptsToUninit (ptr + BitVec.ofNat 64 size) (cap - size))
        | _ => ⌜False⌝ }

/-- Contract for C `free(ptr)` reclaiming a non-null heap block. -/
@[expose] def cFreeFnSpec (alloc : RustAllocModel) (k : Nat) (ptr : BitVec 64)
    (cap stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗ alloc.Heap k ∗ alloc.Block ptr cap ∗ X86.ptsToUninit ptr cap
        | _ => ⌜False⌝
      post := fun _ _ => alloc.Heap (k + 1) }

/-- Contract for C `realloc(ptr, newSize)` growing/shrinking a partially-initialized block. -/
@[expose] def cReallocFnSpec (alloc : RustAllocModel) (k : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap newSize stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: .int .w64 n :: _ =>
          ⌜p = ptr ∧ ptr ≠ 0#64 ∧ n = BitVec.ofNat 64 newSize ∧
           bs.length ≤ oldCap ∧ bs.length ≤ newSize ∧ 1 ≤ newSize⌝ ∗
          alloc.Heap k ∗ alloc.Block ptr oldCap ∗ X86.ptsTo ptr .full bs ∗
          X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldCap - bs.length)
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 np] =>
          (⌜np = 0#64 ∧ alloc.mayOom⌝ ∗
            alloc.Heap (k + 1) ∗ alloc.Block ptr oldCap ∗ X86.ptsTo ptr .full bs ∗
            X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldCap - bs.length)) ∨ₛ
          (∃ₛ newCap : Nat,
            ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ newSize ≤ newCap ∧
             np.toNat + newCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            alloc.Heap (k + 1) ∗ alloc.Block np newCap ∗ X86.ptsTo np .full bs ∗
            X86.ptsToUninit (np + BitVec.ofNat 64 bs.length) (newCap - bs.length))
        | _ => ⌜False⌝ }

/-- Live `BufReader<StdinRaw>` cursor fields at `brPtr` (`+0x18 pos`, `+0x20 filled`). -/
@[expose] def bufReaderCursorFields (brPtr : BitVec 64) (pos filled : BitVec 64) : X86.SepProp :=
  X86.ptsToU64 (brPtr + 0x18#64) .full pos ∗
  X86.ptsToU64 (brPtr + 0x20#64) .full filled

/-- Full initialized `BufReader<StdinRaw>` representation inside `stdin::INSTANCE` (56 B):
    `OnceLock` state word at `+0x30` is `0#32`, backing buffer holds `bufBytes` with cursor
    `pos ≤ filled ≤ cap`. -/
@[expose] def StdinReady (pl : LinkPlacement) (alloc : RustAllocModel)
    (bufPtr : BitVec 64) (cap pos filled : Nat) (bufBytes : List (BitVec 8)) : X86.SepProp :=
  let base := stdinInstanceAddr pl
  ⌜pos ≤ filled ∧ filled ≤ cap ∧ bufBytes.length = filled ∧
   bufPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
  X86.ptsToU64 base .full (BitVec.ofNat 64 cap) ∗
  X86.ptsToU64 (base + 0x08#64) .full bufPtr ∗
  X86.ptsToU64 (base + 0x10#64) .full (BitVec.ofNat 64 filled) ∗
  X86.ptsToU64 (base + 0x18#64) .full (BitVec.ofNat 64 pos) ∗
  X86.ptsToU64 (base + 0x20#64) .full (BitVec.ofNat 64 filled) ∗
  X86.ptsToU32 (base + 0x30#64) .full 0#32 ∗
  alloc.Block bufPtr cap ∗
  X86.ptsTo bufPtr .full bufBytes ∗
  X86.ptsToUninit (bufPtr + BitVec.ofNat 64 filled) (cap - filled)

/-- 25-byte `BufWriter<StdoutRaw>` field layout at `bwPtr` (`cap`, `bufPtr`, `len`, `panicked = 0`). -/
@[expose] def bufWriterStdoutFields (bwPtr cap bufPtr : BitVec 64) (len : Nat) : X86.SepProp :=
  X86.ptsToU64 bwPtr .full cap ∗
  X86.ptsToU64 (bwPtr + 0x08#64) .full bufPtr ∗
  X86.ptsToU64 (bwPtr + 0x10#64) .full (BitVec.ofNat 64 len) ∗
  X86.ptsToU8 (bwPtr + 0x18#64) .full 0#8

/-- Initialized `STDOUT` global (`OnceLock<ReentrantLock<RefCell<LineWriter<StdoutRaw>>>>`):
    `Once` state word at `+0x38` is `0#32`, `BufWriter<StdoutRaw>` at `+0x18` owns a
    `STDOUT_BUF_CAP`-byte heap block holding `bufBytes`. -/
@[expose] def StdoutReady (pl : LinkPlacement) (alloc : RustAllocModel)
    (bufPtr : BitVec 64) (bufBytes : List (BitVec 8)) : X86.SepProp :=
  let base := stdoutGlobalAddr pl
  ⌜bufBytes.length ≤ STDOUT_BUF_CAP ∧
   bufPtr.toNat + STDOUT_BUF_CAP ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
  X86.ptsToU32 (base + 0x38#64) .full 0#32 ∗
  bufWriterStdoutFields (base + 0x18#64) (BitVec.ofNat 64 STDOUT_BUF_CAP) bufPtr bufBytes.length ∗
  alloc.Block bufPtr STDOUT_BUF_CAP ∗
  X86.ptsTo bufPtr .full bufBytes ∗
  X86.ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (STDOUT_BUF_CAP - bufBytes.length)

/-! ## 5. Canonical `ProofLib.X86.ABI.FnSpec` Contracts -/

/-- Contract for `__rustc::__rdl_alloc(size, align)` on the `align ≤ 16 ∧ align ≤ size` fast path
    (delegating directly via tail-call to `malloc(size)`). -/
@[expose] def rdlAllocFnSpec (alloc : RustAllocModel) (k size align stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sz :: .int .w64 al :: _ =>
          ⌜sz = BitVec.ofNat 64 size ∧ al = BitVec.ofNat 64 align ∧
           1 ≤ size ∧ align ≤ 16 ∧ align ≤ size ∧ size < 2 ^ 64⌝ ∗
          alloc.Heap k
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ptr] =>
          (⌜ptr = 0#64 ∧ alloc.mayOom⌝ ∗ alloc.Heap (k + 1)) ∨ₛ
          (∃ₛ cap : Nat,
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ size ≤ cap ∧
             ptr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            alloc.Heap (k + 1) ∗ alloc.Block ptr cap ∗ X86.ptsToUninit ptr cap)
        | _ => ⌜False⌝ }

/-- Contract for `__rustc::__rdl_dealloc(ptr, size, align)` (tail-calls `free(ptr)`). -/
@[expose] def rdlDeallocFnSpec (alloc : RustAllocModel) (k : Nat) (ptr : BitVec 64)
    (cap stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ =>
          ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗ alloc.Heap k ∗ alloc.Block ptr cap ∗ X86.ptsToUninit ptr cap
        | _ => ⌜False⌝
      post := fun _ _ => alloc.Heap (k + 1) }

/-- Contract for `__rustc::__rdl_realloc(ptr, old_size, align, new_size)` on the
    `align ≤ 16 ∧ align ≤ new_size` fast path (tail-calls `realloc(ptr, new_size)`). -/
@[expose] def rdlReallocFnSpec (alloc : RustAllocModel) (k : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap newSize align stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 64 + stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ :: .int .w64 al :: .int .w64 nsz :: _ =>
          ⌜p = ptr ∧ ptr ≠ 0#64 ∧
           al = BitVec.ofNat 64 align ∧ nsz = BitVec.ofNat 64 newSize ∧
           bs.length ≤ oldCap ∧ bs.length ≤ newSize ∧
           1 ≤ newSize ∧ align ≤ 16 ∧ align ≤ newSize ∧ newSize < 2 ^ 64⌝ ∗
          alloc.Heap k ∗ alloc.Block ptr oldCap ∗ X86.ptsTo ptr .full bs ∗
          X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldCap - bs.length)
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 np] =>
          (⌜np = 0#64 ∧ alloc.mayOom⌝ ∗
            alloc.Heap (k + 1) ∗ alloc.Block ptr oldCap ∗ X86.ptsTo ptr .full bs ∗
            X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldCap - bs.length)) ∨ₛ
          (∃ₛ newCap : Nat,
            ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ newSize ≤ newCap ∧
             np.toNat + newCap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            alloc.Heap (k + 1) ∗ alloc.Block np newCap ∗ X86.ptsTo np .full bs ∗
            X86.ptsToUninit (np + BitVec.ofNat 64 bs.length) (newCap - bs.length))
        | _ => ⌜False⌝ }

/-- Contract for `__rustc::__rdl_alloc_zeroed(size, align)` on the `align ≤ 16 ∧ align ≤ size`
    fast path (tail-calls `calloc(size, 1)`). -/
@[expose] def rdlAllocZeroedFnSpec (alloc : RustAllocModel) (k size align stackNeed : Nat) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 48 + stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sz :: .int .w64 al :: _ =>
          ⌜sz = BitVec.ofNat 64 size ∧ al = BitVec.ofNat 64 align ∧
           1 ≤ size ∧ align ≤ 16 ∧ align ≤ size ∧ size < 2 ^ 64⌝ ∗
          alloc.Heap k
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ptr] =>
          (⌜ptr = 0#64 ∧ alloc.mayOom⌝ ∗ alloc.Heap (k + 1)) ∨ₛ
          (∃ₛ cap : Nat,
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ size ≤ cap ∧
             ptr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            alloc.Heap (k + 1) ∗ alloc.Block ptr cap ∗
            X86.ptsTo ptr .full (List.replicate size 0#8) ∗
            X86.ptsToUninit (ptr + BitVec.ofNat 64 size) (cap - size))
        | _ => ⌜False⌝ }

/-- No-op contract for `__rustc::__rust_no_alloc_shim_is_unstable_v2()`. -/
@[expose] def rustNoAllocShimFnSpec (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ _ => X86.emp }

/-- Contract for `RawVecInner::finish_grow(sretPtr, oldCap=0, oldPtr, newCap, elemAlign, elemSize)`
    on the fresh-allocation path (`oldCap = 0`, `1 ≤ newCap * elemSize ≤ isize::MAX - elemAlign`,
    `elemAlign ≤ 16 ∧ elemAlign ≤ newBytes`).
    Writes the 24-byte `Result<(*mut u8, usize), TryReserveError>` out-value at `sretPtr`:
    - On allocation success: `(0, newPtr, newBytes)`.
    - On OOM (`alloc.mayOom`): `(1, elemAlign, newBytes)`. -/
@[expose] def rawVecFinishGrowFreshFnSpec (alloc : RustAllocModel) (k : Nat) (sretPtr : BitVec 64)
    (newCap elemAlign elemSize allocStackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 48 + allocStackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aSret :: .int .w64 aOldCap :: _ :: .int .w64 aNewCap ::
            .int .w64 aAlign :: .int .w64 aElem :: _ =>
          let newBytes := newCap * elemSize
          ⌜aSret = sretPtr ∧ aOldCap = 0#64 ∧
           aNewCap = BitVec.ofNat 64 newCap ∧
           aAlign = BitVec.ofNat 64 elemAlign ∧
           aElem = BitVec.ofNat 64 elemSize ∧
           newCap < 2 ^ 64 ∧ elemSize < 2 ^ 64 ∧
           1 ≤ newBytes ∧ newBytes + elemAlign ≤ 0x8000000000000000 ∧
           elemAlign ≤ 16 ∧ elemAlign ≤ newBytes⌝ ∗
          X86.ptsToUninit sretPtr 24 ∗ alloc.Heap k
        | _ => ⌜False⌝
      post := fun _ _ =>
        let newBytes := newCap * elemSize
        (⌜alloc.mayOom⌝ ∗
          X86.ptsTo sretPtr .full
            (X86.Obj.leBytes64 1#64 ++ X86.Obj.leBytes64 (BitVec.ofNat 64 elemAlign) ++
              X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗
          alloc.Heap (k + 1)) ∨ₛ
        (∃ₛ newPtr : BitVec 64, ∃ₛ cap : Nat,
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newBytes ≤ cap ∧
           newPtr.toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsTo sretPtr .full
            (X86.Obj.leBytes64 0#64 ++ X86.Obj.leBytes64 newPtr ++
              X86.Obj.leBytes64 (BitVec.ofNat 64 newBytes)) ∗
          alloc.Heap (k + 1) ∗ alloc.Block newPtr cap ∗ X86.ptsToUninit newPtr cap) }

/-- Contract for `std::sys::io::error::unix::is_interrupted(code)` (`eax = 1` iff `code == 4`). -/
@[expose] def isInterruptedFnSpec (code : BitVec 32) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0.truncate 32 = code⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r] => ⌜r.truncate 8 = if code = 4#32 then 1#8 else 0#8⌝
        | _ => ⌜False⌝ }

/-- Contract for zero-returning `core::io::error::OsFunctions::DEFAULT` closures (`xor eax, eax; ret`). -/
@[expose] def osFunctionsZeroFnSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ }

/-- Contract for `ErrorKind::Uncategorized` (`0x2a`) closure in `OsFunctions::DEFAULT` (`mov al, 0x2a; ret`). -/
@[expose] def osFunctionsUncategorizedFnSpec : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ rets =>
        match rets with
        | [.int .w64 r] => ⌜r.truncate 8 = 0x2a#8⌝
        | _ => ⌜False⌝ }

/-- Contract for `std::io::stdio::stdin()` on the already-initialized fast path (`Once = 0`),
    returning `stdinInstanceAddr pl`. -/
@[expose] def stdinFastFnSpec (pl : LinkPlacement) (q : Dfrac) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) q 0#32
      post := fun _ rets =>
        ⌜rets = [.int .w64 (stdinInstanceAddr pl)]⌝ ∗
        X86.ptsToU32 (stdinInstanceAddr pl + 0x30#64) q 0#32 }

/-- Contract for `std::io::stdio::stdout()` on the already-initialized fast path (`Once = 0`),
    returning `stdoutGlobalAddr pl`. -/
@[expose] def stdoutFastFnSpec (pl : LinkPlacement) (q : Dfrac) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) q 0#32
      post := fun _ rets =>
        ⌜rets = [.int .w64 (stdoutGlobalAddr pl)]⌝ ∗
        X86.ptsToU32 (stdoutGlobalAddr pl + 0x38#64) q 0#32 }

/-- Contract for `<std::io::stdio::StdinLock as std::io::BufRead>::consume(&mut self, amt)`:
    clamps `pos + amt` to `filled` (unsigned 64-bit comparison when `pos + amt` does not wrap). -/
@[expose] def stdinLockConsumeFnSpec (lockPtr brPtr pos filled amt : BitVec 64) (q : Dfrac) :
    FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ =>
          ⌜a0 = lockPtr ∧ a1 = amt⌝ ∗
          X86.ptsToU64 lockPtr q brPtr ∗
          bufReaderCursorFields brPtr pos filled
        | _ => ⌜False⌝
      post := fun _ _ =>
        let newPos := if filled < amt + pos then filled else amt + pos
        X86.ptsToU64 lockPtr q brPtr ∗
        bufReaderCursorFields brPtr newPos filled }

/-- Contract for `<std::io::stdio::StdinLock as std::io::BufRead>::fill_buf(&mut self)`
    returning a slice `(ptr, len)` of buffered bytes from `stdin`. -/
@[expose] def stdinLockFillBufFnSpec (lockPtr brPtr : BitVec 64) (P Q : BitVec 64 → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = lockPtr⌝ ∗ X86.ptsToU64 lockPtr .full brPtr ∗ P lockPtr brPtr
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 ptr, .int .w64 len] => X86.ptsToU64 lockPtr .full brPtr ∗ Q ptr len
        | _ => ⌜False⌝ }

/-- Contract for `<&std::io::stdio::Stdout as std::io::Write>::flush(&mut &Stdout)`
    given caller-owned `Stdout` handle pointer `handleSlot` storing `stdoutPtr`. -/
@[expose] def stdoutRefFlushFnSpec (stdoutPtr : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 slot :: _ => X86.ptsToU64 slot .full stdoutPtr ∗ P
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | .int .w64 slot :: _ => ⌜rets = [.int .w64 0#64]⌝ ∗ X86.ptsToU64 slot .full stdoutPtr ∗ Q
        | _ => ⌜False⌝ }

/-- Contract for `<std::io::stdio::Stdout as std::io::Write>::flush(&mut Stdout)`. -/
@[expose] def stdoutFlushFnSpec (stdoutPtr : BitVec 64) (P Q : X86.SepProp)
    (refStackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32 + refStackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = stdoutPtr⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

/-- Contract for `<&std::io::stdio::Stdout as std::io::Write>::write_all(&mut &Stdout, buf)`
    given pointer `slot` storing `stdoutPtr`, slice `(bufPtr, bufLen)`. -/
@[expose] def stdoutRefWriteAllFnSpec (stdoutPtr bufPtr bufLen : BitVec 64) (P Q : X86.SepProp)
    (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 slot :: .int .w64 p :: .int .w64 n :: _ =>
          ⌜p = bufPtr ∧ n = bufLen⌝ ∗ X86.ptsToU64 slot .full stdoutPtr ∗ P
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | .int .w64 slot :: _ => ⌜rets = [.int .w64 0#64]⌝ ∗ X86.ptsToU64 slot .full stdoutPtr ∗ Q
        | _ => ⌜False⌝ }

/-- Contract for `<std::io::stdio::Stdout as std::io::Write>::write_all(&mut Stdout, buf)`. -/
@[expose] def stdoutWriteAllFnSpec (stdoutPtr bufPtr bufLen : BitVec 64) (P Q : X86.SepProp)
    (refStackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32 + refStackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 p :: .int .w64 n :: _ =>
          ⌜a0 = stdoutPtr ∧ p = bufPtr ∧ n = bufLen⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝ ∗ Q }

/-- Contract for `core::fmt::Formatter::write_str(&mut Formatter, s: &str)`:
    dispatches via `Formatter`'s `(bufData, bufVtable)` fat pointer to `vtable[+0x18](bufData, sPtr, sLen)`. -/
@[expose] def formatterWriteStrFnSpec (fmtPtr bufData bufVtable writeStrFn sPtr sLen : BitVec 64)
    (qFmt qVt : Dfrac) (P Q : List Val → X86.SepProp) (calleeStackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := calleeStackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 aFmt :: .int .w64 aPtr :: .int .w64 aLen :: _ =>
          ⌜aFmt = fmtPtr ∧ aPtr = sPtr ∧ aLen = sLen⌝ ∗
          X86.ptsToU64 fmtPtr qFmt bufData ∗
          X86.ptsToU64 (fmtPtr + 0x08#64) qFmt bufVtable ∗
          X86.ptsToU64 (bufVtable + 0x18#64) qVt writeStrFn ∗
          P [.int .w64 bufData, .int .w64 sPtr, .int .w64 sLen]
        | _ => ⌜False⌝
      post := fun _ rets =>
        X86.ptsToU64 fmtPtr qFmt bufData ∗
        X86.ptsToU64 (fmtPtr + 0x08#64) qFmt bufVtable ∗
        X86.ptsToU64 (bufVtable + 0x18#64) qVt writeStrFn ∗
        Q rets }

/-- Contract for `core::slice::sort::stable::drift::sqrt_approx(n)`. -/
@[expose] def sqrtApproxFnSpec (n : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 0
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ => ⌜a0 = n⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 (sqrtApprox n)]⌝ }

/-- Contract for non-returning abort/panic functions (`abort_internal`, `std::process::abort`,
    `__rust_abort`, `__rust_start_panic`, `rust_panic`): precondition `P`, postcondition `⌜False⌝`. -/
@[expose] def abortFnSpec (P : X86.SepProp) (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ => P
      post := fun _ _ => ⌜False⌝ }

/-- Contract for `std::rt::lang_start_internal(mainData, mainVtable, argc, argv, sigpipe)`:
    initializes Rust runtime state, invokes the user's `main` closure through `mainVtable[+0x28]`,
    runs `rt::cleanup` (flushing `stdout`), and returns the process exit status `exitCode` in `rax`. -/
@[expose] def langStartInternalFnSpec (mainData mainVtable argc argv sigpipe exitCode : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: .int .w64 a3 :: .int .w64 a4 :: _ =>
          ⌜a0 = mainData ∧ a1 = mainVtable ∧ a2 = argc ∧ a3 = argv ∧ a4 = sigpipe⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 exitCode]⌝ ∗ Q }

/-! ## 6. Link Placement Predicates & Existential `RustStdX86Iface` Bundle -/

/-- Placement obligations for the core `RustStdX86` allocator, stdio, error, and panic leaves. -/
structure RustStdX86LeafPlacement (pl : LinkPlacement) : Prop where
  rdl_alloc_addr : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtomId
  rdl_dealloc_addr : pl.symAddr rdlDeallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtomId
  rdl_realloc_addr : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtomId
  rdl_alloc_zeroed_addr :
    pl.symAddr rdlAllocZeroedSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtomId
  malloc_def : pl.isUndefWeakTarget (.sym "malloc" false) = false
  free_def : pl.isUndefWeakTarget (.sym "free" false) = false
  realloc_def : pl.isUndefWeakTarget (.sym "realloc" false) = false
  calloc_def : pl.isUndefWeakTarget (.sym "calloc" false) = false
  rust_alloc_def : pl.isUndefWeakTarget (.sym rustAllocSym false) = false
  rust_realloc_def : pl.isUndefWeakTarget (.sym rustReallocSym false) = false
  rust_no_alloc_shim_def : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false
  finish_grow_addr :
    pl.symAddr finishGrowSym =
      pl.atomAddr rNvMs5_NtCs8WDM7dFiV1N_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiaXzZB6mOEP_3stdAtomId
  stdin_addr : pl.symAddr stdinSym = pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdinAtomId
  stdout_addr : pl.symAddr stdoutSym = pl.atomAddr rNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stdoutAtomId
  stdin_lock_consume_addr :
    pl.symAddr stdinLockConsumeSym =
      pl.atomAddr rNvXs8_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consumeAtomId
  stdout_flush_addr :
    pl.symAddr stdoutFlushSym =
      pl.atomAddr rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtomId
  stdout_write_all_addr :
    pl.symAddr stdoutWriteAllSym =
      pl.atomAddr rNvXse_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtomId
  stdout_ref_flush_def : pl.isUndefWeakTarget (.sym stdoutRefFlushSym false) = false
  stdout_ref_write_all_def : pl.isUndefWeakTarget (.sym stdoutRefWriteAllSym false) = false
  is_interrupted_addr :
    pl.symAddr isInterruptedSym =
      pl.atomAddr rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys2io5error4unix14is_interruptedAtomId
  sqrt_approx_addr :
    pl.symAddr sqrtApproxSym =
      pl.atomAddr rNvNtNtNtNtCs9L9tuJX2du2_4core5slice4sort6stable5drift11sqrt_approxAtomId
  formatter_write_str_addr :
    pl.symAddr formatterWriteStrSym =
      pl.atomAddr rNvMsa_NtCs9L9tuJX2du2_4core3fmtNtB5_9Formatter9write_strAtomId
  abort_internal_addr :
    pl.symAddr abortInternalSym =
      pl.atomAddr rNvNtNtNtCsiaXzZB6mOEP_3std3sys3pal4unix14abort_internalAtomId
  process_abort_addr :
    pl.symAddr processAbortSym = pl.atomAddr rNvNtCsiaXzZB6mOEP_3std7process5abortAtomId
  rust_abort_addr :
    pl.symAddr rustAbortSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc12_rust_abortAtomId
  rust_start_panic_addr :
    pl.symAddr rustStartPanicSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rust_start_panicAtomId
  rust_panic_addr :
    pl.symAddr rustPanicSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc10rust_panicAtomId
  abort_def : pl.isUndefWeakTarget (.sym "abort" false) = false
  process_abort_def : pl.isUndefWeakTarget (.sym processAbortSym false) = false
  rust_abort_def : pl.isUndefWeakTarget (.sym rustAbortSym false) = false
  rust_start_panic_def : pl.isUndefWeakTarget (.sym rustStartPanicSym false) = false

/-- Existential runtime contract bundle for Rust `1.98.1` `x86_64-unknown-linux-musl` `std`,
    parameterized by placement `pl`, persistent code/GOT context `ctx`, abstract allocator
    `alloc`, and execution configuration `cfg`. -/
structure RustStdX86Iface (pl : LinkPlacement) (ctx : X86.SepProp) (alloc : RustAllocModel)
    (cfg : X86.RunCfg) (allocStackNeed : Nat) : Prop where
  rdl_alloc : ∀ (k size align : Nat),
    FnSpecAt cfg (pl.symAddr rdlAllocSym) ctx (rdlAllocFnSpec alloc k size align allocStackNeed)
  rdl_dealloc : ∀ (k : Nat) (ptr : BitVec 64) (cap : Nat),
    FnSpecAt cfg (pl.symAddr rdlDeallocSym) ctx (rdlDeallocFnSpec alloc k ptr cap allocStackNeed)
  rdl_realloc : ∀ (k : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) (oldCap newSize align : Nat),
    FnSpecAt cfg (pl.symAddr rdlReallocSym) ctx
      (rdlReallocFnSpec alloc k ptr bs oldCap newSize align allocStackNeed)
  rdl_alloc_zeroed : ∀ (k size align : Nat),
    FnSpecAt cfg (pl.symAddr rdlAllocZeroedSym) ctx
      (rdlAllocZeroedFnSpec alloc k size align allocStackNeed)
  finish_grow_fresh : ∀ (k : Nat) (sretPtr : BitVec 64) (newCap elemAlign elemSize : Nat),
    FnSpecAt cfg (pl.symAddr finishGrowSym) ctx
      (rawVecFinishGrowFreshFnSpec alloc k sretPtr newCap elemAlign elemSize allocStackNeed)
  stdin_fast : ∀ (q : Dfrac),
    FnSpecAt cfg (pl.symAddr stdinSym) ctx (stdinFastFnSpec pl q)
  stdout_fast : ∀ (q : Dfrac),
    FnSpecAt cfg (pl.symAddr stdoutSym) ctx (stdoutFastFnSpec pl q)
  stdin_lock_consume : ∀ (lockPtr brPtr pos filled amt : BitVec 64) (q : Dfrac),
    FnSpecAt cfg (pl.symAddr stdinLockConsumeSym) ctx
      (stdinLockConsumeFnSpec lockPtr brPtr pos filled amt q)
  is_interrupted : ∀ (code : BitVec 32),
    FnSpecAt cfg (pl.symAddr isInterruptedSym) ctx (isInterruptedFnSpec code)
  sqrt_approx : ∀ (n : BitVec 64),
    FnSpecAt cfg (pl.symAddr sqrtApproxSym) ctx (sqrtApproxFnSpec n)
  abort_internal : ∀ (P : X86.SepProp) (sn : Nat),
    FnSpecAt cfg (pl.symAddr "abort") ctx (abortFnSpec P sn) →
    FnSpecAt cfg (pl.symAddr abortInternalSym) ctx (abortFnSpec P (16 + sn))
  process_abort : ∀ (P : X86.SepProp) (sn : Nat),
    FnSpecAt cfg (pl.symAddr "abort") ctx (abortFnSpec P sn) →
    FnSpecAt cfg (pl.symAddr processAbortSym) ctx (abortFnSpec P (32 + sn))
  rust_abort : ∀ (P : X86.SepProp) (sn : Nat),
    FnSpecAt cfg (pl.symAddr "abort") ctx (abortFnSpec P sn) →
    FnSpecAt cfg (pl.symAddr rustAbortSym) ctx (abortFnSpec P (48 + sn))
  rust_start_panic : ∀ (P : X86.SepProp) (sn : Nat),
    FnSpecAt cfg (pl.symAddr "abort") ctx (abortFnSpec P sn) →
    FnSpecAt cfg (pl.symAddr rustStartPanicSym) ctx (abortFnSpec P (64 + sn))
  rust_panic : ∀ (P : X86.SepProp) (sn : Nat),
    FnSpecAt cfg (pl.symAddr "abort") ctx (abortFnSpec P sn) →
    FnSpecAt cfg (pl.symAddr rustPanicSym) ctx (abortFnSpec P (112 + sn))

end VerifiedLibraries.RustStdX86

end
