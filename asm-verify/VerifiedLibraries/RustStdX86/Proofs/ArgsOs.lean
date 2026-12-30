/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Proofs.Spec
import ProofLib.X86.Sep.Tactics
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.OnceCallTail
import VerifiedLibraries.RustStdX86.Proofs.LangStartCleanupBase

/-!
# Placement-Generic Proof of `std::env::args_os` (`VerifiedLibraries.RustStdX86.Proofs.ArgsOs`)

Verifies `std::env::args_os` (`_RNvNtCsiaXzZB6mOEP_3std3env7args_os`) over an abstract
`LinkPlacement`, abstract heap/block predicates (`BufBlock`, `ArgBlock`, `Heap : Nat → SepProp`),
and abstract callee `FnSpecAt` contracts for `__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc`,
`strlen`, and `memcpy`:
- `args_os_fnSpecAt`: general non-empty argument list `args : List (List (BitVec 8))`
  (`0 < args.length`, `24 * args.length < 2 ^ 62`, every `arg.length < 2 ^ 62`).
- `args_os_sym_fnSpecAt`: symbol-addressed wrapper at `pl.symAddr argsOsSym`.
- `args_os_two_fnSpecAt`: 2-argument (`[arg0, arg1]`) specialization.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Public Atom Aliases, Callee Specs, Ownership Predicates, & `argsOsFnSpec` -/

public section

/-- Code atom for `std::env::args_os` (`_RNvNtCsiaXzZB6mOEP_3std3env7args_os`). -/
abbrev argsOsAtom : CodeAtom :=
  rNvNtCsiaXzZB6mOEP_3std3env7args_osAtom

/-- `.bss` global `std::sys::args::unix::imp::ARGC`. -/
abbrev argsOsArgcAtomId : AtomId :=
  rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys4args4unix3imp4ARGC_0AtomId

/-- `.bss` global `std::sys::args::unix::imp::ARGV`. -/
abbrev argsOsArgvAtomId : AtomId :=
  rNvNtNtNtNtCsiaXzZB6mOEP_3std3sys4args4unix3imp4ARGV_0AtomId

/-- Abstract no-op `FnSpec` for `__rustc::__rust_no_alloc_shim_is_unstable_v2()` with `tls`. -/
@[expose] def argsOsNoAllocShimFnSpec (stackNeed : Nat := 0)
    (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun _ => X86.emp
      post := fun _ _ => X86.emp }

/-- Abstract non-null `FnSpec` for `__rustc::__rust_alloc(size, align)` existentially returning
    `p ≠ 0` with `p.toNat + size ≤ 2 ^ 64`. -/
@[expose] def argsOsAllocFnSpec (size align : Nat)
    (P : X86.SepProp) (Q : BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 sz :: .int .w64 al :: _ =>
          ⌜sz = BitVec.ofNat 64 size ∧ al = BitVec.ofNat 64 align⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ p : BitVec 64,
          ⌜rets = [.int .w64 p] ∧ p ≠ 0#64 ∧ p.toNat + size ≤ 2 ^ 64⌝ ∗ Q p }

/-- Abstract `FnSpec` for `strlen(ptr)` returning `len` while preserving `P`. -/
@[expose] def argsOsStrlenFnSpec (ptr : BitVec 64) (len : Nat)
    (P : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 p :: _ => ⌜p = ptr⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 (BitVec.ofNat 64 len)]⌝ ∗ P }

/-- Abstract `FnSpec` for `memcpy(dst, src, bs.length)` initializing `dst` from `SrcRes`. -/
@[expose] def argsOsMemcpyFnSpec (dst src : BitVec 64) (bs : List (BitVec 8))
    (SrcRes : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 d :: .int .w64 s :: .int .w64 n :: _ =>
          ⌜d = dst ∧ s = src ∧ n = BitVec.ofNat 64 bs.length⌝ ∗
            X86.ptsToUninit dst bs.length ∗ SrcRes
        | _ => ⌜False⌝
      post := fun _ _ => X86.ptsTo dst .full bs ∗ SrcRes }

/-- Separating conjunction over a contiguous index range `[start, start + count)`. -/
@[expose] def sepRange (P : Nat → X86.SepProp) (start : Nat) : Nat → X86.SepProp
  | 0 => X86.emp
  | n + 1 => P start ∗ sepRange P (start + 1) n

/-- Ownership of a contiguous `argv` pointer array at `argvPtr`. -/
@[expose] def argvPtrsAt (argvPtr : BitVec 64) (dq : Dfrac) : List (BitVec 64) → X86.SepProp
  | [] => X86.emp
  | p :: ps => X86.ptsToU64 argvPtr dq p ∗ argvPtrsAt (argvPtr + 8#64) dq ps

/-- Ownership of a 24-byte `OsString` (`Vec<u8>`) value at `addr` with exact capacity `bs.length`,
    backed by `ArgBlock ptr bs.length` when `0 < bs.length`. -/
@[expose] def osStringExactOwn
    (ArgBlock : BitVec 64 → Nat → X86.SepProp) (addr : BitVec 64)
    (bs : List (BitVec 8)) : X86.SepProp :=
  ∃ₛ ptr : BitVec 64,
    ⌜bs.length < 2 ^ 62 ∧ ptr ≠ 0#64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    X86.ptsToU64 addr .full (BitVec.ofNat 64 bs.length) ∗
    X86.ptsToU64 (addr + 8#64) .full ptr ∗
    X86.ptsToU64 (addr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if bs.length = 0 then X86.emp
     else ArgBlock ptr bs.length ∗ X86.ptsTo ptr .full bs)

/-- Ownership of consecutive 24-byte `OsString` slots starting at `bufPtr`. -/
@[expose] def osStringsAt
    (ArgBlock : BitVec 64 → Nat → X86.SepProp) (bufPtr : BitVec 64) :
    List (List (BitVec 8)) → X86.SepProp
  | [] => X86.emp
  | arg :: rest =>
    osStringExactOwn ArgBlock bufPtr arg ∗
    osStringsAt ArgBlock (bufPtr + 24#64) rest

/-- Ownership of a 32-byte `std::env::ArgsOs` (`vec::IntoIter<OsString>`) at `sretPtr` holding
    non-empty `args` inside an outer buffer backed by `BufBlock bufPtr (24 * args.length)`. -/
@[expose] def argsOsOwn
    (BufBlock ArgBlock : BitVec 64 → Nat → X86.SepProp)
    (sretPtr : BitVec 64) (args : List (List (BitVec 8))) : X86.SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜0 < args.length ∧ 24 * args.length < 2 ^ 62 ∧ bufPtr ≠ 0#64 ∧
      bufPtr.toNat + 24 * args.length ≤ 2 ^ 64⌝ ∗
    X86.ptsToU64 sretPtr .full bufPtr ∗
    X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
    X86.ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 args.length) ∗
    X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * args.length)) ∗
    BufBlock bufPtr (24 * args.length) ∗
    osStringsAt ArgBlock bufPtr args

/-- `FnSpec` for `std::env::args_os(sretPtr)` populating `argsOsOwn` while preserving `ARGC`,
    `ARGV`, `argvPtrsAt`, and `CStrs`, and threading `Heap0 ↦ HeapFin`. -/
@[expose] def argsOsFnSpec (pl : LinkPlacement)
    (BufBlock ArgBlock : BitVec 64 → Nat → X86.SepProp)
    (sretPtr argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (CStrs Heap0 HeapFin : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun a =>
        match a with
        | [.int .w64 out, _, _, _, _, _] =>
          ⌜out = sretPtr⌝ ∗
          X86.ptsToUninit sretPtr 32 ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 args.length) ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
          argvPtrsAt argvPtr dqArr argPtrs ∗
          CStrs ∗
          Heap0
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 sretPtr]⌝ ∗
        argsOsOwn BufBlock ArgBlock sretPtr args ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 args.length) ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
        argvPtrsAt argvPtr dqArr argPtrs ∗
        CStrs ∗
        HeapFin }

end

/-! ## 2. Atom Relocation Facts, Block Slices, & Local Stepping Helpers -/

private theorem argsOs_relocs_sorted_eq :
    sortRelocsByOffset argsOsAtom.relocs = argsOsAtom.relocs := by decide

private theorem argsOs_relocs_pairwise :
    argsOsAtom.relocs.Pairwise (fun x y => x.offset < y.offset) := by decide

private theorem argsOs_relocs_noTls :
    ∀ r' ∈ argsOsAtom.relocs, r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by decide

private theorem argsOs_relocs_gap3 :
    ∀ r' ∈ argsOsAtom.relocs, r'.kind.isGotPcRel = true → 3 ≤ r'.offset := by decide

private theorem argsOs_relocs_gap2 :
    ∀ r' ∈ argsOsAtom.relocs, r'.kind.isGotPcRel = true → 2 ≤ r'.offset := by decide

private theorem argsOs_relocs_clearAll3 :
    ∀ r1 ∈ argsOsAtom.relocs, ∀ r2 ∈ argsOsAtom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 3 := by decide

private theorem argsOs_relocs_clearAll2 :
    ∀ r1 ∈ argsOsAtom.relocs, ∀ r2 ∈ argsOsAtom.relocs, r1.offset < r2.offset →
      r2.kind.isGotPcRel = true → r1.offset + relocWidth r1.kind ≤ r2.offset - 2 := by decide

private theorem isUndefWeakTarget_nonWeak (pl : LinkPlacement) (s : String) :
    pl.isUndefWeakTarget (.sym s false) = false := rfl

private theorem argsOs_notTlsPaired (r : RelocSite) :
    notTlsPaired argsOsAtom.relocs r := by
  intro r1 hr1
  have hnt := argsOs_relocs_noTls r1 hr1
  exact ⟨fun h => absurd h hnt.1, fun h => absurd h hnt.2⟩

private theorem argsOs_bytes_len : argsOsAtom.bytes.length = 531 := by decide +kernel

-- Top-level contiguous no-reloc block byte equalities (checked once in an empty context).
private abbrev blk00Bytes : List (BitVec 8) :=
  [0x55#8, 0x48#8, 0x89#8, 0xe5#8, 0x41#8, 0x57#8, 0x41#8, 0x56#8, 0x41#8, 0x55#8, 0x41#8,
   0x54#8, 0x53#8, 0x48#8, 0x83#8, 0xec#8, 0x38#8]
private abbrev blk18Bytes : List (BitVec 8) :=
  [0x48#8, 0x89#8, 0x45#8, 0xa8#8, 0x48#8, 0x85#8, 0xc0#8, 0x74#8, 0x2a#8, 0x48#8, 0xb8#8,
   0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x05#8]
private abbrev blk32Bytes : List (BitVec 8) :=
  [0x4a#8, 0x8d#8, 0x0c#8, 0xe5#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x48#8, 0x8d#8, 0x34#8,
   0x49#8, 0x49#8, 0x39#8, 0xc4#8, 0x76#8, 0x3a#8]
private abbrev blk54Bytes : List (BitVec 8) :=
  [0x48#8, 0x8d#8, 0x0c#8, 0x5b#8, 0x48#8, 0x8d#8, 0x0c#8, 0xca#8, 0x48#8, 0x89#8, 0x17#8,
   0x48#8, 0x89#8, 0x57#8, 0x08#8, 0x48#8, 0x89#8, 0x47#8, 0x10#8, 0x48#8, 0x89#8, 0x4f#8,
   0x18#8, 0x48#8, 0x89#8, 0xf8#8, 0x48#8, 0x83#8, 0xc4#8, 0x38#8, 0x5b#8, 0x41#8, 0x5c#8,
   0x41#8, 0x5d#8, 0x41#8, 0x5e#8, 0x41#8, 0x5f#8, 0x5d#8, 0xc3#8]
private abbrev blk7dBytes : List (BitVec 8) :=
  [0x48#8, 0x85#8, 0xf6#8, 0x74#8, 0x32#8, 0x48#8, 0x89#8, 0xfb#8]
private abbrev blk8eBytes : List (BitVec 8) :=
  [0xbe#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8]
private abbrev blk9cBytes : List (BitVec 8) :=
  [0xbf#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8, 0x4c#8, 0x89#8, 0xf6#8, 0x48#8, 0x89#8, 0xd9#8,
   0x48#8, 0x89#8, 0xc2#8, 0x4c#8, 0x89#8, 0xe0#8, 0x48#8, 0x85#8, 0xd2#8, 0x75#8, 0x0c#8]
private abbrev blkBeBytes : List (BitVec 8) :=
  [0x48#8, 0x89#8, 0x45#8, 0xc0#8, 0x48#8, 0x89#8, 0x55#8, 0xc8#8, 0x48#8, 0xc7#8, 0x45#8,
   0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x4d#8, 0x85#8, 0xe4#8, 0x0f#8, 0x84#8, 0xd0#8,
   0x00#8, 0x00#8, 0x00#8, 0x48#8, 0x89#8, 0x4d#8, 0xb8#8, 0x41#8, 0xbe#8, 0x02#8, 0x00#8,
   0x00#8, 0x00#8, 0x31#8, 0xdb#8, 0x4c#8, 0x89#8, 0x65#8, 0xb0#8, 0xeb#8, 0x2d#8]
private abbrev blkF0Bytes : List (BitVec 8) :=
  [0x48#8, 0xff#8, 0xc3#8, 0x4e#8, 0x89#8, 0x64#8, 0xf2#8, 0xf0#8, 0x4e#8, 0x89#8, 0x6c#8,
   0xf2#8, 0xf8#8, 0x4e#8, 0x89#8, 0x24#8, 0xf2#8, 0x48#8, 0x89#8, 0x5d#8, 0xd0#8, 0x49#8,
   0x83#8, 0xc6#8, 0x03#8, 0x4c#8, 0x8b#8, 0x65#8, 0xb0#8, 0x49#8, 0x39#8, 0xdc#8, 0x0f#8,
   0x84#8, 0x9b#8, 0x00#8, 0x00#8, 0x00#8, 0x48#8, 0x8b#8, 0x45#8, 0xa8#8, 0x4c#8, 0x8b#8,
   0x3c#8, 0xd8#8, 0x4d#8, 0x85#8, 0xff#8, 0x0f#8, 0x84#8, 0x8d#8, 0x00#8, 0x00#8, 0x00#8,
   0x48#8, 0x89#8, 0x55#8, 0xa0#8]
private abbrev blk134Bytes : List (BitVec 8) :=
  [0x49#8, 0x89#8, 0xc4#8, 0x48#8, 0x85#8, 0xc0#8]
private abbrev blk142Bytes : List (BitVec 8) :=
  [0xbe#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8]
private abbrev blk150Bytes : List (BitVec 8) :=
  [0x48#8, 0x85#8, 0xc0#8, 0x74#8, 0x70#8, 0x49#8, 0x89#8, 0xc5#8, 0x48#8, 0x89#8, 0xc7#8,
   0x4c#8, 0x89#8, 0xfe#8]
private abbrev blk167Bytes : List (BitVec 8) :=
  [0x48#8, 0x3b#8, 0x5d#8, 0xc0#8, 0x48#8, 0x8b#8, 0x55#8, 0xa0#8, 0x0f#8, 0x85#8, 0x7b#8,
   0xff#8, 0xff#8, 0xff#8]
private abbrev blk180Bytes : List (BitVec 8) :=
  [0x41#8, 0xbd#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8, 0x48#8, 0x3b#8, 0x5d#8, 0xc0#8, 0x48#8,
   0x8b#8, 0x55#8, 0xa0#8, 0x0f#8, 0x85#8, 0x5c#8, 0xff#8, 0xff#8, 0xff#8]
private abbrev blk1b1Bytes : List (BitVec 8) :=
  [0x4c#8, 0x89#8, 0xe3#8, 0x48#8, 0x8b#8, 0x45#8, 0xc0#8, 0x48#8, 0x8b#8, 0x55#8, 0xc8#8,
   0x48#8, 0x8b#8, 0x7d#8, 0xb8#8, 0xe9#8, 0x8f#8, 0xfe#8, 0xff#8, 0xff#8]

private theorem argsOs_blk00_eq : (argsOsAtom.bytes.drop 0x00).take 17 = blk00Bytes := by decide +kernel
private theorem argsOs_blk18_eq : (argsOsAtom.bytes.drop 0x18).take 19 = blk18Bytes := by decide +kernel
private theorem argsOs_blk32_eq : (argsOsAtom.bytes.drop 0x32).take 17 = blk32Bytes := by decide +kernel
private theorem argsOs_blk54_eq : (argsOsAtom.bytes.drop 0x54).take 41 = blk54Bytes := by decide +kernel
private theorem argsOs_blk7d_eq : (argsOsAtom.bytes.drop 0x7d).take 8 = blk7dBytes := by decide +kernel
private theorem argsOs_blk8e_eq : (argsOsAtom.bytes.drop 0x8e).take 5 = blk8eBytes := by decide +kernel
private theorem argsOs_blk9c_eq : (argsOsAtom.bytes.drop 0x9c).take 22 = blk9cBytes := by decide +kernel
private theorem argsOs_blkBe_eq : (argsOsAtom.bytes.drop 0xbe).take 43 = blkBeBytes := by decide +kernel
private theorem argsOs_blkF0_eq : (argsOsAtom.bytes.drop 0xf0).take 59 = blkF0Bytes := by decide +kernel
private theorem argsOs_blk134_eq : (argsOsAtom.bytes.drop 0x134).take 6 = blk134Bytes := by decide +kernel
private theorem argsOs_blk142_eq : (argsOsAtom.bytes.drop 0x142).take 5 = blk142Bytes := by decide +kernel
private theorem argsOs_blk150_eq : (argsOsAtom.bytes.drop 0x150).take 14 = blk150Bytes := by decide +kernel
private theorem argsOs_blk167_eq : (argsOsAtom.bytes.drop 0x167).take 14 = blk167Bytes := by decide +kernel
private theorem argsOs_blk180_eq : (argsOsAtom.bytes.drop 0x180).take 20 = blk180Bytes := by decide +kernel
private theorem argsOs_blk1b1_eq : (argsOsAtom.bytes.drop 0x1b1).take 20 = blk1b1Bytes := by decide +kernel

-- Top-level pre-GOT and GOT 2-byte prefix equalities (checked once in an empty context).
private theorem argsOs_preGot85_eq : (argsOsAtom.bytes.drop 0x85).take 3 = [0x49#8, 0x89#8, 0xf6#8] := by decide +kernel
private theorem argsOs_got88_eq : (argsOsAtom.bytes.drop 0x88).take 2 = [0xff#8, 0x15#8] := by decide +kernel
private theorem argsOs_preGot93_eq : (argsOsAtom.bytes.drop 0x93).take 3 = [0x4c#8, 0x89#8, 0xf7#8] := by decide +kernel
private theorem argsOs_got96_eq : (argsOsAtom.bytes.drop 0x96).take 2 = [0xff#8, 0x15#8] := by decide +kernel
private theorem argsOs_preGot12b_eq : (argsOsAtom.bytes.drop 0x12b).take 3 = [0x4c#8, 0x89#8, 0xff#8] := by decide +kernel
private theorem argsOs_got12e_eq : (argsOsAtom.bytes.drop 0x12e).take 2 = [0xff#8, 0x15#8] := by decide +kernel
private theorem argsOs_preGot13a_eq : (argsOsAtom.bytes.drop 0x13a).take 2 = [0x74#8, 0x44#8] := by decide +kernel
private theorem argsOs_got13c_eq : (argsOsAtom.bytes.drop 0x13c).take 2 = [0xff#8, 0x15#8] := by decide +kernel
private theorem argsOs_preGot147_eq : (argsOsAtom.bytes.drop 0x147).take 3 = [0x4c#8, 0x89#8, 0xe7#8] := by decide +kernel
private theorem argsOs_got14a_eq : (argsOsAtom.bytes.drop 0x14a).take 2 = [0xff#8, 0x15#8] := by decide +kernel
private theorem argsOs_preGot15e_eq : (argsOsAtom.bytes.drop 0x15e).take 3 = [0x4c#8, 0x89#8, 0xe2#8] := by decide +kernel
private theorem argsOs_got161_eq : (argsOsAtom.bytes.drop 0x161).take 2 = [0xff#8, 0x15#8] := by decide +kernel

private theorem codeAt_from_block {pl : LinkPlacement} {slice blk : List (BitVec 8)}
    {blkOff relOff len : Nat} {sub : List (BitVec 8)}
    (hBlk : X86.codeAt (pl.atomAddr argsOsAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr argsOsAtom.id + BitVec.ofNat 64 blkOff) blk)
    (hBound : relOff + len ≤ blk.length)
    (hEq : (blk.drop relOff).take len = sub)
    (hBlk264 : blk.length ≤ 2 ^ 64 := by decide) :
    X86.codeAt (pl.atomAddr argsOsAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr argsOsAtom.id + BitVec.ofNat 64 (blkOff + relOff)) sub := by
  have hsub := ProofLib.X86.Lowering.codeAt_subslice
    (base := pl.atomAddr argsOsAtom.id + BitVec.ofNat 64 blkOff)
    (bs := blk) (off := relOff) (len := len) hBound hBlk264
  rw [hEq, bv64_add_ofNat] at hsub
  exact X86.Entails.trans hBlk hsub

private theorem reaches_bind_frame {cfg : RunCfg} {pc nextPc : BitVec 64}
    {P1 Q1 P Frame : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h1 : X86.Reaches cfg pc P1 (fun pc' => ⌜pc' = nextPc⌝ ∗ Q1))
    (hPre : P ⊢ P1 ∗ Frame)
    (h2 : X86.Reaches cfg nextPc (Q1 ∗ Frame) Q) :
    X86.Reaches cfg pc P Q :=
  X86.Reaches.bind_at (nextPc := nextPc)
    (X86.Reaches.conseq hPre (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame Frame h1)) h2

private theorem reaches_bind_call {cfg : RunCfg} {pc nextPc : BitVec 64}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {tls : Option (BitVec 64)}
    {P1 Q1 P Frame : X86.SepProp} {Q : BitVec 64 → X86.SepProp}
    (h1 : X86.Reaches cfg pc P1 (fun pc' => ⌜pc' = nextPc⌝ ∗ Q1))
    (hPre : (ctx ∗ ctx ∗ tlsRes tls ∗ tlsRes tls ∗ P) ⊢ P1 ∗ Frame)
    (h2 : X86.Reaches cfg nextPc (Q1 ∗ Frame) Q) :
    X86.Reaches cfg pc (ctx ∗ tlsRes tls ∗ P) Q :=
  reaches_bind_frame h1
    (X86.Entails.trans (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup ctx))
      (X86.sepConj_mono_left P (X86.Entails.of_eq (X86.pers_dup (tlsRes tls)))))
      (X86.Entails.trans (by sep_perm) hPre)) h2

private theorem sepConj_pure_right (A B : X86.SepProp) (p : Prop) :
    (A ∗ (⌜p⌝ ∗ B)) = (⌜p⌝ ∗ (A ∗ B)) :=
  X86.Entails.antisymm (by sep_perm) (by sep_perm)

private theorem sepConj_pure_left_assoc (p : Prop) (A B : X86.SepProp) :
    ((⌜p⌝ ∗ A) ∗ B) = (⌜p⌝ ∗ (A ∗ B)) :=
  X86.sepConj_assoc _ _ _

private theorem reaches_bind_exists_pure {cfg : RunCfg} {pc nextPc : BitVec 64} {α : Type}
    {P1 Prefix Frame P : X86.SepProp} {p : α → Prop} {Body : α → X86.SepProp}
    {Q : BitVec 64 → X86.SepProp}
    (h1 : X86.Reaches cfg pc P1 (fun pc' => ⌜pc' = nextPc⌝ ∗ Prefix ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Body x))
    (hPre : P ⊢ P1 ∗ Frame)
    (hCont : ∀ x : α, p x → X86.Reaches cfg nextPc (Prefix ∗ Body x ∗ Frame) Q) :
    X86.Reaches cfg pc P Q := by
  refine reaches_bind_frame h1 hPre ?_
  rw [X86.sepExists_sepConj_right, X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun x => ?_
  rw [sepConj_pure_right, sepConj_pure_left_assoc]
  refine X86.Reaches.pure_left fun hx => ?_
  exact X86.Reaches.mono_pre (by sep_perm) (hCont x hx)

private theorem reaches_bind_exists_pure3 {cfg : RunCfg} {pc nextPc : BitVec 64} {α : Type}
    {P1 A B C Frame P : X86.SepProp} {p : α → Prop} {Body : α → X86.SepProp}
    {Q : BitVec 64 → X86.SepProp}
    (h1 : X86.Reaches cfg pc P1
      (fun pc' => ⌜pc' = nextPc⌝ ∗ A ∗ B ∗ C ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Body x))
    (hPre : P ⊢ P1 ∗ Frame)
    (hCont : ∀ x : α, p x → X86.Reaches cfg nextPc (A ∗ B ∗ C ∗ Body x ∗ Frame) Q) :
    X86.Reaches cfg pc P Q := by
  refine reaches_bind_frame h1 hPre ?_
  rw [X86.sepExists_sepConj_right, X86.sepExists_sepConj_right, X86.sepExists_sepConj_right,
    X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun x => ?_
  rw [sepConj_pure_right, sepConj_pure_right, sepConj_pure_right, sepConj_pure_left_assoc]
  refine X86.Reaches.pure_left fun hx => ?_
  exact X86.Reaches.mono_pre (by sep_perm) (hCont x hx)

private theorem reaches_bind_exists2_pure3 {cfg : RunCfg} {pc nextPc : BitVec 64} {α β : Type}
    {P1 A B C Frame P : X86.SepProp} {p : α → β → Prop} {Body : α → β → X86.SepProp}
    {Q : BitVec 64 → X86.SepProp}
    (h1 : X86.Reaches cfg pc P1
      (fun pc' => ⌜pc' = nextPc⌝ ∗ A ∗ B ∗ C ∗ ∃ₛ x : α, ∃ₛ y : β, ⌜p x y⌝ ∗ Body x y))
    (hPre : P ⊢ P1 ∗ Frame)
    (hCont : ∀ (x : α) (y : β), p x y → X86.Reaches cfg nextPc (A ∗ B ∗ C ∗ Body x y ∗ Frame) Q) :
    X86.Reaches cfg pc P Q := by
  refine reaches_bind_frame h1 hPre ?_
  rw [X86.sepExists_sepConj_right, X86.sepExists_sepConj_right, X86.sepExists_sepConj_right,
    X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun x => ?_
  rw [X86.sepExists_sepConj_right, X86.sepExists_sepConj_right, X86.sepExists_sepConj_right,
    X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun y => ?_
  rw [sepConj_pure_right, sepConj_pure_right, sepConj_pure_right, sepConj_pure_left_assoc]
  refine X86.Reaches.pure_left fun hxy => ?_
  exact X86.Reaches.mono_pre (by sep_perm) (hCont x y hxy)

private theorem reaches_bind_call_exists_pure {cfg : RunCfg} {pc nextPc : BitVec 64} {α : Type}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {tls : Option (BitVec 64)}
    {P1 Prefix P Frame : X86.SepProp} {p : α → Prop} {Body : α → X86.SepProp}
    {Q : BitVec 64 → X86.SepProp}
    (h1 : X86.Reaches cfg pc P1 (fun pc' => ⌜pc' = nextPc⌝ ∗ Prefix ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Body x))
    (hPre : (ctx ∗ ctx ∗ tlsRes tls ∗ tlsRes tls ∗ P) ⊢ P1 ∗ Frame)
    (hCont : ∀ x : α, p x → X86.Reaches cfg nextPc (Prefix ∗ Body x ∗ Frame) Q) :
    X86.Reaches cfg pc (ctx ∗ tlsRes tls ∗ P) Q :=
  reaches_bind_exists_pure h1
    (X86.Entails.trans (X86.sepConj_mono (X86.Entails.of_eq (X86.pers_dup ctx))
      (X86.sepConj_mono_left P (X86.Entails.of_eq (X86.pers_dup (tlsRes tls)))))
      (X86.Entails.trans (by sep_perm) hPre)) hCont

private theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

private theorem rflags_setRFlags (rb : X86Regs) (f : RFlags) :
    (rb.setRFlags f).rflags = f := rfl

private theorem df_computeAdd (sz : OpSize) (a b : BitVec 64) (cin df : Bool) :
    (X86.computeAdd sz a b cin df).2.df = df := rfl

private theorem df_computeSub (sz : OpSize) (a b : BitVec 64) (bin df : Bool) :
    (X86.computeSub sz a b bin df).2.df = df := rfl

private theorem df_computeLogicFlags (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (X86.computeLogicFlags sz v df).1.df = df := rfl

private theorem step_movabs_reg64 {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movabs dst imm, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst imm)) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  subst hrb; subst hrip
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem argsOs_blk_loaded {pl : LinkPlacement} {slice blk : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (off len : Nat) (hno : sliceHasNoReloc argsOsAtom.relocs off len = true)
    (hoff : off + len ≤ 531) (heq : (argsOsAtom.bytes.drop off).take len = blk) :
    X86.codeAt (pl.atomAddr argsOsAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr argsOsAtom.id + BitVec.ofNat 64 off) blk :=
  codeAt_atom_noReloc_eq hreal hno (argsOs_bytes_len ▸ hoff) heq

private theorem argsOs_code_preGot_at {pl : LinkPlacement} {slice sub : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (off len k : Nat)
    (hk : k < argsOsAtom.relocs.length)
    (hlenPos : 1 ≤ len) (hoffEnd : off + len = (argsOsAtom.relocs[k]'hk).offset - 2)
    (hr3 : 3 ≤ (argsOsAtom.relocs[k]'hk).offset)
    (hnoPrefix : sliceHasNoReloc argsOsAtom.relocs off (len - 1) = true)
    (hbound : off + len ≤ 531)
    (hgot : (argsOsAtom.relocs[k]'hk).kind.isGotPcRel = true)
    (h2 : (argsOsAtom.bytes.drop ((argsOsAtom.relocs[k]'hk).offset - 2)).take 2 = [0xff#8, 0x15#8])
    (heq : (argsOsAtom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr argsOsAtom.id) slice ⊢
      X86.codeAt (pl.atomAddr argsOsAtom.id + BitVec.ofNat 64 off) sub :=
  codeAt_atom_pre_got_eq hreal hlenPos hoffEnd hr3 hnoPrefix (argsOs_bytes_len ▸ hbound)
    (argsOs_relocs_sorted_eq ▸ argsOs_relocs_pairwise)
    (argsOs_relocs_sorted_eq ▸ argsOs_relocs_noTls)
    (argsOs_relocs_sorted_eq ▸ argsOs_relocs_gap3)
    (argsOs_relocs_sorted_eq ▸ argsOs_relocs_clearAll3)
    (by rw [argsOs_relocs_sorted_eq]; exact List.getElem_mem hk)
    hgot (Or.inl rfl) h2 heq

private theorem elim_agreeExcept_zero {P Q : X86.SepProp} {rb : X86Regs} :
    (P ∗ (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbFinal⌝ ∗
      X86.regsOwn rbFinal) ∗ Q) ⊢ (P ∗ X86.regsOwn rb ∗ Q) := by
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb rbFinal⌝ ∗
      X86.regsOwn rbFinal) ∗ (P ∗ Q))) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun rbFinal => ?_
  rw [sepConj_pure_left_assoc]
  refine X86.pure_sepConj_elim_left fun hAg => ?_
  have hEq : rb = rbFinal := by
    rcases rb with ⟨regs1, xmms1, rf1, mx1⟩
    rcases rbFinal with ⟨regs2, xmms2, rf2, mx2⟩
    rcases hAg with ⟨hregs, hxmms, hrf, hmx⟩
    have hregsEq : regs1 = regs2 := by
      rcases regs1 with ⟨a1, c1, d1, b1, sp1, bp1, si1, di1, r81, r91, r101, r111, r121, r131, r141, r151⟩
      rcases regs2 with ⟨a2, c2, d2, b2, sp2, bp2, si2, di2, r82, r92, r102, r112, r122, r132, r142, r152⟩
      have h0 := hregs .rax (by decide); have h1 := hregs .rcx (by decide)
      have h2 := hregs .rdx (by decide); have h3 := hregs .rbx (by decide)
      have h4 := hregs .rsp (by decide); have h5 := hregs .rbp (by decide)
      have h6 := hregs .rsi (by decide); have h7 := hregs .rdi (by decide)
      have h8 := hregs .r8 (by decide); have h9 := hregs .r9 (by decide)
      have h10 := hregs .r10 (by decide); have h11 := hregs .r11 (by decide)
      have h12 := hregs .r12 (by decide); have h13 := hregs .r13 (by decide)
      have h14 := hregs .r14 (by decide); have h15 := hregs .r15 (by decide)
      simp only [RegFile.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl
    have hrfEq : rf1 = rf2 := by
      rcases rf1 with ⟨cf1, pf1, af1, zf1, sf1, of1, df1⟩
      rcases rf2 with ⟨cf2, pf2, af2, zf2, sf2, of2, df2⟩
      rcases hrf with ⟨hcf, hpf, haf, hzf, hsf, hof, hdf⟩
      simp only [RFlagsMask.none, forall_const] at hcf hpf haf hzf hsf hof hdf
      subst hcf hpf haf hzf hsf hof hdf; rfl
    subst hregsEq hxmms hrfEq hmx; rfl
  subst hEq; sep_perm

private theorem zero16_getLsbD (r : Reg64) : (0#16 : BitVec 16).getLsbD r.toNat = false := by
  cases r <;> decide

private theorem decode_mov_rax_rip32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .rax)
        (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem decode_mov_r12_rip32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.reg .r12)
        (.mem { ripRel := true, disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 }), 7) := by
  rw [← bv32_append_eq_word32OfBytesLE]; rfl

private theorem step_mov_reg64_rip_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem { ripRel := true, disp := disp }), bs.length)) :
    let addr := pc + BitVec.ofNat 64 bs.length + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsToU64 addr q v) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64_lsd hRdBs
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem { ripRel := true, disp := disp })) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      readOpSize, writeRmOperand, CpuState.writeRegSize, OpSize.bytes]
    simp only [↓reduceIte]
    change (match (match (if !(s.mem.canRead addr 8) then none else some (s.mem.read64 addr)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    rw [hRd8, hVal]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_lea_mem64 {cfg : RunCfg} {pc : BitVec 64} {m : MemAddr} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst m, bs.length))
    (heval : ∀ s : X86.State, X86Regs.ofState s = rb → s.rip = pc → X86.evalEffectiveOffset s m bs.length = v) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v)) := by
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hrun hrip hrb => ?_
  have hv := heval s hrb hrip
  subst hrb; subst hrip
  dsimp only [execInstPure, execInstWithSvc, CpuState.writeRegSize]
  rw [hv]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_mov_mem64_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm), bs.length)) :
    let addr := rb.readReg64 base + disp
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full imm) := by
  intro addr
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem (baseDispAddr base disp)) (.imm imm)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 imm))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, evalAddr, evalEffectiveOffset,
      baseDispAddr, writeRmOperand, writeOpSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hWr8' : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hWr8
    have hMask : imm &&& opSizeMask .Q64 = imm := BitVec.and_allOnes
    rw [hWr8', hMask, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 imm).length ≤ 2 ^ 64 := by rw [AtomSep.Pure.leBytes64_length]; omega
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem step_mov_reg64_mem64_addr {cfg : RunCfg} {pc addr : BitVec 64} {m : MemAddr}
    {bs : List (BitVec 8)} {dst : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem m), bs.length))
    (heval : ∀ s : X86.State, X86Regs.ofState s = rb → s.rip = pc → X86.evalAddr s m bs.length = addr) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsToU64 addr q v) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.writeReg64 dst v) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  have hv := heval s hrb hrip
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64_lsd hRdBs
  have hres : X86.execInstPure (.mov .Q64 (.reg dst) (.mem m)) bs.length s =
      EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, readOpSize, writeRmOperand,
      CpuState.writeRegSize, OpSize.bytes]
    rw [hv]
    change (match (match (if !(s.mem.canRead addr 8) then none else some (s.mem.read64 addr)) with
        | some v => Except.ok v | none => Except.error "#PF: unreadable memory") with
      | Except.error msg => EvalResult.fault s msg
      | Except.ok v => EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length))) = _
    rw [hRd8, hVal]; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_mov_mem64_addr_reg64_uninit {cfg : RunCfg} {pc addr : BitVec 64} {m : MemAddr}
    {bs : List (BitVec 8)} {src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem m) (.reg src), bs.length))
    (heval : ∀ s : X86.State, X86Regs.ofState s = rb → s.rip = pc → X86.evalAddr s m bs.length = addr) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 addr .full (rb.readReg64 src)) := by
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_write_uninit (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb) (bsNew := AsmCore.leBytes64 (rb.readReg64 src))
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hWr => ?_)
  have hv := heval s hrb hrip
  subst hrb; subst hrip
  have hWr8 : s.mem.canWrite addr 8 = true := hWr
  have hres : X86.execInstPure (.mov .Q64 (.mem m) (.reg src)) bs.length s =
      EvalResult.pure ((s.setMem (s.mem.writeBytes addr (AsmCore.leBytes64 (s.readReg64 src)))).setRip
        (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, readOperand, writeRmOperand, writeOpSize,
      CpuState.readRegSize, OpSize.bytes]
    rw [hv, hWr8, X86.mem_write64_eq_writeBytes]; rfl
  dsimp only; rw [hres]
  have hlen8 : (AsmCore.leBytes64 (s.readReg64 src)).length ≤ 2 ^ 64 := by
    rw [AtomSep.Pure.leBytes64_length]; omega
  exact ⟨hrun, rfl, rfl, fun a => X86.mem_writeBytes_perm _ _ _ a,
    fun a => X86.mem_writeBytes_anon _ _ _ a,
    X86.mem_writeBytes_in _ _ _ hlen8,
    fun a hout => X86.mem_writeBytes_cells_out _ _ _ hlen8 hout,
    rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cmp_reg64_mem64 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {lhs base : Reg64} {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg lhs) (.mem (baseDispAddr base disp)), bs.length)) :
    let addr := rb.readReg64 base + disp
    let rf := (computeSub .Q64 (rb.readReg64 lhs) v false rb.rflags.df).2
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 addr q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.setRFlags rf) ∗ X86.ptsToU64 addr q v) := by
  intro addr rf
  refine X86.Reaches.mono_post (fun _ => elim_agreeExcept_zero)
    (X86.Reaches.step_mem_read (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := addr) (rb' := rb.setRFlags rf) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hrun hrip hrb hRd hRdBs => ?_)
  subst hrb; subst hrip
  have hRd8 : s.mem.canRead addr 8 = true := hRd
  have hVal : s.mem.read64 addr = v := mem_read64_of_leBytes64_lsd hRdBs
  have hres : X86.execInstPure (.alu .cmp .Q64 (.reg lhs) (.mem (baseDispAddr base disp))) bs.length s =
      EvalResult.pure ((s.setRFlags rf).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
    dsimp only [execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand,
      evalAddr, evalEffectiveOffset, baseDispAddr, readOpSize, CpuState.readRegSize, OpSize.bytes]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    have hRd8' : s.mem.canRead (s.readReg64 base + disp) 8 = true := hRd8
    have hVal' : s.mem.read64 (s.readReg64 base + disp) = v := hVal
    rw [hRd8', hVal']; rfl
  dsimp only; rw [hres]
  exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem argsOs_pc32_mov_rax {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, cfg.prog.externAt? pc = none) :
    X86.Reaches cfg (pl.atomAddr argsOsAtom.id + 0x11#64)
      (X86.codeAt (pl.atomAddr argsOsAtom.id) slice ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) q v)
      (fun pc' => ⌜pc' = pl.atomAddr argsOsAtom.id + 0x18#64⌝ ∗
        X86.codeAt (pl.atomAddr argsOsAtom.id) slice ∗
        X86.regsOwn (rb.writeReg64 .rax v) ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) q v) := by
  let r : RelocSite := { offset := 20, kind := .pc32, target := .atom argsOsArgvAtomId 0, addend := -4 }
  have hr : r ∈ argsOsAtom.relocs := by decide
  have hpc := codeAt_pc32_bytes hreal hr (Or.inl rfl) (argsOs_notTlsPaired r)
    (off := 17) (len := 7) (by decide) (by decide) (by rw [argsOs_bytes_len]; omega) (by decide) (Or.inl rfl)
  rcases hpc with ⟨hwLen, hAddr, hCodeSub⟩
  rcases list_eq_four hwLen with ⟨b0, b1, b2, b3, hW⟩
  rw [hW] at hAddr hCodeSub
  have hPre : (argsOsAtom.bytes.drop 17).take (r.offset - 17) = [0x48#8, 0x8b#8, 0x05#8] := by decide
  have hSuf : (argsOsAtom.bytes.drop (r.offset + 4)).take (17 + 7 - (r.offset + 4)) = [] := by decide
  rw [hPre, hSuf] at hCodeSub
  have hTarget : pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + (↑17 + ↑7 - ↑r.offset)) =
      pl.atomAddr argsOsArgvAtomId := by
    simp [r, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
  change _ = pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + (↑17 + ↑7 - ↑r.offset)) at hAddr
  rw [hTarget] at hAddr
  have hStep := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := pl.atomAddr argsOsAtom.id + 0x11#64)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0x48#8, 0x8b#8, 0x05#8, b0, b1, b2, b3]) (dst := .rax) (rb := rb) (q := q) (v := v)
    (hNoExt _) (by simp) (by simp) (decode_mov_rax_rip32 b0 b1 b2 b3)
  have hPcNext : pl.atomAddr argsOsAtom.id + 0x11#64 + BitVec.ofNat 64 7 =
      pl.atomAddr argsOsAtom.id + 0x18#64 := bv64_add_ofNat _ 17 7
  have hAddr' : pl.atomAddr argsOsAtom.id + 0x11#64 + BitVec.ofNat 64 7 +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr argsOsArgvAtomId := by
    rw [hPcNext]; exact hAddr
  simp only [List.length_cons, List.length_nil] at hStep
  rw [hAddr', hPcNext] at hStep
  have hWith := step_with_code (C := X86.codeAt (pl.atomAddr argsOsAtom.id) slice)
    (by simpa using hCodeSub) hStep
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hWith

private theorem argsOs_pc32_mov_r12 {cfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : X86Regs} {q : Dfrac} {v : BitVec 64}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, cfg.prog.externAt? pc = none) :
    X86.Reaches cfg (pl.atomAddr argsOsAtom.id + 0x2b#64)
      (X86.codeAt (pl.atomAddr argsOsAtom.id) slice ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) q v)
      (fun pc' => ⌜pc' = pl.atomAddr argsOsAtom.id + 0x32#64⌝ ∗
        X86.codeAt (pl.atomAddr argsOsAtom.id) slice ∗
        X86.regsOwn (rb.writeReg64 .r12 v) ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) q v) := by
  let r : RelocSite := { offset := 46, kind := .pc32, target := .atom argsOsArgcAtomId 0, addend := -4 }
  have hr : r ∈ argsOsAtom.relocs := by decide
  have hpc := codeAt_pc32_bytes hreal hr (Or.inl rfl) (argsOs_notTlsPaired r)
    (off := 43) (len := 7) (by decide) (by decide) (by rw [argsOs_bytes_len]; omega) (by decide) (Or.inl rfl)
  rcases hpc with ⟨hwLen, hAddr, hCodeSub⟩
  rcases list_eq_four hwLen with ⟨b0, b1, b2, b3, hW⟩
  rw [hW] at hAddr hCodeSub
  have hPre : (argsOsAtom.bytes.drop 43).take (r.offset - 43) = [0x4c#8, 0x8b#8, 0x25#8] := by decide
  have hSuf : (argsOsAtom.bytes.drop (r.offset + 4)).take (43 + 7 - (r.offset + 4)) = [] := by decide
  rw [hPre, hSuf] at hCodeSub
  have hTarget : pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + (↑43 + ↑7 - ↑r.offset)) =
      pl.atomAddr argsOsArgcAtomId := by
    simp [r, LinkPlacement.codeTargetBase, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]
  change _ = pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + (↑43 + ↑7 - ↑r.offset)) at hAddr
  rw [hTarget] at hAddr
  have hStep := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := pl.atomAddr argsOsAtom.id + 0x2b#64)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0x4c#8, 0x8b#8, 0x25#8, b0, b1, b2, b3]) (dst := .r12) (rb := rb) (q := q) (v := v)
    (hNoExt _) (by simp) (by simp) (decode_mov_r12_rip32 b0 b1 b2 b3)
  have hPcNext : pl.atomAddr argsOsAtom.id + 0x2b#64 + BitVec.ofNat 64 7 =
      pl.atomAddr argsOsAtom.id + 0x32#64 := bv64_add_ofNat _ 43 7
  have hAddr' : pl.atomAddr argsOsAtom.id + 0x2b#64 + BitVec.ofNat 64 7 +
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr argsOsArgcAtomId := by
    rw [hPcNext]; exact hAddr
  simp only [List.length_cons, List.length_nil] at hStep
  rw [hAddr', hPcNext] at hStep
  have hWith := step_with_code (C := X86.codeAt (pl.atomAddr argsOsAtom.id) slice)
    (by simpa using hCodeSub) hStep
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hWith

private theorem argsOs_got_call_step {runCfg : RunCfg} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    {off : Nat} {sym : String} {k : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hk : k < argsOsAtom.relocs.length)
    (hoff : (argsOsAtom.relocs[k]'hk).offset = off + 2)
    (hgot : (argsOsAtom.relocs[k]'hk).kind.isGotPcRel = true)
    (htgt : (argsOsAtom.relocs[k]'hk).target = .sym sym false)
    (hadd : (argsOsAtom.relocs[k]'hk).addend = -4)
    (hbytes : (argsOsAtom.bytes.drop off).take 2 = [0xff#8, 0x15#8])
    (hbound : off + 6 ≤ 531)
    (hGotSlot : ctx ⊢ GotSlotFrozen pl (.sym sym false))
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg (pl.symAddr sym) ctx fnSpec) :
    let base := pl.atomAddr argsOsAtom.id
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg (base + BitVec.ofNat 64 off)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = base + BitVec.ofNat 64 (off + 6)⌝ ∗
        X86.codeAt base slice ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro base rbEntry
  let r := argsOsAtom.relocs[k]'hk
  have hRealBytes : codeAtomRealizesBytes pl base 0 argsOsAtom.bytes slice argsOsAtom.relocs = true := by
    unfold codeAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true, argsOs_relocs_sorted_eq] at hreal
    exact hreal.2
  have hGot6 := codeAtomRealizesBytes_got6 hRealBytes argsOs_relocs_pairwise argsOs_relocs_noTls
    argsOs_relocs_gap2 argsOs_relocs_clearAll2 (fun _ _ _ => Nat.zero_le _)
    (List.getElem_mem hk) hgot (a2 := 0x15#8) (Or.inl rfl)
    (by simpa [r, hoff] using hbytes)
  rcases hGot6 with ⟨s1, s2, s3, s4, s5, s6, hSlice6, hChk⟩
  have hSub6 : X86.codeAt base slice ⊢ X86.codeAt (base + BitVec.ofNat 64 off) [s1, s2, s3, s4, s5, s6] := by
    have hs := codeAt_atom_subslice hreal (off := off) (len := 6) (argsOs_bytes_len ▸ hbound)
    have hEq6 : (slice.drop off).take 6 = [s1, s2, s3, s4, s5, s6] := by
      simpa [r, hoff] using hSlice6
    rwa [hEq6] at hs
  have hCallee' : FnSpecAt runCfg (pl.codeTargetBase r.target) ctx fnSpec := by
    rw [htgt]
    simpa [LinkPlacement.codeTargetBase, LinkPlacement.targetBase, isUndefWeakTarget_nonWeak] using hCallee
  have hGotSlot' : ctx ⊢ GotSlotFrozen pl r.target := by rw [htgt]; exact hGotSlot
  have hDef' : pl.isUndefWeakTarget r.target = false := by rw [htgt]; rfl
  have hCall := step_got_call (runCfg := runCfg) (pl := pl) (base := base) (off := off)
    (r := r) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6)
    (ctx := ctx) (fnSpec := fnSpec) (rb := rb) (cap := cap)
    (hNoExt _) (hNoExt _) hgot hoff hadd hDef' hGotSlot' hNoRsp hAlign hRspGe hDf hCap hCallee' hChk
  have hWith := step_with_code (C := X86.codeAt base slice) hSub6 hCall
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) hWith

/-! ### Separation-Logic, Stack-Frame, Condition, & `SysvPreserved` Helpers -/

private theorem sepRange_append_one (P : Nat → X86.SepProp) (start n : Nat) :
    (sepRange P start n ∗ P (start + n)) ⊢ sepRange P start (n + 1) := by
  induction n generalizing start with
  | zero =>
    simp only [sepRange, Nat.add_zero]
    sep_perm
  | succ k ih =>
    simp only [sepRange]
    have hAdd : start + (k + 1) = (start + 1) + k := by omega
    rw [hAdd]
    refine X86.Entails.trans (by sep_perm :
      ((P start ∗ sepRange P (start + 1) k) ∗ P (start + 1 + k)) ⊢
      (P start ∗ (sepRange P (start + 1) k ∗ P (start + 1 + k)))) ?_
    exact X86.sepConj_mono_right _ (ih (start + 1))

private theorem argvPtrsAt_append_one (argvPtr : BitVec 64) (dq : Dfrac)
    (ps : List (BitVec 64)) (p : BitVec 64) :
    (argvPtrsAt argvPtr dq ps ∗ X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * ps.length)) dq p) ⊢
      argvPtrsAt argvPtr dq (ps ++ [p]) := by
  induction ps generalizing argvPtr with
  | nil =>
    simp only [argvPtrsAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append]
    sep_perm
  | cons q qs ih =>
    simp only [argvPtrsAt, List.length_cons, List.cons_append]
    have hOff : argvPtr + BitVec.ofNat 64 (8 * (qs.length + 1)) =
        (argvPtr + 8#64) + BitVec.ofNat 64 (8 * qs.length) := by
      rw [bv64_add_ofNat]; congr 1; congr 1; omega
    rw [hOff]
    refine X86.Entails.trans (by sep_perm) (X86.sepConj_mono_right _ (ih (argvPtr + 8#64)))

private theorem osStringsAt_append_one (ArgBlock : BitVec 64 → Nat → X86.SepProp)
    (bufPtr : BitVec 64) (xs : List (List (BitVec 8))) (x : List (BitVec 8)) :
    (osStringsAt ArgBlock bufPtr xs ∗
      osStringExactOwn ArgBlock (bufPtr + BitVec.ofNat 64 (24 * xs.length)) x) ⊢
      osStringsAt ArgBlock bufPtr (xs ++ [x]) := by
  induction xs generalizing bufPtr with
  | nil =>
    simp only [osStringsAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, List.nil_append]
    sep_perm
  | cons y ys ih =>
    simp only [osStringsAt, List.length_cons, List.cons_append]
    have hOff : bufPtr + BitVec.ofNat 64 (24 * (ys.length + 1)) =
        (bufPtr + 24#64) + BitVec.ofNat 64 (24 * ys.length) := by
      rw [bv64_add_ofNat]; congr 1; congr 1; omega
    rw [hOff]
    refine X86.Entails.trans (by sep_perm) (X86.sepConj_mono_right _ (ih (bufPtr + 24#64)))

private theorem stackBytes_split8 {rsp : BitVec 64} {cap : Nat} (h8 : 8 ≤ cap) :
    X86.stackBytes rsp cap ⊢
      X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8 :=
  X86.retSlot_push_split h8

private theorem stackBytes_join8 {rsp : BitVec 64} {cap : Nat} (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    (X86.stackBytes (rsp - 8#64) (cap - 8) ∗ X86.ptsToUninit (rsp - 8#64) 8) ⊢
      X86.stackBytes rsp cap := by
  unfold X86.stackBytes
  have h1 : (rsp - 8#64) - BitVec.ofNat 64 (cap - 8) = rsp - BitVec.ofNat 64 cap := by
    have : BitVec.ofNat 64 cap = 8#64 + BitVec.ofNat 64 (cap - 8) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [this]; bv_omega
  have h2 : (rsp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - 8) = rsp - 8#64 := by
    rw [← h1]; bv_omega
  rw [h1, ← h2]
  have hj := uninit_join (a := rsp - BitVec.ofNat 64 cap) (n := cap - 8) (m := 8) (by omega)
  rwa [show cap - 8 + 8 = cap by omega] at hj

private theorem stack_frame_carve_104 {rsp0 : BitVec 64} {cap : Nat} (h104 : 104 ≤ cap) :
    let rbp := rsp0 - 8#64
    X86.stackBytes rsp0 cap ⊢
      X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
      X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x58#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x50#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x48#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x40#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x38#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x30#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x28#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x20#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x18#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x10#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x08#64)) 8 ∗
      X86.ptsToUninit rbp 8 := by
  intro rbp
  have s1 := stackBytes_split8 (rsp := rsp0) (cap := cap) (by omega)
  have s2 := stackBytes_split8 (rsp := rsp0 - 8#64) (cap := cap - 8) (by omega)
  have s3 := stackBytes_split8 (rsp := rsp0 - 16#64) (cap := cap - 16) (by omega)
  have s4 := stackBytes_split8 (rsp := rsp0 - 24#64) (cap := cap - 24) (by omega)
  have s5 := stackBytes_split8 (rsp := rsp0 - 32#64) (cap := cap - 32) (by omega)
  have s6 := stackBytes_split8 (rsp := rsp0 - 40#64) (cap := cap - 40) (by omega)
  have s7 := stackBytes_split8 (rsp := rsp0 - 48#64) (cap := cap - 48) (by omega)
  have s8 := stackBytes_split8 (rsp := rsp0 - 56#64) (cap := cap - 56) (by omega)
  have s9 := stackBytes_split8 (rsp := rsp0 - 64#64) (cap := cap - 64) (by omega)
  have s10 := stackBytes_split8 (rsp := rsp0 - 72#64) (cap := cap - 72) (by omega)
  have s11 := stackBytes_split8 (rsp := rsp0 - 80#64) (cap := cap - 80) (by omega)
  have s12 := stackBytes_split8 (rsp := rsp0 - 88#64) (cap := cap - 88) (by omega)
  have s13 := stackBytes_split8 (rsp := rsp0 - 96#64) (cap := cap - 96) (by omega)
  have hsub : ∀ a b : BitVec 64, (rsp0 - a) - b = rsp0 - (a + b) := fun a b => by bv_omega
  have hrbp : ∀ d : BitVec 64, rbp + (-d) = rsp0 - (d + 8#64) := fun d => by simp only [rbp]; bv_omega
  simp only [hsub, Nat.sub_sub] at s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
  simp only [hrbp]
  refine X86.Entails.trans s1 ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ s2) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s3)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s4))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s5)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s6))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s7)))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s8))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s9)))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s10))))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s11)))))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s12))))))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ s13)))))))))))) ?_
  sep_perm

private theorem stack_frame_reclaim_104 {rsp0 : BitVec 64} {cap : Nat}
    (h104 : 104 ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    let rbp := rsp0 - 8#64
    (X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
      X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x58#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x50#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x48#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x40#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x38#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x30#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x28#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x20#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x18#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x10#64)) 8 ∗
      X86.ptsToUninit (rbp + (-0x08#64)) 8 ∗
      X86.ptsToUninit rbp 8) ⊢
      X86.stackBytes rsp0 cap := by
  intro rbp
  have hsub : ∀ a b : BitVec 64, (rsp0 - a) - b = rsp0 - (a + b) := fun a b => by bv_omega
  have hrbp : ∀ d : BitVec 64, rbp + (-d) = rsp0 - (d + 8#64) := fun d => by simp only [rbp]; bv_omega
  have j13 := stackBytes_join8 (rsp := rsp0 - 96#64) (cap := cap - 96) (by omega) (by omega)
  have j12 := stackBytes_join8 (rsp := rsp0 - 88#64) (cap := cap - 88) (by omega) (by omega)
  have j11 := stackBytes_join8 (rsp := rsp0 - 80#64) (cap := cap - 80) (by omega) (by omega)
  have j10 := stackBytes_join8 (rsp := rsp0 - 72#64) (cap := cap - 72) (by omega) (by omega)
  have j9 := stackBytes_join8 (rsp := rsp0 - 64#64) (cap := cap - 64) (by omega) (by omega)
  have j8 := stackBytes_join8 (rsp := rsp0 - 56#64) (cap := cap - 56) (by omega) (by omega)
  have j7 := stackBytes_join8 (rsp := rsp0 - 48#64) (cap := cap - 48) (by omega) (by omega)
  have j6 := stackBytes_join8 (rsp := rsp0 - 40#64) (cap := cap - 40) (by omega) (by omega)
  have j5 := stackBytes_join8 (rsp := rsp0 - 32#64) (cap := cap - 32) (by omega) (by omega)
  have j4 := stackBytes_join8 (rsp := rsp0 - 24#64) (cap := cap - 24) (by omega) (by omega)
  have j3 := stackBytes_join8 (rsp := rsp0 - 16#64) (cap := cap - 16) (by omega) (by omega)
  have j2 := stackBytes_join8 (rsp := rsp0 - 8#64) (cap := cap - 8) (by omega) (by omega)
  have j1 := stackBytes_join8 (rsp := rsp0) (cap := cap) (by omega) h264
  simp only [hsub, Nat.sub_sub] at j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  simp only [hrbp]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (((((((((((((X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗ X86.ptsToUninit (rsp0 - 104#64) 8) ∗
      X86.ptsToUninit (rsp0 - 96#64) 8) ∗ X86.ptsToUninit (rsp0 - 88#64) 8) ∗
      X86.ptsToUninit (rsp0 - 80#64) 8) ∗ X86.ptsToUninit (rsp0 - 72#64) 8) ∗
      X86.ptsToUninit (rsp0 - 64#64) 8) ∗ X86.ptsToUninit (rsp0 - 56#64) 8) ∗
      X86.ptsToUninit (rsp0 - 48#64) 8) ∗ X86.ptsToUninit (rsp0 - 40#64) 8) ∗
      X86.ptsToUninit (rsp0 - 32#64) 8) ∗ X86.ptsToUninit (rsp0 - 24#64) 8) ∗
      X86.ptsToUninit (rsp0 - 16#64) 8) ∗ X86.ptsToUninit (rsp0 - 8#64) 8)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j13)))))))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j12))))))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j11)))))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j10))))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j9)))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j8))))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j7)))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j6))))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j5)))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j4))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_mono_left _ j3)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_left _ j2) j1

private theorem sysvPreserved_callee_regs {rb rb' : X86Regs}
    (h : SysvPreserved sysv6Cc (rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)) rb') :
    rb'.readReg64 .rbx = rb.readReg64 .rbx ∧
    rb'.readReg64 .rbp = rb.readReg64 .rbp ∧
    rb'.readReg64 .r12 = rb.readReg64 .r12 ∧
    rb'.readReg64 .r13 = rb.readReg64 .r13 ∧
    rb'.readReg64 .r14 = rb.readReg64 .r14 ∧
    rb'.readReg64 .r15 = rb.readReg64 .r15 ∧
    rb'.rflags.df = rb.rflags.df := by
  have h1 := h.2.1
  have h2 := h.2.2
  have hreg : ∀ r : Reg64, X86Loc.gpr r ∈ sysv6Cc.preservedLocs → r ≠ .rsp →
      rb'.readReg64 r = rb.readReg64 r := fun r hmem hne => by
    have heq := h2 (.gpr r) hmem
    simp only [x86LocEnv, readReg64_writeReg64_of_ne _ hne.symm] at heq
    exact eq_of_heq (Val.int.inj heq).2
  exact ⟨hreg .rbx (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide),
    hreg .rbp (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide),
    hreg .r12 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide),
    hreg .r13 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide),
    hreg .r14 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide),
    hreg .r15 (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]) (by decide), h1⟩

private theorem bv64_and_mask64 (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

private theorem zf_test64 {v : BitVec 64} {df : Bool} :
    (X86.computeLogicFlags .Q64 (v &&& v) df).1.zf = (v == 0#64) := by
  simp only [X86.computeLogicFlags, X86.opSizeMask, BitVec.and_self, bv64_and_mask64]

private theorem df_test64 {v : BitVec 64} {df : Bool} :
    (X86.computeLogicFlags .Q64 (v &&& v) df).1.df = df := rfl

private theorem evalCond_e_cmp64 {a b : BitVec 64} {df : Bool} :
    X86.evalCond .e (X86.computeSub .Q64 a b false df).2 = (a == b) := by
  simp only [X86.evalCond, X86.computeSub, X86.opSizeMask, Bool.false_eq_true, ↓reduceIte,
    BitVec.sub_zero, bv64_and_mask64]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := by bv_omega
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem evalCond_ne_cmp64 {a b : BitVec 64} {df : Bool} :
    X86.evalCond .ne (X86.computeSub .Q64 a b false df).2 = !(a == b) := by
  have h : X86.evalCond .ne (X86.computeSub .Q64 a b false df).2 =
      !(X86.evalCond .e (X86.computeSub .Q64 a b false df).2) := rfl
  rw [h, evalCond_e_cmp64]

private theorem evalCond_be_cmp64 {a b : BitVec 64} {df : Bool} (hle : a.toNat ≤ b.toNat) :
    X86.evalCond .be (X86.computeSub .Q64 a b false df).2 = true := by
  simp only [X86.evalCond, X86.computeSub, X86.opSizeMask, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero, BitVec.sub_zero, bv64_and_mask64, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr (by rw [BitVec.eq_of_toNat_eq heq]; simp)

private theorem bv64_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
    exact ht
  · intro h; subst h; rfl

/-! ## 3. Epilogue, Loop Latch, Loop Body, & Inductive Loop -/

/-- Epilogue part 1 (`0x1b1 → 0x54 → 0x6e`): writes the 32-byte `ArgsOs` struct into `sretPtr`
    and sets `rax := sretPtr`. -/
private theorem argsOs_epilogue_write_sret {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs} {rbp sretPtr bufPtr : BitVec 64} {n : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRbp : rb.readReg64 .rbp = rbp)
    (hR12 : rb.readReg64 .r12 = BitVec.ofNat 64 n)
    (hDf : rb.rflags.df = false) :
    let base := pl.atomAddr argsOsAtom.id
    X86.Reaches runCfg (base + 0x1b1#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
        X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
        X86.ptsToUninit sretPtr 32)
      (fun pc' => ⌜pc' = base + 0x6e#64⌝ ∗ X86.codeAt base slice ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
           rb'.readReg64 .rax = sretPtr ∧
           rb'.rflags.df = false⌝ ∗
          X86.regsOwn rb' ∗
          X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
          X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
          X86.ptsToU64 sretPtr .full bufPtr ∗
          X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          X86.ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * n))) := by
  intro base
  have hB1 := argsOs_blk_loaded hreal 0x1b1 20 (by decide) (by omega) argsOs_blk1b1_eq
  have hB2 := argsOs_blk_loaded hreal 0x54 41 (by decide) (by omega) argsOs_blk54_eq
  have hsret : X86.ptsToUninit sretPtr 32 ⊢
      X86.ptsToUninit sretPtr 8 ∗ X86.ptsToUninit (sretPtr + 8#64) 8 ∗
      X86.ptsToUninit (sretPtr + 16#64) 8 ∗ X86.ptsToUninit (sretPtr + 24#64) 8 := by
    have s1 := uninit_split (a := sretPtr) (n := 8) (m := 24) (by omega)
    have s2 := uninit_split (a := sretPtr + 8#64) (n := 8) (m := 16) (by omega)
    have s3 := uninit_split (a := sretPtr + 16#64) (n := 8) (m := 8) (by omega)
    rw [bv64_add_ofNat] at s2 s3
    refine X86.Entails.trans s1 (X86.Entails.trans (X86.sepConj_mono_right _ s2)
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ s3)) (by sep_perm)))
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hsret))))) ?_
  -- 0x1b1: mov rbx, r12
  have hS0 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x1b1#64) (dst := .rbx) (src := .r12)
    (rb := rb) (bs := [0x4c#8, 0x89#8, 0xe3#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hR12] at hS0
  rw [show base + 0x1b1#64 + BitVec.ofNat 64 3 = base + 0x1b4#64 by bv_omega] at hS0
  refine step_bind (codeAt_from_block hB1 (relOff := 0) (len := 3) (by decide) (by decide)) hS0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rbx (BitVec.ofNat 64 n)
  -- 0x1b4: mov rax, [rbp - 0x40]
  have hS1 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x1b4#64) (disp := -0x40#64)
    (dst := .rax) (base := .rbp) (rb := rb1) (q := .full) (v := BitVec.ofNat 64 n)
    (bs := [0x48#8, 0x8b#8, 0x45#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb1, readReg64_writeReg64_of_ne _ (by decide : Reg64.rbx ≠ .rbp), hRbp] at hS1
  rw [show base + 0x1b4#64 + BitVec.ofNat 64 4 = base + 0x1b8#64 by bv_omega] at hS1
  refine step_bind (codeAt_from_block hB1 (relOff := 3) (len := 4) (by decide) (by decide)) hS1 (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rax (BitVec.ofNat 64 n)
  -- 0x1b8: mov rdx, [rbp - 0x38]
  have hS2 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x1b8#64) (disp := -0x38#64)
    (dst := .rdx) (base := .rbp) (rb := rb2) (q := .full) (v := bufPtr)
    (bs := [0x48#8, 0x8b#8, 0x55#8, 0xc8#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb2, rb1, readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rbx ≠ .rbp), hRbp] at hS2
  rw [show base + 0x1b8#64 + BitVec.ofNat 64 4 = base + 0x1bc#64 by bv_omega] at hS2
  refine step_bind (codeAt_from_block hB1 (relOff := 7) (len := 4) (by decide) (by decide)) hS2 (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rdx bufPtr
  -- 0x1bc: mov rdi, [rbp - 0x48]
  have hS3 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x1bc#64) (disp := -0x48#64)
    (dst := .rdi) (base := .rbp) (rb := rb3) (q := .full) (v := sretPtr)
    (bs := [0x48#8, 0x8b#8, 0x7d#8, 0xb8#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb3, rb2, rb1,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rbx ≠ .rbp), hRbp] at hS3
  rw [show base + 0x1bc#64 + BitVec.ofNat 64 4 = base + 0x1c0#64 by bv_omega] at hS3
  refine step_bind (codeAt_from_block hB1 (relOff := 11) (len := 4) (by decide) (by decide)) hS3 (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rdi sretPtr
  -- 0x1c0: jmp 0x54 (-0x171)
  have hS4 := step_jmp_rel (cfg := runCfg) (pc := base + 0x1c0#64) (disp := (-0x171#64))
    (rb := rb4) (bs := [0xe9#8, 0x8f#8, 0xfe#8, 0xff#8, 0xff#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS4
  rw [show base + 0x1c0#64 + BitVec.ofNat 64 5 + (-0x171#64) = base + 0x54#64 by bv_omega] at hS4
  refine step_bind (codeAt_from_block hB1 (relOff := 15) (len := 5) (by decide) (by decide)) hS4 (by sep_perm) ?_
  -- 0x54: lea rcx, [rbx + rbx*2]
  have hS5 := step_lea_mem64 (cfg := runCfg) (pc := base + 0x54#64)
    (m := { base := some .rbx, index := some (.rbx, .s2), disp := 0#64 })
    (dst := .rcx) (rb := rb4) (v := BitVec.ofNat 64 (3 * n))
    (bs := [0x48#8, 0x8d#8, 0x0c#8, 0x5b#8]) (hNoExt _) (by decide) (by decide) (by decide)
    (fun s hrb _ => by
      have hrbx : s.readReg64 .rbx = BitVec.ofNat 64 n := by
        change (X86Regs.ofState s).readReg64 .rbx = _; rw [hrb]
        simp [rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
      simp only [evalEffectiveOffset, Scale.shift, Bool.false_eq_true, ↓reduceIte,
        BitVec.add_zero, hrbx, BitVec.ofNat_mul]; bv_omega)
  simp only [List.length] at hS5
  rw [show base + 0x54#64 + BitVec.ofNat 64 4 = base + 0x58#64 by bv_omega] at hS5
  refine step_bind (codeAt_from_block hB2 (relOff := 0) (len := 4) (by decide) (by decide)) hS5 (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rcx (BitVec.ofNat 64 (3 * n))
  -- 0x58: lea rcx, [rdx + rcx*8]
  have hS6 := step_lea_mem64 (cfg := runCfg) (pc := base + 0x58#64)
    (m := { base := some .rdx, index := some (.rcx, .s8), disp := 0#64 })
    (dst := .rcx) (rb := rb5) (v := bufPtr + BitVec.ofNat 64 (24 * n))
    (bs := [0x48#8, 0x8d#8, 0x0c#8, 0xca#8]) (hNoExt _) (by decide) (by decide) (by decide)
    (fun s hrb _ => by
      have hrdx : s.readReg64 .rdx = bufPtr := by
        change (X86Regs.ofState s).readReg64 .rdx = _; rw [hrb]
        simp [rb5, rb4, rb3, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
      have hrcx : s.readReg64 .rcx = BitVec.ofNat 64 (3 * n) := by
        change (X86Regs.ofState s).readReg64 .rcx = _; rw [hrb]
        simp [rb5, readReg64_writeReg64_self]
      simp only [evalEffectiveOffset, Scale.shift, Bool.false_eq_true, ↓reduceIte,
        BitVec.add_zero, hrdx, hrcx, BitVec.ofNat_mul]; bv_omega)
  simp only [List.length] at hS6
  rw [show base + 0x58#64 + BitVec.ofNat 64 4 = base + 0x5c#64 by bv_omega] at hS6
  refine step_bind (codeAt_from_block hB2 (relOff := 4) (len := 4) (by decide) (by decide)) hS6 (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rcx (bufPtr + BitVec.ofNat 64 (24 * n))
  have hrb6_rdi : rb6.readReg64 .rdi = sretPtr := by
    simp [rb6, rb5, rb4, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hrb6_rdx : rb6.readReg64 .rdx = bufPtr := by
    simp [rb6, rb5, rb4, rb3, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hrb6_rax : rb6.readReg64 .rax = BitVec.ofNat 64 n := by
    simp [rb6, rb5, rb4, rb3, rb2, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hrb6_rcx : rb6.readReg64 .rcx = bufPtr + BitVec.ofNat 64 (24 * n) := by
    simp [rb6, readReg64_writeReg64_self]
  -- 0x5c..0x6b: write 4 qwords to sretPtr and mov rax, rdi
  have hS7 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x5c#64) (disp := 0#64)
    (base := .rdi) (src := .rdx) (rb := rb6) (bs := [0x48#8, 0x89#8, 0x17#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb6_rdi, hrb6_rdx, BitVec.add_zero] at hS7
  rw [show base + 0x5c#64 + BitVec.ofNat 64 3 = base + 0x5f#64 by bv_omega] at hS7
  refine step_bind (codeAt_from_block hB2 (relOff := 8) (len := 3) (by decide) (by decide)) hS7 (by sep_perm) ?_
  have hS8 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x5f#64) (disp := 8#64)
    (base := .rdi) (src := .rdx) (rb := rb6) (bs := [0x48#8, 0x89#8, 0x57#8, 0x08#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb6_rdi, hrb6_rdx] at hS8
  rw [show base + 0x5f#64 + BitVec.ofNat 64 4 = base + 0x63#64 by bv_omega] at hS8
  refine step_bind (codeAt_from_block hB2 (relOff := 11) (len := 4) (by decide) (by decide)) hS8 (by sep_perm) ?_
  have hS9 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x63#64) (disp := 16#64)
    (base := .rdi) (src := .rax) (rb := rb6) (bs := [0x48#8, 0x89#8, 0x47#8, 0x10#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb6_rdi, hrb6_rax] at hS9
  rw [show base + 0x63#64 + BitVec.ofNat 64 4 = base + 0x67#64 by bv_omega] at hS9
  refine step_bind (codeAt_from_block hB2 (relOff := 15) (len := 4) (by decide) (by decide)) hS9 (by sep_perm) ?_
  have hS10 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x67#64) (disp := 24#64)
    (base := .rdi) (src := .rcx) (rb := rb6) (bs := [0x48#8, 0x89#8, 0x4f#8, 0x18#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb6_rdi, hrb6_rcx] at hS10
  rw [show base + 0x67#64 + BitVec.ofNat 64 4 = base + 0x6b#64 by bv_omega] at hS10
  refine step_bind (codeAt_from_block hB2 (relOff := 19) (len := 4) (by decide) (by decide)) hS10 (by sep_perm) ?_
  have hS11 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x6b#64) (dst := .rax) (src := .rdi)
    (rb := rb6) (bs := [0x48#8, 0x89#8, 0xf8#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb6_rdi] at hS11
  rw [show base + 0x6b#64 + BitVec.ofNat 64 3 = base + 0x6e#64 by bv_omega] at hS11
  have hWith := step_with_code (C := X86.codeAt base slice)
    (codeAt_from_block hB2 (relOff := 23) (len := 3) (by decide) (by decide)) hS11
  let rb7 := rb6.writeReg64 .rax sretPtr
  have hInv : rb7.readReg64 .rsp = rb.readReg64 .rsp ∧
      rb7.readReg64 .rax = sretPtr ∧ rb7.rflags.df = false := by
    refine ⟨?_, ?_, ?_⟩
    · simp [rb7, rb6, rb5, rb4, rb3, rb2, rb1, readReg64_writeReg64_of_ne]
    · simp [rb7, readReg64_writeReg64_self]
    · exact hDf
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame
    (X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
     X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
     X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
     X86.ptsToU64 sretPtr .full bufPtr ∗
     X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
     X86.ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
     X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * n))) hWith)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜pc' = base + 0x6e#64⌝ ∗ X86.codeAt base slice ∗ (X86.regsOwn rb7 ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb7)
  exact X86.pure_sepConj_intro_left hInv (by sep_perm)

/-- Epilogue part 2a-1 (`0x6e → 0x77`): adjusts `rsp` and pops `rbx`, `r12`, `r13`. -/
private theorem argsOs_epilogue_pops_lo {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 rb : X86Regs} {sretPtr : BitVec 64}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 104#64)
    (hRax : rb.readReg64 .rax = sretPtr)
    (hDf : rb.rflags.df = false) :
    let base := pl.atomAddr argsOsAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    X86.Reaches runCfg (base + 0x6e#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13))
      (fun pc' => ⌜pc' = base + 0x77#64⌝ ∗ X86.codeAt base slice ∗
        ∃ₛ rb4 : X86Regs,
          ⌜rb4.readReg64 .rsp = rbp + (-0x10#64) ∧ rb4.readReg64 .rax = sretPtr ∧
           rb4.rflags.df = false ∧
           rb4.readReg64 .rbx = rb0.readReg64 .rbx ∧
           rb4.readReg64 .r12 = rb0.readReg64 .r12 ∧
           rb4.readReg64 .r13 = rb0.readReg64 .r13⌝ ∗
          X86.regsOwn rb4 ∗
          X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13)) := by
  intro base rsp0 rbp
  have hB2 := argsOs_blk_loaded hreal 0x54 41 (by decide) (by omega) argsOs_blk54_eq
  have hS0 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x6e#64) (imm := 0x38#64)
    (r := .rsp) (rb := rb) (bs := [0x48#8, 0x83#8, 0xc4#8, 0x38#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hS0
  simp only [List.length, hRsp] at hS0
  rw [show (rsp0 - 104#64) + 0x38#64 = rbp + (-0x28#64) by
      simp only [rbp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    show base + 0x6e#64 + BitVec.ofNat 64 4 = base + 0x72#64 by rw [BitVec.add_assoc]; rfl] at hS0
  refine step_bind (codeAt_from_block hB2 (relOff := 26) (len := 4) (by decide) (by decide)) hS0 (by sep_perm) ?_
  have hFl1Df : (computeAdd .Q64 (rsp0 - 104#64) 0x38#64 false rb.rflags.df).2.df = false := by
    rw [df_computeAdd]; exact hDf
  generalize (computeAdd .Q64 (rsp0 - 104#64) 0x38#64 false rb.rflags.df).2 = fl1 at hFl1Df ⊢
  let rb1 := (rb.writeReg64 .rsp (rbp + (-0x28#64))).setRFlags fl1
  have hS1 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x72#64) (dst := .rbx) (rb := rb1)
    (q := .full) (v := rb0.readReg64 .rbx) (bs := [0x5b#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hS1; simp only [List.length] at hS1
  rw [show rb1.readReg64 .rsp = rbp + (-0x28#64) by
        dsimp only [rb1]; rw [readReg64_setRFlags, readReg64_writeReg64_self],
    show rbp + (-0x28#64) + 8#64 = rbp + (-0x20#64) by rw [BitVec.add_assoc]; rfl,
    show base + 0x72#64 + BitVec.ofNat 64 1 = base + 0x73#64 by rw [BitVec.add_assoc]; rfl] at hS1
  refine step_bind (codeAt_from_block hB2 (relOff := 30) (len := 1) (by decide) (by decide)) hS1 (by sep_perm) ?_
  let rb2 := (rb1.writeReg64 .rsp (rbp + (-0x20#64))).writeReg64 .rbx (rb0.readReg64 .rbx)
  have hS2 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x73#64) (dst := .r12) (rb := rb2)
    (q := .full) (v := rb0.readReg64 .r12) (bs := [0x41#8, 0x5c#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hS2; simp only [List.length] at hS2
  rw [show rb2.readReg64 .rsp = rbp + (-0x20#64) by
        dsimp only [rb2]
        rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbx ≠ .rsp), readReg64_writeReg64_self],
    show rbp + (-0x20#64) + 8#64 = rbp + (-0x18#64) by rw [BitVec.add_assoc]; rfl,
    show base + 0x73#64 + BitVec.ofNat 64 2 = base + 0x75#64 by rw [BitVec.add_assoc]; rfl] at hS2
  refine step_bind (codeAt_from_block hB2 (relOff := 31) (len := 2) (by decide) (by decide)) hS2 (by sep_perm) ?_
  let rb3 := (rb2.writeReg64 .rsp (rbp + (-0x18#64))).writeReg64 .r12 (rb0.readReg64 .r12)
  have hS3 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x75#64) (dst := .r13) (rb := rb3)
    (q := .full) (v := rb0.readReg64 .r13) (bs := [0x41#8, 0x5d#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hS3; simp only [List.length] at hS3
  rw [show rb3.readReg64 .rsp = rbp + (-0x18#64) by
        dsimp only [rb3]
        rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r12 ≠ .rsp), readReg64_writeReg64_self],
    show rbp + (-0x18#64) + 8#64 = rbp + (-0x10#64) by rw [BitVec.add_assoc]; rfl,
    show base + 0x75#64 + BitVec.ofNat 64 2 = base + 0x77#64 by rw [BitVec.add_assoc]; rfl] at hS3
  have hWith := step_with_code (C := X86.codeAt base slice)
    (codeAt_from_block hB2 (relOff := 33) (len := 2) (by decide) (by decide)) hS3
  let rb4 := (rb3.writeReg64 .rsp (rbp + (-0x10#64))).writeReg64 .r13 (rb0.readReg64 .r13)
  have hInv : rb4.readReg64 .rsp = rbp + (-0x10#64) ∧ rb4.readReg64 .rax = sretPtr ∧
      rb4.rflags.df = false ∧
      rb4.readReg64 .rbx = rb0.readReg64 .rbx ∧
      rb4.readReg64 .r12 = rb0.readReg64 .r12 ∧
      rb4.readReg64 .r13 = rb0.readReg64 .r13 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [rb4]
      rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .rsp), readReg64_writeReg64_self]
    · rw [show rb4.readReg64 .rax = rb3.readReg64 .rax by
            dsimp only [rb4]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .rax),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rax)]]
      rw [show rb3.readReg64 .rax = rb2.readReg64 .rax by
            dsimp only [rb3]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r12 ≠ .rax),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rax)]]
      rw [show rb2.readReg64 .rax = rb1.readReg64 .rax by
            dsimp only [rb2]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbx ≠ .rax),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rax)]]
      dsimp only [rb1]
      rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rax)]
      exact hRax
    · rw [show rb4.rflags = rb3.rflags by dsimp only [rb4]; rw [rflags_writeReg64, rflags_writeReg64]]
      rw [show rb3.rflags = rb2.rflags by dsimp only [rb3]; rw [rflags_writeReg64, rflags_writeReg64]]
      rw [show rb2.rflags = rb1.rflags by dsimp only [rb2]; rw [rflags_writeReg64, rflags_writeReg64]]
      dsimp only [rb1]
      rw [rflags_setRFlags]
      exact hFl1Df
    · rw [show rb4.readReg64 .rbx = rb3.readReg64 .rbx by
            dsimp only [rb4]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .rbx),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)]]
      rw [show rb3.readReg64 .rbx = rb2.readReg64 .rbx by
            dsimp only [rb3]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r12 ≠ .rbx),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)]]
      dsimp only [rb2]; rw [readReg64_writeReg64_self]
    · rw [show rb4.readReg64 .r12 = rb3.readReg64 .r12 by
            dsimp only [rb4]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .r12),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r12)]]
      dsimp only [rb3]; rw [readReg64_writeReg64_self]
    · dsimp only [rb4]; rw [readReg64_writeReg64_self]
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame
    (X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
     X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12)) hWith)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜pc' = base + 0x77#64⌝ ∗ X86.codeAt base slice ∗ (X86.regsOwn rb4 ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb4)
  exact X86.pure_sepConj_intro_left hInv (by sep_perm)

/-- Epilogue part 2a-2 (`0x77 → 0x7c`): pops `r14`, `r15`, `rbp`. -/
private theorem argsOs_epilogue_pops_hi {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 rb4 : X86Regs} {sretPtr : BitVec 64}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (h4Rsp : rb4.readReg64 .rsp = (rb0.readReg64 .rsp - 8#64) + (-0x10#64))
    (h4Rax : rb4.readReg64 .rax = sretPtr)
    (h4Df : rb4.rflags.df = false)
    (h4Rbx : rb4.readReg64 .rbx = rb0.readReg64 .rbx)
    (h4R12 : rb4.readReg64 .r12 = rb0.readReg64 .r12)
    (h4R13 : rb4.readReg64 .r13 = rb0.readReg64 .r13) :
    let base := pl.atomAddr argsOsAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    X86.Reaches runCfg (base + 0x77#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb4 ∗
        X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 rbp .full (rb0.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 0x7c#64⌝ ∗ X86.codeAt base slice ∗
        ∃ₛ rb7 : X86Regs,
          ⌜rb7.readReg64 .rsp = rsp0 ∧ rb7.readReg64 .rax = sretPtr ∧
           rb7.rflags.df = false ∧
           rb7.readReg64 .rbx = rb0.readReg64 .rbx ∧
           rb7.readReg64 .rbp = rb0.readReg64 .rbp ∧
           rb7.readReg64 .r12 = rb0.readReg64 .r12 ∧
           rb7.readReg64 .r13 = rb0.readReg64 .r13 ∧
           rb7.readReg64 .r14 = rb0.readReg64 .r14 ∧
           rb7.readReg64 .r15 = rb0.readReg64 .r15⌝ ∗
          X86.regsOwn rb7 ∗
          X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 rbp .full (rb0.readReg64 .rbp)) := by
  intro base rsp0 rbp
  have hB2 := argsOs_blk_loaded hreal 0x54 41 (by decide) (by omega) argsOs_blk54_eq
  have hS4 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x77#64) (dst := .r14) (rb := rb4)
    (q := .full) (v := rb0.readReg64 .r14) (bs := [0x41#8, 0x5e#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hS4; simp only [List.length] at hS4
  rw [show rb4.readReg64 .rsp = rbp + (-0x10#64) from h4Rsp,
    show rbp + (-0x10#64) + 8#64 = rbp + (-0x08#64) by rw [BitVec.add_assoc]; rfl,
    show base + 0x77#64 + BitVec.ofNat 64 2 = base + 0x79#64 by rw [BitVec.add_assoc]; rfl] at hS4
  refine step_bind (codeAt_from_block hB2 (relOff := 35) (len := 2) (by decide) (by decide)) hS4 (by sep_perm) ?_
  let rb5 := (rb4.writeReg64 .rsp (rbp + (-0x08#64))).writeReg64 .r14 (rb0.readReg64 .r14)
  have hS5 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x79#64) (dst := .r15) (rb := rb5)
    (q := .full) (v := rb0.readReg64 .r15) (bs := [0x41#8, 0x5f#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hS5; simp only [List.length] at hS5
  rw [show rb5.readReg64 .rsp = rbp + (-0x08#64) by
      simp [rb5, readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .rsp), readReg64_writeReg64_self],
    show rbp + (-0x08#64) + 8#64 = rbp by rw [BitVec.add_assoc]; simp,
    show base + 0x79#64 + BitVec.ofNat 64 2 = base + 0x7b#64 by rw [BitVec.add_assoc]; rfl] at hS5
  refine step_bind (codeAt_from_block hB2 (relOff := 37) (len := 2) (by decide) (by decide)) hS5 (by sep_perm) ?_
  let rb6 := (rb5.writeReg64 .rsp rbp).writeReg64 .r15 (rb0.readReg64 .r15)
  have hS6 := step_pop_reg64 (cfg := runCfg) (pc := base + 0x7b#64) (dst := .rbp) (rb := rb6)
    (q := .full) (v := rb0.readReg64 .rbp) (bs := [0x5d#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hS6; simp only [List.length] at hS6
  rw [show rb6.readReg64 .rsp = rbp by
      simp [rb6, readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rsp), readReg64_writeReg64_self],
    show rbp + 8#64 = rsp0 by simp only [rbp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; simp,
    show base + 0x7b#64 + BitVec.ofNat 64 1 = base + 0x7c#64 by rw [BitVec.add_assoc]; rfl] at hS6
  have hWith := step_with_code (C := X86.codeAt base slice)
    (codeAt_from_block hB2 (relOff := 39) (len := 1) (by decide) (by decide)) hS6
  let rb7 := (rb6.writeReg64 .rsp rsp0).writeReg64 .rbp (rb0.readReg64 .rbp)
  have hInv : rb7.readReg64 .rsp = rsp0 ∧ rb7.readReg64 .rax = sretPtr ∧
      rb7.rflags.df = false ∧
      rb7.readReg64 .rbx = rb0.readReg64 .rbx ∧
      rb7.readReg64 .rbp = rb0.readReg64 .rbp ∧
      rb7.readReg64 .r12 = rb0.readReg64 .r12 ∧
      rb7.readReg64 .r13 = rb0.readReg64 .r13 ∧
      rb7.readReg64 .r14 = rb0.readReg64 .r14 ∧
      rb7.readReg64 .r15 = rb0.readReg64 .r15 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [rb7]
      rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .rsp), readReg64_writeReg64_self]
    · rw [show rb7.readReg64 .rax = rb6.readReg64 .rax by
            dsimp only [rb7]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .rax),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rax)]]
      rw [show rb6.readReg64 .rax = rb5.readReg64 .rax by
            dsimp only [rb6]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rax),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rax)]]
      rw [show rb5.readReg64 .rax = rb4.readReg64 .rax by
            dsimp only [rb5]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .rax),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rax)]]
      exact h4Rax
    · rw [show rb7.rflags = rb6.rflags by dsimp only [rb7]; rw [rflags_writeReg64, rflags_writeReg64]]
      rw [show rb6.rflags = rb5.rflags by dsimp only [rb6]; rw [rflags_writeReg64, rflags_writeReg64]]
      rw [show rb5.rflags = rb4.rflags by dsimp only [rb5]; rw [rflags_writeReg64, rflags_writeReg64]]
      exact h4Df
    · rw [show rb7.readReg64 .rbx = rb6.readReg64 .rbx by
            dsimp only [rb7]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .rbx),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)]]
      rw [show rb6.readReg64 .rbx = rb5.readReg64 .rbx by
            dsimp only [rb6]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .rbx),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)]]
      rw [show rb5.readReg64 .rbx = rb4.readReg64 .rbx by
            dsimp only [rb5]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .rbx),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)]]
      exact h4Rbx
    · dsimp only [rb7]; rw [readReg64_writeReg64_self]
    · rw [show rb7.readReg64 .r12 = rb6.readReg64 .r12 by
            dsimp only [rb7]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .r12),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r12)]]
      rw [show rb6.readReg64 .r12 = rb5.readReg64 .r12 by
            dsimp only [rb6]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .r12),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r12)]]
      rw [show rb5.readReg64 .r12 = rb4.readReg64 .r12 by
            dsimp only [rb5]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .r12),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r12)]]
      exact h4R12
    · rw [show rb7.readReg64 .r13 = rb6.readReg64 .r13 by
            dsimp only [rb7]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .r13),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r13)]]
      rw [show rb6.readReg64 .r13 = rb5.readReg64 .r13 by
            dsimp only [rb6]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .r13),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r13)]]
      rw [show rb5.readReg64 .r13 = rb4.readReg64 .r13 by
            dsimp only [rb5]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .r13),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r13)]]
      exact h4R13
    · rw [show rb7.readReg64 .r14 = rb6.readReg64 .r14 by
            dsimp only [rb7]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .r14),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r14)]]
      rw [show rb6.readReg64 .r14 = rb5.readReg64 .r14 by
            dsimp only [rb6]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.r15 ≠ .r14),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r14)]]
      dsimp only [rb5]; rw [readReg64_writeReg64_self]
    · rw [show rb7.readReg64 .r15 = rb6.readReg64 .r15 by
            dsimp only [rb7]
            rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .r15),
                readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r15)]]
      dsimp only [rb6]; rw [readReg64_writeReg64_self]
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame
    (X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
     X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15)) hWith)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜pc' = base + 0x7c#64⌝ ∗ X86.codeAt base slice ∗ (X86.regsOwn rb7 ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb7)
  exact X86.pure_sepConj_intro_left hInv (by sep_perm)

/-- Epilogue part 2a (`0x6e → 0x7c`): adjusts `rsp` and restores all 6 callee-saved registers. -/
private theorem argsOs_epilogue_pops {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 rb : X86Regs} {sretPtr : BitVec 64}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 104#64)
    (hRax : rb.readReg64 .rax = sretPtr)
    (hDf : rb.rflags.df = false) :
    let base := pl.atomAddr argsOsAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    X86.Reaches runCfg (base + 0x6e#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 rbp .full (rb0.readReg64 .rbp))
      (fun pc' => ⌜pc' = base + 0x7c#64⌝ ∗ X86.codeAt base slice ∗
        ∃ₛ rb7 : X86Regs,
          ⌜rb7.readReg64 .rsp = rsp0 ∧ rb7.readReg64 .rax = sretPtr ∧
           rb7.rflags.df = false ∧
           rb7.readReg64 .rbx = rb0.readReg64 .rbx ∧
           rb7.readReg64 .rbp = rb0.readReg64 .rbp ∧
           rb7.readReg64 .r12 = rb0.readReg64 .r12 ∧
           rb7.readReg64 .r13 = rb0.readReg64 .r13 ∧
           rb7.readReg64 .r14 = rb0.readReg64 .r14 ∧
           rb7.readReg64 .r15 = rb0.readReg64 .r15⌝ ∗
          X86.regsOwn rb7 ∗
          X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 rbp .full (rb0.readReg64 .rbp)) := by
  intro base rsp0 rbp
  have hLo := argsOs_epilogue_pops_lo (rb0 := rb0) (sretPtr := sretPtr) hreal hNoExt hRsp hRax hDf
  refine reaches_bind_exists_pure hLo (by sep_perm) fun rb4 ⟨h4Rsp, h4Rax, h4Df, h4Rbx, h4R12, h4R13⟩ => ?_
  have hHi := argsOs_epilogue_pops_hi (rb0 := rb0) (sretPtr := sretPtr)
    hreal hNoExt h4Rsp h4Rax h4Df h4Rbx h4R12 h4R13
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame _ hHi)
  conv => lhs; simp only [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun rb7 => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜pc' = base + 0x7c#64⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hPc => ?_
  refine X86.pure_sepConj_intro_left hPc ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.codeAt base slice ∗ _)) ?_
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb7)
  sep_perm

/-- Epilogue part 2b (`0x6e → 0x7c ret`): pops callee-saved regs, reclaims the 104-byte frame,
    and executes `ret`, returning `sretPtr` in `rax`. -/
private theorem argsOs_epilogue_pop_ret {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 rb : X86Regs} {retAddr sretPtr bufPtr argvPtr : BitVec 64}
    {cap n : Nat} {PostRest : X86.SepProp}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCap104 : 104 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hDf0 : rb0.rflags.df = false)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 104#64)
    (hRax : rb.readReg64 .rax = sretPtr)
    (hDf : rb.rflags.df = false) :
    let base := pl.atomAddr argsOsAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    X86.Reaches runCfg (base + 0x6e#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.retSlot rsp0 retAddr ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
        X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
        X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
        X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
        X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 rbp .full (rb0.readReg64 .rbp) ∗
        PostRest)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
        ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 sretPtr]⌝ ∗ PostRest) := by
  intro base rsp0 rbp
  have hB2 := argsOs_blk_loaded hreal 0x54 41 (by decide) (by omega) argsOs_blk54_eq
  have hPops := argsOs_epilogue_pops (rb0 := rb0) (sretPtr := sretPtr) hreal hNoExt hRsp hRax hDf
  refine reaches_bind_exists_pure hPops (by sep_perm) fun rb7 ⟨h7Rsp, h7Rax, h7Df, h7Rbx, h7Rbp, h7R12, h7R13, h7R14, h7R15⟩ => ?_
  have hReclaimBupd :
      (X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
        X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
        X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
        X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
        X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 rbp .full (rb0.readReg64 .rbp)) ⊢ |==> X86.stackBytes rsp0 cap := by
    refine X86.Entails.trans ?_ (X86.bupd_mono (stack_frame_reclaim_104 hCap104 hCap264))
    exact bupd_sepConj_lsd (X86.bupd_intro _) (bupd_sepConj_lsd (X86.bupd_intro _)
      (bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (bupd_sepConj_lsd (ptsToU64_to_uninit _ _)
      (bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (bupd_sepConj_lsd (ptsToU64_to_uninit _ _)
      (bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (bupd_sepConj_lsd (ptsToU64_to_uninit _ _)
      (bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (bupd_sepConj_lsd (ptsToU64_to_uninit _ _)
      (bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (bupd_sepConj_lsd (ptsToU64_to_uninit _ _)
      (bupd_sepConj_lsd (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)))))))))))))
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    ((X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
      X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
      X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
      X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
      X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
      X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
      X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
      X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 n) ∗
      X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
      X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
      X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13) ∗
      X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
      X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
      X86.ptsToU64 rbp .full (rb0.readReg64 .rbp)) ∗
      (X86.codeAt base slice ∗ X86.regsOwn rb7 ∗ X86.retSlot rsp0 retAddr ∗ PostRest))) ?_
  refine bupd_step hReclaimBupd ?_
  -- 0x7c: ret
  have hRet := step_ret (cfg := runCfg) (pc := base + 0x7c#64) (retAddr := retAddr)
    (rb := rb7) (q := .full) (hNoExt _)
  rw [h7Rsp] at hRet
  have hRetWith := step_with_code (C := X86.codeAt base slice)
    (codeAt_from_block hB2 (relOff := 40) (len := 1) (by decide) (by decide)) hRet
  refine X86.Reaches.conseq (by unfold X86.retSlot; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame (X86.stackBytes rsp0 cap ∗ PostRest) hRetWith)
  let rbFin := rb7.writeReg64 .rsp (rsp0 + 8#64)
  have hPres : SysvPreserved sysv6Cc rb0 rbFin := by
    refine sysvPreserved_of_same_calleeSaved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [rbFin, rsp0, readReg64_writeReg64_self]
    · simp [rbFin, rflags_writeReg64, h7Df, hDf0]
    · simp [rbFin, readReg64_writeReg64_of_ne, h7Rbx]
    · simp [rbFin, readReg64_writeReg64_of_ne, h7Rbp]
    · simp [rbFin, readReg64_writeReg64_of_ne, h7R12]
    · simp [rbFin, readReg64_writeReg64_of_ne, h7R13]
    · simp [rbFin, readReg64_writeReg64_of_ne, h7R14]
    · simp [rbFin, readReg64_writeReg64_of_ne, h7R15]
  have hRetEq : readCallConvRets sysv6Cc rbFin = [.int .w64 sretPtr] := by
    rw [readCallConvRets_sysv6]
    simp [rbFin, readReg64_writeReg64_of_ne, h7Rax]
  refine finish_fnSpec_post (rb := rb0) (rb' := rbFin) (pc' := pc') (retAddr := retAddr)
    (cap := cap) (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 sretPtr]⌝ ∗ PostRest)
    (Drop := X86.codeAt base slice) hPres ?_
  refine X86.Entails.trans (by unfold X86.retSlot; sep_perm : _ ⊢
    ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rbFin ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗ PostRest) ∗
      X86.codeAt base slice)) ?_
  refine X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))))
  exact X86.pure_sepConj_intro_left hRetEq (X86.Entails.refl _)

/-- Combined epilogue (`0x1b1 → 0x54 → 0x7c ret`). -/
private theorem argsOs_epilogue_reaches {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 rb : X86Regs} {retAddr sretPtr bufPtr argvPtr : BitVec 64}
    {cap n : Nat} {Rest PostRest : X86.SepProp}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCap104 : 104 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hDf0 : rb0.rflags.df = false)
    (hRbp : rb.readReg64 .rbp = rb0.readReg64 .rsp - 8#64)
    (hRsp : rb.readReg64 .rsp = rb0.readReg64 .rsp - 104#64)
    (hR12 : rb.readReg64 .r12 = BitVec.ofNat 64 n)
    (hDf : rb.rflags.df = false)
    (hPost : (X86.ptsToU64 sretPtr .full bufPtr ∗
      X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      X86.ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
      X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * n)) ∗
      Rest) ⊢ PostRest) :
    let base := pl.atomAddr argsOsAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    X86.Reaches runCfg (base + 0x1b1#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.retSlot rsp0 retAddr ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
        X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
        X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
        X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
        X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
        X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
        X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13) ∗
        X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
        X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
        X86.ptsToU64 rbp .full (rb0.readReg64 .rbp) ∗
        X86.ptsToUninit sretPtr 32 ∗
        Rest)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
        X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
        ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 sretPtr]⌝ ∗ PostRest) := by
  intro base rsp0 rbp
  have h1 := argsOs_epilogue_write_sret (bufPtr := bufPtr) (sretPtr := sretPtr)
    hreal hNoExt hRbp hR12 hDf
  refine reaches_bind_exists_pure h1 (by sep_perm) fun rb' ⟨hRsp', hRax', hDf'⟩ => ?_
  rw [hRsp] at hRsp'
  refine X86.Reaches.mono_pre ?_
    (argsOs_epilogue_pop_ret (bufPtr := bufPtr) (argvPtr := argvPtr) (n := n)
      hreal hNoExt hCap104 hCap264 hDf0 hRsp' hRax' hDf' (PostRest := PostRest))
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((X86.ptsToU64 sretPtr .full bufPtr ∗ X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      X86.ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
      X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * n)) ∗ Rest) ∗ _)) ?_
  exact X86.Entails.trans (X86.sepConj_mono_left _ hPost) (by sep_perm)

/-- Loop latch (`0xf0 .. 0x115`). -/
private theorem argsOs_latch_reaches {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs} {rbp bufPtr dstPtr : BitVec 64}
    {i n argLen : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hiLt : i < n) (hnLt : 24 * n < 2 ^ 62)
    (hRbp : rb.readReg64 .rbp = rbp)
    (hRdx : rb.readReg64 .rdx = bufPtr)
    (hRbx : rb.readReg64 .rbx = BitVec.ofNat 64 i)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i))
    (hR12 : rb.readReg64 .r12 = BitVec.ofNat 64 argLen)
    (hR13 : rb.readReg64 .r13 = dstPtr)
    (hDf : rb.rflags.df = false) :
    let base := pl.atomAddr argsOsAtom.id
    let slot := bufPtr + BitVec.ofNat 64 (24 * i)
    let nextPc := if i + 1 = n then base + 0x1b1#64 else base + 0x116#64
    X86.Reaches runCfg (base + 0xf0#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToUninit slot 24 ∗
        X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 i) ∗
        X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n))
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        X86.codeAt base slice ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rbp = rbp ∧
           rb'.readReg64 .rsp = rb.readReg64 .rsp ∧
           rb'.readReg64 .rdx = bufPtr ∧
           rb'.readReg64 .rbx = BitVec.ofNat 64 (i + 1) ∧
           rb'.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * (i + 1)) ∧
           rb'.readReg64 .r12 = BitVec.ofNat 64 n ∧
           rb'.rflags.df = false⌝ ∗
          X86.regsOwn rb' ∗
          X86.ptsToU64 slot .full (BitVec.ofNat 64 argLen) ∗
          X86.ptsToU64 (slot + 8#64) .full dstPtr ∗
          X86.ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 argLen) ∗
          X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 (i + 1)) ∗
          X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n)) := by
  intro base slot nextPc
  have hBF := argsOs_blk_loaded hreal 0xf0 59 (by decide) (by omega) argsOs_blkF0_eq
  have hslot : X86.ptsToUninit slot 24 ⊢
      X86.ptsToUninit slot 8 ∗ X86.ptsToUninit (slot + 8#64) 8 ∗ X86.ptsToUninit (slot + 16#64) 8 := by
    have s1 := uninit_split (a := slot) (n := 8) (m := 16) (by omega)
    have s2 := uninit_split (a := slot + 8#64) (n := 8) (m := 8) (by omega)
    rw [show slot + 8#64 + 8#64 = slot + 16#64 by bv_omega] at s2
    refine X86.Entails.trans s1 (X86.Entails.trans (X86.sepConj_mono_right _ s2) (by sep_perm))
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_left _ hslot))) ?_
  -- 0xf0: inc rbx
  have hS0 := step_inc_reg (cfg := runCfg) (pc := base + 0xf0#64) (sz := .Q64) (dst := .rbx)
    (rb := rb) (bs := [0x48#8, 0xff#8, 0xc3#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS0
  rw [show base + 0xf0#64 + BitVec.ofNat 64 3 = base + 0xf3#64 by bv_omega] at hS0
  refine step_bind (codeAt_from_block hBF (relOff := 0) (len := 3) (by decide) (by decide)) hS0 (by sep_perm) ?_
  let rb1 := (rb.writeRegSize .Q64 .rbx
    (computeAdd .Q64 (rb.readRegSize .Q64 .rbx) 1#64 false rb.rflags.df).1).setRFlags
    { (computeAdd .Q64 (rb.readRegSize .Q64 .rbx) 1#64 false rb.rflags.df).2 with cf := rb.rflags.cf }
  have hrb1_rbx : rb1.readReg64 .rbx = BitVec.ofNat 64 (i + 1) := by
    change ((rb.writeReg64 .rbx (computeAdd .Q64 (rb.readReg64 .rbx) 1#64 false rb.rflags.df).1).setRFlags _).readReg64 .rbx = _
    rw [readReg64_setRFlags, readReg64_writeReg64_self, hRbx]
    simp only [computeAdd, opSizeMask, Bool.false_eq_true, ↓reduceIte, bv64_and_mask64]
    bv_omega
  have hrb1_other : ∀ r, r ≠ .rbx → rb1.readReg64 r = rb.readReg64 r := fun r hr => by
    change ((rb.writeReg64 .rbx _).setRFlags _).readReg64 r = _
    rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ hr.symm]
  have hrb1_df : rb1.rflags.df = false := by
    change (computeAdd .Q64 (rb.readRegSize .Q64 .rbx) 1#64 false rb.rflags.df).2.df = false
    simp [computeAdd, hDf]
  -- 0xf3, 0xf8, 0xfd: write 3 qwords to bufPtr + 24*i
  have hS1 := step_mov_mem64_addr_reg64_uninit (cfg := runCfg) (pc := base + 0xf3#64) (addr := slot)
    (m := { base := some .rdx, index := some (.r14, .s8), disp := (-0x10#64) })
    (src := .r12) (rb := rb1) (bs := [0x4e#8, 0x89#8, 0x64#8, 0xf2#8, 0xf0#8])
    (hNoExt _) (by decide) (by decide) (by decide)
    (fun s hrb _ => by
      have hrdx : s.readReg64 .rdx = bufPtr := by
        change (X86Regs.ofState s).readReg64 .rdx = _; rw [hrb, hrb1_other .rdx (by decide), hRdx]
      have hr14 : s.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) := by
        change (X86Regs.ofState s).readReg64 .r14 = _; rw [hrb, hrb1_other .r14 (by decide), hR14]
      simp only [evalAddr, evalEffectiveOffset, Scale.shift, Bool.false_eq_true, ↓reduceIte,
        hrdx, hr14, slot, BitVec.ofNat_add, BitVec.ofNat_mul]; bv_omega)
  simp only [List.length, hrb1_other .r12 (by decide), hR12] at hS1
  rw [show base + 0xf3#64 + BitVec.ofNat 64 5 = base + 0xf8#64 by bv_omega] at hS1
  refine step_bind (codeAt_from_block hBF (relOff := 3) (len := 5) (by decide) (by decide)) hS1 (by sep_perm) ?_
  have hS2 := step_mov_mem64_addr_reg64_uninit (cfg := runCfg) (pc := base + 0xf8#64) (addr := slot + 8#64)
    (m := { base := some .rdx, index := some (.r14, .s8), disp := (-0x08#64) })
    (src := .r13) (rb := rb1) (bs := [0x4e#8, 0x89#8, 0x6c#8, 0xf2#8, 0xf8#8])
    (hNoExt _) (by decide) (by decide) (by decide)
    (fun s hrb _ => by
      have hrdx : s.readReg64 .rdx = bufPtr := by
        change (X86Regs.ofState s).readReg64 .rdx = _; rw [hrb, hrb1_other .rdx (by decide), hRdx]
      have hr14 : s.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) := by
        change (X86Regs.ofState s).readReg64 .r14 = _; rw [hrb, hrb1_other .r14 (by decide), hR14]
      simp only [evalAddr, evalEffectiveOffset, Scale.shift, Bool.false_eq_true, ↓reduceIte,
        hrdx, hr14, slot, BitVec.ofNat_add, BitVec.ofNat_mul]; bv_omega)
  simp only [List.length, hrb1_other .r13 (by decide), hR13] at hS2
  rw [show base + 0xf8#64 + BitVec.ofNat 64 5 = base + 0xfd#64 by bv_omega] at hS2
  refine step_bind (codeAt_from_block hBF (relOff := 8) (len := 5) (by decide) (by decide)) hS2 (by sep_perm) ?_
  have hS3 := step_mov_mem64_addr_reg64_uninit (cfg := runCfg) (pc := base + 0xfd#64) (addr := slot + 16#64)
    (m := { base := some .rdx, index := some (.r14, .s8), disp := 0#64 })
    (src := .r12) (rb := rb1) (bs := [0x4e#8, 0x89#8, 0x24#8, 0xf2#8])
    (hNoExt _) (by decide) (by decide) (by decide)
    (fun s hrb _ => by
      have hrdx : s.readReg64 .rdx = bufPtr := by
        change (X86Regs.ofState s).readReg64 .rdx = _; rw [hrb, hrb1_other .rdx (by decide), hRdx]
      have hr14 : s.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) := by
        change (X86Regs.ofState s).readReg64 .r14 = _; rw [hrb, hrb1_other .r14 (by decide), hR14]
      simp only [evalAddr, evalEffectiveOffset, Scale.shift, Bool.false_eq_true, ↓reduceIte,
        BitVec.add_zero, hrdx, hr14, slot, BitVec.ofNat_add, BitVec.ofNat_mul]; bv_omega)
  simp only [List.length, hrb1_other .r12 (by decide), hR12] at hS3
  rw [show base + 0xfd#64 + BitVec.ofNat 64 4 = base + 0x101#64 by bv_omega] at hS3
  refine step_bind (codeAt_from_block hBF (relOff := 13) (len := 4) (by decide) (by decide)) hS3 (by sep_perm) ?_
  -- 0x101: mov [rbp - 0x30], rbx
  have hS4 := step_mov_mem64_reg64_ptsTo (cfg := runCfg) (pc := base + 0x101#64) (disp := -0x30#64)
    (base := .rbp) (src := .rbx) (rb := rb1) (vOld := BitVec.ofNat 64 i)
    (bs := [0x48#8, 0x89#8, 0x5d#8, 0xd0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb1_other .rbp (by decide), hRbp, hrb1_rbx] at hS4
  rw [show base + 0x101#64 + BitVec.ofNat 64 4 = base + 0x105#64 by bv_omega] at hS4
  refine step_bind (codeAt_from_block hBF (relOff := 17) (len := 4) (by decide) (by decide)) hS4 (by sep_perm) ?_
  -- 0x105: add r14, 3
  have hS5 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x105#64) (imm := 3#64)
    (r := .r14) (rb := rb1) (bs := [0x49#8, 0x83#8, 0xc6#8, 0x03#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb1_other .r14 (by decide), hR14] at hS5
  rw [show BitVec.ofNat 64 (2 + 3 * i) + 3#64 = BitVec.ofNat 64 (2 + 3 * (i + 1)) by
      simp only [BitVec.ofNat_add, BitVec.ofNat_mul]; bv_omega,
    show base + 0x105#64 + BitVec.ofNat 64 4 = base + 0x109#64 by bv_omega] at hS5
  refine step_bind (codeAt_from_block hBF (relOff := 21) (len := 4) (by decide) (by decide)) hS5 (by sep_perm) ?_
  let rb2 := (rb1.writeReg64 .r14 (BitVec.ofNat 64 (2 + 3 * (i + 1)))).setRFlags
    (computeAdd .Q64 (BitVec.ofNat 64 (2 + 3 * i)) 3#64 false rb1.rflags.df).2
  have hrb2_rbp : rb2.readReg64 .rbp = rbp := by
    simp [rb2, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrb1_other .rbp (by decide), hRbp]
  -- 0x109: mov r12, [rbp - 0x50]
  have hS6 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x109#64) (disp := -0x50#64)
    (dst := .r12) (base := .rbp) (rb := rb2) (q := .full) (v := BitVec.ofNat 64 n)
    (bs := [0x4c#8, 0x8b#8, 0x65#8, 0xb0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb2_rbp] at hS6
  rw [show base + 0x109#64 + BitVec.ofNat 64 4 = base + 0x10d#64 by bv_omega] at hS6
  refine step_bind (codeAt_from_block hBF (relOff := 25) (len := 4) (by decide) (by decide)) hS6 (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .r12 (BitVec.ofNat 64 n)
  have hrb3_r12 : rb3.readReg64 .r12 = BitVec.ofNat 64 n := by simp [rb3, readReg64_writeReg64_self]
  have hrb3_rbx : rb3.readReg64 .rbx = BitVec.ofNat 64 (i + 1) := by
    simp [rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrb1_rbx]
  -- 0x10d: cmp r12, rbx
  have hS7 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x10d#64) (r1 := .r12) (r2 := .rbx)
    (rb := rb3) (bs := [0x49#8, 0x39#8, 0xdc#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb3_r12, hrb3_rbx] at hS7
  rw [show base + 0x10d#64 + BitVec.ofNat 64 3 = base + 0x110#64 by bv_omega] at hS7
  refine step_bind (codeAt_from_block hBF (relOff := 29) (len := 3) (by decide) (by decide)) hS7 (by sep_perm) ?_
  let rb4 := rb3.setRFlags (computeSub .Q64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 (i + 1)) false rb3.rflags.df).2
  -- 0x110: je +0x9b
  have hS8 := step_jcc_rel (cfg := runCfg) (pc := base + 0x110#64) (disp := 0x9b#64)
    (cc := .e) (rb := rb4) (bs := [0x0f#8, 0x84#8, 0x9b#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hS8
  have hCond : X86.evalCond .e rb4.rflags = decide (i + 1 = n) := by
    simp only [rb4, X86Regs.setRFlags, evalCond_e_cmp64]
    by_cases hEq : i + 1 = n
    · subst hEq; simp
    · have hne : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (i + 1) := fun h =>
        hEq ((bv64_ofNat_eq_iff (by omega) (by omega)).mp h).symm
      simp [hEq, beq_eq_false_iff_ne.mpr hne]
  have hNextEq : (if X86.evalCond .e rb4.rflags then
      base + 0x110#64 + BitVec.ofNat 64 6 + 0x9b#64 else base + 0x110#64 + BitVec.ofNat 64 6) = nextPc := by
    rw [hCond]; simp only [nextPc]
    by_cases hEq : i + 1 = n <;> simp [hEq] <;> bv_omega
  rw [hNextEq] at hS8
  have hWith := step_with_code (C := X86.codeAt base slice)
    (codeAt_from_block hBF (relOff := 32) (len := 6) (by decide) (by decide)) hS8
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame
      (X86.ptsToU64 slot .full (BitVec.ofNat 64 argLen) ∗
       X86.ptsToU64 (slot + 8#64) .full dstPtr ∗
       X86.ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 argLen) ∗
       X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 (i + 1)) ∗
       X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n)) hWith)
  have hInv4 : rb4.readReg64 .rbp = rbp ∧
      rb4.readReg64 .rsp = rb.readReg64 .rsp ∧
      rb4.readReg64 .rdx = bufPtr ∧
      rb4.readReg64 .rbx = BitVec.ofNat 64 (i + 1) ∧
      rb4.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * (i + 1)) ∧
      rb4.readReg64 .r12 = BitVec.ofNat 64 n ∧
      rb4.rflags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [rb4, rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrb1_other .rbp (by decide), hRbp]
    · simp [rb4, rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrb1_other .rsp (by decide)]
    · simp [rb4, rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrb1_other .rdx (by decide), hRdx]
    · simp [rb4, rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_of_ne, hrb1_rbx]
    · simp [rb4, rb3, rb2, readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    · simp [rb4, rb3, readReg64_setRFlags, readReg64_writeReg64_self]
    · simp [rb4, rb3, rb2, rflags_setRFlags, rflags_writeReg64, df_computeSub, df_computeAdd, hrb1_df]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜pc' = nextPc⌝ ∗ X86.codeAt base slice ∗ (X86.regsOwn rb4 ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb4)
  exact X86.pure_sepConj_intro_left hInv4 (by sep_perm)

/-- Loop body head (`0x116 .. 0x13a`): loads `argv[i]`, calls `strlen`, tests length, and
    jumps to `0x180` (`arg.length = 0`) or falls through to `0x13c` (`0 < arg.length`). -/
private theorem argsOs_iter_head {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {rb : X86Regs} {rbp rsp0 argvPtr argPtr bufPtr : BitVec 64}
    {dqArr : Dfrac} {arg : List (BitVec 8)} {CStrI : X86.SepProp}
    {cap calleeStackNeed i : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hArgPtrNz : argPtr ≠ 0#64) (hArgLenLt : arg.length < 2 ^ 62)
    (hAlign : X86.rspAligned16 (rsp0 - 104#64))
    (hRspGe : 8 ≤ (rsp0 - 104#64).toNat)
    (hCap : calleeStackNeed + 8 ≤ cap - 104)
    (hRbp : rb.readReg64 .rbp = rbp)
    (hRsp : rb.readReg64 .rsp = rsp0 - 104#64)
    (hRdx : rb.readReg64 .rdx = bufPtr)
    (hRbx : rb.readReg64 .rbx = BitVec.ofNat 64 i)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i))
    (hDf : rb.rflags.df = false)
    (hStrlenGot : ctx ⊢ GotSlotFrozen pl (.sym "strlen" false))
    (hStrlen : FnSpecAt runCfg (pl.symAddr "strlen") ctx
      (argsOsStrlenFnSpec argPtr arg.length CStrI calleeStackNeed tls)) :
    let base := pl.atomAddr argsOsAtom.id
    let nextPc := if arg.length = 0 then base + 0x180#64 else base + 0x13c#64
    X86.Reaches runCfg (base + 0x116#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
        X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
        X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        CStrI)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rbp = rbp ∧
           rb'.readReg64 .rsp = rsp0 - 104#64 ∧
           rb'.readReg64 .rbx = BitVec.ofNat 64 i ∧
           rb'.readReg64 .r12 = BitVec.ofNat 64 arg.length ∧
           rb'.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) ∧
           rb'.readReg64 .r15 = argPtr ∧
           rb'.rflags.df = false⌝ ∗
          X86.regsOwn rb' ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          X86.ptsToU64 (rbp + (-0x60#64)) .full bufPtr ∗
          X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
          X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          CStrI) := by
  intro base nextPc
  have hBF := argsOs_blk_loaded hreal 0xf0 59 (by decide) (by omega) argsOs_blkF0_eq
  have hB134 := argsOs_blk_loaded hreal 0x134 6 (by decide) (by omega) argsOs_blk134_eq
  -- 0x116: mov rax, [rbp - 0x58]
  have hS0 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x116#64) (disp := -0x58#64)
    (dst := .rax) (base := .rbp) (rb := rb) (q := .full) (v := argvPtr)
    (bs := [0x48#8, 0x8b#8, 0x45#8, 0xa8#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hRbp] at hS0
  rw [show base + 0x116#64 + BitVec.ofNat 64 4 = base + 0x11a#64 by bv_omega] at hS0
  refine step_bind (codeAt_from_block hBF (relOff := 38) (len := 4) (by decide) (by decide)) hS0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .rax argvPtr
  -- 0x11a: mov r15, [rax + rbx*8]
  have hS1 := step_mov_reg64_mem64_addr (cfg := runCfg) (pc := base + 0x11a#64)
    (addr := argvPtr + BitVec.ofNat 64 (8 * i))
    (m := { base := some .rax, index := some (.rbx, .s8), disp := 0#64 })
    (dst := .r15) (rb := rb1) (q := dqArr) (v := argPtr)
    (bs := [0x4c#8, 0x8b#8, 0x3c#8, 0xd8#8]) (hNoExt _) (by decide) (by decide) (by decide)
    (fun s hrb _ => by
      have hrax : s.readReg64 .rax = argvPtr := by
        change (X86Regs.ofState s).readReg64 .rax = _; rw [hrb]; simp [rb1, readReg64_writeReg64_self]
      have hrbx : s.readReg64 .rbx = BitVec.ofNat 64 i := by
        change (X86Regs.ofState s).readReg64 .rbx = _; rw [hrb]
        simp [rb1, readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rbx), hRbx]
      simp only [evalAddr, evalEffectiveOffset, Scale.shift, Bool.false_eq_true, ↓reduceIte,
        BitVec.add_zero, hrax, hrbx, BitVec.ofNat_mul]; bv_omega)
  simp only [List.length] at hS1
  rw [show base + 0x11a#64 + BitVec.ofNat 64 4 = base + 0x11e#64 by bv_omega] at hS1
  refine step_bind (codeAt_from_block hBF (relOff := 42) (len := 4) (by decide) (by decide)) hS1 (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .r15 argPtr
  -- 0x11e: test r15, r15
  have hS2 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x11e#64) (r1 := .r15) (r2 := .r15)
    (rb := rb2) (bs := [0x4d#8, 0x85#8, 0xff#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb2, readReg64_writeReg64_self] at hS2
  rw [show base + 0x11e#64 + BitVec.ofNat 64 3 = base + 0x121#64 by bv_omega] at hS2
  refine step_bind_exists_pure (codeAt_from_block hBF (relOff := 46) (len := 3) (by decide) (by decide))
    hS2 (by sep_perm) fun rb3 hAg3 => ?_
  have hrb3_reg : ∀ r : Reg64, rb3.readReg64 r = rb2.readReg64 r := fun r =>
    (agreeExcept_preserves_reg (zero16_getLsbD r) hAg3).symm
  have hrb3_zf : rb3.rflags.zf = false := by
    have hz := (agreeExcept_preserves_zf (by decide) hAg3).symm
    simp only [X86Regs.setRFlags, zf_test64] at hz
    rw [hz, beq_eq_false_iff_ne.mpr hArgPtrNz]
  have hrb3_df : rb3.rflags.df = false := by
    have hd := (agreeExcept_preserves_df hAg3).symm
    simp only [X86Regs.setRFlags, df_test64] at hd; rw [hd]; exact hDf
  -- 0x121: je +0x8d (not taken)
  have hS3 := step_jcc_rel (cfg := runCfg) (pc := base + 0x121#64) (disp := 0x8d#64) (cc := .e)
    (rb := rb3) (bs := [0x0f#8, 0x84#8, 0x8d#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, X86.evalCond, hrb3_zf, Bool.false_eq_true, ↓reduceIte] at hS3
  rw [show base + 0x121#64 + BitVec.ofNat 64 6 = base + 0x127#64 by bv_omega] at hS3
  refine step_bind (codeAt_from_block hBF (relOff := 49) (len := 6) (by decide) (by decide)) hS3 (by sep_perm) ?_
  have hrb3_rbp : rb3.readReg64 .rbp = rbp := by
    rw [hrb3_reg]; simp [rb2, rb1, readReg64_writeReg64_of_ne, hRbp]
  have hrb3_rdx : rb3.readReg64 .rdx = bufPtr := by
    rw [hrb3_reg]; simp [rb2, rb1, readReg64_writeReg64_of_ne, hRdx]
  have hrb3_r15 : rb3.readReg64 .r15 = argPtr := by
    rw [hrb3_reg]; simp [rb2, readReg64_writeReg64_self]
  have hrb3_rsp : rb3.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb3_reg]; simp [rb2, rb1, readReg64_writeReg64_of_ne, hRsp]
  have hrb3_rbx : rb3.readReg64 .rbx = BitVec.ofNat 64 i := by
    rw [hrb3_reg]; simp [rb2, rb1, readReg64_writeReg64_of_ne, hRbx]
  have hrb3_r14 : rb3.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) := by
    rw [hrb3_reg]; simp [rb2, rb1, readReg64_writeReg64_of_ne, hR14]
  -- 0x127: mov [rbp - 0x60], rdx
  have hS4 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x127#64) (disp := -0x60#64)
    (base := .rbp) (src := .rdx) (rb := rb3) (bs := [0x48#8, 0x89#8, 0x55#8, 0xa0#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb3_rbp, hrb3_rdx] at hS4
  rw [show base + 0x127#64 + BitVec.ofNat 64 4 = base + 0x12b#64 by bv_omega] at hS4
  refine step_bind (codeAt_from_block hBF (relOff := 55) (len := 4) (by decide) (by decide)) hS4 (by sep_perm) ?_
  -- 0x12b: mov rdi, r15 (pre-GOT before reloc[5] at 304)
  have hPre5 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x12b#64) [0x4c#8, 0x89#8, 0xff#8] :=
    argsOs_code_preGot_at hreal 0x12b 3 5 (by decide) (by omega) (by decide) (by decide)
      (by decide) (by omega) (by decide) argsOs_got12e_eq argsOs_preGot12b_eq
  have hS5 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x12b#64) (dst := .rdi) (src := .r15)
    (rb := rb3) (bs := [0x4c#8, 0x89#8, 0xff#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb3_r15] at hS5
  rw [show base + 0x12b#64 + BitVec.ofNat 64 3 = base + 0x12e#64 by bv_omega] at hS5
  refine step_bind hPre5 hS5 (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rdi argPtr
  have hrb4_rsp : rb4.readReg64 .rsp = rsp0 - 104#64 := by
    simp [rb4, readReg64_writeReg64_of_ne, hrb3_rsp]
  -- 0x12e: call *strlen@GOTPCREL(%rip) (reloc[5] at 304)
  have hCallStrlen := argsOs_got_call_step (runCfg := runCfg) (pl := pl) (slice := slice)
    (ctx := ctx) (fnSpec := argsOsStrlenFnSpec argPtr arg.length CStrI calleeStackNeed tls)
    (rb := rb4) (cap := cap - 104) (off := 0x12e) (sym := "strlen") (k := 5)
    hreal hNoExt (by decide) (by decide) (by decide) (by decide) (by decide)
    argsOs_got12e_eq (by omega) hStrlenGot rsp_not_in_sysv6Cc_argLocs
    (by rw [hrb4_rsp]; exact hAlign) (by rw [hrb4_rsp]; exact hRspGe) hrb3_df hCap hStrlen
  have hStrlenPre : CStrI ⊢
      (argsOsStrlenFnSpec argPtr arg.length CStrI calleeStackNeed tls).spec.pre
        (readCallConvArgs sysv6Cc rb4) := by
    rw [Helpers.readCallConvArgs_sysv6]
    dsimp only [argsOsStrlenFnSpec]
    rw [show rb4.readReg64 .rdi = argPtr from readReg64_writeReg64_self _ _ _]
    exact X86.pure_sepConj_intro_left rfl (X86.Entails.refl _)
  rw [hrb4_rsp, show (0x12e : Nat) + 6 = 0x134 from rfl] at hCallStrlen
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ tlsRes tls ∗ _)) ?_
  refine reaches_bind_call_exists_pure hCallStrlen (by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (CStrI ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hStrlenPre) ?_
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ X86.emp ∗ _ ∗ _ ∗ _) ∗ _); sep_perm) fun rb5 ⟨hrb5_rsp, hPres5⟩ => ?_
  simp only [argsOsStrlenFnSpec, readCallConvRets_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜[Val.int .w64 (rb5.readReg64 .rax)] = [Val.int .w64 (BitVec.ofNat 64 arg.length)]⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun hRet5 => ?_
  have hrb5_rax : rb5.readReg64 .rax = BitVec.ofNat 64 arg.length :=
    eq_of_heq (Val.int.inj (List.cons.inj hRet5).1).2
  rw [← hrb4_rsp] at hPres5
  rcases sysvPreserved_callee_regs hPres5 with ⟨hrb5_rbx, hrb5_rbp, _, _, hrb5_r14, hrb5_r15, hrb5_df⟩
  simp only [rb4, rflags_writeReg64,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r14),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r15),
    hrb3_rbx, hrb3_rbp, hrb3_r14, hrb3_r15, hrb3_df] at hrb5_rbx hrb5_rbp hrb5_r14 hrb5_r15 hrb5_df
  -- 0x134: mov r12, rax
  have hS6 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x134#64) (dst := .r12) (src := .rax)
    (rb := rb5) (bs := [0x49#8, 0x89#8, 0xc4#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb5_rax] at hS6
  rw [show base + 0x134#64 + BitVec.ofNat 64 3 = base + 0x137#64 by bv_omega] at hS6
  refine step_bind (codeAt_from_block hB134 (relOff := 0) (len := 3) (by decide) (by decide)) hS6 (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .r12 (BitVec.ofNat 64 arg.length)
  have hrb6_rax : rb6.readReg64 .rax = BitVec.ofNat 64 arg.length := by
    simp [rb6, readReg64_writeReg64_of_ne _ (by decide : Reg64.r12 ≠ .rax), hrb5_rax]
  -- 0x137: test rax, rax
  have hS7 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x137#64) (r1 := .rax) (r2 := .rax)
    (rb := rb6) (bs := [0x48#8, 0x85#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb6_rax] at hS7
  rw [show base + 0x137#64 + BitVec.ofNat 64 3 = base + 0x13a#64 by bv_omega] at hS7
  refine step_bind_exists_pure (codeAt_from_block hB134 (relOff := 3) (len := 3) (by decide) (by decide))
    hS7 (by sep_perm) fun rb7 hAg7 => ?_
  have hrb7_reg : ∀ r : Reg64, rb7.readReg64 r = rb6.readReg64 r := fun r =>
    (agreeExcept_preserves_reg (zero16_getLsbD r) hAg7).symm
  have hrb7_zf : rb7.rflags.zf = decide (arg.length = 0) := by
    have hz := (agreeExcept_preserves_zf (by decide) hAg7).symm
    simp only [X86Regs.setRFlags, zf_test64] at hz
    rw [hz]
    by_cases h0 : arg.length = 0
    · simp [h0]
    · have hne : BitVec.ofNat 64 arg.length ≠ 0#64 := fun h =>
        h0 ((bv64_ofNat_eq_iff (by omega) (by omega)).mp h)
      simp [h0, beq_eq_false_iff_ne.mpr hne]
  have hrb7_df : rb7.rflags.df = false := by
    have hd := (agreeExcept_preserves_df hAg7).symm
    simp only [X86Regs.setRFlags, df_test64] at hd; rw [hd]; exact hrb5_df
  -- 0x13a: je +0x44 (pre-GOT before reloc[6] at 318)
  have hPre6 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x13a#64) [0x74#8, 0x44#8] :=
    argsOs_code_preGot_at hreal 0x13a 2 6 (by decide) (by omega) (by decide) (by decide)
      (by decide) (by omega) (by decide) argsOs_got13c_eq argsOs_preGot13a_eq
  have hS8 := step_jcc_rel (cfg := runCfg) (pc := base + 0x13a#64) (disp := 0x44#64) (cc := .e)
    (rb := rb7) (bs := [0x74#8, 0x44#8]) (hNoExt _) (by decide) (by decide) (by decide)
  have hNextEq : (if X86.evalCond .e rb7.rflags then
      base + 0x13a#64 + BitVec.ofNat 64 2 + 0x44#64 else base + 0x13a#64 + BitVec.ofNat 64 2) = nextPc := by
    simp only [X86.evalCond, hrb7_zf, nextPc]
    by_cases h0 : arg.length = 0 <;> simp [h0] <;> bv_omega
  simp only [List.length] at hS8
  rw [hNextEq] at hS8
  have hWith := step_with_code (C := X86.codeAt base slice) hPre6 hS8
  have hInv7 : rb7.readReg64 .rbp = rbp ∧
      rb7.readReg64 .rsp = rsp0 - 104#64 ∧
      rb7.readReg64 .rbx = BitVec.ofNat 64 i ∧
      rb7.readReg64 .r12 = BitVec.ofNat 64 arg.length ∧
      rb7.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) ∧
      rb7.readReg64 .r15 = argPtr ∧
      rb7.rflags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hrb7_df⟩
    · rw [hrb7_reg]; simp [rb6, readReg64_writeReg64_of_ne, hrb5_rbp]
    · rw [hrb7_reg]; simp [rb6, readReg64_writeReg64_of_ne, hrb5_rsp]
    · rw [hrb7_reg]; simp [rb6, readReg64_writeReg64_of_ne, hrb5_rbx]
    · rw [hrb7_reg]; simp [rb6, readReg64_writeReg64_self]
    · rw [hrb7_reg]; simp [rb6, readReg64_writeReg64_of_ne, hrb5_r14]
    · rw [hrb7_reg]; simp [rb6, readReg64_writeReg64_of_ne, hrb5_r15]
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame
    (ctx ∗ tlsRes tls ∗ X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
     X86.ptsToU64 (rbp + (-0x60#64)) .full bufPtr ∗
     X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
     X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗ CStrI) hWith)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜pc' = nextPc⌝ ∗ X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ (X86.regsOwn rb7 ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ ?_)))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb7)
  exact X86.pure_sepConj_intro_left hInv7 (by sep_perm)

/-- Zero-length argument branch (`0x180 .. 0x194 → 0xf0`). -/
private theorem argsOs_iter_zero {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb : X86Regs} {rbp rsp0 bufPtr : BitVec 64} {i n : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hiLt : i < n) (hnLt : 24 * n < 2 ^ 62)
    (hRbp : rb.readReg64 .rbp = rbp)
    (hRsp : rb.readReg64 .rsp = rsp0 - 104#64)
    (hRbx : rb.readReg64 .rbx = BitVec.ofNat 64 i)
    (hR12 : rb.readReg64 .r12 = 0#64)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i))
    (hDf : rb.rflags.df = false) :
    let base := pl.atomAddr argsOsAtom.id
    X86.Reaches runCfg (base + 0x180#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (rbp + (-0x60#64)) .full bufPtr ∗
        X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n))
      (fun pc' => ⌜pc' = base + 0xf0#64⌝ ∗ X86.codeAt base slice ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rbp = rbp ∧
           rb'.readReg64 .rsp = rsp0 - 104#64 ∧
           rb'.readReg64 .rdx = bufPtr ∧
           rb'.readReg64 .rbx = BitVec.ofNat 64 i ∧
           rb'.readReg64 .r12 = 0#64 ∧
           rb'.readReg64 .r13 = 1#64 ∧
           rb'.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) ∧
           rb'.rflags.df = false⌝ ∗
          X86.regsOwn rb' ∗
          X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
          X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n)) := by
  intro base
  have hB := argsOs_blk_loaded hreal 0x180 20 (by decide) (by omega) argsOs_blk180_eq
  -- 0x180: mov r13d, 1
  have hZ0 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x180#64) (imm := 1#64)
    (dst := .r13) (rb := rb) (bs := [0x41#8, 0xbd#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hZ0
  rw [show base + 0x180#64 + BitVec.ofNat 64 6 = base + 0x186#64 by bv_omega] at hZ0
  refine step_bind (codeAt_from_block hB (relOff := 0) (len := 6) (by decide) (by decide)) hZ0 (by sep_perm) ?_
  let rb1 := rb.writeReg64 .r13 (((1#64 : BitVec 64).truncate 32).zeroExtend 64)
  have hrb1_rbp : rb1.readReg64 .rbp = rbp := by simp [rb1, readReg64_writeReg64_of_ne, hRbp]
  have hrb1_rbx : rb1.readReg64 .rbx = BitVec.ofNat 64 i := by simp [rb1, readReg64_writeReg64_of_ne, hRbx]
  -- 0x186: cmp rbx, [rbp - 0x40]
  have hZ1 := step_cmp_reg64_mem64 (cfg := runCfg) (pc := base + 0x186#64) (disp := -0x40#64)
    (lhs := .rbx) (base := .rbp) (rb := rb1) (q := .full) (v := BitVec.ofNat 64 n)
    (bs := [0x48#8, 0x3b#8, 0x5d#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb1_rbp, hrb1_rbx] at hZ1
  rw [show base + 0x186#64 + BitVec.ofNat 64 4 = base + 0x18a#64 by bv_omega] at hZ1
  refine step_bind (codeAt_from_block hB (relOff := 6) (len := 4) (by decide) (by decide)) hZ1 (by sep_perm) ?_
  let rb2 := rb1.setRFlags (computeSub .Q64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) false rb1.rflags.df).2
  -- 0x18a: mov rdx, [rbp - 0x60]
  have hZ2 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x18a#64) (disp := -0x60#64)
    (dst := .rdx) (base := .rbp) (rb := rb2) (q := .full) (v := bufPtr)
    (bs := [0x48#8, 0x8b#8, 0x55#8, 0xa0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb2, readReg64_setRFlags, hrb1_rbp] at hZ2
  rw [show base + 0x18a#64 + BitVec.ofNat 64 4 = base + 0x18e#64 by bv_omega] at hZ2
  refine step_bind (codeAt_from_block hB (relOff := 10) (len := 4) (by decide) (by decide)) hZ2 (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rdx bufPtr
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToU64 (rbp + (-0x60#64)) .full bufPtr ∗ _)) ?_
  refine bupd_step (ptsToU64_to_uninit (rbp + (-0x60#64)) bufPtr) ?_
  -- 0x18e: jne -0xa4 (taken → 0xf0)
  have hZ3 := step_jcc_rel (cfg := runCfg) (pc := base + 0x18e#64) (disp := (-0xa4#64)) (cc := .ne)
    (rb := rb3) (bs := [0x0f#8, 0x85#8, 0x5c#8, 0xff#8, 0xff#8, 0xff#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  have hNe : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 n := fun h =>
    Nat.ne_of_lt hiLt ((bv64_ofNat_eq_iff (by omega) (by omega)).mp h)
  have hCondNe : X86.evalCond .ne rb3.rflags = true := by
    change X86.evalCond .ne (computeSub .Q64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) false rb1.rflags.df).2 = true
    rw [evalCond_ne_cmp64, beq_eq_false_iff_ne.mpr hNe]; rfl
  simp only [List.length, hCondNe, ↓reduceIte] at hZ3
  rw [show base + 0x18e#64 + BitVec.ofNat 64 6 + (-0xa4#64) = base + 0xf0#64 by bv_omega] at hZ3
  have hWith := step_with_code (C := X86.codeAt base slice)
    (codeAt_from_block hB (relOff := 14) (len := 6) (by decide) (by decide)) hZ3
  have hInv : rb3.readReg64 .rbp = rbp ∧ rb3.readReg64 .rsp = rsp0 - 104#64 ∧
      rb3.readReg64 .rdx = bufPtr ∧ rb3.readReg64 .rbx = BitVec.ofNat 64 i ∧
      rb3.readReg64 .r12 = 0#64 ∧ rb3.readReg64 .r13 = 1#64 ∧
      rb3.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) ∧ rb3.rflags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [rb3, rb2, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrb1_rbp]
    · simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_setRFlags, hRsp]
    · simp [rb3, readReg64_writeReg64_self]
    · simp [rb3, rb2, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrb1_rbx]
    · simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR12]
    · simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_setRFlags, readReg64_writeReg64_self]
    · simp [rb3, rb2, rb1, readReg64_writeReg64_of_ne, readReg64_setRFlags, hR14]
    · simp [rb3, rb2, rb1, rflags_writeReg64, rflags_setRFlags, df_computeSub, hDf]
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame
    (X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗ X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n)) hWith)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜pc' = base + 0xf0#64⌝ ∗ X86.codeAt base slice ∗ (X86.regsOwn rb3 ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb3)
  exact X86.pure_sepConj_intro_left hInv (by sep_perm)

/-- Non-zero argument branch (`0x13c .. 0x175 → 0xf0`): allocates `arg.length` bytes, copies
    `arg` via `memcpy`, reloads `bufPtr`, and jumps to latch `0xf0`. -/
private theorem argsOs_iter_nonzero {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {ArgBlock : BitVec 64 → Nat → X86.SepProp}
    {rb : X86Regs} {rbp rsp0 argPtr bufPtr : BitVec 64}
    {arg : List (BitVec 8)} {CStrI HeapIn HeapOut : X86.SepProp}
    {cap calleeStackNeed i n : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hiLt : i < n) (hnLt : 24 * n < 2 ^ 62) (hArgPos : 0 < arg.length)
    (hAlign : X86.rspAligned16 (rsp0 - 104#64))
    (hRspGe : 8 ≤ (rsp0 - 104#64).toNat)
    (hCap : calleeStackNeed + 8 ≤ cap - 104)
    (hRbp : rb.readReg64 .rbp = rbp)
    (hRsp : rb.readReg64 .rsp = rsp0 - 104#64)
    (hRbx : rb.readReg64 .rbx = BitVec.ofNat 64 i)
    (hR12 : rb.readReg64 .r12 = BitVec.ofNat 64 arg.length)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i))
    (hR15 : rb.readReg64 .r15 = argPtr)
    (hDf : rb.rflags.df = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (argsOsNoAllocShimFnSpec calleeStackNeed tls))
    (hAllocArg : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (argsOsAllocFnSpec arg.length 1 HeapIn
        (fun p => ArgBlock p arg.length ∗ X86.ptsToUninit p arg.length ∗ HeapOut)
        calleeStackNeed tls))
    (hMemcpy : ∀ dst : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (argsOsMemcpyFnSpec dst argPtr arg CStrI calleeStackNeed tls)) :
    let base := pl.atomAddr argsOsAtom.id
    X86.Reaches runCfg (base + 0x13c#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToU64 (rbp + (-0x60#64)) .full bufPtr ∗
        X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
        CStrI ∗ HeapIn)
      (fun pc' => ⌜pc' = base + 0xf0#64⌝ ∗ X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
        ∃ₛ dstPtr : BitVec 64, ∃ₛ rb' : X86Regs,
          ⌜dstPtr ≠ 0#64 ∧ dstPtr.toNat + arg.length ≤ 2 ^ 64 ∧
           rb'.readReg64 .rbp = rbp ∧
           rb'.readReg64 .rsp = rsp0 - 104#64 ∧
           rb'.readReg64 .rdx = bufPtr ∧
           rb'.readReg64 .rbx = BitVec.ofNat 64 i ∧
           rb'.readReg64 .r12 = BitVec.ofNat 64 arg.length ∧
           rb'.readReg64 .r13 = dstPtr ∧
           rb'.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) ∧
           rb'.rflags.df = false⌝ ∗
          X86.regsOwn rb' ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
          X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
          ArgBlock dstPtr arg.length ∗ X86.ptsTo dstPtr .full arg ∗
          CStrI ∗ HeapOut) := by
  intro base
  have _ := hArgPos
  have hB142 := argsOs_blk_loaded hreal 0x142 5 (by decide) (by omega) argsOs_blk142_eq
  have hB150 := argsOs_blk_loaded hreal 0x150 14 (by decide) (by omega) argsOs_blk150_eq
  have hB167 := argsOs_blk_loaded hreal 0x167 14 (by decide) (by omega) argsOs_blk167_eq
  -- 0x13c: call *rustNoAllocShimSym@GOTPCREL(%rip) (reloc[6] at 318)
  have hCallShim := argsOs_got_call_step (runCfg := runCfg) (pl := pl) (slice := slice)
    (ctx := ctx) (fnSpec := argsOsNoAllocShimFnSpec calleeStackNeed tls)
    (rb := rb) (cap := cap - 104) (off := 0x13c) (sym := rustNoAllocShimSym) (k := 6)
    hreal hNoExt (by decide) (by decide) (by decide) (by decide) (by decide)
    argsOs_got13c_eq (by omega) hShimGot rsp_not_in_sysv6Cc_argLocs
    (by rw [hRsp]; exact hAlign) (by rw [hRsp]; exact hRspGe) hDf hCap hShim
  rw [hRsp, show (0x13c : Nat) + 6 = 0x142 from rfl] at hCallShim
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ tlsRes tls ∗ _)) ?_
  refine reaches_bind_call_exists_pure hCallShim (by
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ X86.emp ∗ _ ∗ _ ∗ X86.emp) ∗ _); sep_perm) fun rb1 ⟨hrb1_rsp, hPres1⟩ => ?_
  rw [← hRsp] at hPres1
  rcases sysvPreserved_callee_regs hPres1 with ⟨hrb1_rbx, hrb1_rbp, hrb1_r12, _, hrb1_r14, hrb1_r15, hrb1_df⟩
  rw [hRbx] at hrb1_rbx; rw [hRbp] at hrb1_rbp; rw [hR12] at hrb1_r12
  rw [hR14] at hrb1_r14; rw [hR15] at hrb1_r15; rw [hDf] at hrb1_df
  -- 0x142: mov esi, 1; 0x147: mov rdi, r12 (pre-GOT before reloc[7] at 332)
  have hA0 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x142#64) (imm := 1#64)
    (dst := .rsi) (rb := rb1) (bs := [0xbe#8, 0x01#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hA0
  rw [show base + 0x142#64 + BitVec.ofNat 64 5 = base + 0x147#64 by bv_omega] at hA0
  refine step_bind (codeAt_from_block hB142 (relOff := 0) (len := 5) (by decide) (by decide)) hA0 (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rsi (((1#64 : BitVec 64).truncate 32).zeroExtend 64)
  have hPre7 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x147#64) [0x4c#8, 0x89#8, 0xe7#8] :=
    argsOs_code_preGot_at hreal 0x147 3 7 (by decide) (by omega) (by decide) (by decide)
      (by decide) (by omega) (by decide) argsOs_got14a_eq argsOs_preGot147_eq
  have hA1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x147#64) (dst := .rdi) (src := .r12)
    (rb := rb2) (bs := [0x4c#8, 0x89#8, 0xe7#8]) (hNoExt _) (by decide) (by decide) (by decide)
  have hrb2_r12 : rb2.readReg64 .r12 = BitVec.ofNat 64 arg.length := by
    simp [rb2, readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r12), hrb1_r12]
  simp only [List.length, hrb2_r12] at hA1
  rw [show base + 0x147#64 + BitVec.ofNat 64 3 = base + 0x14a#64 by bv_omega] at hA1
  refine step_bind hPre7 hA1 (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rdi (BitVec.ofNat 64 arg.length)
  have hrb3_rsp : rb3.readReg64 .rsp = rsp0 - 104#64 := by
    simp [rb3, rb2, readReg64_writeReg64_of_ne, hrb1_rsp]
  -- 0x14a: call *rustAllocSym@GOTPCREL(%rip) (reloc[7] at 332)
  have hCallAlloc := argsOs_got_call_step (runCfg := runCfg) (pl := pl) (slice := slice)
    (ctx := ctx)
    (fnSpec := argsOsAllocFnSpec arg.length 1 HeapIn
      (fun p => ArgBlock p arg.length ∗ X86.ptsToUninit p arg.length ∗ HeapOut)
      calleeStackNeed tls)
    (rb := rb3) (cap := cap - 104) (off := 0x14a) (sym := rustAllocSym) (k := 7)
    hreal hNoExt (by decide) (by decide) (by decide) (by decide) (by decide)
    argsOs_got14a_eq (by omega) hAllocGot rsp_not_in_sysv6Cc_argLocs
    (by rw [hrb3_rsp]; exact hAlign) (by rw [hrb3_rsp]; exact hRspGe) hrb1_df hCap hAllocArg
  have hAllocPre : HeapIn ⊢
      (argsOsAllocFnSpec arg.length 1 HeapIn
        (fun p => ArgBlock p arg.length ∗ X86.ptsToUninit p arg.length ∗ HeapOut)
        calleeStackNeed tls).spec.pre (readCallConvArgs sysv6Cc rb3) := by
    rw [Helpers.readCallConvArgs_sysv6]
    dsimp only [argsOsAllocFnSpec]
    have h3di : rb3.readReg64 .rdi = BitVec.ofNat 64 arg.length := readReg64_writeReg64_self _ _ _
    have h3si : rb3.readReg64 .rsi = 1#64 := by
      simp [rb3, rb2, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    rw [h3di, h3si]
    exact X86.pure_sepConj_intro_left ⟨rfl, rfl⟩ (X86.Entails.refl _)
  rw [hrb3_rsp, show (0x14a : Nat) + 6 = 0x150 from rfl] at hCallAlloc
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ tlsRes tls ∗ _)) ?_
  refine reaches_bind_call_exists_pure hCallAlloc (by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (HeapIn ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hAllocPre) ?_
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ X86.emp ∗ _ ∗ _ ∗ _) ∗ _); sep_perm) fun rb4 ⟨hrb4_rsp, hPres4⟩ => ?_
  conv => arg 3; simp only [argsOsAllocFnSpec, readCallConvRets_sysv6,
    X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
  refine X86.Reaches.exists_left fun dstPtr => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜[Val.int .w64 (rb4.readReg64 .rax)] = [Val.int .w64 dstPtr] ∧
          dstPtr ≠ 0#64 ∧ dstPtr.toNat + arg.length ≤ 2 ^ 64⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun ⟨hRet4, hDstNz, hDstBd⟩ => ?_
  have hrb4_rax : rb4.readReg64 .rax = dstPtr := eq_of_heq (Val.int.inj (List.cons.inj hRet4).1).2
  rw [← hrb3_rsp] at hPres4
  rcases sysvPreserved_callee_regs hPres4 with ⟨hrb4_rbx, hrb4_rbp, hrb4_r12, _, hrb4_r14, hrb4_r15, hrb4_df⟩
  simp only [rb3, rb2, rflags_writeReg64,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r14),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r15),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r14),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r15),
    hrb1_rbx, hrb1_rbp, hrb1_r12, hrb1_r14, hrb1_r15, hrb1_df]
    at hrb4_rbx hrb4_rbp hrb4_r12 hrb4_r14 hrb4_r15 hrb4_df
  -- 0x150: test rax, rax; 0x153: je +0x70 (not taken)
  have hA2 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x150#64) (r1 := .rax) (r2 := .rax)
    (rb := rb4) (bs := [0x48#8, 0x85#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb4_rax] at hA2
  rw [show base + 0x150#64 + BitVec.ofNat 64 3 = base + 0x153#64 by bv_omega] at hA2
  refine step_bind_exists_pure (codeAt_from_block hB150 (relOff := 0) (len := 3) (by decide) (by decide))
    hA2 (by sep_perm) fun rb5 hAg5 => ?_
  have hrb5_reg : ∀ r : Reg64, rb5.readReg64 r = rb4.readReg64 r := fun r =>
    (agreeExcept_preserves_reg (zero16_getLsbD r) hAg5).symm
  have hrb5_zf : rb5.rflags.zf = false := by
    have hz := (agreeExcept_preserves_zf (by decide) hAg5).symm
    simp only [X86Regs.setRFlags, zf_test64] at hz; rw [hz, beq_eq_false_iff_ne.mpr hDstNz]
  have hrb5_df : rb5.rflags.df = false := by
    have hd := (agreeExcept_preserves_df hAg5).symm
    simp only [X86Regs.setRFlags, df_test64] at hd; rw [hd]; exact hrb4_df
  have hA3 := step_jcc_rel (cfg := runCfg) (pc := base + 0x153#64) (disp := 0x70#64) (cc := .e)
    (rb := rb5) (bs := [0x74#8, 0x70#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, X86.evalCond, hrb5_zf, Bool.false_eq_true, ↓reduceIte] at hA3
  rw [show base + 0x153#64 + BitVec.ofNat 64 2 = base + 0x155#64 by bv_omega] at hA3
  refine step_bind (codeAt_from_block hB150 (relOff := 3) (len := 2) (by decide) (by decide)) hA3 (by sep_perm) ?_
  -- 0x155..0x15e: mov r13, rax; mov rdi, rax; mov rsi, r15; mov rdx, r12 (pre-GOT)
  have hA4 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x155#64) (dst := .r13) (src := .rax)
    (rb := rb5) (bs := [0x49#8, 0x89#8, 0xc5#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb5_reg, hrb4_rax] at hA4
  rw [show base + 0x155#64 + BitVec.ofNat 64 3 = base + 0x158#64 by bv_omega] at hA4
  refine step_bind (codeAt_from_block hB150 (relOff := 5) (len := 3) (by decide) (by decide)) hA4 (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .r13 dstPtr
  have hA5 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x158#64) (dst := .rdi) (src := .rax)
    (rb := rb6) (bs := [0x48#8, 0x89#8, 0xc7#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb6, readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .rax),
    hrb5_reg, hrb4_rax] at hA5
  rw [show base + 0x158#64 + BitVec.ofNat 64 3 = base + 0x15b#64 by bv_omega] at hA5
  refine step_bind (codeAt_from_block hB150 (relOff := 8) (len := 3) (by decide) (by decide)) hA5 (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rdi dstPtr
  have hA6 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x15b#64) (dst := .rsi) (src := .r15)
    (rb := rb7) (bs := [0x4c#8, 0x89#8, 0xfe#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb7, rb6, readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r15),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .r15), hrb5_reg, hrb4_r15] at hA6
  rw [show base + 0x15b#64 + BitVec.ofNat 64 3 = base + 0x15e#64 by bv_omega] at hA6
  refine step_bind (codeAt_from_block hB150 (relOff := 11) (len := 3) (by decide) (by decide)) hA6 (by sep_perm) ?_
  let rb8 := rb7.writeReg64 .rsi argPtr
  have hPre8 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x15e#64) [0x4c#8, 0x89#8, 0xe2#8] :=
    argsOs_code_preGot_at hreal 0x15e 3 8 (by decide) (by omega) (by decide) (by decide)
      (by decide) (by omega) (by decide) argsOs_got161_eq argsOs_preGot15e_eq
  have hA7 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x15e#64) (dst := .rdx) (src := .r12)
    (rb := rb8) (bs := [0x4c#8, 0x89#8, 0xe2#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb8, rb7, rb6,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .r12), hrb5_reg, hrb4_r12] at hA7
  rw [show base + 0x15e#64 + BitVec.ofNat 64 3 = base + 0x161#64 by bv_omega] at hA7
  refine step_bind hPre8 hA7 (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .rdx (BitVec.ofNat 64 arg.length)
  have hrb9_rsp : rb9.readReg64 .rsp = rsp0 - 104#64 := by
    simp [rb9, rb8, rb7, rb6, readReg64_writeReg64_of_ne, hrb5_reg, hrb4_rsp]
  -- 0x161: call *memcpy@GOTPCREL(%rip) (reloc[8] at 355)
  have hCallMc := argsOs_got_call_step (runCfg := runCfg) (pl := pl) (slice := slice)
    (ctx := ctx) (fnSpec := argsOsMemcpyFnSpec dstPtr argPtr arg CStrI calleeStackNeed tls)
    (rb := rb9) (cap := cap - 104) (off := 0x161) (sym := "memcpy") (k := 8)
    hreal hNoExt (by decide) (by decide) (by decide) (by decide) (by decide)
    argsOs_got161_eq (by omega) hMemcpyGot rsp_not_in_sysv6Cc_argLocs
    (by rw [hrb9_rsp]; exact hAlign) (by rw [hrb9_rsp]; exact hRspGe) hrb5_df hCap (hMemcpy dstPtr)
  have hMcPre : (X86.ptsToUninit dstPtr arg.length ∗ CStrI) ⊢
      (argsOsMemcpyFnSpec dstPtr argPtr arg CStrI calleeStackNeed tls).spec.pre
        (readCallConvArgs sysv6Cc rb9) := by
    rw [Helpers.readCallConvArgs_sysv6]
    dsimp only [argsOsMemcpyFnSpec]
    have h9di : rb9.readReg64 .rdi = dstPtr := by
      simp [rb9, rb8, rb7, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have h9si : rb9.readReg64 .rsi = argPtr := by
      simp [rb9, rb8, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    have h9dx : rb9.readReg64 .rdx = BitVec.ofNat 64 arg.length := readReg64_writeReg64_self _ _ _
    rw [h9di, h9si, h9dx]
    exact X86.pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (X86.Entails.refl _)
  rw [hrb9_rsp, show (0x161 : Nat) + 6 = 0x167 from rfl] at hCallMc
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ tlsRes tls ∗ _)) ?_
  refine reaches_bind_call_exists_pure hCallMc (by
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToUninit dstPtr arg.length ∗ CStrI) ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ hMcPre) ?_
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ X86.emp ∗ _ ∗ _ ∗ _) ∗ _); sep_perm) fun rb10 ⟨hrb10_rsp, hPres10⟩ => ?_
  dsimp only [argsOsMemcpyFnSpec]
  rw [← hrb9_rsp] at hPres10
  rcases sysvPreserved_callee_regs hPres10 with ⟨hrb10_rbx, hrb10_rbp, hrb10_r12, hrb10_r13, hrb10_r14, _, hrb10_df⟩
  simp only [rb9, rb8, rb7, rb6, rflags_writeReg64,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .r13),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r13),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r13),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .r14),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r14),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r14),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.r13 ≠ .r14),
    readReg64_writeReg64_self, hrb5_reg, hrb4_rbx, hrb4_rbp, hrb4_r12, hrb4_r14, hrb5_df]
    at hrb10_rbx hrb10_rbp hrb10_r12 hrb10_r13 hrb10_r14 hrb10_df
  -- 0x167: cmp rbx, [rbp - 0x40]; 0x16b: mov rdx, [rbp - 0x60]; 0x16f: jne -0x85 → 0xf0
  have hA8 := step_cmp_reg64_mem64 (cfg := runCfg) (pc := base + 0x167#64) (disp := -0x40#64)
    (lhs := .rbx) (base := .rbp) (rb := rb10) (q := .full) (v := BitVec.ofNat 64 n)
    (bs := [0x48#8, 0x3b#8, 0x5d#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb10_rbp, hrb10_rbx] at hA8
  rw [show base + 0x167#64 + BitVec.ofNat 64 4 = base + 0x16b#64 by bv_omega] at hA8
  refine step_bind (codeAt_from_block hB167 (relOff := 0) (len := 4) (by decide) (by decide)) hA8 (by sep_perm) ?_
  let rb11 := rb10.setRFlags (computeSub .Q64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) false rb10.rflags.df).2
  have hA9 := step_mov_reg64_mem64 (cfg := runCfg) (pc := base + 0x16b#64) (disp := -0x60#64)
    (dst := .rdx) (base := .rbp) (rb := rb11) (q := .full) (v := bufPtr)
    (bs := [0x48#8, 0x8b#8, 0x55#8, 0xa0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb11, readReg64_setRFlags, hrb10_rbp] at hA9
  rw [show base + 0x16b#64 + BitVec.ofNat 64 4 = base + 0x16f#64 by bv_omega] at hA9
  refine step_bind (codeAt_from_block hB167 (relOff := 4) (len := 4) (by decide) (by decide)) hA9 (by sep_perm) ?_
  let rb12 := rb11.writeReg64 .rdx bufPtr
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToU64 (rbp + (-0x60#64)) .full bufPtr ∗ _)) ?_
  refine bupd_step (ptsToU64_to_uninit (rbp + (-0x60#64)) bufPtr) ?_
  have hA10 := step_jcc_rel (cfg := runCfg) (pc := base + 0x16f#64) (disp := (-0x85#64)) (cc := .ne)
    (rb := rb12) (bs := [0x0f#8, 0x85#8, 0x7b#8, 0xff#8, 0xff#8, 0xff#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  have hNe : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 n := fun h =>
    Nat.ne_of_lt hiLt ((bv64_ofNat_eq_iff (by omega) (by omega)).mp h)
  have hCondNe : X86.evalCond .ne rb12.rflags = true := by
    change X86.evalCond .ne (computeSub .Q64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) false rb10.rflags.df).2 = true
    rw [evalCond_ne_cmp64, beq_eq_false_iff_ne.mpr hNe]; rfl
  simp only [List.length, hCondNe, ↓reduceIte] at hA10
  rw [show base + 0x16f#64 + BitVec.ofNat 64 6 + (-0x85#64) = base + 0xf0#64 by bv_omega] at hA10
  have hWith := step_with_code (C := X86.codeAt base slice)
    (codeAt_from_block hB167 (relOff := 8) (len := 6) (by decide) (by decide)) hA10
  have hInv : dstPtr ≠ 0#64 ∧ dstPtr.toNat + arg.length ≤ 2 ^ 64 ∧
      rb12.readReg64 .rbp = rbp ∧ rb12.readReg64 .rsp = rsp0 - 104#64 ∧
      rb12.readReg64 .rdx = bufPtr ∧ rb12.readReg64 .rbx = BitVec.ofNat 64 i ∧
      rb12.readReg64 .r12 = BitVec.ofNat 64 arg.length ∧ rb12.readReg64 .r13 = dstPtr ∧
      rb12.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) ∧ rb12.rflags.df = false := by
    refine ⟨hDstNz, hDstBd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [rb12, rb11, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrb10_rbp]
    · simp [rb12, rb11, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrb10_rsp]
    · simp [rb12, readReg64_writeReg64_self]
    · simp [rb12, rb11, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrb10_rbx]
    · simp [rb12, rb11, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrb10_r12]
    · simp [rb12, rb11, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrb10_r13]
    · simp [rb12, rb11, readReg64_writeReg64_of_ne, readReg64_setRFlags, hrb10_r14]
    · simp [rb12, rb11, rflags_writeReg64, rflags_setRFlags, df_computeSub, hrb10_df]
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame
    (ctx ∗ tlsRes tls ∗ X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
     X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
     X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
     ArgBlock dstPtr arg.length ∗ X86.ptsTo dstPtr .full arg ∗ CStrI ∗ HeapOut) hWith)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜pc' = base + 0xf0#64⌝ ∗ X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ (X86.regsOwn rb12 ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ ?_)))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ dstPtr)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb12)
  exact X86.pure_sepConj_intro_left hInv (by sep_perm)

/-- Complete single iteration (`0x116 → {0x13c | 0x180} → 0xf0 → {0x1b1 | 0x116}`). -/
private theorem argsOs_iter_reaches {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {ArgBlock : BitVec 64 → Nat → X86.SepProp}
    {rb : X86Regs} {rbp rsp0 argvPtr argPtr bufPtr : BitVec 64} {dqArr : Dfrac}
    {arg : List (BitVec 8)} {CStrI HeapIn HeapOut : X86.SepProp}
    {cap calleeStackNeed i n : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hiLt : i < n) (hnLt : 24 * n < 2 ^ 62)
    (hArgPtrNz : argPtr ≠ 0#64) (hArgLenLt : arg.length < 2 ^ 62)
    (hAlign : X86.rspAligned16 (rsp0 - 104#64))
    (hRspGe : 8 ≤ (rsp0 - 104#64).toNat)
    (hCap : calleeStackNeed + 8 ≤ cap - 104)
    (hRbp : rb.readReg64 .rbp = rbp)
    (hRsp : rb.readReg64 .rsp = rsp0 - 104#64)
    (hRdx : rb.readReg64 .rdx = bufPtr)
    (hRbx : rb.readReg64 .rbx = BitVec.ofNat 64 i)
    (hR14 : rb.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i))
    (hDf : rb.rflags.df = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hStrlenGot : ctx ⊢ GotSlotFrozen pl (.sym "strlen" false))
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (argsOsNoAllocShimFnSpec calleeStackNeed tls))
    (hStrlen : FnSpecAt runCfg (pl.symAddr "strlen") ctx
      (argsOsStrlenFnSpec argPtr arg.length CStrI calleeStackNeed tls))
    (hAllocArg : 0 < arg.length →
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (argsOsAllocFnSpec arg.length 1 HeapIn
          (fun p => ArgBlock p arg.length ∗ X86.ptsToUninit p arg.length ∗ HeapOut)
          calleeStackNeed tls))
    (hHeapZero : arg.length = 0 → HeapIn ⊢ HeapOut)
    (hMemcpy : 0 < arg.length → ∀ dst : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (argsOsMemcpyFnSpec dst argPtr arg CStrI calleeStackNeed tls)) :
    let base := pl.atomAddr argsOsAtom.id
    let slot := bufPtr + BitVec.ofNat 64 (24 * i)
    let nextPc := if i + 1 = n then base + 0x1b1#64 else base + 0x116#64
    X86.Reaches runCfg (base + 0x116#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
        X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
        X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 i) ∗
        X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        X86.ptsToUninit slot 24 ∗
        CStrI ∗ HeapIn)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rbp = rbp ∧
           rb'.readReg64 .rsp = rsp0 - 104#64 ∧
           rb'.readReg64 .rdx = bufPtr ∧
           rb'.readReg64 .rbx = BitVec.ofNat 64 (i + 1) ∧
           rb'.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * (i + 1)) ∧
           rb'.readReg64 .r12 = BitVec.ofNat 64 n ∧
           rb'.rflags.df = false⌝ ∗
          X86.regsOwn rb' ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
          X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
          X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 (i + 1)) ∗
          X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          osStringExactOwn ArgBlock slot arg ∗
          CStrI ∗ HeapOut) := by
  intro base slot nextPc
  have hHead := argsOs_iter_head (argvPtr := argvPtr) (dqArr := dqArr)
    hreal hNoExt hArgPtrNz hArgLenLt hAlign hRspGe hCap
    hRbp hRsp hRdx hRbx hR14 hDf hStrlenGot hStrlen
  refine reaches_bind_exists_pure3 hHead (by sep_perm)
    fun rb1 ⟨hrb1_rbp, hrb1_rsp, hrb1_rbx, hrb1_r12, hrb1_r14, hrb1_r15, hrb1_df⟩ => ?_
  have hFromLatch :
      ∀ (rbL : X86Regs) (dstPtr : BitVec 64),
        dstPtr ≠ 0#64 → dstPtr.toNat + arg.length ≤ 2 ^ 64 →
        rbL.readReg64 .rbp = rbp → rbL.readReg64 .rsp = rsp0 - 104#64 →
        rbL.readReg64 .rdx = bufPtr → rbL.readReg64 .rbx = BitVec.ofNat 64 i →
        rbL.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) →
        rbL.readReg64 .r12 = BitVec.ofNat 64 arg.length →
        rbL.readReg64 .r13 = dstPtr → rbL.rflags.df = false →
        X86.Reaches runCfg (base + 0xf0#64)
          (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rbL ∗
            X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
            X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
            X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
            X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
            X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
            X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 i) ∗
            X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
            X86.ptsToUninit slot 24 ∗
            (if arg.length = 0 then X86.emp else ArgBlock dstPtr arg.length ∗ X86.ptsTo dstPtr .full arg) ∗
            CStrI ∗ HeapOut)
          (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
            ∃ₛ rb' : X86Regs,
              ⌜rb'.readReg64 .rbp = rbp ∧ rb'.readReg64 .rsp = rsp0 - 104#64 ∧
               rb'.readReg64 .rdx = bufPtr ∧ rb'.readReg64 .rbx = BitVec.ofNat 64 (i + 1) ∧
               rb'.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * (i + 1)) ∧
               rb'.readReg64 .r12 = BitVec.ofNat 64 n ∧ rb'.rflags.df = false⌝ ∗
              X86.regsOwn rb' ∗ X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
              X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
              X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
              X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
              X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
              X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 (i + 1)) ∗
              X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
              osStringExactOwn ArgBlock slot arg ∗ CStrI ∗ HeapOut) := by
    intro rbL dstPtr hDstNz hDstBd hL_rbp hL_rsp hL_rdx hL_rbx hL_r14 hL_r12 hL_r13 hL_df
    have hL := argsOs_latch_reaches hreal hNoExt hiLt hnLt hL_rbp hL_rdx hL_rbx hL_r14 hL_r12 hL_r13 hL_df
    rw [hL_rsp] at hL
    refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame _ hL)
    dsimp only [nextPc]
    conv => lhs; simp only [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
    refine X86.sepExists_elim fun rb' => ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (⌜pc' = if i + 1 = n then base + 0x1b1#64 else base + 0x116#64⌝ ∗ _)) ?_
    refine X86.pure_sepConj_elim_left fun hPc => ?_
    refine X86.pure_sepConj_intro_left hPc ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ _)) ?_
    refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
    have hPack : (X86.ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 arg.length) ∗
        X86.ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i) + 8#64) .full dstPtr ∗
        X86.ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i) + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
        (if arg.length = 0 then X86.emp else ArgBlock dstPtr arg.length ∗ X86.ptsTo dstPtr .full arg)) ⊢
        osStringExactOwn ArgBlock (bufPtr + BitVec.ofNat 64 (24 * i)) arg := by
      unfold osStringExactOwn
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ dstPtr)
      exact X86.pure_sepConj_intro_left ⟨hArgLenLt, hDstNz, hDstBd⟩ (X86.Entails.refl _)
    dsimp only [slot]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i)) .full (BitVec.ofNat 64 arg.length) ∗
        X86.ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i) + 8#64) .full dstPtr ∗
        X86.ptsToU64 (bufPtr + BitVec.ofNat 64 (24 * i) + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
        (if arg.length = 0 then X86.emp else ArgBlock dstPtr arg.length ∗ X86.ptsTo dstPtr .full arg)) ∗ _)) ?_
    exact X86.Entails.trans (X86.sepConj_mono_left _ hPack) (by sep_perm)
  by_cases hZero : arg.length = 0
  · simp only [hZero, ↓reduceIte]
    have hZ := argsOs_iter_zero (bufPtr := bufPtr) hreal hNoExt hiLt hnLt hrb1_rbp hrb1_rsp hrb1_rbx
      (by simpa [hZero] using hrb1_r12) hrb1_r14 hrb1_df
    refine reaches_bind_exists_pure hZ (by sep_perm)
      fun rbL ⟨hL_rbp, hL_rsp, hL_rdx, hL_rbx, hL_r12, hL_r13, hL_r14, hL_df⟩ => ?_
    refine X86.Reaches.mono_pre ?_ (hFromLatch rbL 1#64 (by decide) (by rw [hZero]; decide)
      hL_rbp hL_rsp hL_rdx hL_rbx hL_r14 (by simpa [hZero] using hL_r12) hL_r13 hL_df)
    simp only [hZero, ↓reduceIte]
    refine X86.Entails.trans (by sep_perm : _ ⊢ (HeapIn ∗ _))
      (X86.Entails.trans (X86.sepConj_mono_left _ (hHeapZero hZero)) (by sep_perm))
  · have hPos : 0 < arg.length := Nat.pos_of_ne_zero hZero
    simp only [hZero, ↓reduceIte]
    have hNZ := argsOs_iter_nonzero (bufPtr := bufPtr) hreal hNoExt hiLt hnLt hPos hAlign hRspGe hCap
      hrb1_rbp hrb1_rsp hrb1_rbx hrb1_r12 hrb1_r14 hrb1_r15 hrb1_df
      hShimGot hAllocGot hMemcpyGot hShim (hAllocArg hPos) (hMemcpy hPos)
    refine reaches_bind_exists2_pure3 hNZ (by sep_perm)
      fun dstPtr rbL ⟨hDstNz, hDstBd, hL_rbp, hL_rsp, hL_rdx, hL_rbx, hL_r12, hL_r13, hL_r14, hL_df⟩ => ?_
    refine X86.Reaches.mono_pre ?_ (hFromLatch rbL dstPtr hDstNz hDstBd
      hL_rbp hL_rsp hL_rdx hL_rbx hL_r14 hL_r12 hL_r13 hL_df)
    simp only [hZero, ↓reduceIte]; sep_perm

/-- Inductive loop proof from `0x116` at iteration `i` with `rem = args.length - i > 0`
    remaining arguments through loop exit and `argsOs_epilogue_reaches`. -/
private theorem argsOs_loop_reaches {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {BufBlock ArgBlock : BitVec 64 → Nat → X86.SepProp}
    {rb0 : X86Regs} {retAddr sretPtr argvPtr bufPtr : BitVec 64}
    {dqArgc dqArgv dqArr : Dfrac} {argPtrs : List (BitVec 64)} {args : List (List (BitVec 8))}
    {CStr Heap : Nat → X86.SepProp} {cap calleeStackNeed : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hCap104 : 104 ≤ cap) (hCap264 : cap ≤ 2 ^ 64)
    (hAlign : X86.rspAligned16 (rb0.readReg64 .rsp - 104#64))
    (hRspGe : 8 ≤ (rb0.readReg64 .rsp - 104#64).toNat)
    (hCap : calleeStackNeed + 8 ≤ cap - 104)
    (hDf0 : rb0.rflags.df = false)
    (hLenEq : argPtrs.length = args.length)
    (hPos : 0 < args.length) (hBound : 24 * args.length < 2 ^ 62)
    (hBufNz : bufPtr ≠ 0#64) (hBufBd : bufPtr.toNat + 24 * args.length ≤ 2 ^ 64)
    (hArgPtrNz : ∀ (i : Nat) (hi : i < args.length), argPtrs[i]'(hLenEq.symm ▸ hi) ≠ 0#64)
    (hArgLenLt : ∀ (i : Nat) (hi : i < args.length), (args[i]'hi).length < 2 ^ 62)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hStrlenGot : ctx ⊢ GotSlotFrozen pl (.sym "strlen" false))
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (argsOsNoAllocShimFnSpec calleeStackNeed tls))
    (hStrlen : ∀ (i : Nat) (hi : i < args.length),
      FnSpecAt runCfg (pl.symAddr "strlen") ctx
        (argsOsStrlenFnSpec (argPtrs[i]'(hLenEq.symm ▸ hi)) (args[i]'hi).length (CStr i)
          calleeStackNeed tls))
    (hAllocArg : ∀ (i : Nat) (hi : i < args.length), 0 < (args[i]'hi).length →
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (argsOsAllocFnSpec (args[i]'hi).length 1 (Heap (i + 1))
          (fun p => ArgBlock p (args[i]'hi).length ∗ X86.ptsToUninit p (args[i]'hi).length ∗
            Heap (i + 2))
          calleeStackNeed tls))
    (hHeapZero : ∀ (i : Nat) (hi : i < args.length), (args[i]'hi).length = 0 →
      Heap (i + 1) ⊢ Heap (i + 2))
    (hMemcpy : ∀ (i : Nat) (hi : i < args.length), 0 < (args[i]'hi).length →
      ∀ dst : BitVec 64,
        FnSpecAt runCfg (pl.symAddr "memcpy") ctx
          (argsOsMemcpyFnSpec dst (argPtrs[i]'(hLenEq.symm ▸ hi)) (args[i]'hi) (CStr i)
            calleeStackNeed tls)) :
    ∀ (rem i : Nat), i + rem = args.length → 0 < rem → ∀ (rb : X86Regs),
      rb.readReg64 .rbp = rb0.readReg64 .rsp - 8#64 →
      rb.readReg64 .rsp = rb0.readReg64 .rsp - 104#64 →
      rb.readReg64 .rdx = bufPtr →
      rb.readReg64 .rbx = BitVec.ofNat 64 i →
      rb.readReg64 .r14 = BitVec.ofNat 64 (2 + 3 * i) →
      rb.rflags.df = false →
      let base := pl.atomAddr argsOsAtom.id
      let rsp0 := rb0.readReg64 .rsp
      let rbp := rsp0 - 8#64
      let n := args.length
      X86.Reaches runCfg (base + 0x116#64)
        (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb ∗
          X86.retSlot rsp0 retAddr ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
          X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
          X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
          X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
          X86.ptsToU64 (rbp + (-0x30#64)) .full (BitVec.ofNat 64 i) ∗
          X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 rbp .full (rb0.readReg64 .rbp) ∗
          X86.ptsToUninit sretPtr 32 ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
          BufBlock bufPtr (24 * n) ∗
          argvPtrsAt argvPtr dqArr (argPtrs.take i) ∗
          argvPtrsAt (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (argPtrs.drop i) ∗
          sepRange CStr 0 i ∗ sepRange CStr i rem ∗
          osStringsAt ArgBlock bufPtr (args.take i) ∗
          X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) (24 * rem) ∗
          Heap (i + 1))
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rbOut : X86Regs,
          ⌜SysvPreserved sysv6Cc rb0 rbOut⌝ ∗
          X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
          ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 sretPtr]⌝ ∗
          argsOsOwn BufBlock ArgBlock sretPtr args ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
          argvPtrsAt argvPtr dqArr argPtrs ∗
          sepRange CStr 0 n ∗
          Heap (n + 1)) := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem' ih =>
    intro i hSum _ rb hRbp hRsp hRdx hRbx hR14 hDf
    dsimp only
    let base := pl.atomAddr argsOsAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    let n := args.length
    have hi : i < n := by omega
    have hiP : i < argPtrs.length := hLenEq.symm ▸ hi
    have hDropP : argPtrs.drop i = (argPtrs[i]'hiP) :: argPtrs.drop (i + 1) := List.drop_eq_getElem_cons hiP
    have hTakeP : argPtrs.take (i + 1) = argPtrs.take i ++ [argPtrs[i]'hiP] := List.take_succ_eq_append_getElem hiP
    have hTakeA : args.take (i + 1) = args.take i ++ [args[i]'hi] := List.take_succ_eq_append_getElem hi
    have hTakePLen : (argPtrs.take i).length = i := by simp [List.length_take]; omega
    have hTakeALen : (args.take i).length = i := by simp [List.length_take]; omega
    -- Split argvPtrsAt (drop i), sepRange CStr i (rem' + 1), and ptsToUninit (24 * (rem' + 1))
    have hUninitSplit :
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) ⊢
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * rem') := by
      have hs := uninit_split (a := bufPtr + BitVec.ofNat 64 (24 * i)) (n := 24) (m := 24 * rem') (by omega)
      rw [show 24 + 24 * rem' = 24 * (rem' + 1) by omega, bv64_add_ofNat,
        show 24 * i + 24 = 24 * (i + 1) by omega] at hs
      exact hs
    have hDropPEq : argvPtrsAt (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (argPtrs.drop i) =
        (X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (argPtrs[i]'hiP) ∗
         argvPtrsAt (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (argPtrs.drop (i + 1))) := by
      rw [hDropP, argvPtrsAt, bv64_add_ofNat, show 8 * i + 8 = 8 * (i + 1) by omega]
    have hIter := argsOs_iter_reaches (ArgBlock := ArgBlock) (argvPtr := argvPtr) (dqArr := dqArr)
      (arg := args[i]'hi) (CStrI := CStr i) (HeapIn := Heap (i + 1)) (HeapOut := Heap (i + 2))
      (i := i) (n := n)
      hreal hNoExt hi hBound (hArgPtrNz i hi) (hArgLenLt i hi) hAlign hRspGe hCap
      hRbp hRsp hRdx hRbx hR14 hDf hShimGot hAllocGot hStrlenGot hMemcpyGot
      hShim (hStrlen i hi) (hAllocArg i hi) (hHeapZero i hi) (hMemcpy i hi)
    rw [hDropPEq]; simp only [sepRange]
    refine reaches_bind_exists_pure3 hIter (by
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) (24 * (rem' + 1)) ∗ _)) ?_
      exact X86.Entails.trans (X86.sepConj_mono_left _ hUninitSplit) (by sep_perm))
      fun rb' ⟨hRbp', hRsp', hRdx', hRbx', hR14', hR12', hDf'⟩ => ?_
    -- Join i-th element onto processed prefixes
    have hJoinP : (argvPtrsAt argvPtr dqArr (argPtrs.take i) ∗
        X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (argPtrs[i]'hiP)) ⊢
        argvPtrsAt argvPtr dqArr (argPtrs.take (i + 1)) := by
      rw [hTakeP]
      have h := argvPtrsAt_append_one argvPtr dqArr (argPtrs.take i) (argPtrs[i]'hiP)
      rwa [hTakePLen] at h
    have hJoinA : (osStringsAt ArgBlock bufPtr (args.take i) ∗
        osStringExactOwn ArgBlock (bufPtr + BitVec.ofNat 64 (24 * i)) (args[i]'hi)) ⊢
        osStringsAt ArgBlock bufPtr (args.take (i + 1)) := by
      rw [hTakeA]
      have h := osStringsAt_append_one ArgBlock bufPtr (args.take i) (args[i]'hi)
      rwa [hTakeALen] at h
    have hJoinC : (sepRange CStr 0 i ∗ CStr i) ⊢ sepRange CStr 0 (i + 1) := by
      simpa using sepRange_append_one CStr 0 i
    cases rem' with
    | zero =>
      have hi1 : i + 1 = n := by omega
      simp only [hi1, ↓reduceIte]
      have hTakePAll : argPtrs.take n = argPtrs := List.take_of_length_le (by omega)
      have hTakeAAll : args.take n = args := List.take_of_length_le (by omega)
      have hDropPNil : argPtrs.drop n = [] := List.drop_of_length_le (by omega)
      rw [hi1, hTakePAll] at hJoinP
      rw [hi1, hTakeAAll] at hJoinA
      rw [hi1] at hJoinC
      refine X86.Reaches.mono_pre ?_
        (argsOs_epilogue_reaches (rb0 := rb0) (rb := rb') (retAddr := retAddr)
          (sretPtr := sretPtr) (bufPtr := bufPtr) (argvPtr := argvPtr) (cap := cap) (n := n)
          (Rest := ctx ∗ tlsRes tls ∗
            X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
            X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
            BufBlock bufPtr (24 * n) ∗
            argvPtrsAt argvPtr dqArr argPtrs ∗
            sepRange CStr 0 n ∗
            osStringsAt ArgBlock bufPtr args ∗
            Heap (n + 1))
          (PostRest := argsOsOwn BufBlock ArgBlock sretPtr args ∗
            X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
            X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
            argvPtrsAt argvPtr dqArr argPtrs ∗
            sepRange CStr 0 n ∗
            Heap (n + 1))
          hreal hNoExt hCap104 hCap264 hDf0 hRbp' hRsp' hR12' hDf' ?_)
      · rw [hDropPNil]
        simp only [argvPtrsAt, sepRange, Nat.mul_zero, X86.ptsToUninit_zero]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((argvPtrsAt argvPtr dqArr (argPtrs.take i) ∗
                X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (argPtrs[i]'hiP)) ∗
               (osStringsAt ArgBlock bufPtr (args.take i) ∗
                osStringExactOwn ArgBlock (bufPtr + BitVec.ofNat 64 (24 * i)) (args[i]'hi)) ∗
               (sepRange CStr 0 i ∗ CStr i) ∗ _)) ?_
        refine X86.Entails.trans (X86.sepConj_mono hJoinP
          (X86.sepConj_mono hJoinA (X86.sepConj_mono_left _ hJoinC))) ?_
        dsimp only [n]
        rw [show i + 2 = args.length + 1 by omega]
        sep_perm
      · unfold argsOsOwn
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsToU64 sretPtr .full bufPtr ∗ X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                X86.ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
                X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * n)) ∗
                BufBlock bufPtr (24 * n) ∗ osStringsAt ArgBlock bufPtr args) ∗
               (X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
                X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
                argvPtrsAt argvPtr dqArr argPtrs ∗ sepRange CStr 0 n ∗ Heap (n + 1)) ∗
               (ctx ∗ tlsRes tls))) ?_
        refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)) ?_
        refine X86.sepConj_mono_left _ ?_
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ bufPtr)
        exact X86.pure_sepConj_intro_left ⟨hPos, hBound, hBufNz, hBufBd⟩ (X86.Entails.refl _)
    | succ rem'' =>
      have hNe : i + 1 ≠ n := by omega
      simp only [hNe, ↓reduceIte]
      have hRec := ih (i + 1) (by omega) (by omega) rb' hRbp' hRsp' hRdx' hRbx' hR14' hDf'
      refine X86.Reaches.mono_pre ?_ hRec
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((argvPtrsAt argvPtr dqArr (argPtrs.take i) ∗
              X86.ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (argPtrs[i]'hiP)) ∗
             (osStringsAt ArgBlock bufPtr (args.take i) ∗
              osStringExactOwn ArgBlock (bufPtr + BitVec.ofNat 64 (24 * i)) (args[i]'hi)) ∗
             (sepRange CStr 0 i ∗ CStr i) ∗ _)) ?_
      refine X86.Entails.trans (X86.sepConj_mono hJoinP
        (X86.sepConj_mono hJoinA (X86.sepConj_mono_left _ hJoinC))) ?_
      sep_perm

/-! ## 4. Prologue & Public `FnSpecAt` Theorems -/

/-- Prologue part 1 (`0x00 → 0x11`): carves the 104-byte stack frame, saves the 6 callee-saved
    registers, and adjusts `rsp` and `rbp`. -/
private theorem argsOs_prologue_save_frame {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb0 : X86Regs} {sretPtr : BitVec 64} {cap : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRdi : rb0.readReg64 .rdi = sretPtr)
    (hCap104 : 104 ≤ cap)
    (hDf0 : rb0.rflags.df = false) :
    let base := pl.atomAddr argsOsAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    X86.Reaches runCfg base
      (X86.codeAt base slice ∗ X86.regsOwn rb0 ∗ X86.stackBytes rsp0 cap)
      (fun pc' => ⌜pc' = base + 0x11#64⌝ ∗ X86.codeAt base slice ∗
        ∃ₛ rb8 : X86Regs,
          ⌜rb8.readReg64 .rbp = rbp ∧ rb8.readReg64 .rsp = rsp0 - 104#64 ∧
           rb8.readReg64 .rdi = sretPtr ∧ rb8.rflags.df = false⌝ ∗
          X86.regsOwn rb8 ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
          X86.ptsToUninit (rbp + (-0x58#64)) 8 ∗
          X86.ptsToUninit (rbp + (-0x50#64)) 8 ∗
          X86.ptsToUninit (rbp + (-0x48#64)) 8 ∗
          X86.ptsToUninit (rbp + (-0x40#64)) 8 ∗
          X86.ptsToUninit (rbp + (-0x38#64)) 8 ∗
          X86.ptsToUninit (rbp + (-0x30#64)) 8 ∗
          X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 rbp .full (rb0.readReg64 .rbp)) := by
  intro base rsp0 rbp
  have hB00 := argsOs_blk_loaded hreal 0x00 17 (by decide) (by omega) argsOs_blk00_eq
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (stack_frame_carve_104 hCap104))) ?_
  -- 0x00..0x0d: push rbp; mov rbp, rsp; push r15..rbx; sub rsp, 0x38
  have hP0 := step_push_reg64 (cfg := runCfg) (pc := base) (src := .rbp) (rb := rb0)
    (bs := [0x55#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP0; simp only [List.length] at hP0
  have hB00_0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_from_block hB00 (relOff := 0) (len := 1) (by decide) (by decide)
  refine step_bind hB00_0 hP0 (by sep_perm) ?_
  let rb1 := rb0.writeReg64 .rsp rbp
  have hP1 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64) (dst := .rbp) (src := .rsp)
    (rb := rb1) (bs := [0x48#8, 0x89#8, 0xe5#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP1
  rw [show rb1.readReg64 .rsp = rbp by simp [rb1, readReg64_writeReg64_self],
    show base + 1#64 + BitVec.ofNat 64 3 = base + 4#64 by rw [BitVec.add_assoc]; rfl] at hP1
  refine step_bind (codeAt_from_block hB00 (relOff := 1) (len := 3) (by decide) (by decide)) hP1 (by sep_perm) ?_
  let rb2 := rb1.writeReg64 .rbp rbp
  have hP2 := step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (src := .r15) (rb := rb2)
    (bs := [0x41#8, 0x57#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP2; simp only [List.length] at hP2
  rw [show rb2.readReg64 .rsp = rbp by
        dsimp only [rb2, rb1]
        rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .rsp), readReg64_writeReg64_self],
    show rb2.readReg64 .r15 = rb0.readReg64 .r15 by
        dsimp only [rb2, rb1]
        rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .r15),
            readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r15)],
    show rbp - 8#64 = rbp + (-0x08#64) by rw [BitVec.sub_eq_add_neg],
    show base + 4#64 + BitVec.ofNat 64 2 = base + 6#64 by rw [BitVec.add_assoc]; rfl] at hP2
  refine step_bind (codeAt_from_block hB00 (relOff := 4) (len := 2) (by decide) (by decide)) hP2 (by sep_perm) ?_
  let rb3 := rb2.writeReg64 .rsp (rbp + (-0x08#64))
  have hP3 := step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (src := .r14) (rb := rb3)
    (bs := [0x41#8, 0x56#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP3; simp only [List.length] at hP3
  rw [show rb3.readReg64 .rsp = rbp + (-0x08#64) by dsimp only [rb3]; rw [readReg64_writeReg64_self],
    show rb3.readReg64 .r14 = rb0.readReg64 .r14 by
        rw [show rb3.readReg64 .r14 = rb2.readReg64 .r14 by
              dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r14)]]
        dsimp only [rb2, rb1]
        rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .r14),
            readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r14)],
    show rbp + (-0x08#64) - 8#64 = rbp + (-0x10#64) by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    show base + 6#64 + BitVec.ofNat 64 2 = base + 8#64 by rw [BitVec.add_assoc]; rfl] at hP3
  refine step_bind (codeAt_from_block hB00 (relOff := 6) (len := 2) (by decide) (by decide)) hP3 (by sep_perm) ?_
  let rb4 := rb3.writeReg64 .rsp (rbp + (-0x10#64))
  have hP4 := step_push_reg64 (cfg := runCfg) (pc := base + 8#64) (src := .r13) (rb := rb4)
    (bs := [0x41#8, 0x55#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP4; simp only [List.length] at hP4
  rw [show rb4.readReg64 .rsp = rbp + (-0x10#64) by dsimp only [rb4]; rw [readReg64_writeReg64_self],
    show rb4.readReg64 .r13 = rb0.readReg64 .r13 by
        rw [show rb4.readReg64 .r13 = rb3.readReg64 .r13 by
              dsimp only [rb4]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r13)]]
        rw [show rb3.readReg64 .r13 = rb2.readReg64 .r13 by
              dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r13)]]
        dsimp only [rb2, rb1]
        rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .r13),
            readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r13)],
    show rbp + (-0x10#64) - 8#64 = rbp + (-0x18#64) by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    show base + 8#64 + BitVec.ofNat 64 2 = base + 10#64 by rw [BitVec.add_assoc]; rfl] at hP4
  refine step_bind (codeAt_from_block hB00 (relOff := 8) (len := 2) (by decide) (by decide)) hP4 (by sep_perm) ?_
  let rb5 := rb4.writeReg64 .rsp (rbp + (-0x18#64))
  have hP5 := step_push_reg64 (cfg := runCfg) (pc := base + 10#64) (src := .r12) (rb := rb5)
    (bs := [0x41#8, 0x54#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP5; simp only [List.length] at hP5
  rw [show rb5.readReg64 .rsp = rbp + (-0x18#64) by dsimp only [rb5]; rw [readReg64_writeReg64_self],
    show rb5.readReg64 .r12 = rb0.readReg64 .r12 by
        rw [show rb5.readReg64 .r12 = rb4.readReg64 .r12 by
              dsimp only [rb5]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r12)]]
        rw [show rb4.readReg64 .r12 = rb3.readReg64 .r12 by
              dsimp only [rb4]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r12)]]
        rw [show rb3.readReg64 .r12 = rb2.readReg64 .r12 by
              dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r12)]]
        dsimp only [rb2, rb1]
        rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .r12),
            readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .r12)],
    show rbp + (-0x18#64) - 8#64 = rbp + (-0x20#64) by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    show base + 10#64 + BitVec.ofNat 64 2 = base + 12#64 by rw [BitVec.add_assoc]; rfl] at hP5
  refine step_bind (codeAt_from_block hB00 (relOff := 10) (len := 2) (by decide) (by decide)) hP5 (by sep_perm) ?_
  let rb6 := rb5.writeReg64 .rsp (rbp + (-0x20#64))
  have hP6 := step_push_reg64 (cfg := runCfg) (pc := base + 12#64) (src := .rbx) (rb := rb6)
    (bs := [0x53#8]) (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP6; simp only [List.length] at hP6
  rw [show rb6.readReg64 .rsp = rbp + (-0x20#64) by dsimp only [rb6]; rw [readReg64_writeReg64_self],
    show rb6.readReg64 .rbx = rb0.readReg64 .rbx by
        rw [show rb6.readReg64 .rbx = rb5.readReg64 .rbx by
              dsimp only [rb6]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)]]
        rw [show rb5.readReg64 .rbx = rb4.readReg64 .rbx by
              dsimp only [rb5]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)]]
        rw [show rb4.readReg64 .rbx = rb3.readReg64 .rbx by
              dsimp only [rb4]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)]]
        rw [show rb3.readReg64 .rbx = rb2.readReg64 .rbx by
              dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)]]
        dsimp only [rb2, rb1]
        rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .rbx),
            readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbx)],
    show rbp + (-0x20#64) - 8#64 = rbp + (-0x28#64) by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    show base + 12#64 + BitVec.ofNat 64 1 = base + 13#64 by rw [BitVec.add_assoc]; rfl] at hP6
  refine step_bind (codeAt_from_block hB00 (relOff := 12) (len := 1) (by decide) (by decide)) hP6 (by sep_perm) ?_
  let rb7 := rb6.writeReg64 .rsp (rbp + (-0x28#64))
  have hP7 := step_sub_reg64_imm (cfg := runCfg) (pc := base + 13#64) (imm := 0x38#64)
    (r := .rsp) (rb := rb7) (bs := [0x48#8, 0x83#8, 0xec#8, 0x38#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hP7; simp only [List.length] at hP7
  rw [show rb7.readReg64 .rsp = rbp + (-0x28#64) by dsimp only [rb7]; rw [readReg64_writeReg64_self],
    show rbp + (-0x28#64) - 0x38#64 = rsp0 - 104#64 by
      simp only [rbp, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    show base + 13#64 + BitVec.ofNat 64 4 = base + 0x11#64 by rw [BitVec.add_assoc]; rfl] at hP7
  have hWith := step_with_code (C := X86.codeAt base slice)
    (codeAt_from_block hB00 (relOff := 13) (len := 4) (by decide) (by decide)) hP7
  let rb8 := (rb7.writeReg64 .rsp (rsp0 - 104#64)).setRFlags
    (computeSub .Q64 (rbp + (-0x28#64)) 0x38#64 false rb7.rflags.df).2
  have hInv : rb8.readReg64 .rbp = rbp ∧ rb8.readReg64 .rsp = rsp0 - 104#64 ∧
      rb8.readReg64 .rdi = sretPtr ∧ rb8.rflags.df = false := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show rb8.readReg64 .rbp = rb7.readReg64 .rbp by
            dsimp only [rb8]
            rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbp)]]
      rw [show rb7.readReg64 .rbp = rb6.readReg64 .rbp by
            dsimp only [rb7]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbp)]]
      rw [show rb6.readReg64 .rbp = rb5.readReg64 .rbp by
            dsimp only [rb6]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbp)]]
      rw [show rb5.readReg64 .rbp = rb4.readReg64 .rbp by
            dsimp only [rb5]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbp)]]
      rw [show rb4.readReg64 .rbp = rb3.readReg64 .rbp by
            dsimp only [rb4]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbp)]]
      rw [show rb3.readReg64 .rbp = rb2.readReg64 .rbp by
            dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rbp)]]
      dsimp only [rb2]; rw [readReg64_writeReg64_self]
    · dsimp only [rb8]; rw [readReg64_setRFlags, readReg64_writeReg64_self]
    · rw [show rb8.readReg64 .rdi = rb7.readReg64 .rdi by
            dsimp only [rb8]
            rw [readReg64_setRFlags, readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rdi)]]
      rw [show rb7.readReg64 .rdi = rb6.readReg64 .rdi by
            dsimp only [rb7]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rdi)]]
      rw [show rb6.readReg64 .rdi = rb5.readReg64 .rdi by
            dsimp only [rb6]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rdi)]]
      rw [show rb5.readReg64 .rdi = rb4.readReg64 .rdi by
            dsimp only [rb5]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rdi)]]
      rw [show rb4.readReg64 .rdi = rb3.readReg64 .rdi by
            dsimp only [rb4]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rdi)]]
      rw [show rb3.readReg64 .rdi = rb2.readReg64 .rdi by
            dsimp only [rb3]; rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rdi)]]
      dsimp only [rb2, rb1]
      rw [readReg64_writeReg64_of_ne _ (by decide : Reg64.rbp ≠ .rdi),
          readReg64_writeReg64_of_ne _ (by decide : Reg64.rsp ≠ .rdi)]
      exact hRdi
    · dsimp only [rb8]; rw [rflags_setRFlags, df_computeSub]
      rw [show rb7.rflags = rb6.rflags by dsimp only [rb7]; rw [rflags_writeReg64]]
      rw [show rb6.rflags = rb5.rflags by dsimp only [rb6]; rw [rflags_writeReg64]]
      rw [show rb5.rflags = rb4.rflags by dsimp only [rb5]; rw [rflags_writeReg64]]
      rw [show rb4.rflags = rb3.rflags by dsimp only [rb4]; rw [rflags_writeReg64]]
      rw [show rb3.rflags = rb2.rflags by dsimp only [rb3]; rw [rflags_writeReg64]]
      rw [show rb2.rflags = rb1.rflags by dsimp only [rb2]; rw [rflags_writeReg64]]
      dsimp only [rb1]; rw [rflags_writeReg64]
      exact hDf0
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame _ hWith)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜pc' = base + 0x11#64⌝ ∗ X86.codeAt base slice ∗ (X86.regsOwn rb8 ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb8)
  exact X86.pure_sepConj_intro_left hInv (by sep_perm)

/-- Prologue part 2 (`0x11 → 0x9c`): loads `ARGV`/`ARGC`, checks bounds, calls the alloc shim,
    and allocates the outer `24 * n`-byte `OsString` buffer. -/
private theorem argsOs_prologue_load_alloc {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {BufBlock : BitVec 64 → Nat → X86.SepProp}
    {rb8 : X86Regs} {rbp rsp0 sretPtr argvPtr : BitVec 64} {dqArgc dqArgv : Dfrac}
    {Heap0 Heap1 : X86.SepProp} {cap calleeStackNeed n : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hArgvNz : argvPtr ≠ 0#64) (hPos : 0 < n) (hBound : 24 * n < 2 ^ 62)
    (hAlign : X86.rspAligned16 (rsp0 - 104#64))
    (hRspGe : 8 ≤ (rsp0 - 104#64).toNat)
    (hCap : calleeStackNeed + 8 ≤ cap - 104)
    (hrb8_rbp : rb8.readReg64 .rbp = rbp)
    (hrb8_rsp : rb8.readReg64 .rsp = rsp0 - 104#64)
    (hrb8_rdi : rb8.readReg64 .rdi = sretPtr)
    (hrb8_df : rb8.rflags.df = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (argsOsNoAllocShimFnSpec calleeStackNeed tls))
    (hAllocOuter : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (argsOsAllocFnSpec (24 * n) 8 Heap0
        (fun p => BufBlock p (24 * n) ∗ X86.ptsToUninit p (24 * n) ∗ Heap1)
        calleeStackNeed tls)) :
    let base := pl.atomAddr argsOsAtom.id
    X86.Reaches runCfg (base + 0x11#64)
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb8 ∗
        X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
        X86.ptsToUninit (rbp + (-0x58#64)) 8 ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
        Heap0)
      (fun pc' => ⌜pc' = base + 0x9c#64⌝ ∗ X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
        ∃ₛ bufPtr : BitVec 64, ∃ₛ rb22 : X86Regs,
          ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 24 * n ≤ 2 ^ 64 ∧
           rb22.readReg64 .rax = bufPtr ∧ rb22.readReg64 .rbx = sretPtr ∧
           rb22.readReg64 .rbp = rbp ∧ rb22.readReg64 .rsp = rsp0 - 104#64 ∧
           rb22.readReg64 .r12 = BitVec.ofNat 64 n ∧
           rb22.readReg64 .r14 = BitVec.ofNat 64 (24 * n) ∧
           rb22.rflags.df = false⌝ ∗
          X86.regsOwn rb22 ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
          BufBlock bufPtr (24 * n) ∗
          X86.ptsToUninit bufPtr (24 * n) ∗
          Heap1) := by
  intro base
  have hB18 := argsOs_blk_loaded hreal 0x18 19 (by decide) (by omega) argsOs_blk18_eq
  have hB32 := argsOs_blk_loaded hreal 0x32 17 (by decide) (by omega) argsOs_blk32_eq
  have hB7d := argsOs_blk_loaded hreal 0x7d 8 (by decide) (by omega) argsOs_blk7d_eq
  have hB8e := argsOs_blk_loaded hreal 0x8e 5 (by decide) (by omega) argsOs_blk8e_eq
  -- 0x11: mov rax, [ARGV] (PC32)
  have hP8 := argsOs_pc32_mov_rax (cfg := runCfg) (pl := pl) (slice := slice)
    (rb := rb8) (q := dqArgv) (v := argvPtr) hreal hNoExt
  refine reaches_bind_frame hP8 (by sep_perm) ?_
  let rb9 := rb8.writeReg64 .rax argvPtr
  -- 0x18: mov [rbp - 0x58], rax; 0x1c: test rax, rax; 0x1f: je +0x2a (not taken); 0x21: movabs rax, 0x5555...5
  have hP9 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0x18#64) (disp := -0x58#64)
    (base := .rbp) (src := .rax) (rb := rb9) (bs := [0x48#8, 0x89#8, 0x45#8, 0xa8#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb9, readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rbp),
    readReg64_writeReg64_self, hrb8_rbp] at hP9
  rw [show base + 0x18#64 + BitVec.ofNat 64 4 = base + 0x1c#64 by bv_omega] at hP9
  refine step_bind (codeAt_from_block hB18 (relOff := 0) (len := 4) (by decide) (by decide)) hP9 (by sep_perm) ?_
  have hP10 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x1c#64) (r1 := .rax) (r2 := .rax)
    (rb := rb9) (bs := [0x48#8, 0x85#8, 0xc0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb9, readReg64_writeReg64_self] at hP10
  rw [show base + 0x1c#64 + BitVec.ofNat 64 3 = base + 0x1f#64 by bv_omega] at hP10
  refine step_bind_exists_pure (codeAt_from_block hB18 (relOff := 4) (len := 3) (by decide) (by decide))
    hP10 (by sep_perm) fun rb10 hAg10 => ?_
  have hrb10_reg : ∀ r : Reg64, rb10.readReg64 r = rb9.readReg64 r := fun r =>
    (agreeExcept_preserves_reg (zero16_getLsbD r) hAg10).symm
  have hrb10_zf : rb10.rflags.zf = false := by
    have hz := (agreeExcept_preserves_zf (by decide) hAg10).symm
    simp only [X86Regs.setRFlags, zf_test64] at hz; rw [hz, beq_eq_false_iff_ne.mpr hArgvNz]
  have hrb10_df : rb10.rflags.df = false := by
    have hd := (agreeExcept_preserves_df hAg10).symm
    simp only [X86Regs.setRFlags, df_test64] at hd; rw [hd]; exact hrb8_df
  have hP11 := step_jcc_rel (cfg := runCfg) (pc := base + 0x1f#64) (disp := 0x2a#64) (cc := .e)
    (rb := rb10) (bs := [0x74#8, 0x2a#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, X86.evalCond, hrb10_zf, Bool.false_eq_true, ↓reduceIte] at hP11
  rw [show base + 0x1f#64 + BitVec.ofNat 64 2 = base + 0x21#64 by bv_omega] at hP11
  refine step_bind (codeAt_from_block hB18 (relOff := 7) (len := 2) (by decide) (by decide)) hP11 (by sep_perm) ?_
  have hP12 := step_movabs_reg64 (cfg := runCfg) (pc := base + 0x21#64) (imm := 0x0555555555555555#64)
    (dst := .rax) (rb := rb10)
    (bs := [0x48#8, 0xb8#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x55#8, 0x05#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP12
  rw [show base + 0x21#64 + BitVec.ofNat 64 10 = base + 0x2b#64 by bv_omega] at hP12
  refine step_bind (codeAt_from_block hB18 (relOff := 9) (len := 10) (by decide) (by decide)) hP12 (by sep_perm) ?_
  let rb11 := rb10.writeReg64 .rax 0x0555555555555555#64
  -- 0x2b: mov r12, [ARGC] (PC32)
  have hP13 := argsOs_pc32_mov_r12 (cfg := runCfg) (pl := pl) (slice := slice)
    (rb := rb11) (q := dqArgc) (v := BitVec.ofNat 64 n) hreal hNoExt
  refine reaches_bind_frame hP13 (by sep_perm) ?_
  let rb12 := rb11.writeReg64 .r12 (BitVec.ofNat 64 n)
  -- 0x32: lea rcx, [r12*8]; 0x3a: lea rsi, [rcx + rcx*2]; 0x3e: cmp r12, rax; 0x41: jbe +0x3a → 0x7d
  have hP14 := step_lea_mem64 (cfg := runCfg) (pc := base + 0x32#64)
    (m := { base := none, index := some (.r12, .s8), disp := 0#64 })
    (dst := .rcx) (rb := rb12) (v := BitVec.ofNat 64 (8 * n))
    (bs := [0x4a#8, 0x8d#8, 0x0c#8, 0xe5#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
    (fun s hrb _ => by
      have hr12 : s.readReg64 .r12 = BitVec.ofNat 64 n := by
        change (X86Regs.ofState s).readReg64 .r12 = _; rw [hrb]; simp [rb12, readReg64_writeReg64_self]
      simp only [evalEffectiveOffset, Scale.shift, Bool.false_eq_true, ↓reduceIte,
        BitVec.zero_add, BitVec.add_zero, hr12, BitVec.ofNat_mul]; bv_omega)
  simp only [List.length] at hP14
  rw [show base + 0x32#64 + BitVec.ofNat 64 8 = base + 0x3a#64 by bv_omega] at hP14
  refine step_bind (codeAt_from_block hB32 (relOff := 0) (len := 8) (by decide) (by decide)) hP14 (by sep_perm) ?_
  let rb13 := rb12.writeReg64 .rcx (BitVec.ofNat 64 (8 * n))
  have hP15 := step_lea_mem64 (cfg := runCfg) (pc := base + 0x3a#64)
    (m := { base := some .rcx, index := some (.rcx, .s2), disp := 0#64 })
    (dst := .rsi) (rb := rb13) (v := BitVec.ofNat 64 (24 * n))
    (bs := [0x48#8, 0x8d#8, 0x34#8, 0x49#8]) (hNoExt _) (by decide) (by decide) (by decide)
    (fun s hrb _ => by
      have hrcx : s.readReg64 .rcx = BitVec.ofNat 64 (8 * n) := by
        change (X86Regs.ofState s).readReg64 .rcx = _; rw [hrb]; simp [rb13, readReg64_writeReg64_self]
      simp only [evalEffectiveOffset, Scale.shift, Bool.false_eq_true, ↓reduceIte,
        BitVec.add_zero, hrcx, BitVec.ofNat_mul]; bv_omega)
  simp only [List.length] at hP15
  rw [show base + 0x3a#64 + BitVec.ofNat 64 4 = base + 0x3e#64 by bv_omega] at hP15
  refine step_bind (codeAt_from_block hB32 (relOff := 8) (len := 4) (by decide) (by decide)) hP15 (by sep_perm) ?_
  let rb14 := rb13.writeReg64 .rsi (BitVec.ofNat 64 (24 * n))
  have hrb14_r12 : rb14.readReg64 .r12 = BitVec.ofNat 64 n := by
    simp [rb14, rb13, rb12, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hrb14_rax : rb14.readReg64 .rax = 0x0555555555555555#64 := by
    simp [rb14, rb13, rb12, rb11, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hP16 := step_cmp_reg64_reg64 (cfg := runCfg) (pc := base + 0x3e#64) (r1 := .r12) (r2 := .rax)
    (rb := rb14) (bs := [0x49#8, 0x39#8, 0xc4#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb14_r12, hrb14_rax] at hP16
  rw [show base + 0x3e#64 + BitVec.ofNat 64 3 = base + 0x41#64 by bv_omega] at hP16
  refine step_bind (codeAt_from_block hB32 (relOff := 12) (len := 3) (by decide) (by decide)) hP16 (by sep_perm) ?_
  let rb15 := rb14.setRFlags (computeSub .Q64 (BitVec.ofNat 64 n) 0x0555555555555555#64 false rb14.rflags.df).2
  have hP17 := step_jcc_rel (cfg := runCfg) (pc := base + 0x41#64) (disp := 0x3a#64) (cc := .be)
    (rb := rb15) (bs := [0x76#8, 0x3a#8]) (hNoExt _) (by decide) (by decide) (by decide)
  have hBe : X86.evalCond .be rb15.rflags = true := by
    refine evalCond_be_cmp64 ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change n ≤ 0x0555555555555555; omega
  simp only [List.length, hBe, ↓reduceIte] at hP17
  rw [show base + 0x41#64 + BitVec.ofNat 64 2 + 0x3a#64 = base + 0x7d#64 by bv_omega] at hP17
  refine step_bind (codeAt_from_block hB32 (relOff := 15) (len := 2) (by decide) (by decide)) hP17 (by sep_perm) ?_
  -- 0x7d: test rsi, rsi; 0x80: je +0x32 (not taken); 0x82: mov rbx, rdi; 0x85: mov r14, rsi (pre-GOT)
  have hrb15_rsi : rb15.readReg64 .rsi = BitVec.ofNat 64 (24 * n) := by
    simp [rb15, rb14, readReg64_setRFlags, readReg64_writeReg64_self]
  have hrb15_df : rb15.rflags.df = false := by
    simp [rb15, rb14, rb13, rb12, rb11, rflags_setRFlags, rflags_writeReg64, df_computeSub, hrb10_df]
  have hP18 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0x7d#64) (r1 := .rsi) (r2 := .rsi)
    (rb := rb15) (bs := [0x48#8, 0x85#8, 0xf6#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb15_rsi] at hP18
  rw [show base + 0x7d#64 + BitVec.ofNat 64 3 = base + 0x80#64 by bv_omega] at hP18
  refine step_bind_exists_pure (codeAt_from_block hB7d (relOff := 0) (len := 3) (by decide) (by decide))
    hP18 (by sep_perm) fun rb16 hAg16 => ?_
  have hrb16_reg : ∀ r : Reg64, rb16.readReg64 r = rb15.readReg64 r := fun r =>
    (agreeExcept_preserves_reg (zero16_getLsbD r) hAg16).symm
  have h24nNe0 : BitVec.ofNat 64 (24 * n) ≠ 0#64 := fun h => by
    have := (bv64_ofNat_eq_iff (by omega) (by omega)).mp h; omega
  have hrb16_zf : rb16.rflags.zf = false := by
    have hz := (agreeExcept_preserves_zf (by decide) hAg16).symm
    simp only [X86Regs.setRFlags, zf_test64] at hz; rw [hz, beq_eq_false_iff_ne.mpr h24nNe0]
  have hrb16_df : rb16.rflags.df = false := by
    have hd := (agreeExcept_preserves_df hAg16).symm
    simp only [X86Regs.setRFlags, df_test64] at hd; rw [hd]; exact hrb15_df
  have hP19 := step_jcc_rel (cfg := runCfg) (pc := base + 0x80#64) (disp := 0x32#64) (cc := .e)
    (rb := rb16) (bs := [0x74#8, 0x32#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, X86.evalCond, hrb16_zf, Bool.false_eq_true, ↓reduceIte] at hP19
  rw [show base + 0x80#64 + BitVec.ofNat 64 2 = base + 0x82#64 by bv_omega] at hP19
  refine step_bind (codeAt_from_block hB7d (relOff := 3) (len := 2) (by decide) (by decide)) hP19 (by sep_perm) ?_
  have hrb16_rdi : rb16.readReg64 .rdi = sretPtr := by
    rw [hrb16_reg]; simp [rb15, rb14, rb13, rb12, rb11, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hrb10_reg, rb9, hrb8_rdi]
  have hrb16_rsi : rb16.readReg64 .rsi = BitVec.ofNat 64 (24 * n) := by rw [hrb16_reg]; exact hrb15_rsi
  have hrb16_rbp : rb16.readReg64 .rbp = rbp := by
    rw [hrb16_reg]; simp [rb15, rb14, rb13, rb12, rb11, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hrb10_reg, rb9, hrb8_rbp]
  have hrb16_rsp : rb16.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb16_reg]; simp [rb15, rb14, rb13, rb12, rb11, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hrb10_reg, rb9, hrb8_rsp]
  have hrb16_r12 : rb16.readReg64 .r12 = BitVec.ofNat 64 n := by
    rw [hrb16_reg]; simp [rb15, readReg64_setRFlags, hrb14_r12]
  have hP20 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x82#64) (dst := .rbx) (src := .rdi)
    (rb := rb16) (bs := [0x48#8, 0x89#8, 0xfb#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb16_rdi] at hP20
  rw [show base + 0x82#64 + BitVec.ofNat 64 3 = base + 0x85#64 by bv_omega] at hP20
  refine step_bind (codeAt_from_block hB7d (relOff := 5) (len := 3) (by decide) (by decide)) hP20 (by sep_perm) ?_
  let rb17 := rb16.writeReg64 .rbx sretPtr
  have hPre3 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x85#64) [0x49#8, 0x89#8, 0xf6#8] :=
    argsOs_code_preGot_at hreal 0x85 3 3 (by decide) (by omega) (by decide) (by decide)
      (by decide) (by omega) (by decide) argsOs_got88_eq argsOs_preGot85_eq
  have hP21 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x85#64) (dst := .r14) (src := .rsi)
    (rb := rb17) (bs := [0x49#8, 0x89#8, 0xf6#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb17, readReg64_writeReg64_of_ne _ (by decide : Reg64.rbx ≠ .rsi),
    hrb16_rsi] at hP21
  rw [show base + 0x85#64 + BitVec.ofNat 64 3 = base + 0x88#64 by bv_omega] at hP21
  refine step_bind hPre3 hP21 (by sep_perm) ?_
  let rb18 := rb17.writeReg64 .r14 (BitVec.ofNat 64 (24 * n))
  have hrb18_rsp : rb18.readReg64 .rsp = rsp0 - 104#64 := by
    simp [rb18, rb17, readReg64_writeReg64_of_ne, hrb16_rsp]
  -- 0x88: call *rustNoAllocShimSym@GOTPCREL(%rip) (reloc[3] at 138)
  have hCallShim := argsOs_got_call_step (runCfg := runCfg) (pl := pl) (slice := slice)
    (ctx := ctx) (fnSpec := argsOsNoAllocShimFnSpec calleeStackNeed tls)
    (rb := rb18) (cap := cap - 104) (off := 0x88) (sym := rustNoAllocShimSym) (k := 3)
    hreal hNoExt (by decide) (by decide) (by decide) (by decide) (by decide)
    argsOs_got88_eq (by omega) hShimGot rsp_not_in_sysv6Cc_argLocs
    (by rw [hrb18_rsp]; exact hAlign) (by rw [hrb18_rsp]; exact hRspGe) hrb16_df hCap hShim
  rw [hrb18_rsp, show (0x88 : Nat) + 6 = 0x8e from rfl] at hCallShim
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (ctx ∗ tlsRes tls ∗ _)) ?_
  refine reaches_bind_call_exists_pure hCallShim (by
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ X86.emp ∗ _ ∗ _ ∗ X86.emp) ∗ _); sep_perm) fun rb19 ⟨hrb19_rsp, hPres19⟩ => ?_
  rw [← hrb18_rsp] at hPres19
  rcases sysvPreserved_callee_regs hPres19 with ⟨hrb19_rbx, hrb19_rbp, hrb19_r12, _, hrb19_r14, _, hrb19_df⟩
  simp only [rb18, rb17, rflags_writeReg64, readReg64_writeReg64_self,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rbx ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.r14 ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rbx ≠ .r12),
    hrb16_rbp, hrb16_r12, hrb16_df] at hrb19_rbx hrb19_rbp hrb19_r12 hrb19_r14 hrb19_df
  -- 0x8e: mov esi, 8; 0x93: mov rdi, r14 (pre-GOT before reloc[4] at 152)
  have hP22 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x8e#64) (imm := 8#64)
    (dst := .rsi) (rb := rb19) (bs := [0xbe#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP22
  rw [show base + 0x8e#64 + BitVec.ofNat 64 5 = base + 0x93#64 by bv_omega] at hP22
  refine step_bind (codeAt_from_block hB8e (relOff := 0) (len := 5) (by decide) (by decide)) hP22 (by sep_perm) ?_
  let rb20 := rb19.writeReg64 .rsi (((8#64 : BitVec 64).truncate 32).zeroExtend 64)
  have hPre4 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x93#64) [0x4c#8, 0x89#8, 0xf7#8] :=
    argsOs_code_preGot_at hreal 0x93 3 4 (by decide) (by omega) (by decide) (by decide)
      (by decide) (by omega) (by decide) argsOs_got96_eq argsOs_preGot93_eq
  have hP23 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x93#64) (dst := .rdi) (src := .r14)
    (rb := rb20) (bs := [0x4c#8, 0x89#8, 0xf7#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb20, readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r14),
    hrb19_r14] at hP23
  rw [show base + 0x93#64 + BitVec.ofNat 64 3 = base + 0x96#64 by bv_omega] at hP23
  refine step_bind hPre4 hP23 (by sep_perm) ?_
  let rb21 := rb20.writeReg64 .rdi (BitVec.ofNat 64 (24 * n))
  have hrb21_rsp : rb21.readReg64 .rsp = rsp0 - 104#64 := by
    simp [rb21, rb20, readReg64_writeReg64_of_ne, hrb19_rsp]
  -- 0x96: call *rustAllocSym@GOTPCREL(%rip) (reloc[4] at 152)
  have hCallAlloc := argsOs_got_call_step (runCfg := runCfg) (pl := pl) (slice := slice)
    (ctx := ctx)
    (fnSpec := argsOsAllocFnSpec (24 * n) 8 Heap0
      (fun p => BufBlock p (24 * n) ∗ X86.ptsToUninit p (24 * n) ∗ Heap1)
      calleeStackNeed tls)
    (rb := rb21) (cap := cap - 104) (off := 0x96) (sym := rustAllocSym) (k := 4)
    hreal hNoExt (by decide) (by decide) (by decide) (by decide) (by decide)
    argsOs_got96_eq (by omega) hAllocGot rsp_not_in_sysv6Cc_argLocs
    (by rw [hrb21_rsp]; exact hAlign) (by rw [hrb21_rsp]; exact hRspGe) hrb19_df hCap hAllocOuter
  have hAllocPre : Heap0 ⊢
      (argsOsAllocFnSpec (24 * n) 8 Heap0
        (fun p => BufBlock p (24 * n) ∗ X86.ptsToUninit p (24 * n) ∗ Heap1)
        calleeStackNeed tls).spec.pre (readCallConvArgs sysv6Cc rb21) := by
    rw [Helpers.readCallConvArgs_sysv6]
    dsimp only [argsOsAllocFnSpec]
    have h21di : rb21.readReg64 .rdi = BitVec.ofNat 64 (24 * n) := readReg64_writeReg64_self _ _ _
    have h21si : rb21.readReg64 .rsi = 8#64 := by
      simp [rb21, rb20, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
    rw [h21di, h21si]
    exact X86.pure_sepConj_intro_left ⟨rfl, rfl⟩ (X86.Entails.refl _)
  rw [hrb21_rsp, show (0x96 : Nat) + 6 = 0x9c from rfl] at hCallAlloc
  refine X86.Reaches.conseq (by
    have hd := X86.Entails.of_eq (X86.pers_dup ctx)
    have hdt := X86.Entails.of_eq (X86.pers_dup (tlsRes tls))
    refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ tlsRes tls ∗ Heap0 ∗ _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono hd (X86.sepConj_mono hdt (X86.sepConj_mono_left _ hAllocPre))) ?_
    change _ ⊢ ((_ ∗ _ ∗ _ ∗ X86.emp ∗ _ ∗ _ ∗ _) ∗ _); sep_perm) (fun pc' => ?_) (X86.Reaches.frame
    (ctx ∗ tlsRes tls ∗ X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
     X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
     X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr) hCallAlloc)
  conv => lhs; simp only [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun rb22 => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜pc' = base + 0x9c#64⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hPc => ?_
  conv => lhs; simp only [argsOsAllocFnSpec, readCallConvRets_sysv6,
    X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun bufPtr => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜rb22.readReg64 .rsp = rsp0 - 104#64 ∧
          SysvPreserved sysv6Cc (rb21.writeReg64 .rsp (rsp0 - 104#64 - 8#64)) rb22⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hrb22_rsp, hPres22⟩ => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜[Val.int .w64 (rb22.readReg64 .rax)] = [Val.int .w64 bufPtr] ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + 24 * n ≤ 2 ^ 64⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨hRet22, hBufNz, hBufBd⟩ => ?_
  have hrb22_rax : rb22.readReg64 .rax = bufPtr := eq_of_heq (Val.int.inj (List.cons.inj hRet22).1).2
  rw [← hrb21_rsp] at hPres22
  rcases sysvPreserved_callee_regs hPres22 with ⟨hrb22_rbx, hrb22_rbp, hrb22_r12, _, hrb22_r14, _, hrb22_df⟩
  simp only [rb21, rb20, rflags_writeReg64,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r14),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .rbp),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r14),
    hrb19_rbx, hrb19_rbp, hrb19_r12, hrb19_r14, hrb19_df]
    at hrb22_rbx hrb22_rbp hrb22_r12 hrb22_r14 hrb22_df
  refine X86.pure_sepConj_intro_left hPc ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ bufPtr)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb22)
  exact X86.pure_sepConj_intro_left
    ⟨hBufNz, hBufBd, hrb22_rax, hrb22_rbx, hrb22_rbp, hrb22_rsp, hrb22_r12, hrb22_r14, hrb22_df⟩
    (by sep_perm)

/-- Prologue part 3 (`0x9c → 0x116`): validates `bufPtr ≠ 0`, initializes the stack `Vec`
    header and saved `sretPtr`/`argc`, initializes loop registers, and jumps to `0x116`. -/
private theorem argsOs_prologue_init_vec {runCfg : RunCfg} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {rb22 : X86Regs} {rbp rsp0 sretPtr bufPtr : BitVec 64} {n : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPos : 0 < n) (hBound : 24 * n < 2 ^ 62) (hBufNz : bufPtr ≠ 0#64)
    (hrb22_rax : rb22.readReg64 .rax = bufPtr)
    (hrb22_rbx : rb22.readReg64 .rbx = sretPtr)
    (hrb22_rbp : rb22.readReg64 .rbp = rbp)
    (hrb22_rsp : rb22.readReg64 .rsp = rsp0 - 104#64)
    (hrb22_r12 : rb22.readReg64 .r12 = BitVec.ofNat 64 n)
    (hrb22_r14 : rb22.readReg64 .r14 = BitVec.ofNat 64 (24 * n))
    (hrb22_df : rb22.rflags.df = false) :
    let base := pl.atomAddr argsOsAtom.id
    X86.Reaches runCfg (base + 0x9c#64)
      (X86.codeAt base slice ∗ X86.regsOwn rb22 ∗
        X86.ptsToUninit (rbp + (-0x50#64)) 8 ∗
        X86.ptsToUninit (rbp + (-0x48#64)) 8 ∗
        X86.ptsToUninit (rbp + (-0x40#64)) 8 ∗
        X86.ptsToUninit (rbp + (-0x38#64)) 8 ∗
        X86.ptsToUninit (rbp + (-0x30#64)) 8)
      (fun pc' => ⌜pc' = base + 0x116#64⌝ ∗ X86.codeAt base slice ∗
        ∃ₛ rb31 : X86Regs,
          ⌜rb31.readReg64 .rbp = rbp ∧ rb31.readReg64 .rsp = rsp0 - 104#64 ∧
           rb31.readReg64 .rdx = bufPtr ∧ rb31.readReg64 .rbx = 0#64 ∧
           rb31.readReg64 .r14 = 2#64 ∧ rb31.rflags.df = false⌝ ∗
          X86.regsOwn rb31 ∗
          X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
          X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
          X86.ptsToU64 (rbp + (-0x30#64)) .full 0#64) := by
  intro base
  have hB9c := argsOs_blk_loaded hreal 0x9c 22 (by decide) (by omega) argsOs_blk9c_eq
  have hBbe := argsOs_blk_loaded hreal 0xbe 43 (by decide) (by omega) argsOs_blkBe_eq
  -- 0x9c..0xb0: mov edi, 8; mov rsi, r14; mov rcx, rbx; mov rdx, rax; mov rax, r12; test rdx, rdx; jne → 0xbe
  have hP24 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0x9c#64) (imm := 8#64)
    (dst := .rdi) (rb := rb22) (bs := [0xbf#8, 0x08#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP24
  rw [show base + 0x9c#64 + BitVec.ofNat 64 5 = base + 0xa1#64 by bv_omega] at hP24
  refine step_bind (codeAt_from_block hB9c (relOff := 0) (len := 5) (by decide) (by decide)) hP24 (by sep_perm) ?_
  let rb23 := rb22.writeReg64 .rdi (((8#64 : BitVec 64).truncate 32).zeroExtend 64)
  have hP25 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa1#64) (dst := .rsi) (src := .r14)
    (rb := rb23) (bs := [0x4c#8, 0x89#8, 0xf6#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb23, readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r14),
    hrb22_r14] at hP25
  rw [show base + 0xa1#64 + BitVec.ofNat 64 3 = base + 0xa4#64 by bv_omega] at hP25
  refine step_bind (codeAt_from_block hB9c (relOff := 5) (len := 3) (by decide) (by decide)) hP25 (by sep_perm) ?_
  let rb24 := rb23.writeReg64 .rsi (BitVec.ofNat 64 (24 * n))
  have hP26 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa4#64) (dst := .rcx) (src := .rbx)
    (rb := rb24) (bs := [0x48#8, 0x89#8, 0xd9#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb24, rb23,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .rbx),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rbx), hrb22_rbx] at hP26
  rw [show base + 0xa4#64 + BitVec.ofNat 64 3 = base + 0xa7#64 by bv_omega] at hP26
  refine step_bind (codeAt_from_block hB9c (relOff := 8) (len := 3) (by decide) (by decide)) hP26 (by sep_perm) ?_
  let rb25 := rb24.writeReg64 .rcx sretPtr
  have hP27 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xa7#64) (dst := .rdx) (src := .rax)
    (rb := rb25) (bs := [0x48#8, 0x89#8, 0xc2#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb25, rb24, rb23,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .rax),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .rax),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .rax), hrb22_rax] at hP27
  rw [show base + 0xa7#64 + BitVec.ofNat 64 3 = base + 0xaa#64 by bv_omega] at hP27
  refine step_bind (codeAt_from_block hB9c (relOff := 11) (len := 3) (by decide) (by decide)) hP27 (by sep_perm) ?_
  let rb26 := rb25.writeReg64 .rdx bufPtr
  have hP28 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0xaa#64) (dst := .rax) (src := .r12)
    (rb := rb26) (bs := [0x4c#8, 0x89#8, 0xe0#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb26, rb25, rb24, rb23,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdx ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rcx ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rsi ≠ .r12),
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rdi ≠ .r12), hrb22_r12] at hP28
  rw [show base + 0xaa#64 + BitVec.ofNat 64 3 = base + 0xad#64 by bv_omega] at hP28
  refine step_bind (codeAt_from_block hB9c (relOff := 14) (len := 3) (by decide) (by decide)) hP28 (by sep_perm) ?_
  let rb27 := rb26.writeReg64 .rax (BitVec.ofNat 64 n)
  have hP29 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0xad#64) (r1 := .rdx) (r2 := .rdx)
    (rb := rb27) (bs := [0x48#8, 0x85#8, 0xd2#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, rb27, rb26,
    readReg64_writeReg64_of_ne _ (by decide : Reg64.rax ≠ .rdx), readReg64_writeReg64_self] at hP29
  rw [show base + 0xad#64 + BitVec.ofNat 64 3 = base + 0xb0#64 by bv_omega] at hP29
  refine step_bind_exists_pure (codeAt_from_block hB9c (relOff := 17) (len := 3) (by decide) (by decide))
    hP29 (by sep_perm) fun rb28 hAg28 => ?_
  have hrb28_reg : ∀ r : Reg64, rb28.readReg64 r = rb27.readReg64 r := fun r =>
    (agreeExcept_preserves_reg (zero16_getLsbD r) hAg28).symm
  have hrb28_zf : rb28.rflags.zf = false := by
    have hz := (agreeExcept_preserves_zf (by decide) hAg28).symm
    simp only [X86Regs.setRFlags, zf_test64] at hz; rw [hz, beq_eq_false_iff_ne.mpr hBufNz]
  have hrb28_df : rb28.rflags.df = false := by
    have hd := (agreeExcept_preserves_df hAg28).symm
    simp only [X86Regs.setRFlags, df_test64] at hd; rw [hd]; exact hrb22_df
  have hP30 := step_jcc_rel (cfg := runCfg) (pc := base + 0xb0#64) (disp := 0x0c#64) (cc := .ne)
    (rb := rb28) (bs := [0x75#8, 0x0c#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, X86.evalCond, hrb28_zf, Bool.not_false, ↓reduceIte] at hP30
  rw [show base + 0xb0#64 + BitVec.ofNat 64 2 + 0x0c#64 = base + 0xbe#64 by bv_omega] at hP30
  refine step_bind (codeAt_from_block hB9c (relOff := 20) (len := 2) (by decide) (by decide)) hP30 (by sep_perm) ?_
  -- 0xbe..0xe7: init stack Vec header (cap, ptr, len=0), test r12, save sretPtr, r14:=2, rbx:=0, save argc, jmp 0x116
  have hrb28_rbp : rb28.readReg64 .rbp = rbp := by
    rw [hrb28_reg]; simp [rb27, rb26, rb25, rb24, rb23, readReg64_writeReg64_of_ne, hrb22_rbp]
  have hrb28_rsp : rb28.readReg64 .rsp = rsp0 - 104#64 := by
    rw [hrb28_reg]; simp [rb27, rb26, rb25, rb24, rb23, readReg64_writeReg64_of_ne, hrb22_rsp]
  have hrb28_rax : rb28.readReg64 .rax = BitVec.ofNat 64 n := by
    rw [hrb28_reg]; simp [rb27, readReg64_writeReg64_self]
  have hrb28_rdx : rb28.readReg64 .rdx = bufPtr := by
    rw [hrb28_reg]; simp [rb27, rb26, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hrb28_rcx : rb28.readReg64 .rcx = sretPtr := by
    rw [hrb28_reg]; simp [rb27, rb26, rb25, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hrb28_r12 : rb28.readReg64 .r12 = BitVec.ofNat 64 n := by
    rw [hrb28_reg]; simp [rb27, rb26, rb25, rb24, rb23, readReg64_writeReg64_of_ne, hrb22_r12]
  have hP31 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0xbe#64) (disp := -0x40#64)
    (base := .rbp) (src := .rax) (rb := rb28) (bs := [0x48#8, 0x89#8, 0x45#8, 0xc0#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb28_rbp, hrb28_rax] at hP31
  rw [show base + 0xbe#64 + BitVec.ofNat 64 4 = base + 0xc2#64 by bv_omega] at hP31
  refine step_bind (codeAt_from_block hBbe (relOff := 0) (len := 4) (by decide) (by decide)) hP31 (by sep_perm) ?_
  have hP32 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0xc2#64) (disp := -0x38#64)
    (base := .rbp) (src := .rdx) (rb := rb28) (bs := [0x48#8, 0x89#8, 0x55#8, 0xc8#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb28_rbp, hrb28_rdx] at hP32
  rw [show base + 0xc2#64 + BitVec.ofNat 64 4 = base + 0xc6#64 by bv_omega] at hP32
  refine step_bind (codeAt_from_block hBbe (relOff := 4) (len := 4) (by decide) (by decide)) hP32 (by sep_perm) ?_
  have hP33 := step_mov_mem64_imm_uninit (cfg := runCfg) (pc := base + 0xc6#64) (disp := -0x30#64)
    (imm := 0#64) (base := .rbp) (rb := rb28)
    (bs := [0x48#8, 0xc7#8, 0x45#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb28_rbp] at hP33
  rw [show base + 0xc6#64 + BitVec.ofNat 64 8 = base + 0xce#64 by bv_omega] at hP33
  refine step_bind (codeAt_from_block hBbe (relOff := 8) (len := 8) (by decide) (by decide)) hP33 (by sep_perm) ?_
  have hP34 := step_test_reg64_reg64 (cfg := runCfg) (pc := base + 0xce#64) (r1 := .r12) (r2 := .r12)
    (rb := rb28) (bs := [0x4d#8, 0x85#8, 0xe4#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb28_r12] at hP34
  rw [show base + 0xce#64 + BitVec.ofNat 64 3 = base + 0xd1#64 by bv_omega] at hP34
  refine step_bind_exists_pure (codeAt_from_block hBbe (relOff := 16) (len := 3) (by decide) (by decide))
    hP34 (by sep_perm) fun rb29 hAg29 => ?_
  have hrb29_reg : ∀ r : Reg64, rb29.readReg64 r = rb28.readReg64 r := fun r =>
    (agreeExcept_preserves_reg (zero16_getLsbD r) hAg29).symm
  have hnNe0 : BitVec.ofNat 64 n ≠ 0#64 := fun h => by
    have := (bv64_ofNat_eq_iff (by omega) (by omega)).mp h; omega
  have hrb29_zf : rb29.rflags.zf = false := by
    have hz := (agreeExcept_preserves_zf (by decide) hAg29).symm
    simp only [X86Regs.setRFlags, zf_test64] at hz; rw [hz, beq_eq_false_iff_ne.mpr hnNe0]
  have hrb29_df : rb29.rflags.df = false := by
    have hd := (agreeExcept_preserves_df hAg29).symm
    simp only [X86Regs.setRFlags, df_test64] at hd; rw [hd]; exact hrb28_df
  have hP35 := step_jcc_rel (cfg := runCfg) (pc := base + 0xd1#64) (disp := 0xd0#64) (cc := .e)
    (rb := rb29) (bs := [0x0f#8, 0x84#8, 0xd0#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, X86.evalCond, hrb29_zf, Bool.false_eq_true, ↓reduceIte] at hP35
  rw [show base + 0xd1#64 + BitVec.ofNat 64 6 = base + 0xd7#64 by bv_omega] at hP35
  refine step_bind (codeAt_from_block hBbe (relOff := 19) (len := 6) (by decide) (by decide)) hP35 (by sep_perm) ?_
  have hP36 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0xd7#64) (disp := -0x48#64)
    (base := .rbp) (src := .rcx) (rb := rb29) (bs := [0x48#8, 0x89#8, 0x4d#8, 0xb8#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length, hrb29_reg, hrb28_rbp, hrb28_rcx] at hP36
  rw [show base + 0xd7#64 + BitVec.ofNat 64 4 = base + 0xdb#64 by bv_omega] at hP36
  refine step_bind (codeAt_from_block hBbe (relOff := 25) (len := 4) (by decide) (by decide)) hP36 (by sep_perm) ?_
  have hP37 := step_mov_reg32_imm (cfg := runCfg) (pc := base + 0xdb#64) (imm := 2#64)
    (dst := .r14) (rb := rb29) (bs := [0x41#8, 0xbe#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP37
  rw [show base + 0xdb#64 + BitVec.ofNat 64 6 = base + 0xe1#64 by bv_omega] at hP37
  refine step_bind (codeAt_from_block hBbe (relOff := 29) (len := 6) (by decide) (by decide)) hP37 (by sep_perm) ?_
  let rb30 := rb29.writeReg64 .r14 (((2#64 : BitVec 64).truncate 32).zeroExtend 64)
  have hP38 := step_xor_reg32_self (cfg := runCfg) (pc := base + 0xe1#64) (r := .rbx) (rb := rb30)
    (bs := [0x31#8, 0xdb#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP38
  rw [show base + 0xe1#64 + BitVec.ofNat 64 2 = base + 0xe3#64 by bv_omega] at hP38
  refine step_bind_exists_pure (codeAt_from_block hBbe (relOff := 35) (len := 2) (by decide) (by decide))
    hP38 (by sep_perm) fun rb31 hAg31 => ?_
  have hrb31_reg : ∀ r : Reg64, rb31.readReg64 r = (rb30.writeReg64 .rbx 0#64).readReg64 r := fun r =>
    (agreeExcept_preserves_reg (zero16_getLsbD r) hAg31).symm
  have hrb31_df : rb31.rflags.df = false := by
    have hd := (agreeExcept_preserves_df hAg31).symm
    simp only [rflags_setRFlags, df_computeLogicFlags] at hd; rw [hd]; exact hrb29_df
  have hP39 := step_mov_mem64_reg64_uninit (cfg := runCfg) (pc := base + 0xe3#64) (disp := -0x50#64)
    (base := .rbp) (src := .r12) (rb := rb31) (bs := [0x4c#8, 0x89#8, 0x65#8, 0xb0#8])
    (hNoExt _) (by decide) (by decide) (by decide)
  have hrb31_rbp : rb31.readReg64 .rbp = rbp := by
    rw [hrb31_reg]; simp [rb30, readReg64_writeReg64_of_ne, hrb29_reg, hrb28_rbp]
  have hrb31_r12 : rb31.readReg64 .r12 = BitVec.ofNat 64 n := by
    rw [hrb31_reg]; simp [rb30, readReg64_writeReg64_of_ne, hrb29_reg, hrb28_r12]
  simp only [List.length, hrb31_rbp, hrb31_r12] at hP39
  rw [show base + 0xe3#64 + BitVec.ofNat 64 4 = base + 0xe7#64 by bv_omega] at hP39
  refine step_bind (codeAt_from_block hBbe (relOff := 37) (len := 4) (by decide) (by decide)) hP39 (by sep_perm) ?_
  -- 0xe7: jmp +0x2d → 0x116
  have hP40 := step_jmp_rel (cfg := runCfg) (pc := base + 0xe7#64) (disp := 0x2d#64)
    (rb := rb31) (bs := [0xeb#8, 0x2d#8]) (hNoExt _) (by decide) (by decide) (by decide)
  simp only [List.length] at hP40
  rw [show base + 0xe7#64 + BitVec.ofNat 64 2 + 0x2d#64 = base + 0x116#64 by bv_omega] at hP40
  have hWith := step_with_code (C := X86.codeAt base slice)
    (codeAt_from_block hBbe (relOff := 41) (len := 2) (by decide) (by decide)) hP40
  have hInv : rb31.readReg64 .rbp = rbp ∧ rb31.readReg64 .rsp = rsp0 - 104#64 ∧
      rb31.readReg64 .rdx = bufPtr ∧ rb31.readReg64 .rbx = 0#64 ∧
      rb31.readReg64 .r14 = 2#64 ∧ rb31.rflags.df = false := by
    refine ⟨hrb31_rbp, ?_, ?_, ?_, ?_, hrb31_df⟩
    · rw [hrb31_reg]; simp [rb30, readReg64_writeReg64_of_ne, hrb29_reg, hrb28_rsp]
    · rw [hrb31_reg]; simp [rb30, readReg64_writeReg64_of_ne, hrb29_reg, hrb28_rdx]
    · rw [hrb31_reg]; simp [readReg64_writeReg64_self]
    · rw [hrb31_reg]; simp [rb30, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame _ hWith)
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (⌜pc' = base + 0x116#64⌝ ∗ X86.codeAt base slice ∗ (X86.regsOwn rb31 ∗ _))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb31)
  exact X86.pure_sepConj_intro_left hInv (by sep_perm)

/-- Combined prologue (`0x00 → 0x116`): saves callee-saved registers, loads `ARGV`/`ARGC`,
    allocates the outer `24 * n`-byte buffer, initializes the stack `Vec` header, and enters
    the loop at `0x116`. -/
private theorem argsOs_prologue_to_loop {runCfg : RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {slice : List (BitVec 8)} {BufBlock : BitVec 64 → Nat → X86.SepProp}
    {rb0 : X86Regs} {sretPtr argvPtr : BitVec 64} {dqArgc dqArgv : Dfrac}
    {Heap0 Heap1 : X86.SepProp} {cap calleeStackNeed n : Nat}
    (hreal : codeAtomRealizesSlice argsOsAtom pl slice = true)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hRdi : rb0.readReg64 .rdi = sretPtr)
    (hArgvNz : argvPtr ≠ 0#64) (hPos : 0 < n) (hBound : 24 * n < 2 ^ 62)
    (hAlign : X86.rspAligned16 (rb0.readReg64 .rsp - 104#64))
    (hRspGe : 8 ≤ (rb0.readReg64 .rsp - 104#64).toNat)
    (hCap104 : 104 ≤ cap) (hCap : calleeStackNeed + 8 ≤ cap - 104)
    (hDf0 : rb0.rflags.df = false)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (argsOsNoAllocShimFnSpec calleeStackNeed tls))
    (hAllocOuter : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (argsOsAllocFnSpec (24 * n) 8 Heap0
        (fun p => BufBlock p (24 * n) ∗ X86.ptsToUninit p (24 * n) ∗ Heap1)
        calleeStackNeed tls)) :
    let base := pl.atomAddr argsOsAtom.id
    let rsp0 := rb0.readReg64 .rsp
    let rbp := rsp0 - 8#64
    X86.Reaches runCfg base
      (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ X86.regsOwn rb0 ∗
        X86.stackBytes rsp0 cap ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
        Heap0)
      (fun pc' => ⌜pc' = base + 0x116#64⌝ ∗ X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗
        ∃ₛ bufPtr : BitVec 64, ∃ₛ rb : X86Regs,
          ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 24 * n ≤ 2 ^ 64 ∧
           rb.readReg64 .rbp = rbp ∧ rb.readReg64 .rsp = rsp0 - 104#64 ∧
           rb.readReg64 .rdx = bufPtr ∧ rb.readReg64 .rbx = 0#64 ∧
           rb.readReg64 .r14 = 2#64 ∧ rb.rflags.df = false⌝ ∗
          X86.regsOwn rb ∗
          X86.stackBytes (rsp0 - 104#64) (cap - 104) ∗
          X86.ptsToUninit (rbp + (-0x60#64)) 8 ∗
          X86.ptsToU64 (rbp + (-0x58#64)) .full argvPtr ∗
          X86.ptsToU64 (rbp + (-0x50#64)) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (rbp + (-0x48#64)) .full sretPtr ∗
          X86.ptsToU64 (rbp + (-0x40#64)) .full (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (rbp + (-0x38#64)) .full bufPtr ∗
          X86.ptsToU64 (rbp + (-0x30#64)) .full 0#64 ∗
          X86.ptsToU64 (rbp + (-0x28#64)) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rbp + (-0x20#64)) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rbp + (-0x18#64)) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rbp + (-0x10#64)) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rbp + (-0x08#64)) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 rbp .full (rb0.readReg64 .rbp) ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc (BitVec.ofNat 64 n) ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
          BufBlock bufPtr (24 * n) ∗
          X86.ptsToUninit bufPtr (24 * n) ∗
          Heap1) := by
  intro base rsp0 rbp
  have hSave := argsOs_prologue_save_frame hreal hNoExt hRdi hCap104 hDf0
  refine reaches_bind_exists_pure hSave (by sep_perm) fun rb8 ⟨h8Rbp, h8Rsp, h8Rdi, h8Df⟩ => ?_
  have hLoad := argsOs_prologue_load_alloc (BufBlock := BufBlock) (rbp := rbp) (rsp0 := rsp0)
    (sretPtr := sretPtr) (argvPtr := argvPtr) (dqArgc := dqArgc) (dqArgv := dqArgv)
    (Heap0 := Heap0) (Heap1 := Heap1) (cap := cap) (calleeStackNeed := calleeStackNeed) (n := n)
    hreal hNoExt hArgvNz hPos hBound hAlign hRspGe hCap h8Rbp h8Rsp h8Rdi h8Df
    hShimGot hAllocGot hShim hAllocOuter
  refine reaches_bind_exists2_pure3 hLoad (by sep_perm)
    fun bufPtr rb22 ⟨hBufNz, hBufBd, h22Rax, h22Rbx, h22Rbp, h22Rsp, h22R12, h22R14, h22Df⟩ => ?_
  have hInit := argsOs_prologue_init_vec (rbp := rbp) (rsp0 := rsp0) (sretPtr := sretPtr)
    (bufPtr := bufPtr) (n := n) hreal hNoExt hPos hBound hBufNz
    h22Rax h22Rbx h22Rbp h22Rsp h22R12 h22R14 h22Df
  refine X86.Reaches.conseq (by sep_perm) (fun pc' => ?_) (X86.Reaches.frame _ hInit)
  conv => lhs; simp only [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
  refine X86.sepExists_elim fun rb31 => ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (⌜pc' = base + 0x116#64⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun hPc => ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜rb31.readReg64 .rbp = rbp ∧ rb31.readReg64 .rsp = rsp0 - 104#64 ∧
          rb31.readReg64 .rdx = bufPtr ∧ rb31.readReg64 .rbx = 0#64 ∧
          rb31.readReg64 .r14 = 2#64 ∧ rb31.rflags.df = false⌝ ∗ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨h31Rbp, h31Rsp, h31Rdx, h31Rbx, h31R14, h31Df⟩ => ?_
  refine X86.pure_sepConj_intro_left hPc ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ _)) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ bufPtr)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb31)
  exact X86.pure_sepConj_intro_left ⟨hBufNz, hBufBd, h31Rbp, h31Rsp, h31Rdx, h31Rbx, h31R14, h31Df⟩ (by sep_perm)

/-- Placement-generic proof of `std::env::args_os` for any non-empty argument list `args`
    (`0 < args.length`, `24 * args.length < 2 ^ 62`, every `arg.length < 2 ^ 62`). -/
public theorem args_os_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (BufBlock ArgBlock : BitVec 64 → Nat → X86.SepProp)
    (sretPtr argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (CStr Heap : Nat → X86.SepProp)
    (calleeStackNeed : Nat)
    (hArgvNz : argvPtr ≠ 0#64)
    (hLenEq : argPtrs.length = args.length)
    (hPos : 0 < args.length)
    (hBound : 24 * args.length < 2 ^ 62)
    (hArgPtrNz : ∀ (i : Nat) (hi : i < args.length), argPtrs[i]'(hLenEq.symm ▸ hi) ≠ 0#64)
    (hArgLenLt : ∀ (i : Nat) (hi : i < args.length), (args[i]'hi).length < 2 ^ 62)
    (hCode : ctx ⊢ CodeAtomLoaded argsOsAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hStrlenGot : ctx ⊢ GotSlotFrozen pl (.sym "strlen" false))
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (argsOsNoAllocShimFnSpec calleeStackNeed tls))
    (hAllocOuter : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (argsOsAllocFnSpec (24 * args.length) 8 (Heap 0)
        (fun p => BufBlock p (24 * args.length) ∗ X86.ptsToUninit p (24 * args.length) ∗ Heap 1)
        calleeStackNeed tls))
    (hStrlen : ∀ (i : Nat) (hi : i < args.length),
      FnSpecAt runCfg (pl.symAddr "strlen") ctx
        (argsOsStrlenFnSpec (argPtrs[i]'(hLenEq.symm ▸ hi)) (args[i]'hi).length (CStr i)
          calleeStackNeed tls))
    (hAllocArg : ∀ (i : Nat) (hi : i < args.length), 0 < (args[i]'hi).length →
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (argsOsAllocFnSpec (args[i]'hi).length 1 (Heap (i + 1))
          (fun p => ArgBlock p (args[i]'hi).length ∗ X86.ptsToUninit p (args[i]'hi).length ∗
            Heap (i + 2))
          calleeStackNeed tls))
    (hHeapZero : ∀ (i : Nat) (hi : i < args.length), (args[i]'hi).length = 0 →
      Heap (i + 1) ⊢ Heap (i + 2))
    (hMemcpy : ∀ (i : Nat) (hi : i < args.length), 0 < (args[i]'hi).length →
      ∀ dst : BitVec 64,
        FnSpecAt runCfg (pl.symAddr "memcpy") ctx
          (argsOsMemcpyFnSpec dst (argPtrs[i]'(hLenEq.symm ▸ hi)) (args[i]'hi) (CStr i)
            calleeStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr argsOsAtom.id) ctx
      (argsOsFnSpec pl BufBlock ArgBlock sretPtr argvPtr dqArgc dqArgv dqArr
        argPtrs args (sepRange CStr 0 args.length) (Heap 0) (Heap (args.length + 1))
        (calleeStackNeed + 112) tls) := by
  intro rb0 retAddr cap hsp hdf hcap
  simp only [argsOsFnSpec] at hcap
  simp only [argsOsFnSpec, Helpers.readCallConvArgs_sysv6]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜rb0.readReg64 .rdi = sretPtr⌝ ∗ _)) ?_
  refine X86.Reaches.pure_left fun hRdi => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hCapLeRsp hCap264 => ?_
  have hCap104 : 104 ≤ cap := by omega
  have hCapSub : calleeStackNeed + 8 ≤ cap - 104 := by omega
  have hAlign : X86.rspAligned16 (rb0.readReg64 .rsp - 104#64) := by
    have h8 : X86.rspAligned16 (rb0.readReg64 .rsp - 8#64) :=
      rspAlignedEntry_sub8_aligned16 hsp (by omega)
    have h96 := rspAligned16_sub_aligned16 h8 (k := 96) (by decide) (by
      rw [bv64_toNat_sub_of_le (by omega)]; omega)
    rwa [show rb0.readReg64 .rsp - 8#64 - BitVec.ofNat 64 96 = rb0.readReg64 .rsp - 104#64 by bv_omega] at h96
  have hRspGe : 8 ≤ (rb0.readReg64 .rsp - 104#64).toNat := by
    rw [bv64_toNat_sub_of_le (by omega)]; omega
  have hDupCode : ctx ⊢ (CodeAtomLoaded argsOsAtom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hCode)
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (by sep_perm : _ ⊢ (ctx ∗ _))
      (X86.Entails.trans (X86.sepConj_mono_left _ hDupCode) (by sep_perm))) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hPro := argsOs_prologue_to_loop (BufBlock := BufBlock) (sretPtr := sretPtr)
    (argvPtr := argvPtr) (dqArgc := dqArgc) (dqArgv := dqArgv) (Heap0 := Heap 0) (Heap1 := Heap 1)
    (cap := cap) (calleeStackNeed := calleeStackNeed) (n := args.length)
    hreal hNoExt hRdi hArgvNz hPos hBound hAlign hRspGe hCap104 hCapSub hdf
    hShimGot hAllocGot hShim hAllocOuter
  refine reaches_bind_exists2_pure3 hPro (by sep_perm)
    fun bufPtr rb1 ⟨hBufNz, hBufBd, hRbp1, hRsp1, hRdx1, hRbx1, hR141, hDf1⟩ => ?_
  have hLoop := argsOs_loop_reaches (BufBlock := BufBlock) (ArgBlock := ArgBlock)
    (rb0 := rb0) (retAddr := retAddr) (sretPtr := sretPtr) (argvPtr := argvPtr) (bufPtr := bufPtr)
    (dqArgc := dqArgc) (dqArgv := dqArgv) (dqArr := dqArr) (argPtrs := argPtrs) (args := args)
    (CStr := CStr) (Heap := Heap) (cap := cap) (calleeStackNeed := calleeStackNeed)
    hreal hNoExt hCap104 hCap264 hAlign hRspGe hCapSub hdf hLenEq hPos hBound hBufNz hBufBd
    hArgPtrNz hArgLenLt hShimGot hAllocGot hStrlenGot hMemcpyGot
    hShim hStrlen hAllocArg hHeapZero hMemcpy
    args.length 0 (Nat.zero_add _) hPos rb1 hRbp1 hRsp1 hRdx1 hRbx1 hR141 hDf1
  refine X86.Reaches.conseq ?_ (fun pc' => ?_) hLoop
  · simp only [List.take_zero, List.drop_zero, argvPtrsAt, sepRange, osStringsAt,
      Nat.mul_zero, BitVec.add_zero]
    sep_perm
  · refine X86.sepConj_mono_right _ ?_
    refine X86.sepExists_elim fun rbOut => ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
    sep_perm

/-- Symbol-addressed placement-generic proof of `std::env::args_os` at `pl.symAddr argsOsSym`. -/
public theorem args_os_sym_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (BufBlock ArgBlock : BitVec 64 → Nat → X86.SepProp)
    (sretPtr argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (CStr Heap : Nat → X86.SepProp)
    (calleeStackNeed : Nat)
    (hAddr : pl.symAddr argsOsSym = pl.atomAddr argsOsAtom.id)
    (hArgvNz : argvPtr ≠ 0#64)
    (hLenEq : argPtrs.length = args.length)
    (hPos : 0 < args.length)
    (hBound : 24 * args.length < 2 ^ 62)
    (hArgPtrNz : ∀ (i : Nat) (hi : i < args.length), argPtrs[i]'(hLenEq.symm ▸ hi) ≠ 0#64)
    (hArgLenLt : ∀ (i : Nat) (hi : i < args.length), (args[i]'hi).length < 2 ^ 62)
    (hCode : ctx ⊢ CodeAtomLoaded argsOsAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hStrlenGot : ctx ⊢ GotSlotFrozen pl (.sym "strlen" false))
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (argsOsNoAllocShimFnSpec calleeStackNeed tls))
    (hAllocOuter : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (argsOsAllocFnSpec (24 * args.length) 8 (Heap 0)
        (fun p => BufBlock p (24 * args.length) ∗ X86.ptsToUninit p (24 * args.length) ∗ Heap 1)
        calleeStackNeed tls))
    (hStrlen : ∀ (i : Nat) (hi : i < args.length),
      FnSpecAt runCfg (pl.symAddr "strlen") ctx
        (argsOsStrlenFnSpec (argPtrs[i]'(hLenEq.symm ▸ hi)) (args[i]'hi).length (CStr i)
          calleeStackNeed tls))
    (hAllocArg : ∀ (i : Nat) (hi : i < args.length), 0 < (args[i]'hi).length →
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (argsOsAllocFnSpec (args[i]'hi).length 1 (Heap (i + 1))
          (fun p => ArgBlock p (args[i]'hi).length ∗ X86.ptsToUninit p (args[i]'hi).length ∗
            Heap (i + 2))
          calleeStackNeed tls))
    (hHeapZero : ∀ (i : Nat) (hi : i < args.length), (args[i]'hi).length = 0 →
      Heap (i + 1) ⊢ Heap (i + 2))
    (hMemcpy : ∀ (i : Nat) (hi : i < args.length), 0 < (args[i]'hi).length →
      ∀ dst : BitVec 64,
        FnSpecAt runCfg (pl.symAddr "memcpy") ctx
          (argsOsMemcpyFnSpec dst (argPtrs[i]'(hLenEq.symm ▸ hi)) (args[i]'hi) (CStr i)
            calleeStackNeed tls)) :
    FnSpecAt runCfg (pl.symAddr argsOsSym) ctx
      (argsOsFnSpec pl BufBlock ArgBlock sretPtr argvPtr dqArgc dqArgv dqArr
        argPtrs args (sepRange CStr 0 args.length) (Heap 0) (Heap (args.length + 1))
        (calleeStackNeed + 112) tls) := by
  rw [hAddr]
  exact args_os_fnSpecAt BufBlock ArgBlock sretPtr argvPtr dqArgc dqArgv dqArr argPtrs args
    CStr Heap calleeStackNeed hArgvNz hLenEq hPos hBound hArgPtrNz hArgLenLt
    hCode hNoExt hShimGot hAllocGot hStrlenGot hMemcpyGot
    hShim hAllocOuter hStrlen hAllocArg hHeapZero hMemcpy

/-- Two-argument (`argc = 2`, `[arg0, arg1]`) turnkey `FnSpec` for `std::env::args_os`. -/
@[expose] public def argsOsTwoFnSpec (pl : LinkPlacement)
    (BufBlock ArgBlock : BitVec 64 → Nat → X86.SepProp)
    (sretPtr argvPtr arg0Ptr arg1Ptr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (arg0 arg1 : List (BitVec 8))
    (CStr0 CStr1 Heap0 Heap3 : X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun a =>
        match a with
        | [.int .w64 out, _, _, _, _, _] =>
          ⌜out = sretPtr⌝ ∗
          X86.ptsToUninit sretPtr 32 ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc 2#64 ∗
          X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
          X86.ptsToU64 argvPtr dqArr arg0Ptr ∗
          X86.ptsToU64 (argvPtr + 8#64) dqArr arg1Ptr ∗
          CStr0 ∗ CStr1 ∗ Heap0
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 sretPtr]⌝ ∗
        (∃ₛ bufPtr : BitVec 64,
          ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
          X86.ptsToU64 sretPtr .full bufPtr ∗
          X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          X86.ptsToU64 (sretPtr + 16#64) .full 2#64 ∗
          X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + 48#64) ∗
          BufBlock bufPtr 48 ∗
          osStringExactOwn ArgBlock bufPtr arg0 ∗
          osStringExactOwn ArgBlock (bufPtr + 24#64) arg1) ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgcAtomId) dqArgc 2#64 ∗
        X86.ptsToU64 (pl.atomAddr argsOsArgvAtomId) dqArgv argvPtr ∗
        X86.ptsToU64 argvPtr dqArr arg0Ptr ∗
        X86.ptsToU64 (argvPtr + 8#64) dqArr arg1Ptr ∗
        CStr0 ∗ CStr1 ∗ Heap3 }

/-- Two-argument (`argc = 2`, `[arg0, arg1]`) placement-generic proof of `std::env::args_os`. -/
public theorem args_os_two_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (BufBlock ArgBlock : BitVec 64 → Nat → X86.SepProp)
    (sretPtr argvPtr arg0Ptr arg1Ptr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (arg0 arg1 : List (BitVec 8))
    (CStr0 CStr1 Heap0 Heap1 Heap2 Heap3 : X86.SepProp)
    (calleeStackNeed : Nat)
    (hAddr : pl.symAddr argsOsSym = pl.atomAddr argsOsAtom.id)
    (hArgvNz : argvPtr ≠ 0#64) (hArg0Nz : arg0Ptr ≠ 0#64) (hArg1Nz : arg1Ptr ≠ 0#64)
    (hArg0Lt : arg0.length < 2 ^ 62) (hArg1Lt : arg1.length < 2 ^ 62)
    (hCode : ctx ⊢ CodeAtomLoaded argsOsAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hShimGot : ctx ⊢ GotSlotFrozen pl (.sym rustNoAllocShimSym false))
    (hAllocGot : ctx ⊢ GotSlotFrozen pl (.sym rustAllocSym false))
    (hStrlenGot : ctx ⊢ GotSlotFrozen pl (.sym "strlen" false))
    (hMemcpyGot : ctx ⊢ GotSlotFrozen pl (.sym "memcpy" false))
    (hShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
      (argsOsNoAllocShimFnSpec calleeStackNeed tls))
    (hAllocOuter : FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
      (argsOsAllocFnSpec 48 8 Heap0
        (fun p => BufBlock p 48 ∗ X86.ptsToUninit p 48 ∗ Heap1)
        calleeStackNeed tls))
    (hStrlen0 : FnSpecAt runCfg (pl.symAddr "strlen") ctx
      (argsOsStrlenFnSpec arg0Ptr arg0.length CStr0 calleeStackNeed tls))
    (hStrlen1 : FnSpecAt runCfg (pl.symAddr "strlen") ctx
      (argsOsStrlenFnSpec arg1Ptr arg1.length CStr1 calleeStackNeed tls))
    (hAlloc0 : 0 < arg0.length →
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (argsOsAllocFnSpec arg0.length 1 Heap1
          (fun p => ArgBlock p arg0.length ∗ X86.ptsToUninit p arg0.length ∗ Heap2)
          calleeStackNeed tls))
    (hHeap0Zero : arg0.length = 0 → Heap1 ⊢ Heap2)
    (hMemcpy0 : 0 < arg0.length → ∀ dst : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (argsOsMemcpyFnSpec dst arg0Ptr arg0 CStr0 calleeStackNeed tls))
    (hAlloc1 : 0 < arg1.length →
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (argsOsAllocFnSpec arg1.length 1 Heap2
          (fun p => ArgBlock p arg1.length ∗ X86.ptsToUninit p arg1.length ∗ Heap3)
          calleeStackNeed tls))
    (hHeap1Zero : arg1.length = 0 → Heap2 ⊢ Heap3)
    (hMemcpy1 : 0 < arg1.length → ∀ dst : BitVec 64,
      FnSpecAt runCfg (pl.symAddr "memcpy") ctx
        (argsOsMemcpyFnSpec dst arg1Ptr arg1 CStr1 calleeStackNeed tls)) :
    FnSpecAt runCfg (pl.symAddr argsOsSym) ctx
      (argsOsTwoFnSpec pl BufBlock ArgBlock sretPtr argvPtr arg0Ptr arg1Ptr dqArgc dqArgv dqArr
        arg0 arg1 CStr0 CStr1 Heap0 Heap3 (calleeStackNeed + 112) tls) := by
  let CStr : Nat → X86.SepProp := fun i => if i = 0 then CStr0 else CStr1
  let Heap : Nat → X86.SepProp := fun i =>
    match i with
    | 0 => Heap0
    | 1 => Heap1
    | 2 => Heap2
    | _ => Heap3
  have hMain := args_os_sym_fnSpecAt (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
    BufBlock ArgBlock sretPtr argvPtr dqArgc dqArgv dqArr [arg0Ptr, arg1Ptr] [arg0, arg1]
    CStr Heap calleeStackNeed hAddr hArgvNz rfl (by simp) (by simp)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact hArg0Nz
      | 1, _ => exact hArg1Nz)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact hArg0Lt
      | 1, _ => exact hArg1Lt)
    hCode hNoExt hShimGot hAllocGot hStrlenGot hMemcpyGot hShim hAllocOuter
    (fun i hi => by
      match i, hi with
      | 0, _ => exact hStrlen0
      | 1, _ => exact hStrlen1)
    (fun i hi hpos => by
      match i, hi with
      | 0, _ => exact hAlloc0 hpos
      | 1, _ => exact hAlloc1 hpos)
    (fun i hi hz => by
      match i, hi with
      | 0, _ => exact hHeap0Zero hz
      | 1, _ => exact hHeap1Zero hz)
    (fun i hi hpos dst => by
      match i, hi with
      | 0, _ => exact hMemcpy0 hpos dst
      | 1, _ => exact hMemcpy1 hpos dst)
  refine fnSpecAt_conseq hMain rfl (Nat.le_refl _) rfl rfl (fun a => ?_) (fun _ rets => ?_)
  · cases a with
    | nil => exact X86.Entails.refl _
    | cons a0 rest =>
      cases a0 with
      | int w out =>
        cases w with
        | w64 =>
          cases rest with
          | nil => exact X86.Entails.refl _
          | cons _ rest1 =>
            cases rest1 with
            | nil => exact X86.Entails.refl _
            | cons _ rest2 =>
              cases rest2 with
              | nil => exact X86.Entails.refl _
              | cons _ rest3 =>
                cases rest3 with
                | nil => exact X86.Entails.refl _
                | cons _ rest4 =>
                  cases rest4 with
                  | nil => exact X86.Entails.refl _
                  | cons _ rest5 =>
                    cases rest5 with
                    | nil =>
                      simp only [argsOsTwoFnSpec, argsOsFnSpec, argvPtrsAt, sepRange, CStr, Heap,
                        List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
                        ↓reduceIte, Nat.one_ne_zero]
                      sep_perm
                    | cons _ _ => exact X86.Entails.refl _
        | _ => exact X86.Entails.refl _
      | _ => exact X86.Entails.refl _
  · simp only [argsOsTwoFnSpec, argsOsFnSpec, argsOsOwn, osStringsAt, argvPtrsAt, sepRange,
      CStr, Heap, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
      Nat.reduceMul, ↓reduceIte, Nat.one_ne_zero]
    refine X86.sepConj_mono_right _ ?_
    conv => lhs; simp only [X86.sepExists_sepConj_left]
    refine X86.sepExists_elim fun bufPtr => ?_
    rw [sepConj_pure_left_assoc]
    refine X86.pure_sepConj_elim_left fun ⟨_, _, hNz, hBd⟩ => ?_
    have hOwn : (X86.ptsToU64 sretPtr .full bufPtr ∗ X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
        X86.ptsToU64 (sretPtr + 16#64) .full 2#64 ∗
        X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + 48#64) ∗
        BufBlock bufPtr 48 ∗ osStringExactOwn ArgBlock bufPtr arg0 ∗
        osStringExactOwn ArgBlock (bufPtr + 24#64) arg1) ⊢
        (∃ₛ bufPtr : BitVec 64, ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
          X86.ptsToU64 sretPtr .full bufPtr ∗ X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          X86.ptsToU64 (sretPtr + 16#64) .full 2#64 ∗
          X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + 48#64) ∗
          BufBlock bufPtr 48 ∗ osStringExactOwn ArgBlock bufPtr arg0 ∗
          osStringExactOwn ArgBlock (bufPtr + 24#64) arg1) := by
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ bufPtr)
      exact X86.pure_sepConj_intro_left ⟨hNz, hBd⟩ (X86.Entails.refl _)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 sretPtr .full bufPtr ∗ X86.ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
            X86.ptsToU64 (sretPtr + 16#64) .full 2#64 ∗
            X86.ptsToU64 (sretPtr + 24#64) .full (bufPtr + 48#64) ∗
            BufBlock bufPtr 48 ∗ osStringExactOwn ArgBlock bufPtr arg0 ∗
            osStringExactOwn ArgBlock (bufPtr + 24#64) arg1) ∗ _)) ?_
    exact X86.Entails.trans (X86.sepConj_mono_left _ hOwn) (by sep_perm)

end VerifiedLibraries.RustStdX86
