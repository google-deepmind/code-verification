/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import ProofLib.X86.Process.ElfInit
import VerifiedLibraries.MuslRustX86.Proofs.StepHelpers
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import ProofLib.X86.Sep.Tactics

/-!
# Static TLS Placement, Shared Helpers, & `__init_tp` (`VerifiedLibraries.MuslRustX86.Proofs.TlsTp`)

Defines `MuslRustX86TlsPlacement`, `staticTp`, `initTlsCodeBundle`, `initLibcCodeBundle`,
`MuslRustX86CrtGlobalsInit`, `execveArgv0`, `initLibcFnSpec` (delivering `fsBaseOwn (staticTp pl)
∗ ErrnoOwn (staticTp pl) ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8`),
shared `.bss`/relocated-instruction helpers, and proves `init_tp_fnSpecAt` (`__init_tp`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open AsmCore.Process
open X86 X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslRustX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Placement, Code Bundles, & Public Contracts -/

/-- Symbol-resolution and weak-binding obligations for `__init_libc`, `__init_tls`, `__copy_tls`,
    `__init_tp`, `__set_thread_area`, `__init_ssp`, and static Rust-sysroot musl globals.
    Note: Rust-sysroot `__init_libc` zeroes its local `aux[]` array with inline `rep stosq` and
    requires no external `memset` atom. -/
public structure MuslRustX86TlsPlacement (pl : LinkPlacement) : Prop where
  init_libc_addr : pl.symAddr "__init_libc" = pl.atomAddr init_libcAtomId := by decide
  init_tls_addr : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtomId := by decide
  init_tls_def : pl.isUndefWeakTarget (.sym "__init_tls" false) = false := by decide
  copy_tls_addr : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtomId := by decide
  copy_tls_def : pl.isUndefWeakTarget (.sym "__copy_tls" false) = false := by decide
  init_tp_addr : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtomId := by decide
  init_tp_def : pl.isUndefWeakTarget (.sym "__init_tp" false) = false := by decide
  set_thread_area_addr : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtomId := by decide
  set_thread_area_def : pl.isUndefWeakTarget (.sym "__set_thread_area" false) = false := by decide
  init_ssp_addr : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtomId := by decide
  init_ssp_def : pl.isUndefWeakTarget (.sym "__init_ssp" true) = false := by decide
  default_stacksize_addr : pl.symAddr "__default_stacksize" = pl.atomAddr default_stacksizeAtomId := by decide
  default_stacksize_def : pl.isUndefWeakTarget (.sym "__default_stacksize" false) = false := by decide
  builtin_tls_align8 : (pl.atomAddr builtin_tlsAtomId).toNat % 8 = 0 := by decide
  builtin_tls_va : (pl.atomAddr builtin_tlsAtomId).toNat + 0x18 < X86.X86_USER_VA_LIMIT.toNat := by decide
  libc_addr : pl.symAddr "__libc" = pl.atomAddr libcAtomId := by decide
  libc_def : pl.isUndefWeakTarget (.sym "__libc" false) = false := by decide
  thread_list_lock_def : pl.isUndefWeakTarget (.sym "__thread_list_lock" false) = false := by decide
  sysinfo_addr : pl.symAddr "__sysinfo" = pl.atomAddr sysinfoAtomId := by decide
  sysinfo_def : pl.isUndefWeakTarget (.sym "__sysinfo" false) = false := by decide
  hwcap_addr : pl.symAddr "__hwcap" = pl.atomAddr hwcapAtomId := by decide
  hwcap_def : pl.isUndefWeakTarget (.sym "__hwcap" false) = false := by decide
  environ_addr : pl.symAddr "__environ" = pl.atomAddr environAtomId := by decide
  environ_def : pl.isUndefWeakTarget (.sym "__environ" false) = false := by decide
  progname_addr : pl.symAddr "__progname" = pl.atomAddr prognameAtomId := by decide
  progname_def : pl.isUndefWeakTarget (.sym "__progname" false) = false := by decide
  progname_full_addr : pl.symAddr "__progname_full" = pl.atomAddr progname_fullAtomId := by decide
  progname_full_def : pl.isUndefWeakTarget (.sym "__progname_full" false) = false := by decide

/-- Canonical static thread pointer installed by `__init_tls` inside `builtin_tls`. -/
@[expose] public def staticTp (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr builtin_tlsAtomId + 0x18#64

/-- Persistent code bundle for `__init_tls` (`__init_tls`, `__copy_tls`, `__init_tp`, `__set_thread_area`). -/
@[expose] public def initTlsCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded init_tlsAtom pl ∗
  CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗
  CodeAtomLoaded set_thread_areaAtom pl

/-- Persistent code, `.rodata`, and GOT bundle for `__init_libc`. -/
@[expose] public def initLibcCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded init_libcAtom pl ∗
  RODataAtomLoaded init_libc_str1_1_off0Atom pl ∗
  GotSlotFrozen pl (.sym "__environ" false) ∗
  GotSlotFrozen pl (.sym "__progname_full" false) ∗
  GotSlotFrozen pl (.sym "__progname" false) ∗
  initTlsCodeBundle pl ∗
  CodeAtomLoaded init_sspAtom pl

public instance sepPersistent_initTlsCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (initTlsCodeBundle pl) := by
  unfold initTlsCodeBundle; infer_instance

public instance sepPersistent_initLibcCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (initLibcCodeBundle pl) := by
  unfold initLibcCodeBundle; infer_instance

/-- Initial writable `.data` and zero-filled `.bss` Rust-sysroot musl globals consumed by `__init_libc`. -/
@[expose] public def MuslRustX86CrtGlobalsInit (pl : LinkPlacement) : X86.SepProp :=
  RWDataAtomInit default_stacksizeAtom pl ∗
  BssDataAtomInit main_tlsAtom pl ∗
  BssDataAtomInit builtin_tlsAtom pl ∗
  BssDataAtomInit libcAtom pl ∗
  BssDataAtomInit sysinfoAtom pl ∗
  BssDataAtomInit hwcapAtom pl ∗
  BssDataAtomInit environAtom pl ∗
  BssDataAtomInit prognameAtom pl ∗
  BssDataAtomInit progname_fullAtom pl

/-- Deterministic `argv[0]` pointer placed at `[sp + 8]` (`0#64` when `argv` is empty). -/
@[expose] public def execveArgv0 (inputs : ProcessInputs) : BitVec 64 :=
  if h : 0 < inputs.argv.length then
    (execveArgvAddrs inputs)[0]'(by
      rw [execveArgvAddrs, ElfInitCore.length_execveArgvAddrsFor]; exact h)
  else 0#64

/-- Contract for `__init_libc(envp, argv0)` on a static binary without `PT_TLS` or `PT_DYNAMIC`:
    consumes `MuslRustX86CrtGlobalsInit pl` and `fsBaseOwn oldFs`, and delivers
    `fsBaseOwn (staticTp pl) ∗ ErrnoOwn (staticTp pl) ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8`. -/
@[expose] public def initLibcFnSpec (pl : LinkPlacement) (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldFs : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 480
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 envp :: .int .w64 pn :: _ =>
          ⌜envp = execveEnvpPtr sp inputs ∧ pn = execveArgv0 inputs ∧
           phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧
           phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
           (∀ i < phnum, X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 7#32 ∧
                         X86.Obj.word32OfBytesLE phdrBytes (56 * i) ≠ 2#32)⌝ ∗
          ExecveStackLayout sp inputs phdrAddr 56 phnum entryAddr ∗
          X86.ptsTo phdrAddr .discarded phdrBytes ∗
          MuslRustX86CrtGlobalsInit pl ∗
          X86.fsBaseOwn oldFs
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.fsBaseOwn (staticTp pl) ∗
        ErrnoOwn (staticTp pl) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp inputs) 0#8 }

/-! ## 2. Shared Zero-Slice & Stepping Helpers -/

public theorem ptsTo_zero_split (addr : BitVec 64) {k n : Nat} (hk : k ≤ n) (hn : n ≤ 2 ^ 64) :
    X86.ptsTo addr .full (List.replicate n 0#8) =
      (X86.ptsTo addr .full (List.replicate k 0#8) ∗
       X86.ptsTo (addr + BitVec.ofNat 64 k) .full (List.replicate (n - k) 0#8)) := by
  have hrep : List.replicate n (0#8 : BitVec 8) = List.replicate k 0#8 ++ List.replicate (n - k) 0#8 := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2
    by_cases hlt : i < k <;> simp
  rw [hrep, X86.ptsTo_append (by simp; omega), List.length_replicate]

public theorem leBytes64_zero : AsmCore.leBytes64 0#64 = List.replicate 8 0#8 := rfl

public theorem leBytes32_zero : AsmCore.leBytes32 0#32 = List.replicate 4 0#8 := rfl

public theorem ptsTo_zero_eq_u64 (addr : BitVec 64) :
    X86.ptsTo addr .full (List.replicate 8 0#8) = X86.ptsToU64 addr .full 0#64 := rfl

public theorem ptsTo_zero_eq_u32 (addr : BitVec 64) :
    X86.ptsTo addr .full (List.replicate 4 0#8) = X86.ptsToU32 addr .full 0#32 := rfl

public theorem ptsTo_zero_eq_u8 (addr : BitVec 64) :
    X86.ptsTo addr .full (List.replicate 1 0#8) = X86.ptsTo addr .full [0#8] := rfl

/-- Extract the exact zeroed byte slice from `BssDataAtomInit`. -/
public theorem bssDataAtomInit_ptsTo {atom : ObjDataAtom} {pl : LinkPlacement} :
    BssDataAtomInit atom pl ⊢ X86.ptsTo (pl.atomAddr atom.id) .full (List.replicate atom.size 0#8) :=
  X86.Entails.rfl

/-- Split the 0xb8-byte zeroed `struct pthread` tail at `tp + 0x10` into the fields touched by
    `__init_tp` plus the untouched `errno` slot (`tp + 0x34`). Leaves `[tp + 8..0x10)` completely
    disjoint for `__copy_tls`. -/
public theorem tp_tail_zero_split (tp : BitVec 64) :
    X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ⊢
      (X86.ptsToU64 (tp + 0x10#64) .full 0#64 ∗
       X86.ptsToU64 (tp + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (tp + 0x20#64) .full 0#64 ∗
       X86.ptsToU32 (tp + 0x30#64) .full 0#32 ∗
       X86.ptsToU32 (tp + 0x34#64) .full 0#32 ∗
       X86.ptsToU32 (tp + 0x38#64) .full 0#32 ∗
       X86.ptsToU64 (tp + 0x88#64) .full 0#64 ∗
       X86.ptsToU64 (tp + 0xa8#64) .full 0#64) := by
  have h2 := ptsTo_zero_split (tp + 0x10#64) (k := 8) (n := 0xb8) (by decide) (by decide)
  have h3 := ptsTo_zero_split (tp + 0x18#64) (k := 8) (n := 0xb0) (by decide) (by decide)
  have h4 := ptsTo_zero_split (tp + 0x20#64) (k := 8) (n := 0xa8) (by decide) (by decide)
  have h5 := ptsTo_zero_split (tp + 0x28#64) (k := 8) (n := 0xa0) (by decide) (by decide)
  have h6 := ptsTo_zero_split (tp + 0x30#64) (k := 4) (n := 0x98) (by decide) (by decide)
  have h7 := ptsTo_zero_split (tp + 0x34#64) (k := 4) (n := 0x94) (by decide) (by decide)
  have h8 := ptsTo_zero_split (tp + 0x38#64) (k := 4) (n := 0x90) (by decide) (by decide)
  have h9 := ptsTo_zero_split (tp + 0x3c#64) (k := 0x4c) (n := 0x8c) (by decide) (by decide)
  have h10 := ptsTo_zero_split (tp + 0x88#64) (k := 8) (n := 0x40) (by decide) (by decide)
  have h11 := ptsTo_zero_split (tp + 0x90#64) (k := 0x18) (n := 0x38) (by decide) (by decide)
  have h12 := ptsTo_zero_split (tp + 0xa8#64) (k := 8) (n := 0x20) (by decide) (by decide)
  simp only [bv64_add_ofNat] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  simp only [ptsTo_zero_eq_u64, ptsTo_zero_eq_u32]
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToU64 (tp + 0x10#64) .full 0#64 ∗
            X86.ptsToU64 (tp + 0x18#64) .full 0#64 ∗
            X86.ptsToU64 (tp + 0x20#64) .full 0#64 ∗
            X86.ptsToU32 (tp + 0x30#64) .full 0#32 ∗
            X86.ptsToU32 (tp + 0x34#64) .full 0#32 ∗
            X86.ptsToU32 (tp + 0x38#64) .full 0#32 ∗
            X86.ptsToU64 (tp + 0x88#64) .full 0#64 ∗
            X86.ptsToU64 (tp + 0xa8#64) .full 0#64) ∗ _)) ?_
  exact X86.sepConj_elim_left _ _

/-! ## 3. `__init_tp` (`init_tpAtom`) -/

/-- Internal contract for `__init_tp(tp)`: installs `fsBase = tp`, writes `tp` self-pointer and
    thread-control fields, sets `__libc.can_do_threads = 1`, calls `set_tid_address`, and returns `0`
    while delivering `fsBaseOwn tp ∗ ErrnoOwn tp`. -/
@[expose] public def initTpFnSpec (pl : LinkPlacement) (tp oldFs sysinfoVal : BitVec 64) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: _ =>
          ⌜a0 = tp ∧ tp.toNat < X86.X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.fsBaseOwn oldFs ∗
          X86.ptsTo (pl.symAddr "__libc") .full [0#8] ∗
          X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
          X86.ptsToU64 tp .full 0#64 ∗
          X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8)
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ X86.fsBaseOwn tp ∗ ErrnoOwn tp }

private theorem init_tpAtom_len : init_tpAtom.bytes.length = 107 := rfl

private theorem init_tpAtom_relocs : init_tpAtom.relocs =
    [ { offset := 0x8, kind := .plt32, target := .sym "__set_thread_area" false, addend := -4 },
      { offset := 0x14, kind := .pc32, target := .sym "__libc" false, addend := -5 },
      { offset := 0x28, kind := .pc32, target := .sym "__thread_list_lock" false, addend := -4 },
      { offset := 0x34, kind := .pc32, target := .sym "__libc" false, addend := 0x34 },
      { offset := 0x50, kind := .pc32, target := .sym "__sysinfo" false, addend := -4 } ] := rfl

/-- Tail of `__init_tp` from `0x2e` (after `set_tid_address`) through `ret` at `0x63`. -/
private theorem init_tp_after_syscall {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement}
    {tp sysinfoVal retAddr : BitVec 64} {cap : Nat} {slice : List (BitVec 8)}
    {rb rb8 : X86Regs} {d0 d1 d2 d3 e0 e1 e2 e3 : BitVec 8}
    (hcap : 16 ≤ cap) (h264 : cap ≤ 2 ^ 64)
    (hrbx8 : rb8.readReg64 .rbx = tp)
    (hrsp8 : rb8.readReg64 .rsp = rb.readReg64 .rsp - 8#64)
    (hdf8 : rb8.rflags.df = rb.rflags.df)
    (hrbp8 : rb8.readReg64 .rbp = rb.readReg64 .rbp)
    (hr12_8 : rb8.readReg64 .r12 = rb.readReg64 .r12)
    (hr13_8 : rb8.readReg64 .r13 = rb.readReg64 .r13)
    (hr14_8 : rb8.readReg64 .r14 = rb.readReg64 .r14)
    (hr15_8 : rb8.readReg64 .r15 = rb.readReg64 .r15)
    (hTgtLoc : (pl.atomAddr init_tpAtomId + BitVec.ofNat 64 0x38) +
        (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64 = pl.symAddr "__libc" + 0x38#64)
    (hTgtSysinfo : (pl.atomAddr init_tpAtomId + BitVec.ofNat 64 0x54) +
        (X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0).signExtend 64 = pl.symAddr "__sysinfo")
    (hc2e : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x2e#64) [0x89#8, 0x43#8, 0x30#8])
    (hc31 : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x31#64) [0x48#8, 0x8d#8, 0x05#8, d0, d1, d2, d3])
    (hc38 : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x38#64) [0x48#8, 0x89#8, 0x83#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8])
    (hc3f : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x3f#64) [0x48#8, 0x8d#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8])
    (hc46 : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x46#64) [0x48#8, 0x89#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8])
    (hc4d : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x4d#64) [0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3])
    (hc54 : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x54#64) [0x48#8, 0x89#8, 0x5b#8, 0x10#8])
    (hc58 : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x58#64) [0x48#8, 0x89#8, 0x5b#8, 0x18#8])
    (hc5c : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x5c#64) [0x48#8, 0x89#8, 0x43#8, 0x20#8])
    (hc60 : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x60#64) [0x31#8, 0xc0#8])
    (hc62 : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x62#64) [0x5b#8])
    (hc63 : X86.codeAt (pl.atomAddr init_tpAtomId) slice ⊢
        X86.codeAt (pl.atomAddr init_tpAtomId + 0x63#64) [0xc3#8]) :
    X86.Reaches (pureMemCfg onExit oom onFault) (pl.atomAddr init_tpAtomId + 0x2e#64)
      (X86.codeAt (pl.atomAddr init_tpAtomId) slice ∗
       X86.regsOwn rb8 ∗
       X86.retSlot (rb.readReg64 .rsp) retAddr ∗
       X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
       X86.ptsToU64 (rb.readReg64 .rsp - 8#64) .full (rb.readReg64 .rbx) ∗
       X86.fsBaseOwn tp ∗
       X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
       X86.ptsToU64 tp .full tp ∗
       X86.ptsToU64 (tp + 0x10#64) .full 0#64 ∗
       X86.ptsToU64 (tp + 0x18#64) .full 0#64 ∗
       X86.ptsToU64 (tp + 0x20#64) .full 0#64 ∗
       X86.ptsToU32 (tp + 0x30#64) .full 0#32 ∗
       X86.ptsToU32 (tp + 0x34#64) .full 0#32 ∗
       X86.ptsToU64 (tp + 0x88#64) .full 0#64 ∗
       X86.ptsToU64 (tp + 0xa8#64) .full 0#64)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rbOut : X86Regs,
        ⌜SysvPreserved sysv6Cc rb rbOut⌝ ∗ X86.regsOwn rbOut ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
        X86.fsBaseOwn tp ∗ ErrnoOwn tp) := by
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr init_tpAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  -- 0x2e: mov [rbx + 0x30], eax
  have hs2e : X86.Reaches cfg (base + 0x2e#64)
      (X86.codeAt (base + 0x2e#64) [0x89#8, 0x43#8, 0x30#8] ∗ X86.regsOwn rb8 ∗
        X86.ptsToU32 (tp + 0x30#64) .full 0#32)
      (fun pc' => ⌜pc' = base + 0x31#64⌝ ∗ X86.regsOwn rb8 ∗
        X86.ptsToU32 (tp + 0x30#64) .full ((rb8.readReg64 .rax).truncate 32)) := by
    have h := step_mov_mem32_reg32_ptsTo (cfg := cfg) (pc := base + 0x2e#64) (disp := 0x30#64)
      (bs := [0x89#8, 0x43#8, 0x30#8]) (base := .rbx) (src := .rax) (rb := rb8) (vOld := 0#32)
      (hext _) (by decide) (by decide) rfl
    dsimp only at h; rw [hrbx8] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc2e hs2e (by sep_perm) ?_
  -- 0x31: lea (__libc + 0x38)(%rip), %rax
  let rb9 := rb8.writeReg64 .rax (pl.symAddr "__libc" + 0x38#64)
  have hs31 : X86.Reaches cfg (base + 0x31#64)
      (X86.codeAt (base + 0x31#64) [0x48#8, 0x8d#8, 0x05#8, d0, d1, d2, d3] ∗ X86.regsOwn rb8)
      (fun pc' => ⌜pc' = base + 0x38#64⌝ ∗ X86.regsOwn rb9) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 0x31#64)
      (disp := (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x05#8, d0, d1, d2, d3]) (dst := .rax) (rb := rb8)
      (hext _) (by simp) (by simp) (decode_lea_rax_rip d0 d1 d2 d3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtLoc] at h; simpa [rb9] using h
  refine step_bind hc31 hs31 (by sep_perm) ?_
  -- 0x38: mov [rbx + 0xa8], rax
  have hs38 : X86.Reaches cfg (base + 0x38#64)
      (X86.codeAt (base + 0x38#64) [0x48#8, 0x89#8, 0x83#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb9 ∗ X86.ptsToU64 (tp + 0xa8#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x3f#64⌝ ∗ X86.regsOwn rb9 ∗
        X86.ptsToU64 (tp + 0xa8#64) .full (pl.symAddr "__libc" + 0x38#64)) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x38#64) (disp := 0xa8#64)
      (bs := [0x48#8, 0x89#8, 0x83#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rbx) (src := .rax)
      (rb := rb9) (vOld := 0#64) (hext _) (by decide) (by decide) rfl
    have hrbx9 : rb9.readReg64 .rbx = tp := hrbx8
    have hrax9 : rb9.readReg64 .rax = pl.symAddr "__libc" + 0x38#64 := rfl
    dsimp only at h; rw [hrbx9, hrax9] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc38 hs38 (by sep_perm) ?_
  -- 0x3f: lea rax, [rbx + 0x88]
  let rb10 := rb9.writeReg64 .rax (tp + 0x88#64)
  have hs3f : X86.Reaches cfg (base + 0x3f#64)
      (X86.codeAt (base + 0x3f#64) [0x48#8, 0x8d#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb9)
      (fun pc' => ⌜pc' = base + 0x46#64⌝ ∗ X86.regsOwn rb10) := by
    have h := step_lea_baseDisp (cfg := cfg) (pc := base + 0x3f#64) (disp := 0x88#64)
      (bs := [0x48#8, 0x8d#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (base := .rbx)
      (rb := rb9) (hext _) (by decide) (by decide) rfl
    have hrbx9 : rb9.readReg64 .rbx = tp := hrbx8
    rw [hrbx9] at h; simpa [rb10, bv64_add_ofNat] using h
  refine step_bind hc3f hs3f (by sep_perm) ?_
  -- 0x46: mov [rbx + 0x88], rax
  have hs46 : X86.Reaches cfg (base + 0x46#64)
      (X86.codeAt (base + 0x46#64) [0x48#8, 0x89#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb10 ∗ X86.ptsToU64 (tp + 0x88#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x4d#64⌝ ∗ X86.regsOwn rb10 ∗
        X86.ptsToU64 (tp + 0x88#64) .full (tp + 0x88#64)) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x46#64) (disp := 0x88#64)
      (bs := [0x48#8, 0x89#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rbx) (src := .rax)
      (rb := rb10) (vOld := 0#64) (hext _) (by decide) (by decide) rfl
    have hrbx10 : rb10.readReg64 .rbx = tp := hrbx8
    have hrax10 : rb10.readReg64 .rax = tp + 0x88#64 := rfl
    dsimp only at h; rw [hrbx10, hrax10] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc46 hs46 (by sep_perm) ?_
  -- 0x4d: mov rax, __sysinfo(%rip)
  let rb11 := rb10.writeReg64 .rax sysinfoVal
  have hs4d : X86.Reaches cfg (base + 0x4d#64)
      (X86.codeAt (base + 0x4d#64) [0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3] ∗ X86.regsOwn rb10 ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal)
      (fun pc' => ⌜pc' = base + 0x54#64⌝ ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal) := by
    have h := step_mov_reg64_rip_mem64 (cfg := cfg) (pc := base + 0x4d#64)
      (disp := (X86.Obj.word32OfBytesLE [e0, e1, e2, e3] 0).signExtend 64)
      (bs := [0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3]) (dst := .rax) (rb := rb10) (q := .full) (v := sysinfoVal)
      (hext _) (by simp) (by simp) (decode_mov_rax_rip e0 e1 e2 e3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [bv64_add_ofNat, hTgtSysinfo] at h; simpa [rb11] using h
  refine step_bind hc4d hs4d (by sep_perm) ?_
  -- 0x54: mov [rbx + 0x10], rbx
  have hrbx11 : rb11.readReg64 .rbx = tp := hrbx8
  have hs54 : X86.Reaches cfg (base + 0x54#64)
      (X86.codeAt (base + 0x54#64) [0x48#8, 0x89#8, 0x5b#8, 0x10#8] ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (tp + 0x10#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x58#64⌝ ∗ X86.regsOwn rb11 ∗ X86.ptsToU64 (tp + 0x10#64) .full tp) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x54#64) (disp := 0x10#64)
      (bs := [0x48#8, 0x89#8, 0x5b#8, 0x10#8]) (base := .rbx) (src := .rbx) (rb := rb11) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    dsimp only at h; rw [hrbx11] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc54 hs54 (by sep_perm) ?_
  -- 0x58: mov [rbx + 0x18], rbx
  have hs58 : X86.Reaches cfg (base + 0x58#64)
      (X86.codeAt (base + 0x58#64) [0x48#8, 0x89#8, 0x5b#8, 0x18#8] ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (tp + 0x18#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x5c#64⌝ ∗ X86.regsOwn rb11 ∗ X86.ptsToU64 (tp + 0x18#64) .full tp) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x58#64) (disp := 0x18#64)
      (bs := [0x48#8, 0x89#8, 0x5b#8, 0x18#8]) (base := .rbx) (src := .rbx) (rb := rb11) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    dsimp only at h; rw [hrbx11] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc58 hs58 (by sep_perm) ?_
  -- 0x5c: mov [rbx + 0x20], rax
  have hs5c : X86.Reaches cfg (base + 0x5c#64)
      (X86.codeAt (base + 0x5c#64) [0x48#8, 0x89#8, 0x43#8, 0x20#8] ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (tp + 0x20#64) .full 0#64)
      (fun pc' => ⌜pc' = base + 0x60#64⌝ ∗ X86.regsOwn rb11 ∗
        X86.ptsToU64 (tp + 0x20#64) .full sysinfoVal) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 0x5c#64) (disp := 0x20#64)
      (bs := [0x48#8, 0x89#8, 0x43#8, 0x20#8]) (base := .rbx) (src := .rax) (rb := rb11) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    have hrax11 : rb11.readReg64 .rax = sysinfoVal := rfl
    dsimp only at h; rw [hrbx11, hrax11] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc5c hs5c (by sep_perm) ?_
  -- Drop dead memory slots before epilogue
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb11 ∗ X86.retSlot rsp retAddr ∗
            X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbx) ∗
            X86.fsBaseOwn tp ∗ X86.ptsToU64 tp .full tp ∗
            X86.ptsToU32 (tp + 0x34#64) .full 0#32) ∗ _))
    (X86.sepConj_elim_left _ _)) ?_
  -- 0x60: xor eax, eax
  refine step_bind_exists_pure hc60 (step_xor_reg32_self (cfg := cfg) (pc := base + 0x60#64)
    (bs := [0x31#8, 0xc0#8]) (r := .rax) (rb := rb11) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb12 hag12 => ?_
  have hr12_regs : ∀ r, rb12.readReg64 r = (rb11.writeReg64 .rax 0#64).readReg64 r :=
    fun r => agreeExcept_af_regs hag12 r
  have h12_df : rb12.rflags.df = rb11.rflags.df := by
    have h := agreeExcept_af_df hag12
    simp only [X86Regs.setRFlags, X86Regs.writeReg64, computeLogicFlags] at h; exact h
  have hrsp12 : rb12.readReg64 .rsp = rsp1 := by
    rw [hr12_regs .rsp]; exact hrsp8
  -- 0x62: pop rbx
  have hrsp10 : rsp1 + 8#64 = rsp := BitVec.sub_add_cancel _ _
  let rb13 := (rb12.writeReg64 .rsp rsp).writeReg64 .rbx (rb.readReg64 .rbx)
  have hs62 : X86.Reaches cfg (base + 0x62#64)
      (X86.codeAt (base + 0x62#64) [0x5b#8] ∗ X86.regsOwn rb12 ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .rbx))
      (fun pc' => ⌜pc' = base + 0x63#64⌝ ∗ X86.regsOwn rb13 ∗
        X86.ptsToU64 rsp1 .full (rb.readReg64 .rbx)) := by
    have h := step_pop_reg64 (cfg := cfg) (pc := base + 0x62#64) (bs := [0x5b#8]) (dst := .rbx)
      (rb := rb12) (q := .full) (v := rb.readReg64 .rbx) (hext _) (by decide) (by decide) rfl
    dsimp only at h; rw [hrsp12, hrsp10] at h; simpa [rb13, bv64_add_ofNat] using h
  rw [bv64_add_ofNat]
  refine step_bind hc62 hs62 (by sep_perm) ?_
  refine reclaim_pushed_slot (rsp := rsp) (v := rb.readReg64 .rbx) (cap := cap) (by omega) h264
    (by sep_perm) ?_
  -- Freeze `[tp + 0] = tp` to `TlsSelfPtr tp` (`.discarded`)
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.ptsToU64 tp .full tp ∗ _)) ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_persist tp _ (AsmCore.leBytes64 tp)))
      (X86.bupd_frame_r _ _)) ?_
  -- 0x63: ret
  let rb14 := rb13.writeReg64 .rsp (rsp + 8#64)
  have hret : X86.Reaches cfg (base + 0x63#64)
      (X86.codeAt (base + 0x63#64) [0xc3#8] ∗ X86.regsOwn rb13 ∗ X86.retSlot rsp retAddr)
      (fun pc' => ⌜pc' = retAddr⌝ ∗ X86.regsOwn rb14 ∗ X86.retSlot rsp retAddr) := by
    have h := step_ret (cfg := cfg) (pc := base + 0x63#64) (retAddr := retAddr) (rb := rb13)
      (q := .full) (hext _)
    have hr13 : rb13.readReg64 .rsp = rsp := rfl
    dsimp only [X86.retSlot] at h ⊢; rw [hr13] at h; exact h
  refine X86.Reaches.conseq (by dsimp only [rsp, X86.retSlot]; sep_perm) (fun pc' => ?_)
    (X86.Reaches.frame _ (step_with_code hc63 hret))
  have hpres14 : SysvPreserved sysv6Cc rb rb14 := by
    refine sysvPreserved_of_same_calleeSaved rfl ?_ rfl ?_ ?_ ?_ ?_ ?_
    · change rb12.rflags.df = rb.rflags.df; rw [h12_df]; exact hdf8
    · change rb12.readReg64 .rbp = rb.readReg64 .rbp; rw [hr12_regs .rbp]; exact hrbp8
    · change rb12.readReg64 .r12 = rb.readReg64 .r12; rw [hr12_regs .r12]; exact hr12_8
    · change rb12.readReg64 .r13 = rb.readReg64 .r13; rw [hr12_regs .r13]; exact hr13_8
    · change rb12.readReg64 .r14 = rb.readReg64 .r14; rw [hr12_regs .r14]; exact hr14_8
    · change rb12.readReg64 .r15 = rb.readReg64 .r15; rw [hr12_regs .r15]; exact hr15_8
  have hret14 : readCallConvRets sysv6Cc rb14 = [.int .w64 0#64] := by
    rw [readCallConvRets_sysv6]
    change [Val.int .w64 (rb12.readReg64 .rax)] = _
    rw [hr12_regs .rax]; rfl
  have hErrnoPack : (X86.ptsToU64 tp .discarded tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 0#32) ⊢
      ErrnoOwn tp := by
    unfold ErrnoOwn TlsSelfPtr ErrnoSlot
    exact X86.sepConj_mono_right _ (X86.sepExists_intro _ 0#32)
  exact finish_fnSpec_post
    (PostFn := fun rbOut => ⌜readCallConvRets sysv6Cc rbOut = [.int .w64 0#64]⌝ ∗
      X86.fsBaseOwn tp ∗ ErrnoOwn tp)
    hpres14
    (X86.Entails.trans (by dsimp only [rsp, X86.retSlot]; sep_perm :
        _ ⊢ ((⌜pc' = retAddr⌝ ∗ X86.regsOwn rb14 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.fsBaseOwn tp ∗ (X86.ptsToU64 tp .discarded tp ∗ X86.ptsToU32 (tp + 0x34#64) .full 0#32))) ∗ _))
      (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.pure_sepConj_intro_left hret14 (X86.sepConj_mono_right _ hErrnoPack))))))))

/-- Soundness proof for `__init_tp(tp)` (`init_tpAtom`). -/
public theorem init_tp_fnSpecAt {onExit : ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslRustX86TlsPlacement pl) (tp oldFs sysinfoVal : BitVec 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.atomAddr init_tpAtomId)
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpFnSpec pl tp oldFs sysinfoVal) := by
  intro rb retAddr cap halign hdf hcap
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr init_tpAtomId
  let rsp := rb.readReg64 .rsp
  dsimp only [initTpFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hcap ⊢
  rw [readCallConvArgs_sysv6]
  simp only [X86.emp_sepConj]
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜rb.readReg64 .rdi = tp ∧ tp.toNat < X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hrdi, htpVa⟩ => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (CodeAtomLoaded init_tpAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = 107 := hb.1.trans init_tpAtom_len
  have hnotTls : ∀ r : RelocSite, notTlsPaired init_tpAtom.relocs r := fun _ r1 hr1 => by
    rw [init_tpAtom_relocs] at hr1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl <;> exact And.intro (fun h => nomatch h) (fun h => nomatch h)
  -- Relocation target equations
  have hTgtSta : (base + BitVec.ofNat 64 12) + (X86.Obj.word32OfBytesLE slice 8).signExtend 64 =
      pl.atomAddr set_thread_areaAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x8, kind := .plt32, target := .sym "__set_thread_area" false, addend := -4 })
      (by rw [init_tpAtom_relocs]; simp) (Or.inr rfl) (hnotTls _) hpl.set_thread_area_def 12
    refine h.trans ?_
    simp [LinkPlacement.targetBase, hpl.set_thread_area_addr]
  have hTgtLibc0 : (base + BitVec.ofNat 64 0x19) + (X86.Obj.word32OfBytesLE slice 0x14).signExtend 64 =
      pl.symAddr "__libc" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x14, kind := .pc32, target := .sym "__libc" false, addend := -5 })
      (by rw [init_tpAtom_relocs]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x19
    refine h.trans ?_
    simp [LinkPlacement.targetBase]
  have hTgtLock : (base + BitVec.ofNat 64 0x2c) + (X86.Obj.word32OfBytesLE slice 0x28).signExtend 64 =
      pl.symAddr "__thread_list_lock" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x28, kind := .pc32, target := .sym "__thread_list_lock" false, addend := -4 })
      (by rw [init_tpAtom_relocs]; simp) (Or.inl rfl) (hnotTls _) hpl.thread_list_lock_def 0x2c
    refine h.trans ?_
    simp [LinkPlacement.targetBase]
  have hTgtLoc : (base + BitVec.ofNat 64 0x38) + (X86.Obj.word32OfBytesLE slice 0x34).signExtend 64 =
      pl.symAddr "__libc" + 0x38#64 := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x34, kind := .pc32, target := .sym "__libc" false, addend := 0x34 })
      (by rw [init_tpAtom_relocs]; simp) (Or.inl rfl) (hnotTls _) hpl.libc_def 0x38
    refine h.trans ?_
    simp [LinkPlacement.targetBase]
  have hTgtSysinfo : (base + BitVec.ofNat 64 0x54) + (X86.Obj.word32OfBytesLE slice 0x50).signExtend 64 =
      pl.symAddr "__sysinfo" := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x50, kind := .pc32, target := .sym "__sysinfo" false, addend := -4 })
      (by rw [init_tpAtom_relocs]; simp) (Or.inl rfl) (hnotTls _) hpl.sysinfo_def 0x54
    refine h.trans ?_
    simp [LinkPlacement.targetBase]
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 0x8) (by omega)
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 0x14) (by omega)
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 0x28) (by omega)
  obtain ⟨d0, d1, d2, d3, hDBs, hDW⟩ := slice_word32_take4 (slice := slice) (off := 0x34) (by omega)
  obtain ⟨e0, e1, e2, e3, hEBs, hEW⟩ := slice_word32_take4 (slice := slice) (off := 0x50) (by omega)
  -- Instruction slices
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x53#8] := by
    have h := codeAt_atom_noReloc_eq hreal (off := 0x0) (len := 1) (sub := [0x53#8]) rfl (by rw [← hb.1]; omega) rfl
    rw [BitVec.add_zero] at h; exact h
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xfb#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x1) (len := 3) rfl (by rw [← hb.1]; omega) rfl
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x89#8, 0x3f#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x4) (len := 3) rfl (by rw [← hb.1]; omega) rfl
  have hc7 : X86.codeAt base slice ⊢ X86.codeAt (base + 7#64) [0xe8#8, a0, a1, a2, a3] := by
    have h := codeAt_atom_subslice hreal (off := 0x7) (len := 5) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x7 1 4
    have hop := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x7) (len := 1) rfl
    rw [show (init_tpAtom.bytes.drop 0x7).take 1 = [0xe8#8] from rfl] at hop
    rw [hsp, hop, hABs] at h; exact h
  have hc0c : X86.codeAt base slice ⊢ X86.codeAt (base + 0xc#64) [0x85#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0xc) (len := 2) rfl (by rw [← hb.1]; omega) rfl
  have hc0e : X86.codeAt base slice ⊢ X86.codeAt (base + 0xe#64) [0x78#8, 0x54#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0xe) (len := 2) rfl (by rw [← hb.1]; omega) rfl
  have hc10 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x10#64) [0x75#8, 0x07#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x10) (len := 2) rfl (by rw [← hb.1]; omega) rfl
  have hc12 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x12#64) [0xc6#8, 0x05#8, b0, b1, b2, b3, 0x01#8] := by
    have h := codeAt_atom_subslice hreal (off := 0x12) (len := 7) (by rw [← hb.1]; omega)
    have hsp1 := list_take_split slice 0x12 2 5
    have hsp2 := list_take_split slice 0x14 4 1
    have hpre := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x12) (len := 2) rfl
    rw [show (init_tpAtom.bytes.drop 0x12).take 2 = [0xc6#8, 0x05#8] from rfl] at hpre
    have hsuf := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x18) (len := 1) rfl
    rw [show (init_tpAtom.bytes.drop 0x18).take 1 = [0x01#8] from rfl] at hsuf
    rw [hsp1, show (0x12 + 2 : Nat) = 0x14 from rfl, hsp2, show (0x14 + 4 : Nat) = 0x18 from rfl,
      hpre, hBBs, hsuf] at h
    exact h
  have hc19 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x19#64) [0xc7#8, 0x43#8, 0x38#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x19) (len := 7) rfl (by rw [← hb.1]; omega) rfl
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x20#64) [0xb8#8, 0xda#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x20) (len := 5) rfl (by rw [← hb.1]; omega) rfl
  have hc25 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x25#64) [0x48#8, 0x8d#8, 0x3d#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 0x25) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x25 3 4
    have hop := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x25) (len := 3) rfl
    rw [show (init_tpAtom.bytes.drop 0x25).take 3 = [0x48#8, 0x8d#8, 0x3d#8] from rfl] at hop
    rw [hsp, show (0x25 + 3 : Nat) = 0x28 from rfl, hop, hCBs] at h; exact h
  have hc2c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2c#64) X86.Reaches.syscallBytes :=
    codeAt_atom_noReloc_eq hreal (off := 0x2c) (len := 2) rfl (by rw [← hb.1]; omega) rfl
  have hc2e : X86.codeAt base slice ⊢ X86.codeAt (base + 0x2e#64) [0x89#8, 0x43#8, 0x30#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x2e) (len := 3) rfl (by rw [← hb.1]; omega) rfl
  have hc31 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x31#64) [0x48#8, 0x8d#8, 0x05#8, d0, d1, d2, d3] := by
    have h := codeAt_atom_subslice hreal (off := 0x31) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x31 3 4
    have hop := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x31) (len := 3) rfl
    rw [show (init_tpAtom.bytes.drop 0x31).take 3 = [0x48#8, 0x8d#8, 0x05#8] from rfl] at hop
    rw [hsp, show (0x31 + 3 : Nat) = 0x34 from rfl, hop, hDBs] at h; exact h
  have hc38 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x38#64) [0x48#8, 0x89#8, 0x83#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x38) (len := 7) rfl (by rw [← hb.1]; omega) rfl
  have hc3f : X86.codeAt base slice ⊢ X86.codeAt (base + 0x3f#64) [0x48#8, 0x8d#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x3f) (len := 7) rfl (by rw [← hb.1]; omega) rfl
  have hc46 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x46#64) [0x48#8, 0x89#8, 0x83#8, 0x88#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x46) (len := 7) rfl (by rw [← hb.1]; omega) rfl
  have hc4d : X86.codeAt base slice ⊢ X86.codeAt (base + 0x4d#64) [0x48#8, 0x8b#8, 0x05#8, e0, e1, e2, e3] := by
    have h := codeAt_atom_subslice hreal (off := 0x4d) (len := 7) (by rw [← hb.1]; omega)
    have hsp := list_take_split slice 0x4d 3 4
    have hop := codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 0x4d) (len := 3) rfl
    rw [show (init_tpAtom.bytes.drop 0x4d).take 3 = [0x48#8, 0x8b#8, 0x05#8] from rfl] at hop
    rw [hsp, show (0x4d + 3 : Nat) = 0x50 from rfl, hop, hEBs] at h; exact h
  have hc54 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x54#64) [0x48#8, 0x89#8, 0x5b#8, 0x10#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x54) (len := 4) rfl (by rw [← hb.1]; omega) rfl
  have hc58 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x58#64) [0x48#8, 0x89#8, 0x5b#8, 0x18#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x58) (len := 4) rfl (by rw [← hb.1]; omega) rfl
  have hc5c : X86.codeAt base slice ⊢ X86.codeAt (base + 0x5c#64) [0x48#8, 0x89#8, 0x43#8, 0x20#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x5c) (len := 4) rfl (by rw [← hb.1]; omega) rfl
  have hc60 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x60#64) [0x31#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x60) (len := 2) rfl (by rw [← hb.1]; omega) rfl
  have hc62 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x62#64) [0x5b#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x62) (len := 1) rfl (by rw [← hb.1]; omega) rfl
  have hc63 : X86.codeAt base slice ⊢ X86.codeAt (base + 0x63#64) [0xc3#8] :=
    codeAt_atom_noReloc_eq hreal (off := 0x63) (len := 1) rfl (by rw [← hb.1]; omega) rfl
  -- Split stack (2 slots = 16 bytes) and `tp + 0x10` zeroed tail
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo (tp + 0x10#64) .full (List.replicate 0xb8 0#8) ∗ _))
      (X86.sepConj_mono_left _ (tp_tail_zero_split tp))) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap) h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre (by omega : 8 ≤ cap - 8) (by omega) ?_
  have hr2 : rsp1 - 8#64 = rsp2 := bv64_sub_sub_8 rsp 8
  rw [hr2]
  have hAlign2 : X86.rspAlignedEntry rsp2 := by
    unfold X86.rspAlignedEntry at halign ⊢
    change rsp.toNat % 16 = 8 at halign
    have hsub : rsp2.toNat = rsp.toNat - 16 := bv64_toNat_sub_of_le (by omega)
    omega
  -- 0x0: push rbx
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (bs := [0x53#8]) (src := .rbx) (rb := rb)
    (hext _) (by decide) (by decide) rfl) (by sep_perm) ?_
  -- 0x1: mov rbx, rdi
  let rb2 := rb1.writeReg64 .rbx tp
  have hs1 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xfb#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb2) := by
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi) (rb := rb1)
      (hext _) (by decide) (by decide) rfl
    have hr1 : rb1.readReg64 .rdi = tp := hrdi
    rw [hr1] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc1 hs1 (by sep_perm) ?_
  -- 0x4: mov [rdi], rdi  (writes `tp` to `[tp + 0]`)
  have hs2 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x48#8, 0x89#8, 0x3f#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 tp .full 0#64)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb2 ∗ X86.ptsToU64 tp .full tp) := by
    have h := step_mov_mem64_reg64_ptsTo (cfg := cfg) (pc := base + 4#64) (disp := 0#64)
      (bs := [0x48#8, 0x89#8, 0x3f#8]) (base := .rdi) (src := .rdi) (rb := rb2) (vOld := 0#64)
      (hext _) (by decide) (by decide) rfl
    have hr2i : rb2.readReg64 .rdi = tp := hrdi
    dsimp only at h; rw [hr2i, BitVec.add_zero] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc4 hs2 (by sep_perm) ?_
  -- 0x7: call __set_thread_area(tp)
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hCallSta : X86.Reaches cfg (base + 7#64)
      (X86.codeAt (base + 7#64) [0xe8#8, a0, a1, a2, a3] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = pl.atomAddr set_thread_areaAtomId⌝ ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp2 (base + 12#64)) := by
    have h := step_call_rel (cfg := cfg) (pc := base + 7#64)
      (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
      (bs := [0xe8#8, a0, a1, a2, a3]) (rb := rb2) (hext _) (by simp) (by simp) (decode_callRel_5 a0 a1 a2 a3)
    dsimp only [List.length_cons, List.length_nil] at h
    have hsp : rb2.readReg64 .rsp - 8#64 = rsp2 := hr2
    rw [hsp, hAW, bv64_add_ofNat, hTgtSta] at h; simpa [rb3, X86.retSlot] using h
  refine step_bind hc7 hCallSta (by sep_perm) ?_
  have hSta := set_thread_area_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) (oldFs := oldFs) (tp := tp) htpVa
    rb3 (base + 12#64) (cap - 8 - 8) hAlign2 (by exact hdf) (Nat.zero_le _)
  have hrsp3_eq : rb3.readReg64 .rsp = rsp2 := rfl
  rw [hrsp3_eq] at hSta
  dsimp only [setThreadAreaFnSpec, tlsRes, x86V4Arch, x86V4ArchWith] at hSta
  rw [readCallConvArgs_sysv6] at hSta
  have hStaPre : X86.fsBaseOwn oldFs ⊢ ⌜rb3.readReg64 .rdi = tp⌝ ∗ X86.fsBaseOwn oldFs :=
    X86.pure_sepConj_intro_left hrdi X86.Entails.rfl
  refine X86.Reaches.bind_at
    (X86.Reaches.conseq
      (X86.Entails.trans (by sep_perm :
          _ ⊢ ((CodeAtomLoaded set_thread_areaAtom pl ∗ X86.emp ∗ X86.emp ∗ X86.regsOwn rb3 ∗
            X86.retSlot rsp2 (base + 12#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗ X86.fsBaseOwn oldFs) ∗ _))
        (X86.sepConj_mono_left _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ hStaPre))))))))
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.frame _ hSta)) ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ ((∃ₛ rb4 : X86Regs, ⌜SysvPreserved sysv6Cc rb3 rb4⌝ ∗ X86.regsOwn rb4 ∗
        X86.retSlot rsp2 (base + 12#64) ∗ X86.stackBytes rsp2 (cap - 8 - 8) ∗
        ⌜readCallConvRets sysv6Cc rb4 = [.int .w64 0#64]⌝ ∗ X86.fsBaseOwn tp) ∗ _)) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun rb4 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (⌜SysvPreserved sysv6Cc rb3 rb4⌝ ∗ ⌜readCallConvRets sysv6Cc rb4 = [.int .w64 0#64]⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun hpres4 => ?_
  refine X86.reaches_pure_elim fun hret4 => ?_
  have hrax4 : rb4.readReg64 .rax = 0#64 := by
    rw [readCallConvRets_sysv6] at hret4; injection hret4 with h1; injection h1
  have hrsp4 : rb4.readReg64 .rsp = rsp1 := by
    have h := hpres4.1; change rb4.readReg64 .rsp = rsp2 + 8#64 at h
    rw [h]; apply BitVec.eq_of_toNat_eq
    simp only [rsp2, rsp1, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrbx4 : rb4.readReg64 .rbx = tp := by
    have h := hpres4.2.2 (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h
  have hdf4 : rb4.rflags.df = false := hpres4.2.1.trans hdf
  refine reclaim_pushed_slot (rsp := rsp1) (v := base + 12#64) (cap := cap - 8)
    (by omega) (by omega) (by dsimp only [X86.retSlot]; rw [hr2]; sep_perm) ?_
  -- 0xc: test eax, eax
  refine step_bind_exists_pure hc0c (step_test_reg32_self (cfg := cfg) (pc := base + 0xc#64)
    (bs := [0x85#8, 0xc0#8]) (r := .rax) (rb := rb4) (hext _) (by decide) (by decide) rfl)
    (by sep_perm) fun rb5 hag5 => ?_
  have hr5_regs : ∀ r, rb5.readReg64 r = rb4.readReg64 r := fun r => agreeExcept_af_regs hag5 r
  have h5_df : rb5.rflags.df = false := by
    have h := agreeExcept_af_df hag5
    simp only [X86Regs.setRFlags, computeLogicFlags] at h; exact h.trans hdf4
  have h5_js : evalCond .s rb5.rflags = false := by
    have hsf := agreeExcept_af_sf hag5
    dsimp only [evalCond]; rw [hsf]
    simp only [X86Regs.setRFlags, computeLogicFlags, hrax4]; decide
  have h5_ne : evalCond .ne rb5.rflags = false := by
    have hzf := agreeExcept_af_zf hag5
    dsimp only [evalCond]; rw [hzf]
    simp only [X86Regs.setRFlags, computeLogicFlags, hrax4]; decide
  -- 0xe: js 0x64 (not taken)
  have hs0e : X86.Reaches cfg (base + 0xe#64)
      (X86.codeAt (base + 0xe#64) [0x78#8, 0x54#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 0x10#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0xe#64) (disp := 0x54#64)
      (bs := [0x78#8, 0x54#8]) (cc := .s) (rb := rb5) (hext _) (by decide) (by decide) rfl
    simpa [h5_js, bv64_add_ofNat] using h
  rw [bv64_add_ofNat]
  refine step_bind hc0e hs0e (by sep_perm) ?_
  -- 0x10: jne 0x19 (not taken)
  have hs10 : X86.Reaches cfg (base + 0x10#64)
      (X86.codeAt (base + 0x10#64) [0x75#8, 0x07#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 0x12#64⌝ ∗ X86.regsOwn rb5) := by
    have h := step_jcc_rel (cfg := cfg) (pc := base + 0x10#64) (disp := 0x7#64)
      (bs := [0x75#8, 0x07#8]) (cc := .ne) (rb := rb5) (hext _) (by decide) (by decide) rfl
    simpa [h5_ne, bv64_add_ofNat] using h
  refine step_bind hc10 hs10 (by sep_perm) ?_
  -- 0x12: movb $1, __libc(%rip)
  have hs12 : X86.Reaches cfg (base + 0x12#64)
      (X86.codeAt (base + 0x12#64) [0xc6#8, 0x05#8, b0, b1, b2, b3, 0x01#8] ∗ X86.regsOwn rb5 ∗
        X86.ptsTo (pl.symAddr "__libc") .full [0#8])
      (fun pc' => ⌜pc' = base + 0x19#64⌝ ∗ X86.regsOwn rb5 ∗
        X86.ptsTo (pl.symAddr "__libc") .full [1#8]) := by
    have h := step_mov_mem8_imm_rip_ptsTo (cfg := cfg) (pc := base + 0x12#64)
      (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
      (imm := 1#64) (bs := [0xc6#8, 0x05#8, b0, b1, b2, b3, 0x01#8]) (rb := rb5) (bOld := 0#8)
      (hext _) (by simp) (by simp) (decode_mov_mem8_imm_rip b0 b1 b2 b3 0x01#8)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hBW, bv64_add_ofNat, hTgtLibc0] at h; exact h
  refine step_bind hc12 hs12 (by sep_perm) ?_
  -- 0x19: movl $2, 0x38(%rbx)
  have hrbx5 : rb5.readReg64 .rbx = tp := (hr5_regs .rbx).trans hrbx4
  have hs19 : X86.Reaches cfg (base + 0x19#64)
      (X86.codeAt (base + 0x19#64) [0xc7#8, 0x43#8, 0x38#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8] ∗
        X86.regsOwn rb5 ∗ X86.ptsToU32 (tp + 0x38#64) .full 0#32)
      (fun pc' => ⌜pc' = base + 0x20#64⌝ ∗ X86.regsOwn rb5 ∗ X86.ptsToU32 (tp + 0x38#64) .full 2#32) := by
    have h := step_mov_mem32_imm_ptsTo (cfg := cfg) (pc := base + 0x19#64) (disp := 0x38#64) (imm := 2#64)
      (bs := [0xc7#8, 0x43#8, 0x38#8, 0x02#8, 0x00#8, 0x00#8, 0x00#8]) (base := .rbx) (rb := rb5) (vOld := 0#32)
      (hext _) (by decide) (by decide) rfl
    dsimp only at h; rw [hrbx5] at h; simpa [bv64_add_ofNat] using h
  refine step_bind hc19 hs19 (by sep_perm) ?_
  -- 0x20: mov eax, 0xda (__NR_set_tid_address)
  let rb6 := rb5.writeReg64 .rax 0xda#64
  have hs20 : X86.Reaches cfg (base + 0x20#64)
      (X86.codeAt (base + 0x20#64) [0xb8#8, 0xda#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb5)
      (fun pc' => ⌜pc' = base + 0x25#64⌝ ∗ X86.regsOwn rb6) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 0x20#64) (imm := 0xda#64)
      (bs := [0xb8#8, 0xda#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (rb := rb5)
      (hext _) (by decide) (by decide) rfl
    simpa [rb6, bv64_add_ofNat] using h
  refine step_bind hc20 hs20 (by sep_perm) ?_
  -- 0x25: lea __thread_list_lock(%rip), %rdi
  let rb7 := rb6.writeReg64 .rdi (pl.symAddr "__thread_list_lock")
  have hs25 : X86.Reaches cfg (base + 0x25#64)
      (X86.codeAt (base + 0x25#64) [0x48#8, 0x8d#8, 0x3d#8, c0, c1, c2, c3] ∗ X86.regsOwn rb6)
      (fun pc' => ⌜pc' = base + 0x2c#64⌝ ∗ X86.regsOwn rb7) := by
    have h := step_lea_rip (cfg := cfg) (pc := base + 0x25#64)
      (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
      (bs := [0x48#8, 0x8d#8, 0x3d#8, c0, c1, c2, c3]) (dst := .rdi) (rb := rb6)
      (hext _) (by simp) (by simp) (decode_lea_rdi_rip c0 c1 c2 c3)
    dsimp only [List.length_cons, List.length_nil] at h
    rw [hCW, bv64_add_ofNat, hTgtLock] at h; simpa [rb7] using h
  refine step_bind hc25 hs25 (by sep_perm) ?_
  -- 0x2c: syscall (set_tid_address)
  have hs2c : X86.Reaches cfg (base + 0x2c#64)
      (X86.codeAt (base + 0x2c#64) X86.Reaches.syscallBytes ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 0x2e#64⌝ ∗ X86.Reaches.afterSyscallRegsOwn rb7 AsmCore.SIM_TID) := by
    have h := X86.Reaches.step_syscall_set_tid_address (onExit := onExit) (oom := oom)
      (onFault := onFault) (pc := base + 0x2c#64) (rb := rb7) rfl
    have hpc : (base + 0x2c#64) + 2#64 = base + 0x2e#64 := bv64_add_ofNat base 0x2c 2
    rw [hpc] at h; exact h
  refine step_bind hc2c hs2c (by sep_perm) ?_
  refine X86.Reaches.exists_in_ctx fun rcx' => X86.Reaches.exists_in_ctx fun r11' => ?_
  let rb8 := X86.Reaches.afterSyscallRegs rb7 rcx' r11' AsmCore.SIM_TID
  refine X86.Reaches.mono_pre (X86.Entails.trans (by dsimp only [rsp1, rsp, X86.retSlot]; sep_perm :
      _ ⊢ ((X86.codeAt base slice ∗ X86.regsOwn rb8 ∗ X86.retSlot rsp retAddr ∗
            X86.stackBytes rsp1 (cap - 8) ∗ X86.ptsToU64 rsp1 .full (rb.readReg64 .rbx) ∗
            X86.fsBaseOwn tp ∗ X86.ptsToU64 (pl.symAddr "__sysinfo") .full sysinfoVal ∗
            X86.ptsToU64 tp .full tp ∗
            X86.ptsToU64 (tp + 0x10#64) .full 0#64 ∗ X86.ptsToU64 (tp + 0x18#64) .full 0#64 ∗
            X86.ptsToU64 (tp + 0x20#64) .full 0#64 ∗ X86.ptsToU32 (tp + 0x30#64) .full 0#32 ∗
            X86.ptsToU32 (tp + 0x34#64) .full 0#32 ∗ X86.ptsToU64 (tp + 0x88#64) .full 0#64 ∗
            X86.ptsToU64 (tp + 0xa8#64) .full 0#64) ∗ _))
    (X86.sepConj_elim_left _ _)) ?_
  exact init_tp_after_syscall (onExit := onExit) (oom := oom) (onFault := onFault) (pl := pl)
    hcap h264 hrbx5
    (by change rb5.readReg64 .rsp = rsp1; rw [hr5_regs .rsp]; exact hrsp4)
    (by change rb5.rflags.df = rb.rflags.df; exact h5_df.trans hdf.symm)
    (by change rb5.readReg64 .rbp = rb.readReg64 .rbp; rw [hr5_regs .rbp]
        have h := hpres4.2.2 (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h)
    (by change rb5.readReg64 .r12 = rb.readReg64 .r12; rw [hr5_regs .r12]
        have h := hpres4.2.2 (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h)
    (by change rb5.readReg64 .r13 = rb.readReg64 .r13; rw [hr5_regs .r13]
        have h := hpres4.2.2 (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h)
    (by change rb5.readReg64 .r14 = rb.readReg64 .r14; rw [hr5_regs .r14]
        have h := hpres4.2.2 (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h)
    (by change rb5.readReg64 .r15 = rb.readReg64 .r15; rw [hr5_regs .r15]
        have h := hpres4.2.2 (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs]); injection h)
    (by rw [hDW]; exact hTgtLoc) (by rw [hEW]; exact hTgtSysinfo)
    hc2e hc31 hc38 hc3f hc46 hc4d hc54 hc58 hc5c hc60 hc62 hc63

end VerifiedLibraries.MuslRustX86
