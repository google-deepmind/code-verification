/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec

/-!
# Generalized x86-64 Rust-Sysroot Musl CRT Placement & Contracts (`VerifiedLibraries.MuslRustX86.Proofs.CrtContract`)

Defines generalized placement predicates (`MuslRustX86ExitPlacementCore`, `MuslRustX86CrtPlacementCore`)
and contracts (`voidTransformFnSpec`, `ExitTerminatesWithAt`) supporting both minimal C/no-TLS ELFs
(weak 1-byte `__stdio_exit`, empty `.init_array`/`.fini_array`) and full Rust static ELFs
(65-byte `stdio_exitAtom`, 1-entry `.init_array`/`.fini_array`, and `PT_TLS`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

/-- Core exit & init/fini placement obligations independent of `__stdio_exit` implementation
    (1-byte weak stub vs. 65-byte `stdio_exitAtom`) and `.fini_array` length (0 vs. 1 entry). -/
structure MuslRustX86ExitPlacementCore (pl : LinkPlacement) : Prop where
  exit_addr : pl.symAddr "exit" = pl.atomAddr exit_exitAtomId := by decide
  exit_exit_addr : pl.symAddr "_Exit" = pl.atomAddr exitAtomId := by decide
  exit_exit_def : pl.isUndefWeakTarget (.sym "_Exit" false) = false := by decide
  funcs_on_exit_addr : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtomId := by decide
  funcs_on_exit_def : pl.isUndefWeakTarget (.sym "__funcs_on_exit" true) = false := by decide
  libc_exit_fini_addr : pl.symAddr "__libc_exit_fini" = pl.atomAddr libc_exit_finiAtomId := by decide
  libc_exit_fini_def : pl.isUndefWeakTarget (.sym "__libc_exit_fini" true) = false := by decide
  stdio_exit_def : pl.isUndefWeakTarget (.sym "__stdio_exit" true) = false := by decide
  fini_addr : pl.symAddr "_fini" = pl.atomAddr crti_fini_s4AtomId := by decide
  crtn_fini_adj : pl.atomAddr crtn_fini_s4AtomId = pl.atomAddr crti_fini_s4AtomId + 1#64 := by decide
  fini_def : pl.isUndefWeakTarget (.sym "_fini" true) = false := by decide
  fini_array_end_def : pl.isUndefWeakTarget (.sym "__fini_array_end" true) = false := by decide
  fini_array_start_def : pl.isUndefWeakTarget (.sym "__fini_array_start" true) = false := by decide

/-- Project legacy empty-`.fini_array` / weak-`__stdio_exit` placement into `MuslRustX86ExitPlacementCore`. -/
theorem MuslRustX86ExitPlacement.toCore {pl : LinkPlacement}
    (h : MuslRustX86ExitPlacement pl) : MuslRustX86ExitPlacementCore pl :=
  { exit_addr := h.exit_addr, exit_exit_addr := h.exit_exit_addr,
    exit_exit_def := h.exit_exit_def, funcs_on_exit_addr := h.funcs_on_exit_addr,
    funcs_on_exit_def := h.funcs_on_exit_def, libc_exit_fini_addr := h.libc_exit_fini_addr,
    libc_exit_fini_def := h.libc_exit_fini_def, stdio_exit_def := h.stdio_exit_def,
    fini_addr := h.fini_addr, crtn_fini_adj := h.crtn_fini_adj, fini_def := h.fini_def,
    fini_array_end_def := h.fini_array_end_def, fini_array_start_def := h.fini_array_start_def }

/-- Core CRT startup/teardown placement obligations independent of `.init_array`/`.fini_array`
    length and `__stdio_exit` implementation. -/
structure MuslRustX86CrtPlacementCore (pl : LinkPlacement) extends MuslRustX86ExitPlacementCore pl where
  start_addr : pl.symAddr "_start" = pl.atomAddr crt1_text_s0AtomId := by decide
  start_c_addr : pl.symAddr "_start_c" = pl.atomAddr start_cAtomId := by decide
  start_c_def : pl.isUndefWeakTarget (.sym "_start_c" false) = false := by decide
  libc_start_main_addr : pl.symAddr "__libc_start_main" = pl.atomAddr libc_start_mainAtomId := by decide
  libc_start_main_def : pl.isUndefWeakTarget (.sym "__libc_start_main" false) = false := by decide
  init_libc_def : pl.isUndefWeakTarget (.sym "__init_libc" false) = false := by decide
  libc_start_init_addr : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtomId := by decide
  libc_start_init_def : pl.isUndefWeakTarget (.sym "__libc_start_init" true) = false := by decide
  init_addr : pl.symAddr "_init" = pl.atomAddr crti_init_s3AtomId := by decide
  crtn_init_adj : pl.atomAddr crtn_init_s3AtomId = pl.atomAddr crti_init_s3AtomId + 1#64 := by decide
  init_def : pl.isUndefWeakTarget (.sym "_init" true) = false := by decide
  main_def : pl.isUndefWeakTarget (.sym "main" false) = false := by decide
  exit_def : pl.isUndefWeakTarget (.sym "exit" false) = false := by decide
  init_array_start_def : pl.isUndefWeakTarget (.sym "__init_array_start" true) = false := by decide
  init_array_end_def : pl.isUndefWeakTarget (.sym "__init_array_end" true) = false := by decide

/-- Project legacy empty-`.init_array`/`.fini_array` placement into `MuslRustX86CrtPlacementCore`. -/
theorem MuslRustX86CrtPlacement.toCore {pl : LinkPlacement}
    (h : MuslRustX86CrtPlacement pl) : MuslRustX86CrtPlacementCore pl :=
  { toMuslRustX86ExitPlacementCore := h.toMuslRustX86ExitPlacement.toCore,
    start_addr := h.start_addr, start_c_addr := h.start_c_addr, start_c_def := h.start_c_def,
    libc_start_main_addr := h.libc_start_main_addr, libc_start_main_def := h.libc_start_main_def,
    init_libc_def := h.init_libc_def, libc_start_init_addr := h.libc_start_init_addr,
    libc_start_init_def := h.libc_start_init_def, init_addr := h.init_addr,
    crtn_init_adj := h.crtn_init_adj, init_def := h.init_def, main_def := h.main_def,
    exit_def := h.exit_def, init_array_start_def := h.init_array_start_def,
    init_array_end_def := h.init_array_end_def }

/-- Zero-argument state-transforming contract (`P → Q`), used for non-empty
    `.init_array`/`.fini_array` hooks (`libc_start_init`, `libc_exit_fini`, `do_init`, `do_fini`). -/
@[expose] def voidTransformFnSpec (P Q : X86.SepProp) (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun _ => P
      post := fun _ _ => Q }

/-- Diverging process-termination contract for `_Exit(code)` / `exit(code)` under `pureMemCfg`
    with an additional linear/persistent precondition `extraPre` (e.g., `__stdio_exit` / `.fini_array`
    state). -/
@[expose] def ExitTerminatesWithAt (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop)
    (entryAddr : BitVec 64) (ctx extraPre : X86.SepProp) (stackNeed : Nat) : Prop :=
  ∀ (rb : X86Regs) (retAddr : BitVec 64) (cap : Nat)
    (outBs errBs : List (BitVec 8)) (qFs : Dfrac)
    (entries : AsmCore.FsPath → Option AsmCore.FsEntry)
    (post : BitVec 64 → X86.SepProp),
    X86.rspAlignedEntry (rb.readReg64 .rsp) →
    rb.rflags.df = false →
    stackNeed ≤ cap →
    (∀ fs : AsmCore.FsState, fs.entries = entries →
      onExit { exitCode := ((rb.readReg64 .rdi).truncate 32).signExtend 64 &&& 0xff#64
               signal := none
               stdout := outBs
               stderr := errBs
               fs := fs }) →
    X86.Reaches (pureMemCfg onExit oom onFault) entryAddr
      (ctx ∗ extraPre ∗ X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries)
      post

end VerifiedLibraries.MuslRustX86

end
