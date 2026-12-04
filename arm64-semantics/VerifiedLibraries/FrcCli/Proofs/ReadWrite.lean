/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.SyscallCp

/-!
# Hybrid `FrcCli` `read` & `write` Proofs (`VerifiedLibraries.FrcCli.Proofs.ReadWrite`)

Verifies Zig-compiled `readAtom` and `writeAtom` (`12` instructions each, `16`-byte frame) tail-calling
Rust `libc.a`'s `syscall_retAtom` (`MuslRust.syscallRetOkSpec`, `stackNeed = 32`), yielding
`frcStdinReadSpec` and `frcStdoutWriteSpec` (`stackNeed = 48 = 16 + 32`) packaged into existential
`FrcStdioIface onExit pl`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

/-! ## 1. Standard-Stream `read` & `write` Contracts (`stackNeed = 48`) -/

/-- Contract for `read(0, buf, count)` on `stdinStream rem` (`stackNeed = 48 = 16 + 32`),
    clamped to `MAX_RW_COUNT` per Linux `sys_read`. -/
def frcStdinReadSpec (rem : List (BitVec 8)) (stackNeed : Nat := 48) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x2 < VerifiedLibraries.MuslRust.syscallErrThreshold ∧
      (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsToUninit rb.x1 rb.x2.toNat ∗
    stdinStream rem
  post := fun rb rb' =>
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    ptsTo rb.x1 .full chunk ∗
    ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
    stdinStream (rem.drop n)

theorem frcStdinReadSpec_frameX16 (rem : List (BitVec 8)) (stackNeed : Nat) :
    (frcStdinReadSpec rem stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem frcStdinReadSpec_frameX30 (rem : List (BitVec 8)) (stackNeed : Nat) :
    (frcStdinReadSpec rem stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Contract for `write(1, buf, count)` on `stdoutStream outBytes` (`stackNeed = 48 = 16 + 32`),
    clamped to `MAX_RW_COUNT` per Linux `sys_write`. -/
def frcStdoutWriteSpec (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (stackNeed : Nat := 48) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧ rb.x2.toNat = bs.length ∧
      rb.x2 < VerifiedLibraries.MuslRust.syscallErrThreshold ∧
      (bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stdoutStream outBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x1 dq bs ∗
    stdoutStream (outBytes ++ bs.take n)

theorem frcStdoutWriteSpec_frameX16 (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (stackNeed : Nat) :
    (frcStdoutWriteSpec dq bs outBytes stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem frcStdoutWriteSpec_frameX30 (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (stackNeed : Nat) :
    (frcStdoutWriteSpec dq bs outBytes stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. `readAtom` & `writeAtom` Proofs Parameterized over `syscallRetOkSpec` -/

private theorem take_clamped_len_lt_syscallErrThreshold (rem : List (BitVec 8)) {cnt : BitVec 64}
    (hcnt : cnt < VerifiedLibraries.MuslRust.syscallErrThreshold) :
    BitVec.ofNat 64 (rem.take (min cnt.toNat MAX_RW_COUNT)).length <
      VerifiedLibraries.MuslRust.syscallErrThreshold := by
  have hle : (rem.take (min cnt.toNat MAX_RW_COUNT)).length ≤ cnt.toNat := by
    rw [List.length_take]; omega
  have hlt_nat : cnt.toNat < VerifiedLibraries.MuslRust.syscallErrThreshold.toNat :=
    BitVec.lt_def.mp hcnt
  have hlt_pow : (rem.take (min cnt.toNat MAX_RW_COUNT)).length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hle hlt_nat)
      VerifiedLibraries.MuslRust.syscallErrThreshold.isLt
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow]
  omega

private theorem clamped_len_lt_syscallErrThreshold {len : Nat} {cnt : BitVec 64}
    (hlen : cnt.toNat = len)
    (hcnt : cnt < VerifiedLibraries.MuslRust.syscallErrThreshold) :
    BitVec.ofNat 64 (min len MAX_RW_COUNT) <
      VerifiedLibraries.MuslRust.syscallErrThreshold := by
  have hle : min len MAX_RW_COUNT ≤ cnt.toNat := by omega
  have hlt_nat : cnt.toNat < VerifiedLibraries.MuslRust.syscallErrThreshold.toNat :=
    BitVec.lt_def.mp hcnt
  have hlt_pow : min len MAX_RW_COUNT < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hle hlt_nat)
      VerifiedLibraries.MuslRust.syscallErrThreshold.isLt
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow]
  omega

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

/-- `readAtom` satisfies `frcStdinReadSpec rem 48` given `syscall_cp` and `MuslRust.syscallRetOkSpec`. -/
theorem frc_read_atom_ok_of_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rem : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded readAtom pl)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (VerifiedLibraries.Musl.sccpReadSpec rem))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
      VerifiedLibraries.MuslRust.syscallRetOkSpec)
    (hven_cp : pl.veneerAt readAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr readAtom.id) ctx (frcStdinReadSpec rem 48) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [frcStdinReadSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hfd, hcnt, hzero⟩
  sym_stack_alloc 16
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 0#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  have hcnt_musl : rb.x2 < VerifiedLibraries.Musl.Pure.syscallErrThreshold := hcnt
  sym_call hcp
  let n := min rb.x2.toNat MAX_RW_COUNT
  let chunk := rem.take n
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = BitVec.ofNat 64 chunk.length) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  have hlt_ret :
      BitVec.ofNat 64 chunk.length <
        VerifiedLibraries.MuslRust.syscallErrThreshold :=
    take_clamped_len_lt_syscallErrThreshold rem hcnt
  sym_call hret

/-- `writeAtom` satisfies `frcStdoutWriteSpec dq bs outBytes 48` given `syscall_cp` and
    `MuslRust.syscallRetOkSpec`. -/
theorem frc_write_atom_ok_of_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (VerifiedLibraries.Musl.sccpWriteSpec dq bs outBytes))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
      VerifiedLibraries.MuslRust.syscallRetOkSpec)
    (hven_cp : pl.veneerAt writeAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr writeAtom.id) ctx (frcStdoutWriteSpec dq bs outBytes 48) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [frcStdoutWriteSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hfd, hlen, hcnt, hzero⟩
  sym_stack_alloc 16
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 1#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  have hcnt_musl : rb.x2 < VerifiedLibraries.Musl.Pure.syscallErrThreshold := hcnt
  sym_call hcp
  let n := min bs.length MAX_RW_COUNT
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 n) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  have hlt_ret :
      BitVec.ofNat 64 n < VerifiedLibraries.MuslRust.syscallErrThreshold :=
    clamped_len_lt_syscallErrThreshold hlen hcnt
  sym_call hret

/-! ## 3. `FrcStdioPlacement`, `FrcStdioCtx`, `@[fn_spec]`, & `FrcStdioIface` -/

/-- Pure symbol-resolution, weak-binding, and veneer-absence side conditions for `read` and `write`
    in `libfrc_cli_runtime.a`. Every field defaults to `by decide`. -/
structure FrcStdioPlacement (pl : LinkPlacement) : Prop where
  sym_read : pl.symAddr "read" = pl.atomAddr readAtom.id := by decide
  sym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by decide
  sym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by decide
  sym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by decide
  ndef_cp_c : pl.undefWeak "__syscall_cp_c" = false := by decide
  sym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  ven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none := by decide
  ven_read_cp : pl.veneerAt readAtom.id 0x24 = none := by decide
  ven_read_ret : pl.veneerAt readAtom.id 0x2c = none := by decide
  ven_write_cp : pl.veneerAt writeAtom.id 0x24 = none := by decide
  ven_write_ret : pl.veneerAt writeAtom.id 0x2c = none := by decide

/-- Persistent loaded-code context for `FrcCli`'s `read` and `write` wrappers. -/
def FrcStdioCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentFrcStdioCtx (pl : LinkPlacement) :
    SepPersistent (FrcStdioCtx pl) := by
  unfold FrcStdioCtx
  infer_instance

@[fn_spec "read"]
theorem frc_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8)) (hpl : FrcStdioPlacement pl) :
    AbiCallOk onExit (pl.symAddr "read") (FrcStdioCtx pl) (frcStdinReadSpec rem 48) := by
  rw [hpl.sym_read]
  refine frc_read_atom_ok_of_ret rem
    (by unfold FrcStdioCtx; sep_cancel)
    (AbiCallOk.mono_ctx (by unfold FrcStdioCtx; sep_cancel)
      (VerifiedLibraries.Musl.syscall_cp_read_sym_ok rem
        hpl.sym_cp hpl.sym_cp_c hpl.ndef_cp_c hpl.ven_cp_c))
    (AbiCallOk.mono_ctx (by unfold FrcStdioCtx; sep_cancel)
      (VerifiedLibraries.MuslRust.syscall_ret_sym_fast_ok hpl.sym_ret))
    hpl.ven_read_cp hpl.ven_read_ret

@[fn_spec "write"]
theorem frc_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8)) (hpl : FrcStdioPlacement pl) :
    AbiCallOk onExit (pl.symAddr "write") (FrcStdioCtx pl)
      (frcStdoutWriteSpec dq bs outBytes 48) := by
  rw [hpl.sym_write]
  refine frc_write_atom_ok_of_ret dq bs outBytes
    (by unfold FrcStdioCtx; sep_cancel)
    (AbiCallOk.mono_ctx (by unfold FrcStdioCtx; sep_cancel)
      (VerifiedLibraries.Musl.syscall_cp_write_sym_ok dq bs outBytes
        hpl.sym_cp hpl.sym_cp_c hpl.ndef_cp_c hpl.ven_cp_c))
    (AbiCallOk.mono_ctx (by unfold FrcStdioCtx; sep_cancel)
      (VerifiedLibraries.MuslRust.syscall_ret_sym_fast_ok hpl.sym_ret))
    hpl.ven_write_cp hpl.ven_write_ret

/-- Existential standard-stream I/O interface consumed by `frc_read_all`, `frc_write_all`, and `main`. -/
structure FrcStdioIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  readStackNeed : Nat := 48
  writeStackNeed : Nat := 48
  readStackNeed_le : readStackNeed ≤ 256
  writeStackNeed_le : writeStackNeed ≤ 256
  read_ok : ∀ rem : List (BitVec 8),
    AbiCallOk onExit (pl.symAddr "read") Ctx (frcStdinReadSpec rem readStackNeed)
  write_ok : ∀ (dq : Dfrac) (bs outBytes : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr "write") Ctx (frcStdoutWriteSpec dq bs outBytes writeStackNeed)

attribute [instance] FrcStdioIface.isPers

/-- Instantiate `FrcStdioIface onExit pl` (`readStackNeed = 48`, `writeStackNeed = 48`). -/
def frcStdioIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcStdioPlacement pl) : FrcStdioIface onExit pl where
  Ctx := FrcStdioCtx pl
  readStackNeed := 48
  writeStackNeed := 48
  readStackNeed_le := by decide
  writeStackNeed_le := by decide
  read_ok rem := frc_read_sym_ok rem hpl
  write_ok dq bs outBytes := frc_write_sym_ok dq bs outBytes hpl

@[simp] theorem frcStdioIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcStdioPlacement pl) :
    (frcStdioIface onExit pl hpl).Ctx = FrcStdioCtx pl := rfl

@[simp] theorem frcStdioIface_readStackNeed (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcStdioPlacement pl) :
    (frcStdioIface onExit pl hpl).readStackNeed = 48 := rfl

@[simp] theorem frcStdioIface_writeStackNeed (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : FrcStdioPlacement pl) :
    (frcStdioIface onExit pl hpl).writeStackNeed = 48 := rfl

end VerifiedLibraries.FrcCli

end
