/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Read
import VerifiedLibraries.Musl.Proofs.SyscallCp
import VerifiedLibraries.Musl.Proofs.SyscallRet

/-!
# Musl `write` Proof & `MuslStdioIface` Packaging (`VerifiedLibraries.Musl.Proofs.Write`)

Verifies `writeAtom` (`write(1, buf, count)` on standard output) against
`muslStdoutWriteSpec dq bs outBytes`, and packages `read_sym_ok` and `write_sym_ok` into the
existential `MuslStdioIface` interface (`muslStdioCtx`, `muslStdioIface`).
-/

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

private theorem clamped_len_lt_syscallErrThreshold {len : Nat} {cnt : BitVec 64}
    (hlen : cnt.toNat = len) (hcnt : cnt < Pure.syscallErrThreshold) :
    BitVec.ofNat 64 (min len MAX_RW_COUNT) < Pure.syscallErrThreshold := by
  have hle : min len MAX_RW_COUNT ≤ cnt.toNat := by omega
  have hlt_nat : cnt.toNat < Pure.syscallErrThreshold.toNat := BitVec.lt_def.mp hcnt
  have hlt_pow : min len MAX_RW_COUNT < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hle hlt_nat) Pure.syscallErrThreshold.isLt
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow]
  omega

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

private theorem writeCtx_entails_cp (pl : LinkPlacement) :
    (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) :=
  Entails.trans (sepConj_elim_right _ _)
    (sepConj_mono_right _ (sepConj_elim_left _ _))

private theorem writeCtx_entails_ret (pl : LinkPlacement) :
    (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded syscall_retAtom pl :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

private theorem write_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded writeAtom pl ∗ calleeCtx) (sccpWriteSpec dq bs outBytes))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded writeAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_cp : pl.veneerAt writeAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x2c = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hcnt : rb.x2 < Pure.syscallErrThreshold)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit (pl.atomAddr writeAtom.id)
      ((CodeAtomLoaded writeAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 16 ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 16 ∗ (muslStdoutWriteSpec dq bs outBytes).post rb rb') := by
  dsimp only [muslStdoutWriteSpec]
  sym_stack_alloc 16
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 1#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  sym_call hcp
  let n := min bs.length MAX_RW_COUNT
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 n) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  have hlt_ret : BitVec.ofNat 64 n < Pure.syscallErrThreshold :=
    clamped_len_lt_syscallErrThreshold hlen hcnt
  sym_call hret

/-- `writeAtom` satisfies `muslStdoutWriteSpec dq bs outBytes`. -/
theorem write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr writeAtom.id)
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslStdoutWriteSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hfd, hlen, hcnt, hzero⟩
  exact write_atom_ok_aux onExit pl dq bs outBytes
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (writeCtx_entails_cp pl)
      (syscall_cp_write_sym_ok dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
    (AbiCallOk.mono_ctx (writeCtx_entails_ret pl)
      (syscall_ret_sym_fast_ok hsym_ret))
    hven_cp hven_ret rb hsp hfd hlen hcnt hzero

@[fn_spec "write"]
theorem write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.symAddr "write")
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  rw [hsym]
  exact write_atom_ok onExit pl dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

/-! ## Existential `MuslStdioIface` Instance (`muslStdioCtx`, `muslStdioIface`) -/

/-- Combined persistent code-atom footprint for musl's `read` and `write` standard-stream wrappers. -/
@[expose] def muslStdioCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentMuslStdioCtx (pl : LinkPlacement) : SepPersistent (muslStdioCtx pl) := by
  unfold muslStdioCtx
  infer_instance

/-- Existential `MuslStdioIface` packaging `read_sym_ok` and `write_sym_ok` behind `muslStdioCtx pl`. -/
@[expose] def muslStdioIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_read : pl.symAddr "read" = pl.atomAddr readAtom.id := by rfl)
    (hsym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by rfl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by rfl)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by rfl)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none := by rfl)
    (hven_read_cp : pl.veneerAt readAtom.id 0x24 = none := by rfl)
    (hven_read_ret : pl.veneerAt readAtom.id 0x2c = none := by rfl)
    (hven_write_cp : pl.veneerAt writeAtom.id 0x24 = none := by rfl)
    (hven_write_ret : pl.veneerAt writeAtom.id 0x2c = none := by rfl) :
    MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write") where
  Ctx := muslStdioCtx pl
  read_ok := fun rem =>
    AbiCallOk.mono_ctx (sepConj_mono_right _ (sepConj_elim_right _ _))
      (read_sym_ok rem hsym_read hsym_cp hsym_cp_c hndef_cp_c hsym_ret
        hven_cp_c hven_read_cp hven_read_ret)
  write_ok := fun dq bs outBytes =>
    AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (write_sym_ok dq bs outBytes hsym_write hsym_cp hsym_cp_c hndef_cp_c hsym_ret
        hven_cp_c hven_write_cp hven_write_ret)

end VerifiedLibraries.Musl
end
