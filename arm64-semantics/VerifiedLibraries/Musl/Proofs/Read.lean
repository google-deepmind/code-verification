/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import VerifiedLibraries.Musl.Proofs.SyscallCp
import VerifiedLibraries.Musl.Proofs.SyscallRet

/-!
# Musl `read` Proof (`VerifiedLibraries.Musl.Proofs.Read`)

Verifies `readAtom` (`read(0, buf, count)` on standard input) against `muslStdinReadSpec rem`,
composing `syscall_cp_read_sym_ok` (`bl __syscall_cp`) and `syscall_ret_sym_fast_ok`
(`b __syscall_ret` tail-call).
-/

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

private theorem take_clamped_len_lt_syscallErrThreshold (rem : List (BitVec 8)) {cnt : BitVec 64}
    (hcnt : cnt < Pure.syscallErrThreshold) :
    BitVec.ofNat 64 (rem.take (min cnt.toNat MAX_RW_COUNT)).length < Pure.syscallErrThreshold := by
  have hle : (rem.take (min cnt.toNat MAX_RW_COUNT)).length ≤ cnt.toNat := by
    rw [List.length_take]; omega
  have hlt_nat : cnt.toNat < Pure.syscallErrThreshold.toNat := BitVec.lt_def.mp hcnt
  have hlt_pow : (rem.take (min cnt.toNat MAX_RW_COUNT)).length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hle hlt_nat) Pure.syscallErrThreshold.isLt
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow]
  omega

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

private theorem readCtx_entails_cp (pl : LinkPlacement) :
    (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) :=
  Entails.trans (sepConj_elim_right _ _)
    (sepConj_mono_right _ (sepConj_elim_left _ _))

private theorem readCtx_entails_ret (pl : LinkPlacement) :
    (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded syscall_retAtom pl :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

private theorem read_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded readAtom pl ∗ calleeCtx) (sccpReadSpec rem))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded readAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hven_cp : pl.veneerAt readAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x2c = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hcnt : rb.x2 < Pure.syscallErrThreshold)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit (pl.atomAddr readAtom.id)
      ((CodeAtomLoaded readAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 16 ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 16 ∗ (muslStdinReadSpec rem).post rb rb') := by
  dsimp only [muslStdinReadSpec]
  sym_stack_alloc 16
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 0#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  sym_call hcp
  let n := min rb.x2.toNat MAX_RW_COUNT
  let chunk := rem.take n
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = BitVec.ofNat 64 chunk.length) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  have hlt_ret : BitVec.ofNat 64 chunk.length < Pure.syscallErrThreshold :=
    take_clamped_len_lt_syscallErrThreshold rem hcnt
  sym_call hret

/-- `readAtom` satisfies `muslStdinReadSpec rem`. -/
theorem read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt readAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr readAtom.id)
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdinReadSpec rem) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [muslStdinReadSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hfd, hcnt, hzero⟩
  exact read_atom_ok_aux onExit pl rem
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (readCtx_entails_cp pl)
      (syscall_cp_read_sym_ok rem hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
    (AbiCallOk.mono_ctx (readCtx_entails_ret pl)
      (syscall_ret_sym_fast_ok hsym_ret))
    hven_cp hven_ret rb hsp hfd hcnt hzero

@[fn_spec "read"]
theorem read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "read" = pl.atomAddr readAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt readAtom.id 0x24 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.symAddr "read")
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdinReadSpec rem) := by
  rw [hsym]
  exact read_atom_ok onExit pl rem hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

end VerifiedLibraries.Musl
end
