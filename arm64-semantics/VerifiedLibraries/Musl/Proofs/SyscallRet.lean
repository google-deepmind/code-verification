/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import VerifiedLibraries.Musl.Proofs.ErrnoLocation

/-!
# Musl `__syscall_ret` Proofs (`VerifiedLibraries.Musl.Proofs.SyscallRet`)

Verifies `syscall_retAtom` (`__syscall_ret`) against both:
1. `syscallRetOkSpec`: fast non-error path (`rb.x0 < Pure.syscallErrThreshold`), requiring `0` stack
   bytes, `0` callees, and no `ErrnoOwn` resource.
2. `syscallRetSpec`: general contract across both non-error (`rb.x0 < Pure.syscallErrThreshold`) and
   negative-errno (`rb.x0 ≥ Pure.syscallErrThreshold`) returns, updating thread-local `ErrnoOwn` via
   `___errno_location` and returning `-1#64` on error.
-/

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open Carbon
open Carbon.ObjLink

private theorem errnoOwn_intro (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full val) ⊢ ErrnoOwn := by
  unfold ErrnoOwn
  exact Entails.trans
    (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) val)
    (sepExists_intro (fun tp' => ∃ₛ v, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full v) tp)

private theorem errnoOwn_intro_ptsTo (tp : BitVec 64) (val : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 val)) ⊢ ErrnoOwn :=
  errnoOwn_intro tp val

/-! ## 1. Fast Non-Error Path (`syscall_ret_ok_fast`) -/

/-- `syscall_retAtom` satisfies `syscallRetOkSpec` (`rb.x0 < Pure.syscallErrThreshold`, `0` stack). -/
theorem syscall_ret_ok_fast (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [syscallRetOkSpec]
  apply Reaches.mono_pre (P' := ⌜rb.x0 < Pure.syscallErrThreshold⌝ ∗
    (CodeAtomLoaded syscall_retAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0))
  · sep_perm
  apply Reaches.pure_left
  intro hlt
  sym_steps
  sym_branch hlo
  · sym_steps
    sym_ret
  · exact absurd ((Pure.cmn_0xfff_no_carry_iff rb.x0).mpr hlt) (of_decide_eq_false hlo)

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  rw [hsym]
  exact syscall_ret_ok_fast onExit pl

/-! ## 2. General Success + Error Path (`syscall_ret_ok_full`) -/

private def errnoLocationCtxSpec (tp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ rb' => ⌜rb'.x0 = tp - 0xa4#64⌝

private theorem errno_location_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id) :
    AbiCallOk onExit (pl.symAddr "___errno_location")
      (CodeAtomLoaded errno_locationAtom pl ∗ tpidrOwn .discarded tp)
      (errnoLocationCtxSpec tp) := by
  rw [hsym_errno]
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [errnoLocationCtxSpec]
  sym_steps
  sym_ret

private theorem syscall_ret_ok_full_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x10 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (tp : BitVec 64) (errnoVal : BitVec 32) :
    Reaches onExit (pl.atomAddr syscall_retAtom.id)
      ((tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
        ((CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗
          regsOwn rb ∗ StackBelow rb.sp 16))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 16 ∗ syscallRetSpec.post rb rb') := by
  dsimp only [syscallRetSpec]
  sym_steps
  sym_branch hlo
  · have hlt : rb.x0 < Pure.syscallErrThreshold :=
      (Pure.cmn_0xfff_no_carry_iff rb.x0).mp (of_decide_eq_true hlo)
    simp only [hlt, ↓reduceIte]
    sep_rw [errnoOwn_intro tp errnoVal]
    sym_steps
    sym_ret
  · have hnlt : ¬ rb.x0 < Pure.syscallErrThreshold :=
      fun h => of_decide_eq_false hlo ((Pure.cmn_0xfff_no_carry_iff rb.x0).mpr h)
    simp only [hnlt, ↓reduceIte]
    sym_stack_alloc 16
    sym_steps
    sym_call (errno_location_ctx_ok tp hsym_errno)
    apply Reaches.assert_pure (φ := rb_ret.x0 = tp - 0xa4#64) (by sep_frame)
    intro hx0
    dsimp only [ptsToU32]
    rw [hx0]
    sym_steps
    sep_rw [errnoOwn_intro_ptsTo tp (BitVec.truncate 32 0#64 - BitVec.truncate 32 rb.x0)]
    sym_stack_free
    sym_ret

/-- `syscall_retAtom` satisfies `syscallRetSpec` across both non-error and negative-errno inputs. -/
theorem syscall_ret_ok_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x10 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [syscallRetSpec]
  apply Reaches.mono_pre (P' :=
    (∃ₛ (tp : BitVec 64) (errnoVal : BitVec 32),
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ∗
    ((CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl) ∗
      regsOwn rb ∗ StackBelow rb.sp 16))
  · unfold ErrnoOwn; sep_perm
  simp only [sepExists_sepConj_left]
  apply Reaches.exists_left
  intro tp
  apply Reaches.exists_left
  intro errnoVal
  exact syscall_ret_ok_full_aux onExit pl hsym_errno hven_errno rb hsp tp errnoVal

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x10 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  rw [hsym]
  exact syscall_ret_ok_full onExit pl hsym_errno hven_errno

end VerifiedLibraries.Musl
end
