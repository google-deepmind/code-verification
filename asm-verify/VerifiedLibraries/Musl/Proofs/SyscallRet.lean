/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.ErrnoLocation
import VerifiedLibraries.Musl.Proofs.V5Helpers
import VerifiedLibraries.Musl.Generated.SyscallRetFastV4
import VerifiedLibraries.Musl.Generated.SyscallRetFullV4

/-!
# Musl `__syscall_ret` Proofs (`VerifiedLibraries.Musl.Proofs.SyscallRet`)

Verifies `syscall_retAtom` (`__syscall_ret`) using out-of-source generated `NoTpidr` V4
certificates (`Generated/{SyscallRetFastV4,SyscallRetFullV4}`) and ProofLib V5 Tier 0 `MidProg`
against both `syscallRetOkSpec` (fast non-error path) and `syscallRetSpec` (general path across
non-error and negative-errno returns).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.V5Helpers
open VerifiedLibraries.Musl.Generated.SyscallRetFastV4
open VerifiedLibraries.Musl.Generated.SyscallRetFullV4

private theorem evalOvfPred_addU_0xfff_eq (x0 : BitVec 64) :
    evalOvfPred .addU .w64 x0 0xfff#64 = decide (¬ x0 < Pure.syscallErrThreshold) := by
  have hTh : Pure.syscallErrThreshold.toNat = 2 ^ 64 - 0xfff := rfl
  simp only [evalOvfPred, W.bits, BitVec.lt_def, hTh, BitVec.toNat_ofNat]
  by_cases h : x0.toNat < 2 ^ 64 - 0xfff
  · have h1 : ¬ (2 ^ 64 ≤ x0.toNat + 4095) := by omega
    simp [h, h1]
  · have h1 : 2 ^ 64 ≤ x0.toNat + 4095 := by omega
    simp [h, h1]

private def syscallRetFullV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 _] => ErrnoOwn
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0], [.int .w64 ret] =>
        ErrnoOwn ∗ ⌜ret = if x0 < Pure.syscallErrThreshold then x0 else -1#64⌝
    | _, _ => ⌜False⌝

private def errnoLocV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre := fun _ => tpidrOwn .discarded tp
  post := fun _ rets =>
    match rets with
    | [.int .w64 addr] => tpidrOwn .discarded tp ∗ ⌜addr = tp - 0xa4#64⌝
    | _ => ⌜False⌝

/-! ## 1. Fast Non-Error Path (`syscall_ret_ok_fast`) -/

public section

/-- `syscall_retAtom` satisfies `syscallRetOkSpec` (`rb.x0 < Pure.syscallErrThreshold`, `0` stack). -/
theorem syscall_ret_ok_fast (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  let ctx := CodeAtomLoaded syscall_retAtom pl
  have hVen : ctx ⊢ AtomLiveVeneersLoaded syscall_retAtom syscallRetFast_hints pl :=
    Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr _ ⟨b, hb, hdead, hle, hlt⟩ => by
      dsimp only [syscall_retAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      dsimp only [syscallRetFast_hints] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> simp_all)
  refine abiCallOk_of_midFn_ext (ccTable := syscallRetFast_ccTable) (flavor := .sysv)
    0 0 1 1 syscallRetFast_l2 [] 0
    (fun xs => match xs with | [x0] => ⌜x0 < Pure.syscallErrThreshold⌝ | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with | [x0], [r] => ⌜r = x0⌝ | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ _ =>
      syscallRetFast_lowerSoundWith_liveVeneers onExit pl ctx envCtx (Entails.refl _) hVen)
    (fun xs hLen => by
      match xs with
      | [x0] =>
        refine Entails.trans (sepConj_elim_right _ _) (pure_elim fun hlt => ?_)
        have hOvf : evalOvfPred .addU .w64 x0 0xfff#64 = false := by
          rw [evalOvfPred_addU_0xfff_eq]; simp [hlt]
        prog_inline; intro ab _; prog_steps
        prog_branch_false by simp [hOvf]
        prog_steps; exact pure_intro rfl)

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_fast_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl) syscallRetOkSpec := by
  rw [hsym]; exact syscall_ret_ok_fast onExit pl

/-! ## 2. General Success + Error Path (`syscall_ret_ok_full`) -/

/-- `syscall_retAtom` satisfies `syscallRetSpec` across both non-error and negative-errno inputs. -/
theorem syscall_ret_ok_full (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_retAtom.id)
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  let ctx := CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 0 then pl.symAddr "___errno_location" else pl.atomAddr syscall_retAtom.id
  let stackOf : SymId → Nat := fun s => if s = 0 then 0 else 32
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr syscallRetFull_ccTable).withCallFam 0 1 errnoLocV4Spec
  let P : MidProg :=
    MidProg.add MidProg.empty 1
      { fn := syscallRetFull_l2, cc := 0,
        abPred := FrameChunksAbLayout syscallRetFull_hints.frameSize syscallRetFull_hints.chunks }
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_retAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [syscall_retAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact hven_errno)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam (arm64ExtSound_empty symAddr syscallRetFull_ccTable stackOf)
      rfl rfl fun tp =>
        fnSpecAt_of_abiCallOk_v5 (cc := aapcs64CallConv 0 1 0 0 false) rfl rfl (Nat.le_refl 0)
          (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
          ((errno_location_alias_sym_ok (onExit := onExit) tp hsym_errno).mono_ctx
            (sepConj_elim_right _ _))
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (sym := 1) rfl fun envCtx _ _ _ hEnvCalls =>
      syscallRetFull_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
        (sepConj_elim_left _ _) hVen (fun _ _ => Nat.le_refl 0)
        (fun desc calleeCc sig s hMem hLu hSig hCall => by
          simp only [syscallRetFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          subst hMem
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, Arm64EnvCtx.withCallFam,
              Arm64EnvCtx.empty, symAddr] using
              hEnvCalls 0 1 calleeCc sig s hLu hSig hCall⟩)
  have hAbi : AbiCallOk onExit (ext.symAddr 1) ctx
      (V4CallSpec.toAbiSpec syscallRetFull_cc 32 syscallRetFullV4Spec) .sysv := by
    refine abiCallOk_of_wpProgCall_ctx (tp := 0#64) hLinked (sym := 1) (ccId := 0) rfl rfl fun args => ?_
    dsimp only [syscallRetFullV4Spec]
    split
    · rename_i x0
      refine Entails.trans (sepConj_elim_right _ _) ?_
      dsimp only [ErrnoOwn]
      refine sepExists_elim fun tp => sepExists_elim fun errnoVal => ?_
      prog_inline; intro ab _
      prog_steps
      by_cases hlt : x0 < Pure.syscallErrThreshold
      · have hOvf : evalOvfPred .addU .w64 x0 0xfff#64 = false := by
          rw [evalOvfPred_addU_0xfff_eq]; simp [hlt]
        prog_branch_false by simp [hOvf]
        prog_steps
        simp only [hlt, ↓reduceIte]
        rw [sepConj_comm (sepExists _)]
        refine pure_sepConj_intro_left trivial ?_
        exact Entails.trans
          (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) errnoVal)
          (sepExists_intro (fun t => ∃ₛ v, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full v) tp)
      · have hOvf : evalOvfPred .addU .w64 x0 0xfff#64 = true := by
          rw [evalOvfPred_addU_0xfff_eq]; simp [hlt]
        prog_branch_true by simp [hOvf]
        prog_steps
        have hCall : ext.calls 0 1 (errnoLocV4Spec tp) := Or.inl ⟨rfl, rfl, tp, rfl⟩
        prog_ext_call! hCall => addr
        refine Entails.trans (by sep_perm :
          ((tpidrOwn .discarded tp ∗ ⌜addr = tp - 0xa4#64⌝) ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ⊢
            ⌜addr = tp - 0xa4#64⌝ ∗ (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal)) ?_
        refine pure_sepConj_elim_left fun hAddr => ?_
        subst hAddr
        prog_steps
        rw [ptsTo_encodeLE_w32]
        simp only [hlt, ↓reduceIte]
        rw [sepConj_comm (sepExists _)]
        refine pure_sepConj_intro_left rfl ?_
        exact Entails.trans (by sep_perm)
          (Entails.trans
            (sepExists_intro (fun v => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v)
              (0#32 - BitVec.truncate 32 x0))
            (sepExists_intro (fun t => ∃ₛ v, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full v) tp))
    · exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
  exact AbiCallOk.conseq (Nat.le_refl 32) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "__syscall_ret"]
theorem syscall_ret_sym_full_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id)
    (hven_errno : pl.veneerAt syscall_retAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded errno_locationAtom pl)
      syscallRetSpec := by
  rw [hsym]; exact syscall_ret_ok_full onExit pl hsym_errno hven_errno

end

end VerifiedLibraries.Musl
