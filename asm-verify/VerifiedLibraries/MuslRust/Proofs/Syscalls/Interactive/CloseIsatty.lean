/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Core
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers
import VerifiedLibraries.MuslRust.Generated.CloseDecomp
import VerifiedLibraries.MuslRust.Generated.IsattyDecomp

/-!
# Interactive `close` & `isatty` (`VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.CloseIsatty`)

Placement-generic ProofLib V5 (`MidProg`) proofs for musl's `close` and `isatty` wrappers:
- `closeCtx`, `ClosePlacement`, `close_generic_sym_ok`, and interactive stdio/file specializations
  (`close_stdio_0_sym_ok`, `close_stdio_12_sym_ok`, `close_stdio_dup_sym_ok`, `close_file_sym_ok`)
  over `CloseDecomp` (`__aio_close` + `__syscall_cp` + `__syscall_ret`).
- `isattyCtx`, `IsattyPlacement`, `isatty_tty_generic_sym_ok`, `isatty_non_tty_generic_sym_ok`,
  and interactive stdio/file specializations (`isatty_stdio_tty_0_sym_ok`,
  `isatty_stdio_tty_fd_sym_ok`, `isatty_stdio_non_tty_0_sym_ok`, `isatty_stdio_non_tty_fd_sym_ok`,
  `isatty_file_sym_ok`) over `IsattyDecomp` (`v4_mode = "musl"` with `SVC #0` `SYS_IOCTL`,
  `__syscall_ret`, and `___errno_location`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Interactive

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.CloseDecomp

/-! ## 1. Interactive `close` (`CloseDecomp`, ProofLib V5 `MidProg`) -/

private def aioClosePreFn : List (BitVec 64) → SepProp
  | [_] => emp
  | _ => ⌜False⌝

private def aioClosePostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], [r0] => ⌜r0 = x0⌝
  | _, _ => ⌜False⌝

private def sccpClosePreFn (rb0 : MachineRegs) (preP : SepProp) : List (BitVec 64) → SepProp
  | [x0, x1, _, _, _, _, _] =>
      ⌜x0 = SYS_CLOSE ∧ x1 = (rb0.x0.truncate 32).signExtend 64⌝ ∗ preP
  | _ => ⌜False⌝

private def sccpClosePostFn (postQ : SepProp) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = 0#64⌝ ∗ postQ
  | _, _ => ⌜False⌝

private def syscallRetOkPreFn : List (BitVec 64) → SepProp
  | [r] => ⌜r < syscallErrThreshold⌝
  | _ => ⌜False⌝

private def syscallRetOkPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [r], [r0] => ⌜r0 = r⌝
  | _, _ => ⌜False⌝

private theorem trunc32_signExtend_eq (x : BitVec 64) :
    ((x.truncate 32).signExtend 64).truncate 32 = x.truncate 32 := by
  bv_solve

private theorem sxtw_shift_eq (x : BitVec 64) :
    (x <<< (32 : Nat)).sshiftRight 32 = (x.truncate 32).signExtend 64 := by
  bv_solve

private theorem errnoOwn_intro (tp : BitVec 64) (v : BitVec 32) :
    (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full v) ⊢ ErrnoOwn := by
  unfold ErrnoOwn
  refine Entails.trans ?_ (sepExists_intro (fun t =>
      ∃ₛ e : BitVec 32, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full e) tp)
  exact sepExists_intro (fun e => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full e) v

public section

/-- Loaded code atoms for musl's `close` (`close`, `__aio_close`, `__syscall_cp`, `__syscall_ret`). -/
@[expose] def closeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded closeAtom pl ∗
  aioCloseCtx pl ∗
  syscallCpCtx pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentCloseCtx (pl : LinkPlacement) :
    SepPersistent (closeCtx pl) := by
  unfold closeCtx; infer_instance

/-- Placement hypotheses for musl's `close`. -/
@[expose] def ClosePlacement (pl : LinkPlacement) : Prop :=
  SyscallCpPlacement pl ∧
  pl.symAddr "close" = pl.atomAddr closeAtom.id ∧
  AioClosePlacement pl ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.undefWeak "__aio_close" = false ∧
  pl.veneerAt closeAtom.id 0x08 = none ∧
  pl.veneerAt closeAtom.id 0x28 = none ∧
  pl.veneerAt closeAtom.id 0x38 = none

end -- public section

private theorem close_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) (preP postQ : SepProp)
    [SepNoTpidr preP] [SepNoTpidr postQ]
    (hpl : ClosePlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs), pc.toNat % 4 = 0 →
      rSvc.x8 = SYS_CLOSE → rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rSvc with x0 := 0#64 } ∗ postQ)) :
    AbiCallOk onExit (pl.atomAddr closeAtom.id) (closeCtx pl)
      { stackNeed := 48
        pre := fun rb => ⌜rb.x0 = rb0.x0⌝ ∗ preP
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ postQ } := by
  rcases hpl with ⟨hcp_pl, _, haio_pl, hret_sym, hweak, hv08, hv28, hv38⟩
  let ctx := closeCtx pl
  have hCode : ctx ⊢ CodeAtomLoaded closeAtom pl := by unfold ctx closeCtx; sep_cancel
  have hVen : ctx ⊢ AtomVeneersLoaded closeAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _; simp only [closeAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hv08
    · exact hv28
    · exact hv38
  have haio : AbiCallOk onExit (pl.symAddr "__aio_close") ctx aioCloseSpec :=
    AbiCallOk.mono_ctx (by unfold ctx closeCtx; sep_cancel) (aio_close_sym_ok haio_pl)
  have hsr : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (by unfold ctx closeCtx; sep_cancel) (syscall_ret_sym_fast_ok hret_sym)
  have hcp_raw : AbiCallOk onExit (pl.symAddr "__syscall_cp") (syscallCpCtx pl)
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = SYS_CLOSE ∧ rb.x1 = (rb0.x0.truncate 32).signExtend 64⌝ ∗ preP
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ postQ } := by
    refine syscall_cp_generic_sym_ok hcp_pl
      (P := fun rb => ⌜rb.x0 = SYS_CLOSE ∧ rb.x1 = (rb0.x0.truncate 32).signExtend 64⌝ ∗ preP)
      (Q := fun _ ret => ⌜ret = 0#64⌝ ∗ postQ) ?_
    intro pc rb rSvc hAlign hx8 hx0 _ _ _ _ _
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = SYS_CLOSE ∧ rb.x1 = (rb0.x0.truncate 32).signExtend 64⌝ ∗
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP)))
      (by sep_perm) (Reaches.pure_left fun ⟨hNr, hFd⟩ => ?_)
    rw [hNr] at hx8; rw [hFd] at hx0
    refine Reaches.mono_post (fun pc' => ?_) (hsvc pc rSvc hAlign hx8 hx0)
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
  have hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := 0
        pre := fun rb => ⌜rb.x0 = SYS_CLOSE ∧ rb.x1 = (rb0.x0.truncate 32).signExtend 64⌝ ∗ preP
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ postQ } :=
    AbiCallOk.mono_ctx (by unfold ctx closeCtx; sep_cancel) hcp_raw
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__aio_close"
    | 1 => pl.symAddr "__syscall_cp"
    | 2 => pl.symAddr "__syscall_ret"
    | _ => pl.atomAddr closeAtom.id
  let stackOf : SymId → Nat
    | 0 => 0 | 1 => 0 | 2 => 32 | _ => 48
  let aioV4 := mkV4GprSpec 1 1 1 aioClosePreFn aioClosePostFn
  let sccpV4 := mkV4GprSpec 2 7 1 (sccpClosePreFn rb0 preP) (sccpClosePostFn postQ)
  let retV4 := mkV4GprSpec 1 1 1 syscallRetOkPreFn syscallRetOkPostFn
  let ext : Arm64EnvCtx :=
    (((Arm64EnvCtx.empty symAddr close_ccTable).withCall 0 1 aioV4).withCall 1 2 sccpV4).withCall 2 1 retV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_withCall_abiCallOk_gpr
          (arm64ExtSound_empty symAddr close_ccTable stackOf)
          rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) haio)
        rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hcp)
      rfl (Nat.le_refl 32) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hsr
  let P : MidProg := MidProg.add MidProg.empty 3 { fn := close_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    refine (close_lowerSoundWith onExit pl ctx envCtx 32
      (fun d => if d.sym == 2 then 32 else 0) hCode hVen ?_ ?_).forget
    · intro d hd; simp only [close_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [close_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "__aio_close") (V4CallSpec.toCallSpec sig spec) at hFn
        exact ⟨by simp [LinkPlacement.isUndefWeakTarget, hweak], by simpa [LinkPlacement.resolveTarget] using hFn⟩
      · have hFn := hEnv 1 2 calleeCc sig spec hLk hSig hCall
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp") (V4CallSpec.toCallSpec sig spec) at hFn
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
      · have hFn := hEnv 2 1 calleeCc sig spec hLk hSig hCall
        change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret") (V4CallSpec.toCallSpec sig spec) at hFn
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 1) (nRets := 1)
    hLinked rfl (Nat.le_refl 48)
    (fun xs => match xs with | [x0] => ⌜x0 = rb0.x0⌝ ∗ preP | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ ∗ postQ | _ => ⌜False⌝)
    (fun _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun hx0 => ?_)
  subst hx0
  prog_inline; intro ab _; prog_steps
  refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext)
    (preFn := aioClosePreFn) (postFn := aioClosePostFn)
    (xs := [rb0.x0]) (F := preP) (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)))
    (by simp [envGetList, envGet]) rfl
    (Entails.of_eq (emp_sepConj _).symm) ?_
  intro r0
  refine pure_sepConj_elim_left fun hr0 => ?_
  rcases hr0 with rfl
  prog_steps
  refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext)
    (preFn := sccpClosePreFn rb0 preP) (postFn := sccpClosePostFn postQ)
    (xs := [57#64, (rb0.x0 <<< (32 : Nat)).sshiftRight 32, 0#64, 0#64, 0#64, 0#64, 0#64])
    (F := emp) (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
    (by simp [envGetList, envGet]) rfl ?_ ?_
  · refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, sxtw_shift_eq rb0.x0⟩ (Entails.refl _))
  · intro r1
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr1 => ?_)
    rcases hr1 with rfl
    prog_steps
    refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext)
      (preFn := syscallRetOkPreFn) (postFn := syscallRetOkPostFn)
      (xs := [0#64]) (F := postQ) (by decide)
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (by simp [envGetList, envGet]) rfl
      (pure_sepConj_intro_left (by decide) (Entails.refl _)) ?_
    intro r2
    refine pure_sepConj_elim_left fun hr2 => ?_
    rcases hr2 with rfl
    prog_steps
    dsimp only [matchGprList]
    exact pure_sepConj_intro_left rfl (Entails.refl _)

public section

/-- Placement-generic ProofLib V5 (`MidProg`) proof of musl's `close(fd)` over any `SYS_close`
    transition returning `0`. -/
theorem close_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : ClosePlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs), pc.toNat % 4 = 0 → φ rb →
      rSvc.x8 = SYS_CLOSE → rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rSvc with x0 := 0#64 } ∗ Q rb)) :
    AbiCallOk onExit (pl.symAddr "close") (closeCtx pl)
      { stackNeed := 48
        pre := fun rb => ⌜φ rb⌝ ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q rb } := by
  rw [hpl.2.1, AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  dsimp only
  refine Reaches.mono_pre
    (P' := ⌜φ rb0⌝ ∗ (closeCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ P rb0))
    (by sep_perm) (Reaches.pure_left fun hφ => ?_)
  have hFix := close_fixed_ok rb0 (P rb0) (Q rb0) hpl
    (fun pc rSvc hAlign hx8 hx0 => hsvc pc rb0 rSvc hAlign hφ hx8 hx0)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left rfl (Entails.refl _))))

/-- `close(0)` on open interactive `stdin` marks bit 0 of `closed`. -/
theorem close_stdio_0_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : ClosePlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "close") (closeCtx pl)
      { stackNeed := 48
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3⌝ ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ stdinInteractive pos avail queue kIn kOut kErr (closed ||| 1#3) allBytes } :=
  close_generic_sym_ok hpl fun _pc rb rSvc hAlign ⟨hfd, hopen⟩ hx8 hx0 => by
    have hfd' : rSvc.x0.truncate 32 = 0#32 := by rw [hx0, trunc32_signExtend_eq, hfd]
    exact Reaches.step_sys_close_stdio_0 hAlign hx8 hfd' hopen allBytes

/-- `close(fd)` on open interactive `stdout`/`stderr` (`fd ∈ {1, 2}`). -/
theorem close_stdio_12_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : ClosePlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "close") (closeCtx pl)
      { stackNeed := 48
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ (fd = 1#64 ∨ fd = 2#64) ∧
            desc.kind = .stdio ∧ desc.accMode.canRead = false⌝ ∗
          (fdOwn fd .full desc ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          (stdinInteractive pos avail queue kIn kOut kErr (closed ||| (1#3 <<< fd.toNat)) allBytes ∗
            channelTrace evs) } :=
  close_generic_sym_ok hpl fun _pc rb rSvc hAlign ⟨hfd, h12, hkind, hnr⟩ hx8 hx0 => by
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, trunc32_signExtend_eq, hfd]
    exact Reaches.step_sys_close_stdio_12 hAlign hx8 hfd' h12 hkind hnr allBytes

/-- `close(fd)` on a dup'd `.stdio` descriptor (`3 ≤ fd < maxOpenFds`), restoring `fdCredit 1`. -/
theorem close_stdio_dup_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : ClosePlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "close") (closeCtx pl)
      { stackNeed := 48
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧
            (3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds) ∧
            desc.kind = .stdio ∧ (desc.accMode.canRead = true → desc.offset ≤ allBytes.elim pos List.length)⌝ ∗
          (fdOwn fd .full desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          (fdCredit 1 ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes) } :=
  close_generic_sym_ok hpl fun _pc rb rSvc hAlign ⟨hfd, hrange, hkind, _⟩ hx8 hx0 => by
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, trunc32_signExtend_eq, hfd]
    exact Reaches.step_sys_close_stdio_dup hAlign hx8 hfd' hrange hkind allBytes

/-- `close(fd)` on an open dynamic `.localFile` or `.localDir` descriptor (`3 ≤ fd < maxOpenFds`). -/
theorem close_file_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (entry : FdEntry)
    (hpl : ClosePlacement pl) :
    AbiCallOk onExit (pl.symAddr "close") (closeCtx pl)
      { stackNeed := 48
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).slt 0#32 = false ∧ (rb.x0.truncate 32).zeroExtend 64 = fd ∧
            (3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds) ∧
            (entry.kind = .localFile ∨ entry.kind = .localDir)⌝ ∗
          fdOwn fd .full entry
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ fdCredit 1 } :=
  close_generic_sym_ok hpl fun _pc rb rSvc hAlign ⟨hnonneg, hfd, hrange, hkind⟩ hx8 hx0 => by
    have hnonneg' : (rSvc.x0.truncate 32).slt 0#32 = false := by rw [hx0, trunc32_signExtend_eq]; exact hnonneg
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, trunc32_signExtend_eq, hfd]
    exact Reaches.step_sys_close hAlign hx8 hnonneg' hfd' hrange hkind

/-! ## 2. Interactive `isatty` (`IsattyDecomp`, `v4_mode = "musl"`, ProofLib V5) -/

/-- Loaded code atoms for musl's `isatty` (`isatty`, `__syscall_ret`, `___errno_location`). -/
@[expose] def isattyCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded isattyAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl

instance instSepPersistentIsattyCtx (pl : LinkPlacement) :
    SepPersistent (isattyCtx pl) := by
  unfold isattyCtx; infer_instance

/-- Placement hypotheses for musl's `isatty`. -/
@[expose] def IsattyPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "isatty" = pl.atomAddr isattyAtom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.symAddr "___errno_location" = pl.atomAddr errno_locationAtom.id ∧
  pl.veneerAt syscall_retAtom.id 0x24 = none ∧
  pl.veneerAt isattyAtom.id 0x1c = none ∧
  pl.veneerAt isattyAtom.id 0x24 = none

end -- public section

private def isattyRetOkV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with | [r] => ⌜r.as64 < syscallErrThreshold⌝ | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [r] => (match rets with | [.int .w64 ret] => ⌜ret = r.as64⌝ | _ => ⌜False⌝)
    | _ => ⌜False⌝

private def isattyRetFullV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with | [_] => ErrnoOwn | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [r] =>
        (match rets with
        | [.int .w64 ret] =>
            ErrnoOwn ∗ ⌜ret = if r.as64 < syscallErrThreshold then r.as64 else -1#64⌝
        | _ => ⌜False⌝)
    | _ => ⌜False⌝

private def isattyErrnoLocV4Spec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := 1
  pre := fun args => match args with | [] => tpidrOwn .discarded tp | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [.int .w64 ret] => tpidrOwn .discarded tp ∗ ⌜ret = tp - 0xa4#64⌝
    | _ => ⌜False⌝

private def isattySvcTtyV4Spec (rb0 : MachineRegs) (preP : SepProp) : V4CallSpec SepProp where
  cc := 9
  pre := fun args =>
    match args with
    | [nr, fd, cmd, buf] =>
        ⌜nr.as64 = SYS_IOCTL ∧ fd.as64 = (rb0.x0.truncate 32).signExtend 64 ∧ cmd.as64 = 0x5413#64⌝ ∗
        preP ∗ ptsToUninit buf.as64 8
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [_, _, _, buf] =>
        (match rets with
        | [.int .w64 ret] =>
            ⌜ret = 0#64⌝ ∗ ∃ₛ w : AsmCore.TtyWinsize, preP ∗ ptsTo buf.as64 .full w.toBytes
        | _ => ⌜False⌝)
    | _ => ⌜False⌝

private def isattySvcNonTtyV4Spec (rb0 : MachineRegs) (preP : SepProp) : V4CallSpec SepProp where
  cc := 9
  pre := fun args =>
    match args with
    | [nr, fd, cmd, _] =>
        ⌜nr.as64 = SYS_IOCTL ∧ fd.as64 = (rb0.x0.truncate 32).signExtend 64 ∧ cmd.as64 = 0x5413#64⌝ ∗
        preP
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [.int .w64 ret] => ⌜ret = -ENOTTY⌝ ∗ preP
    | _ => ⌜False⌝

private theorem isatty_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (envCtx : Arm64EnvCtx) (hpl : IsattyPlacement pl)
    (hRetCall : ∀ spec, envCtx.calls 0 3 spec →
      isattyCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hErrnoCall : ∀ spec, envCtx.calls 1 1 spec →
      isattyCtx pl ⊢ FnSpecAt onExit (pl.symAddr "___errno_location")
        (V4CallSpec.toCallSpec (CallSig.c 0 1 0 .sysv) spec))
    (hSvcCall : ∀ spec, envCtx.calls 2 9 spec →
      ∀ (pc0 : BitVec 64) (rSvc : MachineRegs) (tp0 : BitVec 64), pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (isattyCtx pl ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rSvc ∗ tpidrOwn .discarded tp0 ∗
            spec.pre [.int .w64 rSvc.x8, .int .w64 rSvc.x0, .int .w64 rSvc.x1, .int .w64 rSvc.x2])
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rSvc with x0 := r } ∗
              spec.post [.int .w64 rSvc.x8, .int .w64 rSvc.x0, .int .w64 rSvc.x1, .int .w64 rSvc.x2] [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr isattyAtom.id) (isattyCtx pl)
      envCtx cc1_1 64 .sysv
      (MuslFrameChunksAbLayout isatty_hints.frameSize (isatty_hints.frameSize + 32) isatty_hints.chunks)
      isatty_l2 := by
  rcases hpl with ⟨_, _, _, _, hv1c, hv24⟩
  let ctx := isattyCtx pl
  have hCode : ctx ⊢ CodeAtomLoaded isattyAtom pl := by unfold ctx isattyCtx; sep_cancel
  have hVen : ctx ⊢ AtomVeneersLoaded isattyAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    simp only [isattyAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hv1c
    · exact hv24
  have hL1 := muslAtomBridge_abiLowerSoundTermTpidrWith onExit isattyAtom pl ctx
    muslCcTable cc1_1 isatty_hints isatty_l1 envCtx 32
    (fun d => if d.sym == 0 then 32 else 0) rfl (fun _ h => h) hCode hVen isatty_cert1
    (by intro d hd; simp only [isatty_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> decide)
    (by intro desc calleeCc sig spec hMem hCc hSig hCall
        simp only [isatty_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · have hCcEq : calleeCc = cc1_1 := by
            have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl
            rw [hLk] at hCc; exact Option.some.inj hCc.symm
          subst hCcEq
          have hSigEq : sig = CallSig.c 1 1 32 .sysv := by
            change callConvToCallSig? cc1_1 32 .sysv = some sig at hSig
            have hS : callConvToCallSig? cc1_1 32 .sysv = some (CallSig.c 1 1 32 .sysv) := rfl
            rw [hS] at hSig; exact Option.some.inj hSig.symm
          subst hSigEq
          exact ⟨by simp [LinkPlacement.isUndefWeakTarget],
            by simpa [LinkPlacement.resolveTarget] using hRetCall spec hCall⟩
        · have hCcEq : calleeCc = cc0_1 := by
            have hLk : muslCcTable.lookup 1 = some cc0_1 := rfl
            rw [hLk] at hCc; exact Option.some.inj hCc.symm
          subst hCcEq
          have hSigEq : sig = CallSig.c 0 1 0 .sysv := by
            change callConvToCallSig? cc0_1 0 .sysv = some sig at hSig
            have hS : callConvToCallSig? cc0_1 0 .sysv = some (CallSig.c 0 1 0 .sysv) := rfl
            rw [hS] at hSig; exact Option.some.inj hSig.symm
          subst hSigEq
          exact ⟨by simp [LinkPlacement.isUndefWeakTarget],
            by simpa [LinkPlacement.resolveTarget] using hErrnoCall spec hCall⟩)
    (hStackBound := by decide)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rSvc tp0 hAl
      simp only [isatty_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
      exact hSvcCall spec hCall pc0 rSvc tp0 hAl)
    (hSvcExiting := by
      intro desc _ hMem hEx
      simp only [isatty_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem; subst hMem
      simp at hEx)
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (hAlloc := by decide) (hCtx := Entails.rfl)
    (hRef := L2.checkRaise_sound_term arm64V4Arch .erased ctx (instSepPersistentIsattyCtx pl)
      isatty_l1 isatty_l2 L2.L2Hints.default (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      isatty_cert2)
    (hLower := hL1)

private theorem isatty_tty_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) (preP : SepProp) [SepNoTpidr preP]
    (hpl : IsattyPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs), pc.toNat % 4 = 0 →
      rSvc.x8 = SYS_IOCTL → rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 → rSvc.x1 = 0x5413#64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP ∗ ptsToUninit rSvc.x2 8))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          (∃ₛ w : AsmCore.TtyWinsize,
            regsOwn { rSvc with x0 := 0#64 } ∗ preP ∗ ptsTo rSvc.x2 .full w.toBytes))) :
    AbiCallOk onExit (pl.atomAddr isattyAtom.id) (isattyCtx pl)
      { stackNeed := 64
        pre := fun rb => ⌜rb.x0 = rb0.x0⌝ ∗ preP
        post := fun _ rb' => ⌜rb'.x0 = 1#64⌝ ∗ preP } := by
  let ctx := isattyCtx pl
  have hsr : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec :=
    AbiCallOk.mono_ctx (by unfold ctx isattyCtx; sep_cancel) (syscall_ret_sym_fast_ok hpl.2.1)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun s c sp =>
        (s = 0 ∧ c = 3 ∧ sp = isattyRetOkV4Spec) ∨
        (s = 2 ∧ c = 9 ∧ sp = isattySvcTtyV4Spec rb0 preP)
      callsInd := fun _ _ _ => False
      callConvs := muslCcTable }
  have hLower := isatty_lower_l2 envCtx hpl
    (fun spec hCall => by
      rcases hCall with ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩
      · exact abiCallOk_seam_fnSpecAt (callConvToCallSig?_cc1_1 32) (Nat.le_refl 32)
          (fun _ => by dsimp only [isattyRetOkV4Spec, syscallRetOkSpec, readCallConvArgs, cc1_1,
            Arm64Loc.readMachineRegs, Val.as64]; exact Entails.rfl)
          (fun _ _ => by dsimp only [isattyRetOkV4Spec, syscallRetOkSpec, readCallConvArgs,
            readCallConvRets, cc1_1, Arm64Loc.readMachineRegs, Val.as64]; exact Entails.rfl) hsr
      · cases hEq)
    (fun _ hCall => by rcases hCall with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ <;> cases hEq)
    (fun spec hCall pc0 rSvc tp0 hAl => by
      rcases hCall with ⟨hEq, _, _⟩ | ⟨_, _, rfl⟩
      · cases hEq
      · dsimp only [isattySvcTtyV4Spec, Val.as64]
        refine Reaches.mono_pre
          (P' := ⌜rSvc.x8 = SYS_IOCTL ∧ rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 ∧
            rSvc.x1 = 0x5413#64⌝ ∗
            ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP ∗ ptsToUninit rSvc.x2 8)) ∗
              (ctx ∗ tpidrOwn .discarded tp0)))
          (by sep_perm) (Reaches.pure_left fun ⟨hx8, hx0, hx1⟩ => ?_)
        refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
          (Reaches.frame (R := ctx ∗ tpidrOwn .discarded tp0) (hsvc pc0 rSvc hAl hx8 hx0 hx1))
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        rw [sepExists_sepConj_left]; refine sepExists_elim fun w => ?_
        refine Entails.trans (by sep_perm) (sepConj_mono_right (tpidrOwn .discarded tp0) ?_)
        refine Entails.trans ?_ (sepExists_intro _ 0#64)
        exact Entails.trans (by sep_perm) (sepConj_mono_right (regsOwn { rSvc with x0 := 0#64 })
          (pure_sepConj_intro_left rfl (Entails.trans (sepConj_elim_left _ ctx) (sepExists_intro _ w)))))
  let v4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args => match args with | [.int .w64 x0] => ⌜x0 = rb0.x0⌝ ∗ preP | _ => ⌜False⌝
      post := fun _ rets => match rets with | [.int .w64 r0] => ⌜r0 = 1#64⌝ ∗ preP | _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := fun args => by
    dsimp only [v4Spec]; split <;> infer_instance
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun args rets => by
    dsimp only [v4Spec]; split <;> infer_instance
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith hLower (spec := v4Spec) ?_
  · exact AbiCallOk.conseq (Nat.le_refl 64)
      (fun _ => by dsimp only [V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, cc1_1,
        Arm64Loc.readMachineRegs]; exact Entails.rfl)
      (fun _ _ => by dsimp only [V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, readCallConvRets,
        cc1_1, Arm64Loc.readMachineRegs]; exact Entails.rfl) hOk
  · intro tp args ab _
    dsimp only [v4Spec]; split
    · rename_i x0
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hx0 => ?_
      subst hx0
      prog_enter; prog_steps_block
      have hAlloca : allocaRes isatty_l2.allocas ab =
          (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ emp) := rfl
      rw [hAlloca]
      refine Entails.trans (by sep_perm :
          (preP ∗ ⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ emp) ⊢
          (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (preP ∗ ptsToUninit (ab 0) 8)))
        (pure_sepConj_elim_left fun hAbBnd => ?_)
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx _ _ _
        (F := emp) (spec := isattySvcTtyV4Spec rb0 preP) (Or.inr ⟨rfl, rfl, rfl⟩) ?_ ?_
      · change (preP ∗ ptsToUninit (ab 0) 8) ⊢
          ((⌜29#64 = SYS_IOCTL ∧ (rb0.x0 <<< 32).sshiftRight 32 = (rb0.x0.truncate 32).signExtend 64 ∧
            21523#64 = 0x5413#64⌝ ∗ preP ∗ ptsToUninit (ab 0) 8) ∗ emp)
        refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (sepConj_mono_left emp (pure_sepConj_intro_left ⟨rfl, sxtw_shift_eq rb0.x0, rfl⟩ Entails.rfl))
      · intro rets
        dsimp only [isattySvcTtyV4Spec, envGetList, envGet, List.map, Val.as64]
        split
        · rename_i v
          change ((⌜v = 0#64⌝ ∗ ∃ₛ w : AsmCore.TtyWinsize, preP ∗ ptsTo (ab 0) .full w.toBytes) ∗ emp) ⊢ _
          refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hv => ?_)
          subst hv
          refine sepExists_elim fun w => ?_
          refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx _ _ _
            (F := preP ∗ ptsTo (ab 0) .full w.toBytes) (spec := isattyRetOkV4Spec)
            (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
          · change (preP ∗ ptsTo (ab 0) .full w.toBytes) ⊢
              (⌜0#64 < syscallErrThreshold⌝ ∗ (preP ∗ ptsTo (ab 0) .full w.toBytes))
            exact pure_sepConj_intro_left (by decide) Entails.rfl
          · intro rets2
            dsimp only [isattyRetOkV4Spec, envGetList, envGet, List.map, Val.as64]
            split
            · rename_i v2
              change (⌜v2 = 0#64⌝ ∗ (preP ∗ ptsTo (ab 0) .full w.toBytes)) ⊢ _
              refine pure_sepConj_elim_left fun hv2 => ?_
              subst hv2
              prog_steps_block
              prog_steps
              refine Entails.trans
                (spatial_ptsTo_bupd_uninit_rem (addr := ab 0) (bs := w.toBytes) (len := 8)
                  (Rem := preP) (by sep_perm) rfl rfl)
                (bupd_mono ?_)
              refine Entails.trans
                (by sep_perm : (ptsToUninit (ab 0) 8 ∗ preP) ⊢ ((ptsToUninit (ab 0) 8 ∗ emp) ∗ preP))
                (sepConj_mono
                  (pure_sepConj_intro_left hAbBnd Entails.rfl)
                  (pure_sepConj_intro_left rfl Entails.rfl))
            · exact pure_sepConj_elim_left False.elim
        · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim

private theorem isatty_non_tty_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) (preP : SepProp)
    (hpl : IsattyPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs), pc.toNat % 4 = 0 →
      rSvc.x8 = SYS_IOCTL → rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 → rSvc.x1 = 0x5413#64 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := -ENOTTY } ∗ preP))) :
    AbiCallOk onExit (pl.atomAddr isattyAtom.id) (isattyCtx pl)
      { stackNeed := 64
        pre := fun rb => ⌜rb.x0 = rb0.x0⌝ ∗ ErrnoOwn ∗ preP
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ ErrnoOwn ∗ preP } := by
  let ctx := isattyCtx pl
  have hsr : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec :=
    AbiCallOk.mono_ctx (by unfold ctx isattyCtx; sep_cancel)
      (syscall_ret_sym_full_ok hpl.2.1 hpl.2.2.1 hpl.2.2.2.1)
  have heloc : ∀ tp' : BitVec 64,
      AbiCallOk onExit (pl.symAddr "___errno_location") ctx (errnoLocationSpec tp') := fun tp' =>
    AbiCallOk.mono_ctx (by unfold ctx isattyCtx; sep_cancel)
      (errno_location_alias_sym_ok tp' hpl.2.2.1)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun s c sp =>
        (s = 0 ∧ c = 3 ∧ sp = isattyRetFullV4Spec) ∨
        (s = 1 ∧ c = 1 ∧ ∃ tp' : BitVec 64, sp = isattyErrnoLocV4Spec tp') ∨
        (s = 2 ∧ c = 9 ∧ sp = isattySvcNonTtyV4Spec rb0 preP)
      callsInd := fun _ _ _ => False
      callConvs := muslCcTable }
  have hLower := isatty_lower_l2 envCtx hpl
    (fun spec hCall => by
      rcases hCall with ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
      · exact abiCallOk_seam_fnSpecAt (callConvToCallSig?_cc1_1 32) (Nat.le_refl 32)
          (fun _ => by dsimp only [isattyRetFullV4Spec, syscallRetSpec, readCallConvArgs, cc1_1,
            Arm64Loc.readMachineRegs]; exact Entails.rfl)
          (fun _ _ => by dsimp only [isattyRetFullV4Spec, syscallRetSpec, readCallConvArgs,
            readCallConvRets, cc1_1, Arm64Loc.readMachineRegs, Val.as64]; exact Entails.rfl) hsr
      · cases hEq
      · cases hEq)
    (fun spec hCall => by
      rcases hCall with ⟨hEq, _, _⟩ | ⟨_, _, tp', rfl⟩ | ⟨hEq, _, _⟩
      · cases hEq
      · exact abiCallOk_seam_fnSpecAt (callConvToCallSig?_cc0_1 0) (Nat.le_refl 0)
          (fun _ => by dsimp only [isattyErrnoLocV4Spec, errnoLocationSpec, readCallConvArgs, cc0_1,
            Arm64Loc.readMachineRegs]; exact Entails.rfl)
          (fun _ _ => by dsimp only [isattyErrnoLocV4Spec, errnoLocationSpec, readCallConvArgs,
            readCallConvRets, cc0_1, Arm64Loc.readMachineRegs]; exact Entails.rfl) (heloc tp')
      · cases hEq)
    (fun spec hCall pc0 rSvc tp0 hAl => by
      rcases hCall with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨_, _, rfl⟩
      · cases hEq
      · cases hEq
      · dsimp only [isattySvcNonTtyV4Spec, Val.as64]
        refine Reaches.mono_pre
          (P' := ⌜rSvc.x8 = SYS_IOCTL ∧ rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 ∧
            rSvc.x1 = 0x5413#64⌝ ∗
            ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP)) ∗
              (ctx ∗ tpidrOwn .discarded tp0)))
          (by sep_perm) (Reaches.pure_left fun ⟨hx8, hx0, hx1⟩ => ?_)
        refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
          (Reaches.frame (R := ctx ∗ tpidrOwn .discarded tp0) (hsvc pc0 rSvc hAl hx8 hx0 hx1))
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        refine Entails.trans (by sep_perm) (sepConj_mono_right (tpidrOwn .discarded tp0) ?_)
        refine Entails.trans ?_ (sepExists_intro _ (-ENOTTY))
        exact Entails.trans (by sep_perm) (sepConj_mono_right (regsOwn { rSvc with x0 := -ENOTTY })
          (pure_sepConj_intro_left rfl (sepConj_elim_left _ ctx))))
  let v4Spec : V4CallSpec SepProp :=
    { cc := 3
      pre := fun args => match args with | [.int .w64 x0] => ⌜x0 = rb0.x0⌝ ∗ ErrnoOwn ∗ preP | _ => ⌜False⌝
      post := fun _ rets => match rets with | [.int .w64 r0] => ⌜r0 = 0#64⌝ ∗ ErrnoOwn ∗ preP | _ => ⌜False⌝ }
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre hLower (spec := v4Spec) ?_
  · refine AbiCallOk.conseq (Nat.le_refl 64) ?_ ?_ hOk
    · intro rb
      dsimp only [V4CallSpec.toAbiSpecTpidrPre, v4Spec, readCallConvArgs, cc1_1,
        Arm64Loc.readMachineRegs]
      refine pure_sepConj_elim_left fun hx0 => ?_
      refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun tp => ?_
      refine Entails.trans
        (Q := tpidrOwn .discarded tp ∗ (ErrnoOwn ∗ preP)) (by sep_perm) ?_
      exact sepConj_mono (sepExists_intro _ tp) (pure_sepConj_intro_left hx0 (Entails.refl _))
    · intro _ _
      dsimp only [V4CallSpec.toAbiSpecTpidrPre, v4Spec, readCallConvArgs, readCallConvRets,
        cc1_1, Arm64Loc.readMachineRegs]
      exact Entails.rfl
  · intro tp args ab _
    dsimp only [v4Spec]; split
    · rename_i x0
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hx0 => ?_
      subst hx0
      prog_enter; prog_steps_block
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx _ _ _
        (F := ErrnoOwn ∗ allocaRes isatty_l2.allocas ab) (spec := isattySvcNonTtyV4Spec rb0 preP)
        (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ?_ ?_
      · change ((ErrnoOwn ∗ preP) ∗ allocaRes isatty_l2.allocas ab) ⊢
          ((⌜29#64 = SYS_IOCTL ∧ (rb0.x0 <<< 32).sshiftRight 32 = (rb0.x0.truncate 32).signExtend 64 ∧
            21523#64 = 0x5413#64⌝ ∗ preP) ∗ (ErrnoOwn ∗ allocaRes isatty_l2.allocas ab))
        refine Entails.trans (by sep_perm :
            ((ErrnoOwn ∗ preP) ∗ allocaRes isatty_l2.allocas ab) ⊢
            (preP ∗ (ErrnoOwn ∗ allocaRes isatty_l2.allocas ab)))
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, sxtw_shift_eq rb0.x0, rfl⟩ Entails.rfl))
      · intro rets
        dsimp only [isattySvcNonTtyV4Spec, envGetList, envGet, List.map, Val.as64]
        split
        · rename_i v
          change ((⌜v = -ENOTTY⌝ ∗ preP) ∗ (ErrnoOwn ∗ allocaRes isatty_l2.allocas ab)) ⊢ _
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hv => ?_
          subst hv
          refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx _ _ _
            (F := preP ∗ allocaRes isatty_l2.allocas ab) (spec := isattyRetFullV4Spec)
            (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
          · change (preP ∗ ErrnoOwn ∗ allocaRes isatty_l2.allocas ab) ⊢
              (ErrnoOwn ∗ (preP ∗ allocaRes isatty_l2.allocas ab))
            sep_perm
          · intro rets2
            dsimp only [isattyRetFullV4Spec, envGetList, envGet, List.map, Val.as64]
            split
            · rename_i v2
              change ((ErrnoOwn ∗ ⌜v2 = if -ENOTTY < syscallErrThreshold then -ENOTTY else -1#64⌝) ∗
                (preP ∗ allocaRes isatty_l2.allocas ab)) ⊢ _
              refine Entails.trans
                (by sep_perm :
                  ((ErrnoOwn ∗ ⌜v2 = if -ENOTTY < syscallErrThreshold then -ENOTTY else -1#64⌝) ∗
                    preP ∗ allocaRes isatty_l2.allocas ab) ⊢
                  (⌜v2 = if -ENOTTY < syscallErrThreshold then -ENOTTY else -1#64⌝ ∗
                    (ErrnoOwn ∗ preP ∗ allocaRes isatty_l2.allocas ab)))
                (pure_sepConj_elim_left fun hv2 => ?_)
              have hv2' : v2 = -1#64 := by rw [hv2]; decide
              subst hv2'
              prog_steps_block
              simp only [show (-1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
              prog_enter
              unfold ErrnoOwn
              rw [sepExists_sepConj_left]; refine sepExists_elim fun tp' => ?_
              rw [sepExists_sepConj_left]; refine sepExists_elim fun errnoVal => ?_
              refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx _ _ _
                (F := ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗ preP ∗ allocaRes isatty_l2.allocas ab)
                (spec := isattyErrnoLocV4Spec tp')
                (Or.inr (Or.inl ⟨rfl, rfl, tp', rfl⟩)) ?_ ?_
              · change ((tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full errnoVal) ∗
                  preP ∗ allocaRes isatty_l2.allocas ab) ⊢
                  (tpidrOwn .discarded tp' ∗
                    (ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗ preP ∗ allocaRes isatty_l2.allocas ab))
                sep_perm
              · intro rets3
                dsimp only [isattyErrnoLocV4Spec, envGetList, List.map]
                split
                · rename_i addr
                  change ((tpidrOwn .discarded tp' ∗ ⌜addr = tp' - 0xa4#64⌝) ∗
                    (ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗ preP ∗ allocaRes isatty_l2.allocas ab)) ⊢ _
                  refine Entails.trans
                    (by sep_perm :
                      ((tpidrOwn .discarded tp' ∗ ⌜addr = tp' - 0xa4#64⌝) ∗
                        ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗ preP ∗ allocaRes isatty_l2.allocas ab) ⊢
                      (⌜addr = tp' - 0xa4#64⌝ ∗
                        (ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗ tpidrOwn .discarded tp' ∗
                          preP ∗ allocaRes isatty_l2.allocas ab)))
                    (pure_sepConj_elim_left fun hAddr => ?_)
                  subst hAddr
                  prog_steps_block
                  prog_branch
                  · prog_steps
                    refine Entails.trans ?_ (bupd_intro _)
                    dsimp only
                    refine Entails.trans (by sep_perm :
                        (ptsToU32 (tp' - 0xa4#64) .full errnoVal ∗ tpidrOwn .discarded tp' ∗
                          preP ∗ allocaRes isatty_l2.allocas ab) ⊢
                        (allocaRes isatty_l2.allocas ab ∗
                          ((tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full errnoVal) ∗ preP)))
                      (sepConj_mono_right _ (pure_sepConj_intro_left rfl
                        (sepConj_mono_left _ (errnoOwn_intro tp' errnoVal))))
                  · prog_steps
                    refine Entails.trans ?_ (bupd_intro _)
                    dsimp only
                    refine Entails.trans (by sep_perm :
                        (ptsToU32 (tp' - 0xa4#64) .full 25#32 ∗ tpidrOwn .discarded tp' ∗
                          preP ∗ allocaRes isatty_l2.allocas ab) ⊢
                        (allocaRes isatty_l2.allocas ab ∗
                          ((tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full 25#32) ∗ preP)))
                      (sepConj_mono_right _ (pure_sepConj_intro_left rfl
                        (sepConj_mono_left _ (errnoOwn_intro tp' 25#32))))
                · exact pure_sepConj_elim_left False.elim
            · exact pure_sepConj_elim_left False.elim
        · exact pure_sepConj_elim_left False.elim
    · exact pure_sepConj_elim_left False.elim

public section

/-- Placement-generic ProofLib V5 proof of musl's `isatty(fd)` on the TTY path (`TIOCGWINSZ`
    succeeds and `isatty` returns `1` without touching `errno`). -/
theorem isatty_tty_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {φ : MachineRegs → Prop} {P : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)]
    (hpl : IsattyPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs), pc.toNat % 4 = 0 → φ rb →
      rSvc.x8 = SYS_IOCTL → rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = 0x5413#64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb ∗ ptsToUninit rSvc.x2 8))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          (∃ₛ w : AsmCore.TtyWinsize,
            regsOwn { rSvc with x0 := 0#64 } ∗ P rb ∗ ptsTo rSvc.x2 .full w.toBytes))) :
    AbiCallOk onExit (pl.symAddr "isatty") (isattyCtx pl)
      { stackNeed := 64
        pre := fun rb => ⌜φ rb⌝ ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = 1#64⌝ ∗ P rb } := by
  rw [hpl.1, AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  dsimp only
  refine Reaches.mono_pre
    (P' := ⌜φ rb0⌝ ∗ (isattyCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ P rb0))
    (by sep_perm) (Reaches.pure_left fun hφ => ?_)
  have hFix := isatty_tty_fixed_ok rb0 (P rb0) hpl
    (fun pc rSvc hAlign hx8 hx0 hx1 => hsvc pc rb0 rSvc hAlign hφ hx8 hx0 hx1)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left rfl (Entails.refl _))))

/-- Placement-generic ProofLib V5 proof of musl's `isatty(fd)` on the non-TTY path (`TIOCGWINSZ`
    returns `-ENOTTY`, `isatty` updates `errno` and returns `0`). -/
theorem isatty_non_tty_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {φ : MachineRegs → Prop} {P : MachineRegs → SepProp}
    (hpl : IsattyPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs), pc.toNat % 4 = 0 → φ rb →
      rSvc.x8 = SYS_IOCTL → rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = 0x5413#64 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := -ENOTTY } ∗ P rb))) :
    AbiCallOk onExit (pl.symAddr "isatty") (isattyCtx pl)
      { stackNeed := 64
        pre := fun rb => ⌜φ rb⌝ ∗ ErrnoOwn ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = 0#64⌝ ∗ ErrnoOwn ∗ P rb } := by
  rw [hpl.1, AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  dsimp only
  refine Reaches.mono_pre
    (P' := ⌜φ rb0⌝ ∗ (isattyCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ (ErrnoOwn ∗ P rb0)))
    (by sep_perm) (Reaches.pure_left fun hφ => ?_)
  have hFix := isatty_non_tty_fixed_ok rb0 (P rb0) hpl
    (fun pc rSvc hAlign hx8 hx0 hx1 => hsvc pc rb0 rSvc hAlign hφ hx8 hx0 hx1)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left rfl (Entails.refl _))))

/-- `isatty(0)` on open TTY `stdin` returns `1`. -/
theorem isatty_stdio_tty_0_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : IsattyPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "isatty") (isattyCtx pl)
      { stackNeed := 64
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3⌝ ∗
          stdinInteractive pos avail queue .tty kOut kErr closed allBytes
        post := fun _ rb' =>
          ⌜rb'.x0 = 1#64⌝ ∗ stdinInteractive pos avail queue .tty kOut kErr closed allBytes } :=
  isatty_tty_generic_sym_ok hpl fun _pc rb rSvc hAlign ⟨hfd, hopen⟩ hx8 hx0 hx1 => by
    have hfd' : rSvc.x0.truncate 32 = 0#32 := by rw [hx0, trunc32_signExtend_eq, hfd]
    have hcmd : rSvc.x1.truncate 32 = AsmCore.TIOCGWINSZ_W32 := by rw [hx1]; decide
    exact Reaches.step_sys_ioctl_stdio_tty_winsize_0 hAlign hx8 hfd' hopen hcmd allBytes

/-- `isatty(fd)` on open TTY `.stdio` descriptor `fd ≥ 1` returns `1`. -/
theorem isatty_stdio_tty_fd_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : IsattyPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "isatty") (isattyCtx pl)
      { stackNeed := 64
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
            desc.kind = .stdio ∧
            (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty⌝ ∗
          (fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
        post := fun _ rb' =>
          ⌜rb'.x0 = 1#64⌝ ∗
          (fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes) } :=
  isatty_tty_generic_sym_ok hpl fun _pc rb rSvc hAlign ⟨hfd, hlt, hkind, htty⟩ hx8 hx0 hx1 => by
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, trunc32_signExtend_eq, hfd]
    have hcmd : rSvc.x1.truncate 32 = AsmCore.TIOCGWINSZ_W32 := by rw [hx1]; decide
    have hStep := Reaches.step_sys_ioctl_stdio_tty_winsize_fd
      (onExit := onExit) (rb := rSvc) (dq := dq) (pos := pos) (avail := avail)
      (queue := queue) (closed := closed) hAlign hx8 hfd' hlt hkind htty hcmd allBytes
    exact Reaches.conseq (by sep_perm)
      (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)) hStep

/-- `isatty(0)` on open non-TTY (`.pipe` or `.regFile`) `stdin` returns `0`. -/
theorem isatty_stdio_non_tty_0_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : IsattyPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "isatty") (isattyCtx pl)
      { stackNeed := 64
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3 ∧ (kIn = .pipe ∨ kIn = .regFile)⌝ ∗
          ErrnoOwn ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ErrnoOwn ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes } :=
  isatty_non_tty_generic_sym_ok hpl fun _pc rb rSvc hAlign ⟨hfd, hopen, hnot⟩ hx8 hx0 hx1 => by
    have hfd' : rSvc.x0.truncate 32 = 0#32 := by rw [hx0, trunc32_signExtend_eq, hfd]
    have hcmd : AsmCore.isTtyOnlyIoctl (rSvc.x1.truncate 32) = true := by rw [hx1]; decide
    exact Reaches.step_sys_ioctl_stdio_non_tty_0 hAlign hx8 hfd' hopen hnot hcmd allBytes

/-- `isatty(fd)` on open non-TTY (`.pipe` or `.regFile`) `.stdio` descriptor `fd ≥ 1` returns `0`. -/
theorem isatty_stdio_non_tty_fd_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : IsattyPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "isatty") (isattyCtx pl)
      { stackNeed := 64
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
            desc.kind = .stdio ∧
            ((if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .pipe ∨
             (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .regFile)⌝ ∗
          ErrnoOwn ∗ (fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ErrnoOwn ∗
          (fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes) } :=
  isatty_non_tty_generic_sym_ok hpl fun _pc rb rSvc hAlign ⟨hfd, hlt, hkind, hnot⟩ hx8 hx0 hx1 => by
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, trunc32_signExtend_eq, hfd]
    have hcmd : AsmCore.isTtyOnlyIoctl (rSvc.x1.truncate 32) = true := by rw [hx1]; decide
    exact Reaches.step_sys_ioctl_stdio_non_tty_fd hAlign hx8 hfd' hlt hkind hnot hcmd allBytes

/-- `isatty(fd)` on an open `.localFile` descriptor returns `0`. -/
theorem isatty_file_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry)
    (hpl : IsattyPlacement pl) :
    AbiCallOk onExit (pl.symAddr "isatty") (isattyCtx pl)
      { stackNeed := 64
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).slt 0#32 = false ∧ (rb.x0.truncate 32).zeroExtend 64 = fd ∧
            entry.kind = .localFile⌝ ∗
          ErrnoOwn ∗ fdOwn fd dq entry
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗ ErrnoOwn ∗ fdOwn fd dq entry } :=
  isatty_non_tty_generic_sym_ok hpl fun _pc rb rSvc hAlign ⟨hnonneg, hfd, hkind⟩ hx8 hx0 hx1 => by
    have hnonneg' : (rSvc.x0.truncate 32).slt 0#32 = false := by rw [hx0, trunc32_signExtend_eq]; exact hnonneg
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, trunc32_signExtend_eq, hfd]
    have hcmd : AsmCore.isTtyOnlyIoctl (rSvc.x1.truncate 32) = true := by rw [hx1]; decide
    exact Reaches.step_sys_ioctl_file hAlign hx8 hnonneg' hfd' hkind hcmd

end -- public section

end VerifiedLibraries.MuslRust.Interactive
