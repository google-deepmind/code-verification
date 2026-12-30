/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Core

import ProofLib.Arm64.Core.ModelSyscallsPpoll
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Generated.PollDecomp

/-!
# Interactive Musl Zero-Timeout `poll` Wrapper (`VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Poll`)

Placement-generic ProofLib V5 (`MidProg`) verification of musl's zero-timeout `poll(fds, nfds, 0)`
over `PollDecomp`, `syscall_cp_generic_sym_ok`, and `syscall_ret_sym_fast_ok`:
- `pollCtx`, `PollPlacement`, `pollStdioInteractiveSpec` (`#derive_abi_frames`)
- `poll_zero_timeout_generic_sym_ok`, `poll_stdio_interactive_generic_sym_ok`,
  `poll_stdio_interactive_sym_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Interactive

open Arm64 Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.MuslRust.Generated.PollDecomp

/-! ## 1. Context, Placement, and Contract -/

public section

/-- Loaded code atoms for `poll`, `__syscall_cp` / `__syscall_cp_c`, and `__syscall_ret`. -/
@[expose] def pollCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded pollAtom pl ∗
  syscallCpCtx pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentPollCtx (pl : LinkPlacement) : SepPersistent (pollCtx pl) := by
  unfold pollCtx; infer_instance

/-- Placement hypotheses for `poll`. -/
@[expose] def PollPlacement (pl : LinkPlacement) : Prop :=
  SyscallCpPlacement pl ∧
  pl.symAddr "poll" = pl.atomAddr pollAtom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.veneerAt pollAtom.id 0x64 = none ∧
  pl.veneerAt pollAtom.id 0x68 = none

/-- Contract for zero-timeout `poll(fds, nfds, 0)` on open interactive standard descriptors
    `{0, 1, 2}` (`0 < nfds ≤ FsState.maxOpenFds`, `stackNeed := 64`). -/
@[expose] def pollStdioInteractiveSpec (ufdsBs : List (BitVec 8))
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (allBytes : Option (List (BitVec 8)) := none) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜0 < (rb.x1.truncate 32).toNat ∧
      (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds ∧
      rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
      ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs ∧
      rb.x2.truncate 32 = 0#32 ∧
      (closed &&& 1#3) = 0#3 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
    ptsTo rb.x0 .full ufdsBs ∗
    stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo rb.x0 .full (ppollClearRevents ufdsBs) ∗
    stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2

#derive_abi_frames pollStdioInteractiveSpec

end -- public section

/-! ## 2. ProofLib V5 (`MidProg`) Machine Proof of Zero-Timeout `poll` -/

private def pollSyscallRetOkPreFn : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 < syscallErrThreshold⌝
  | _ => ⌜False⌝

private def pollSyscallRetOkPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], [r0] => ⌜r0 = x0⌝
  | _, _ => ⌜False⌝

private def sccpPollPreFn (rb0 : MachineRegs) (P0 : SepProp) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4, _, _] =>
      ⌜x0 = SYS_PPOLL ∧ x1 = rb0.x0 ∧ x2 = rb0.x1 ∧ x3 = rb0.sp - 16#64 ∧ x4 = 0#64⌝ ∗
      ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ P0
  | _ => ⌜False⌝

private def sccpPollPostFn (rb0 : MachineRegs) (Q0 : SepProp) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] =>
      ⌜r0 = 0#64⌝ ∗ ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q0
  | _, _ => ⌜False⌝

private def pollFixedPreFn (rb0 : MachineRegs) (P0 : SepProp) (sp0 : BitVec 64) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2] => ⌜sp0 = rb0.sp ∧ x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2⌝ ∗ P0
  | _ => ⌜False⌝

private def pollFixedPostFn (Q0 : SepProp) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = 0#64⌝ ∗ Q0
  | _, _ => ⌜False⌝

private theorem poll_sp_sub16_bounds {sp0 : BitVec 64} (h64 : 64 ≤ sp0.toNat) :
    sp0 - 16#64 ≠ 0#64 ∧ (sp0 - 16#64).toNat + 16 ≤ 2 ^ 64 := by
  have hLt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hSub : (sp0 - 16#64).toNat = sp0.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 16 ≤ sp0.toNat; omega)]
    rfl
  refine ⟨?_, by omega⟩
  intro h0
  have : (sp0 - 16#64).toNat = 0 := by rw [h0]; rfl
  omega

private theorem poll_ab0_eq_sp_sub16 {sp0 : BitVec 64} {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayoutAt sp0 32 [.saved, .saved, .localAlloca 0 16] ab) :
    ab 0 = sp0 - 16#64 := by
  rw [hAb.ab_eq_sp0_add_off 0]
  change sp0 + BitVec.ofInt 64 (-16) = sp0 - 16#64
  bv_omega

private theorem matchGprList_elim : ∀ (n : Nat) (args : List Val)
    (k : List (BitVec 64) → SepProp) (F Q : SepProp),
    (∀ xs : List (BitVec 64), xs.length = n → args = xs.map (Val.int .w64) → (k xs ∗ F) ⊢ Q) →
    (matchGprList n args k ∗ F) ⊢ Q
  | 0, [], _, _, _, h => h [] rfl rfl
  | n + 1, .int .w64 v :: rest, k, F, Q, h =>
      matchGprList_elim n rest (fun vs => k (v :: vs)) F Q fun vs hlen hEq => by
        subst hEq; exact h (v :: vs) (by simp [hlen]) rfl
  | 0, _ :: _, _, _, _, _ | _ + 1, [], _, _, _, _ | _ + 1, .int .w8 _ :: _, _, _, _, _
  | _ + 1, .int .w16 _ :: _, _, _, _, _ | _ + 1, .int .w32 _ :: _, _, _, _, _
  | _ + 1, .v128 _ :: _, _, _, _, _ | _ + 1, .bool _ :: _, _, _, _, _ =>
      pure_sepConj_elim_left False.elim

private theorem poll_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (rb0 : MachineRegs) (P0 Q0 : SepProp)
    [SepNoTpidr P0] [SepNoTpidr Q0]
    (hpl : PollPlacement pl)
    (htmo : rb0.x2.truncate 32 = 0#32)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs),
      pc.toNat % 4 = 0 →
      rSvc.x8 = SYS_PPOLL →
      rSvc.x0 = rb0.x0 →
      rSvc.x1 = rb0.x1 →
      rSvc.x2 = rb0.sp - 16#64 →
      rSvc.x3 = 0#64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗
          (regsOwn rSvc ∗ ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ P0))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          regsOwn { rSvc with x0 := 0#64 } ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q0)) :
    AbiCallOk onExit (pl.atomAddr pollAtom.id) (pollCtx pl)
      { stackNeed := 64
        pre := fun rb => ⌜rb.sp = rb0.sp ∧ rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2⌝ ∗ P0
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q0 } := by
  rcases hpl with ⟨hCpPl, _, hsym_ret, hven64, hven68⟩
  let ctx := pollCtx pl
  have hCode : ctx ⊢ CodeAtomLoaded pollAtom pl := sepConj_elim_left _ _
  have hCtxCp : ctx ⊢ syscallCpCtx pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hCtxRet : ctx ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  have hVen : ctx ⊢ AtomVeneersLoaded pollAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _; simp only [pollAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact hven64; exact hven68
  have hCp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = SYS_PPOLL ∧ rb.x1 = rb0.x0 ∧ rb.x2 = rb0.x1 ∧
            rb.x3 = rb0.sp - 16#64 ∧ rb.x4 = 0#64⌝ ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ P0
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q0 } := by
    refine AbiCallOk.mono_ctx hCtxCp (syscall_cp_generic_sym_ok
      (P := fun rb =>
        ⌜rb.x0 = SYS_PPOLL ∧ rb.x1 = rb0.x0 ∧ rb.x2 = rb0.x1 ∧
          rb.x3 = rb0.sp - 16#64 ∧ rb.x4 = 0#64⌝ ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ P0)
      (Q := fun _ ret =>
        ⌜ret = 0#64⌝ ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q0) hCpPl ?_)
    intro pc rb rSvc hAlign hx8 hx0 hx1 hx2 hx3 _ _
    refine Reaches.mono_pre
      (by sep_perm :
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗
          (⌜rb.x0 = SYS_PPOLL ∧ rb.x1 = rb0.x0 ∧ rb.x2 = rb0.x1 ∧
            rb.x3 = rb0.sp - 16#64 ∧ rb.x4 = 0#64⌝ ∗
          ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ P0))) ⊢
        (⌜rb.x0 = SYS_PPOLL ∧ rb.x1 = rb0.x0 ∧ rb.x2 = rb0.x1 ∧
          rb.x3 = rb0.sp - 16#64 ∧ rb.x4 = 0#64⌝ ∗
          (codeAt pc (leBytes32 svc0InstrWord) ∗
            (regsOwn rSvc ∗ ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ P0))))
      (Reaches.pure_left fun ⟨hnr, ha0, ha1, ha2, ha3⟩ => ?_)
    refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
      (hsvc pc rSvc hAlign (by rw [hx8, hnr]) (by rw [hx0, ha0]) (by rw [hx1, ha1])
        (by rw [hx2, ha2]) (by rw [hx3, ha3]))
    refine sepConj_mono_right _ ?_
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))
  have hRet := AbiCallOk.mono_ctx hCtxRet (syscall_ret_sym_fast_ok (onExit := onExit) hsym_ret)
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__syscall_cp"
    | 1 => pl.symAddr "__syscall_ret"
    | _ => pl.atomAddr pollAtom.id
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => 32
    | _ => 64
  let sccpV4 := mkV4GprSpec 1 7 1 (sccpPollPreFn rb0 P0) (sccpPollPostFn rb0 Q0)
  let retV4 := mkV4GprSpec 2 1 1 pollSyscallRetOkPreFn pollSyscallRetOkPostFn
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr poll_ccTable).withCall 0 1 sccpV4).withCall 1 2 retV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty symAddr poll_ccTable stackOf)
        rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hCp)
      rfl (Nat.le_refl 32) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRet
  let callerSpOf : (AllocaId → BitVec 64) → BitVec 64 :=
    frameChunksCallerSp 32 [.saved, .saved, .localAlloca 0 16]
  have hNoTls : fnUsesTlsBase poll_l1 = false := by decide
  have hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr pollAtom.id) ctx
      (fun ab => machEnvCtxAtSp onExit ctx ext stackOf (callerSpOf ab) .sysv)
      poll_cc 64 .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 32 [.saved, .saved, .localAlloca 0 16] ab)
      poll_l2 :=
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp.of_refines (fnHi := poll_l2) (fnLo := poll_l1)
      (hPers := (inferInstance : SepPersistent ctx)) rfl (Entails.refl _)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
        (inferInstance : SepPersistent ctx) poll_l1 ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      (arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp onExit pollAtom pl ctx
        poll_ccTable poll_cc poll_hints poll_l1
        (fun ab => machEnvCtxAtSp onExit ctx ext stackOf (callerSpOf ab) .sysv)
        32 (fun d => d.stackNeed)
        rfl (fun _ h => h) hCode hVen poll_atom_ok
        (by intro d hd; simp only [poll_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> decide)
        (by
          intro ab desc calleeCc sig spec _ _ hMem hLk hSig hCall
          simp only [poll_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · have hFn := machEnvCtxAtSp_fnSpecAt (onExit := onExit) (ctx := ctx) (ext := ext)
              (stackOf := stackOf) (callerSp := callerSpOf ab) (sym := 0) (flavor := .sysv)
              hLk hSig hCall
            change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp")
              (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp poll_hints.frameSize poll_hints.chunks ab) spec) at hFn
            exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
          · have hFn := machEnvCtxAtSp_fnSpecAt (onExit := onExit) (ctx := ctx) (ext := ext)
              (stackOf := stackOf) (callerSp := callerSpOf ab) (sym := 1) (flavor := .sysv)
              hLk hSig hCall
            change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
              (V4CallSpec.toCallSpecAtSp sig (frameChunksCallerSp poll_hints.frameSize poll_hints.chunks ab) spec) at hFn
            exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩)
        hNoTls)
  let pollV4 : BitVec 64 → V4CallSpec SepProp :=
    fun sp0 => mkV4GprSpec 0 3 1 (pollFixedPreFn rb0 P0 sp0) (pollFixedPostFn Q0)
  have hAbi := abiCallOk_of_wpFnTerm_noTpidrAtSp (onExit := onExit) (ctx := ctx)
    (extFn := fun _ => ext) (stackOf := stackOf) (callerSpOf := callerSpOf)
    (spec := pollV4)
    (fun _ ab _ => arm64ExtSoundAtSp_of_extSound hExt) hLower ?_
  · refine AbiCallOk.conseq (Nat.le_refl 64) ?_ ?_ hAbi
    · intro rb
      simp only [V4CallSpec.toAbiSpecWithSp, pollV4, mkV4GprSpec, readCallConvArgs, poll_cc]
      exact Entails.refl _
    · intro rb rb'
      simp only [V4CallSpec.toAbiSpecWithSp, pollV4, mkV4GprSpec, readCallConvArgs, readCallConvRets,
        poll_cc]
      exact Entails.refl _
  · intro sp0 args ab hAb
    have hAb0 : ab 0 = sp0 - 16#64 := poll_ab0_eq_sp_sub16 hAb
    dsimp only [pollV4, mkV4GprSpec]
    refine matchGprList_elim 3 args _ _ _ fun xs hLen hArgs => ?_; subst hArgs
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen
    dsimp only [pollFixedPreFn, pollFixedPostFn]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hsp, hx0, hx1, hx2⟩ => ?_
    rcases hsp with rfl; rcases hx0 with rfl; rcases hx1 with rfl; rcases hx2 with rfl
    prog_alloca_split (ab 0) into [8, 8]
    prog_enter; prog_steps
    rw [htmo]
    prog_branch_false by decide
    prog_steps
    have hSec0 :
        ((BitVec.zeroExtend 64
                (BitVec.truncate 32
                    ((BitVec.signExtend 64 0#32 * BitVec.signExtend 64 274877907#32).sshiftRight 38) -
                  (0#32).sshiftRight 31) <<<
              32).sshiftRight 32) = 0#64 := by decide
    have hNsec0 :
        ((BitVec.zeroExtend 64
              ((0#32 -
                  (BitVec.truncate 32
                        ((BitVec.signExtend 64 0#32 * BitVec.signExtend 64 274877907#32).sshiftRight 38) -
                      (0#32).sshiftRight 31) *
                    1000#32) *
                1000000#32) <<<
            32).sshiftRight 32) = 0#64 := by decide
    rw [hSec0, hNsec0]
    have hEnc0 : Val.encodeLE MemW.w64 (Val.int W.w64 0#64) = leBytes64 0#64 := rfl
    rw [hEnc0]
    have hMergeTsp :
        (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 0#64)) =
          ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 0#64) := by
      have hlen8 : (leBytes64 0#64).length = 8 := rfl
      rw [ptsTo_append (by rw [hlen8]; decide), hlen8]
    refine wpProgOps_call_ext_gpr1 (P := MidProg.empty) (ext := ext)
      (preFn := sccpPollPreFn rb0 P0) (postFn := sccpPollPostFn rb0 Q0)
      (xs := [SYS_PPOLL, rb0.x0, rb0.x1, rb0.sp - 16#64, 0#64, 8#64, 0#64])
      (F := ⌜(ab 0).toNat + { size := 16, align := 16 : AllocaSlot }.size ≤ 2 ^ 64⌝)
      (by decide)
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
      (by simp [envGetList, envGet, SYS_PPOLL, hAb0]) rfl ?_ ?_
    · dsimp only [sccpPollPreFn]
      rw [← hAb0, ← hMergeTsp]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl⟩ (Entails.refl _)))
    · intro r0
      dsimp only [sccpPollPostFn]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hr0 => ?_
      rcases hr0 with rfl
      refine wpProgOps_call_ext_gpr1 (P := MidProg.empty) (ext := ext)
        (preFn := pollSyscallRetOkPreFn) (postFn := pollSyscallRetOkPostFn)
        (xs := [0#64])
        (F := (ptsTo (rb0.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q0) ∗
          ⌜(ab 0).toNat + { size := 16, align := 16 : AllocaSlot }.size ≤ 2 ^ 64⌝)
        (by decide)
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
        rfl rfl
        (pure_sepConj_intro_left (by decide : (0#64 : BitVec 64) < syscallErrThreshold) (Entails.refl _))
        ?_
      intro r1
      dsimp only [pollSyscallRetOkPostFn]
      refine pure_sepConj_elim_left fun hr1 => ?_; rcases hr1 with rfl
      rw [← hAb0]
      prog_steps
      prog_reclaim
      dsimp only [matchGprList, pollFixedPostFn]
      exact pure_sepConj_intro_left rfl (Entails.refl _)

public section

/-- Placement-generic ProofLib V5 (`MidProg`) combinator for zero-timeout `poll(fds, nfds, 0)`
    over any `SYS_ppoll` transition that succeeds with `0#64`. -/
theorem poll_zero_timeout_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : PollPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → φ rb →
      rb.sp - 16#64 ≠ 0#64 → (rb.sp - 16#64).toNat + 16 ≤ 2 ^ 64 →
      rSvc.x8 = SYS_PPOLL →
      rSvc.x0 = rb.x0 →
      rSvc.x1 = rb.x1 →
      rSvc.x2 = rb.sp - 16#64 →
      rSvc.x3 = 0#64 →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗
          (regsOwn rSvc ∗ ptsTo (rb.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          regsOwn { rSvc with x0 := 0#64 } ∗
          ptsTo (rb.sp - 16#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q rb)) :
    AbiCallOk onExit (pl.symAddr "poll") (pollCtx pl)
      { stackNeed := 64
        pre := fun rb => ⌜φ rb ∧ rb.x2.truncate 32 = 0#32⌝ ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q rb } := by
  rw [hpl.2.1, AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  have hSplit := stackBelow_split_bottom (sp := rb0.sp) (cap := cap) (need := 64) hcap
  refine Reaches.mono_pre
    (P' := ⌜cap ≤ rb0.sp.toNat⌝ ∗ ⌜φ rb0 ∧ rb0.x2.truncate 32 = 0#32⌝ ∗
      (pollCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 64 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 cap) (cap - 64) ∗ P rb0))
    (by dsimp only; rw [hSplit]; sep_perm)
    (Reaches.pure_left fun hcap_le => Reaches.pure_left fun ⟨hphi, htmo⟩ => ?_)
  have ⟨htsp_ne, htsp_nowrap⟩ := poll_sp_sub16_bounds (Nat.le_trans hcap hcap_le)
  have hFix := poll_fixed_ok pl rb0 (P rb0) (Q rb0) hpl htmo
    (fun pc rSvc hAlign hx8 hx0 hx1 hx2 hx3 =>
      hsvc pc rb0 rSvc hAlign hphi htsp_ne htsp_nowrap hx8 hx0 hx1 hx2 hx3)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  rw [hSplit]
  exact Entails.trans
    (pure_sepConj_intro_left hcap_le (Entails.refl _))
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl⟩ (Entails.refl _))))))

/-- Zero-timeout `poll` on interactive standard descriptors `{0, 1, 2}`, parameterized by the
    caller-supplied `SYS_ppoll` step rule `hstep`. -/
theorem poll_stdio_interactive_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (ufdsBs : List (BitVec 8))
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hpl : PollPlacement pl)
    {allBytes : Option (List (BitVec 8))}
    (hstep : ∀ (pc : BitVec 64) (rSvc : MachineRegs),
      pc.toNat % 4 = 0 →
      rSvc.x8 = SYS_PPOLL →
      0 < (rSvc.x1.truncate 32).toNat →
      (rSvc.x1.truncate 32).toNat ≤ FsState.maxOpenFds →
      rSvc.x0.toNat + (rSvc.x1.truncate 32).toNat * 8 ≤ 2 ^ 64 →
      ValidPpollStdioBuf (rSvc.x1.truncate 32).toNat ufdsBs →
      rSvc.x2 ≠ 0#64 →
      rSvc.x2.toNat + 16 ≤ 2 ^ 64 →
      rSvc.x3 = 0#64 →
      (closed &&& 1#3) = 0#3 →
      (e1.kind = .stdio ∨ e1.kind = .localFile) →
      (e2.kind = .stdio ∨ e2.kind = .localFile) →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗
          (regsOwn rSvc ∗ ptsTo rSvc.x0 .full ufdsBs ∗
            ptsTo rSvc.x2 .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
            fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          (regsOwn { rSvc with x0 := 0#64 } ∗ ptsTo rSvc.x0 .full (ppollClearRevents ufdsBs) ∗
            ptsTo rSvc.x2 .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
            fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2))) :
    AbiCallOk onExit (pl.symAddr "poll") (pollCtx pl)
      (pollStdioInteractiveSpec ufdsBs pos avail queue kIn kOut kErr closed dq1 dq2 e1 e2 allBytes) := by
  have hBase := poll_zero_timeout_generic_sym_ok
    (φ := fun rb =>
      0 < (rb.x1.truncate 32).toNat ∧
      (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds ∧
      rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
      ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs ∧
      (closed &&& 1#3) = 0#3 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile))
    (P := fun rb =>
      ptsTo rb.x0 .full ufdsBs ∗
      stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
      fdOwn 1#64 dq1 e1 ∗
      fdOwn 2#64 dq2 e2)
    (Q := fun rb =>
      ptsTo rb.x0 .full (ppollClearRevents ufdsBs) ∗
      stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
      fdOwn 1#64 dq1 e1 ∗
      fdOwn 2#64 dq2 e2)
    hpl (fun pc rb rSvc hAlign ⟨hnfds_pos, hnfds_max, hufds_nowrap, hufds_valid, hopen0, he1, he2⟩
      htsp_ne htsp_nowrap hx8 hx0 hx1 hx2 hx3 => by
      have hs := hstep pc rSvc hAlign hx8 (by rw [hx1]; exact hnfds_pos)
        (by rw [hx1]; exact hnfds_max) (by rw [hx0, hx1]; exact hufds_nowrap)
        (by rw [hx1]; exact hufds_valid) (by rw [hx2]; exact htsp_ne)
        (by rw [hx2]; exact htsp_nowrap) hx3 hopen0 he1 he2
      rw [← hx0, ← hx2]
      exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hs)
  refine AbiCallOk.conseq (Nat.le_refl 64) ?_
    (fun _ _ => by dsimp only [pollStdioInteractiveSpec]; exact Entails.refl _) hBase
  intro rb
  dsimp only [pollStdioInteractiveSpec]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
  exact pure_sepConj_intro_left ⟨⟨h1, h2, h3, h4, h6, h7, h8⟩, h5⟩ (Entails.refl _)

/-- Zero-timeout `poll` on open interactive standard descriptors `{0, 1, 2}` using
    `Reaches.step_sys_ppoll_stdio_interactive`. -/
theorem poll_stdio_interactive_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (ufdsBs : List (BitVec 8))
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hpl : PollPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "poll") (pollCtx pl)
      (pollStdioInteractiveSpec ufdsBs pos avail queue kIn kOut kErr closed dq1 dq2 e1 e2 allBytes) := by
  refine poll_stdio_interactive_generic_sym_ok ufdsBs pos avail queue kIn kOut kErr closed
    dq1 dq2 e1 e2 hpl (allBytes := allBytes) ?_
  intro pc rSvc hAlign hx8 hnfds_pos hnfds_max hufds_nowrap hufds_valid
    htsp_ne htsp_nowrap hx3 hopen0 he1 he2
  exact Reaches.step_sys_ppoll_stdio_interactive (onExit := onExit) (pc := pc) (rb := rSvc)
    (ufdsBs := ufdsBs) (tspBs := leBytes64 0#64 ++ leBytes64 0#64)
    (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
    (closed := closed) (dqTsp := .full) (dq1 := dq1) (dq2 := dq2) (e1 := e1) (e2 := e2)
    hAlign hx8 hnfds_pos hnfds_max hufds_nowrap hufds_valid htsp_ne htsp_nowrap
    (by decide) (by decide) (by decide) hx3 hopen0 he1 he2 allBytes

end -- public section

end VerifiedLibraries.MuslRust.Interactive
