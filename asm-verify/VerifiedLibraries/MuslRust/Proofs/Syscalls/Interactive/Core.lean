/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Interactive
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.IoSyscallsV4
import VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp
import VerifiedLibraries.MuslRust.Generated.AioCloseDecomp

/-!
# Interactive Musl Syscall Combinators & Core Wrappers (`VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Core`)

Placement-generic ProofLib V5 (`MidProg`) combinators and shared interactive syscall helpers:
- Pure read-length bounds (`interactiveReadStep_len_le`, `interactiveReadv2Step_len_le`,
  `ofNat_lt_syscallErrThreshold`)
- Tail-call and single-`SVC #0` helpers (`tail_syscall_ret_fast`, `tail_syscall_ret_full`,
  `step_atom_svc`)
- Generic interactive `__syscall_cp` (`SyscallCpPlacement`, `syscallCpCtx`,
  `syscall_cp_generic_sym_ok`) verified via ProofLib V5 over `SyscallCpDecomp` + `IoSyscallsV4`
- Dummy `__aio_close` (`aioCloseSpec`, `AioClosePlacement`, `aioCloseCtx`, `aio_close_sym_ok`,
  and template-transported `aio_close_codeAtom_sym_ok` for any matching `ret` atom)
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Interactive

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp
open VerifiedLibraries.MuslRust.Generated.AioCloseDecomp

/-! ## 1. Pure Bounds & Low-Level Helpers -/

public section

/-- An interactive `read` step returns at most `n` bytes. -/
theorem interactiveReadStep_len_le (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (n : Nat) :
    (interactiveReadStep avail queue n).1.length ≤ n := by
  unfold interactiveReadStep
  split
  · cases queue with
    | nil => simp
    | cons hd tl => simp only [List.length_take]; omega
  · simp only [List.length_take]; omega

/-- An interactive 2-segment `readv` step returns at most `l0 + l1` bytes total. -/
theorem interactiveReadv2Step_len_le (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (l0 l1 : Nat) :
    (interactiveReadv2Step avail queue l0 l1).1.length +
      (interactiveReadv2Step avail queue l0 l1).2.1.length ≤ l0 + l1 := by
  unfold interactiveReadv2Step
  dsimp only
  split
  · simp only [List.length_nil]
    have h1 := interactiveReadStep_len_le avail queue l0
    omega
  · dsimp only
    have h1 := interactiveReadStep_len_le avail queue l0
    have h2 := interactiveReadStep_len_le (interactiveReadStep avail queue l0).2.1
      (interactiveReadStep avail queue l0).2.2 l1
    omega

/-- Any count `n ≤ MAX_RW_COUNT` fits strictly below `syscallErrThreshold`. -/
theorem ofNat_lt_syscallErrThreshold {n : Nat} (h : n ≤ MAX_RW_COUNT) :
    BitVec.ofNat 64 n < syscallErrThreshold :=
  ofNat_lt_syscallErrThreshold_nat (by change n ≤ 0x7ffff000; exact h)

/-- Tail-call `__syscall_ret` on the non-error fast path (`retVal < syscallErrThreshold`). -/
theorem tail_syscall_ret_fast {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} {pl : LinkPlacement}
    {rb rbTail : MachineRegs} {cap : Nat} {retVal : BitVec 64}
    {postP : SepProp}
    (hsr : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec)
    (hsp : rbTail.sp.toNat % 16 = 0)
    (hcap : 32 ≤ cap)
    (hret_ok : retVal < syscallErrThreshold)
    (hx0 : rbTail.x0 = retVal)
    (hx30 : rbTail.x30 = rb.x30)
    (hsp_eq : rbTail.sp = rb.sp)
    (hcs_tail : CalleeSavedPreserved rb rbTail)
    (hR : R ⊢ postP) :
    Reaches onExit (pl.symAddr "__syscall_ret")
      (ctx ∗ regsOwn rbTail ∗ StackBelow rbTail.sp cap ∗ R)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (⌜rb'.x0 = retVal⌝ ∗ postP)) := by
  rw [AbiCallOk.def_iff] at hsr
  have hcall := Reaches.frame (R := R) (hsr rbTail cap hsp hcap)
  dsimp only [syscallRetOkSpec] at hcall
  refine Reaches.conseq ?_ (fun pc' => ?_) hcall
  · have hlt : rbTail.x0 < syscallErrThreshold := by rw [hx0]; exact hret_ok
    exact Entails.trans (pure_sepConj_intro_left hlt Entails.rfl) (by sep_perm)
  · rw [hx30, hsp_eq, hx0]
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hcs' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs_tail hcs') ?_
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact sepConj_mono_right _ hR

/-- Tail-call `__syscall_ret` on the general (possibly negative errno) path with `ErrnoOwn`. -/
theorem tail_syscall_ret_full {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} {pl : LinkPlacement}
    {rb rbTail : MachineRegs} {cap : Nat} {retVal : BitVec 64}
    {postP : SepProp}
    (hsr : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec)
    (hsp : rbTail.sp.toNat % 16 = 0)
    (hcap : 32 ≤ cap)
    (hx0 : rbTail.x0 = retVal)
    (hx30 : rbTail.x30 = rb.x30)
    (hsp_eq : rbTail.sp = rb.sp)
    (hcs_tail : CalleeSavedPreserved rb rbTail)
    (hR : R ⊢ postP) :
    Reaches onExit (pl.symAddr "__syscall_ret")
      (ctx ∗ regsOwn rbTail ∗ StackBelow rbTail.sp cap ∗ ErrnoOwn ∗ R)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (⌜rb'.x0 = (if retVal < syscallErrThreshold then retVal else (-1 : BitVec 64))⌝ ∗
          ErrnoOwn ∗ postP)) := by
  rw [AbiCallOk.def_iff] at hsr
  have hcall := Reaches.frame (R := R) (hsr rbTail cap hsp hcap)
  dsimp only [syscallRetSpec] at hcall
  refine Reaches.conseq (by sep_perm) (fun pc' => ?_) hcall
  rw [hx30, hsp_eq, hx0]
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hcs' => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs_tail hcs') ?_
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hR))

/-- Execute a single non-relocated `SVC #0` word inside a loaded `CodeAtom`. -/
theorem step_atom_svc {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hsvc : word32OfBytesLE atom.bytes off = svc0InstrWord := by decide)
    (hstep : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord) ∗ P)
        (fun pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64⌝ ∗ Q))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (CodeAtomLoaded atom pl ∗ Q ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ P ∗ R) post := by
  have hdup : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded atom pl ∗
      (⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord)) := by
    have h1 := Entails.trans (by sep_perm : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl)
      (sepConj_mono Entails.rfl (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom))
    rwa [hsvc] at h1
  refine Reaches.mono_pre
    (P' := ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord) ∗ P) ∗
        (CodeAtomLoaded atom pl ∗ R)))
    (Entails.trans (sepConj_mono hdup Entails.rfl) (by sep_perm))
    (Reaches.pure_left fun halign => ?_)
  refine Reaches.bind (Reaches.frame (R := CodeAtomLoaded atom pl ∗ R) (hstep halign)) fun pc' => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64⌝ ∗
      (CodeAtomLoaded atom pl ∗ Q ∗ R))
    (by sep_perm) (Reaches.pure_left fun hpc => ?_)
  rw [hpc]
  have haddr : pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by bv_omega
  rw [haddr]
  exact hcont

end -- public section

/-! ## 2. Generic Interactive `__syscall_cp` (`SyscallCpDecomp` + `IoSyscallsV4`, ProofLib V5) -/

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

private def sccpFixedPreFn (rb0 : MachineRegs) (preP : SepProp) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4, x5, x6] =>
      ⌜x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2 ∧ x3 = rb0.x3 ∧
        x4 = rb0.x4 ∧ x5 = rb0.x5 ∧ x6 = rb0.x6⌝ ∗ preP
  | _ => ⌜False⌝

private def sccpFixedPostFn (postQ : BitVec 64 → SepProp) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => postQ r0
  | _, _ => ⌜False⌝

private theorem syscall_cp_c_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (rb0 : MachineRegs) (preP : SepProp) (postQ : BitVec 64 → SepProp)
    [SepNoTpidr preP] [∀ ret, SepNoTpidr (postQ ret)]
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs), pc.toNat % 4 = 0 →
      rSvc.x8 = rb0.x0 → rSvc.x0 = rb0.x1 → rSvc.x1 = rb0.x2 → rSvc.x2 = rb0.x3 →
      rSvc.x3 = rb0.x4 → rSvc.x4 = rb0.x5 → rSvc.x5 = rb0.x6 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          ∃ₛ retVal, regsOwn { rSvc with x0 := retVal } ∗ postQ retVal)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl)
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧
            rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6⌝ ∗ preP
        post := fun _ rb' => postQ rb'.x0 } := by
  let svcV4 : V4CallSpec SepProp :=
    mkV4GprSpec 1 7 1 (sccpFixedPreFn rb0 preP) (sccpFixedPostFn postQ)
  haveI : ∀ xs, SepNoTpidr (sccpFixedPreFn rb0 preP xs) := by
    intro xs; rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
    all_goals dsimp [sccpFixedPreFn]; infer_instance
  haveI : ∀ xs rs, SepNoTpidr (sccpFixedPostFn postQ xs rs) := by
    intro xs rs; rcases rs with _ | ⟨_, _ | _⟩
    all_goals dsimp [sccpFixedPostFn]; infer_instance
  let envCtx : Arm64EnvCtx := (Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 1 1 svcV4
  have hLower : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) envCtx cc7_1 0 .sysv syscall_cp_c_l2 := by
    refine syscall_cp_c_lower_l2 pl (CodeAtomLoaded syscall_cp_cAtom pl) envCtx (Entails.refl _) ?_
    intro spec hCall pc0 rSvc tp0 hAlign
    rcases hCall with ⟨_, _, rfl⟩ | hOld
    · dsimp only [svcV4, mkV4GprSpec, sccpFixedPreFn, sccpFixedPostFn]
      refine Reaches.mono_pre (Entails.trans (sepConj_elim_right (CodeAtomLoaded syscall_cp_cAtom pl) _)
        (by sep_perm :
          (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rSvc ∗ tpidrOwn .discarded tp0 ∗
            (⌜rSvc.x8 = rb0.x0 ∧ rSvc.x0 = rb0.x1 ∧ rSvc.x1 = rb0.x2 ∧ rSvc.x2 = rb0.x3 ∧
              rSvc.x3 = rb0.x4 ∧ rSvc.x4 = rb0.x5 ∧ rSvc.x5 = rb0.x6⌝ ∗ preP)) ⊢
          (⌜rSvc.x8 = rb0.x0 ∧ rSvc.x0 = rb0.x1 ∧ rSvc.x1 = rb0.x2 ∧ rSvc.x2 = rb0.x3 ∧
              rSvc.x3 = rb0.x4 ∧ rSvc.x4 = rb0.x5 ∧ rSvc.x5 = rb0.x6⌝ ∗
            ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ preP)) ∗
              tpidrOwn .discarded tp0)))) ?_
      refine Reaches.pure_left fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5⟩ => ?_
      refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
        (Reaches.frame (R := tpidrOwn .discarded tp0) (hsvc pc0 rSvc hAlign hx8 hx0 hx1 hx2 hx3 hx4 hx5))
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun retVal => ?_
      refine Entails.trans
        (by sep_perm :
          ((regsOwn { rSvc with x0 := retVal } ∗ postQ retVal) ∗ tpidrOwn .discarded tp0) ⊢
          (tpidrOwn .discarded tp0 ∗ (regsOwn { rSvc with x0 := retVal } ∗ postQ retVal)))
        (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ retVal)
      dsimp only [matchGprList, sccpFixedPostFn]
      exact Entails.refl _
    · cases hOld
  have hAbi := abiCallOk_of_abiLowerSoundTermTpidr (spec := svcV4) hLower ?_
  · refine AbiCallOk.conseq (Nat.le_refl 0) ?_ ?_ hAbi
    · intro rb; simp only [V4CallSpec.toAbiSpec, svcV4, mkV4GprSpec, readCallConvArgs, cc7_1,
        aapcs64CallConv]; exact Entails.refl _
    · intro _ _; simp only [V4CallSpec.toAbiSpec, svcV4, mkV4GprSpec, readCallConvArgs,
        readCallConvRets, cc7_1, aapcs64CallConv]; exact Entails.refl _
  · intro tp args ab
    refine matchGprList_elim 7 args _ _ _ fun xs hLen hArgs => ?_; subst hArgs
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hLen
    dsimp only [allocaRes, syscall_cp_c_l2]
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    prog_enter; prog_steps
    refine wpOps_call_mkV4GprSpec_ret64_erased
      (hCall := ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
      (argBvs := [a0, a1, a2, a3, a4, a5, a6]) (hArgs := by simp [envGetList, envGet]) (hLen := rfl)
      (F := emp) (Entails.of_eq (sepConj_emp _).symm) ?_
    intro r0; refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_; prog_steps
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [allocaResAux, svcV4, mkV4GprSpec, matchGprList, List.map]
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (by sep_perm)

private theorem syscall_cp_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (rb0 : MachineRegs) (preP : SepProp) (postQ : BitVec 64 → SepProp)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hCpC : AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl)
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧
            rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6⌝ ∗ preP
        post := fun _ rb' => postQ rb'.x0 }) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧
            rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6⌝ ∗ preP
        post := fun _ rb' => postQ rb'.x0 } := by
  let ctx := CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_cpAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _; simp only [syscall_cpAtom, List.mem_singleton] at hr; subst hr; exact hven
  have hCpCSym : AbiCallOk onExit (pl.symAddr "__syscall_cp_c") ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2 ∧ rb.x3 = rb0.x3 ∧
            rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6⌝ ∗ preP
        post := fun _ rb' => postQ rb'.x0 } :=
    AbiCallOk.of_sym_eq hsym_c (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hCpC)
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__syscall_cp_c" | _ => pl.atomAddr syscall_cpAtom.id
  let stackOf : SymId → Nat := fun _ => 0
  let sccpV4 := mkV4GprSpec 1 7 1 (sccpFixedPreFn rb0 preP) (sccpFixedPostFn postQ)
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr syscallCp_ccTable).withCall 0 1 sccpV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr syscallCp_ccTable stackOf)
      rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hCpCSym
  let P : MidProg := MidProg.add MidProg.empty 1 { fn := syscallCp_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    refine syscallCp_lowerSound onExit pl ctx envCtx (sepConj_elim_left _ _) hVen ?_
    intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [syscallCp_hints, List.mem_singleton] at hMem; subst hMem
    have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
    change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp_c") (V4CallSpec.toCallSpec sig spec) at hFn
    exact ⟨by simp [LinkPlacement.isUndefWeakTarget, hndef], by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 7) (nRets := 1)
    hLinked rfl (Nat.le_refl 0) (sccpFixedPreFn rb0 preP) (sccpFixedPostFn postQ)
    (fun _ => by dsimp only [aapcs64GprVals, sccpFixedPreFn]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, sccpFixedPostFn]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  prog_inline; intro ab _; prog_steps
  refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
    (preFn := sccpFixedPreFn rb0 preP) (postFn := sccpFixedPostFn postQ)
    (xs := [x0, x1, x2, x3, x4, x5, x6]) (F := emp) (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl (Entails.of_eq (sepConj_emp _).symm) ?_
  intro r0; refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  dsimp only [matchGprList]; exact Entails.refl _

public section

/-- Loaded code atoms for `__syscall_cp` + `__syscall_cp_c`. -/
@[expose] def syscallCpCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl

instance instSepPersistentSyscallCpCtx (pl : LinkPlacement) :
    SepPersistent (syscallCpCtx pl) := by
  unfold syscallCpCtx; infer_instance

/-- Placement hypotheses for `__syscall_cp` + `__syscall_cp_c`. -/
@[expose] def SyscallCpPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id ∧
  pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id ∧
  pl.undefWeak "__syscall_cp_c" = false ∧
  pl.veneerAt syscall_cpAtom.id 0x00 = none

/-- Placement-generic ProofLib V5 (`MidProg`) combinator for `__syscall_cp` over any `SVC #0`
    transition (supports arbitrary interactive/filesystem/channel preconditions `P rb`). -/
theorem syscall_cp_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {P : MachineRegs → SepProp} {Q : MachineRegs → BitVec 64 → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb ret, SepNoTpidr (Q rb ret)]
    (hpl : SyscallCpPlacement pl)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs), pc.toNat % 4 = 0 →
      rSvc.x8 = rb.x0 → rSvc.x0 = rb.x1 → rSvc.x1 = rb.x2 → rSvc.x2 = rb.x3 →
      rSvc.x3 = rb.x4 → rSvc.x4 = rb.x5 → rSvc.x5 = rb.x6 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          ∃ₛ retVal, regsOwn { rSvc with x0 := retVal } ∗ Q rb retVal)) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") (syscallCpCtx pl)
      { stackNeed := 0
        pre := P
        post := fun rb rb' => Q rb rb'.x0 } := by
  rcases hpl with ⟨hsym_cp, hsym_c, hndef, hven⟩
  rw [hsym_cp, AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  have hCpC := syscall_cp_c_fixed_ok pl rb0 (P rb0) (Q rb0) (fun pc rSvc => hsvc pc rb0 rSvc)
  have hCp := syscall_cp_fixed_ok pl rb0 (P rb0) (Q rb0) hsym_c hndef hven hCpC
  rw [AbiCallOk.def_iff] at hCp
  refine Reaches.mono_pre ?_ (hCp rb0 cap hsp hcap)
  dsimp only [syscallCpCtx]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (Entails.refl _))))

/-! ## 3. Dummy `__aio_close` (`AioCloseDecomp`, ProofLib V5 + Template Transport) -/

/-- Contract for musl's dummy `__aio_close(fd)` (identity on `x0`, 0 stack). -/
@[expose] def aioCloseSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0⌝

/-- Loaded code atom for canonical `MuslRust.aio_closeAtom`. -/
@[expose] def aioCloseCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded aio_closeAtom pl

instance instSepPersistentAioCloseCtx (pl : LinkPlacement) :
    SepPersistent (aioCloseCtx pl) := by
  unfold aioCloseCtx; infer_instance

/-- Placement hypothesis for canonical `MuslRust.aio_closeAtom`. -/
@[expose] def AioClosePlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__aio_close" = pl.atomAddr aio_closeAtom.id

/-- Placement-generic ProofLib V5 (`MidProg`) proof of `MuslRust.aio_closeAtom`. -/
theorem aio_close_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} :
    AbiCallOk onExit (pl.atomAddr aio_closeAtom.id) (aioCloseCtx pl) aioCloseSpec := by
  let ctx := aioCloseCtx pl
  have hVen : ctx ⊢ AtomVeneersLoaded aio_closeAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun _ hr => by simp [aio_closeAtom] at hr)
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr aio_closeAtom.id
  let stackOf : SymId → Nat := fun _ => 0
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr aioClose_ccTable
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr aioClose_ccTable stackOf
  let P : MidProg := MidProg.add MidProg.empty 0 { fn := aioClose_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ _ => ?_
    exact aioClose_lowerSound onExit pl ctx envCtx (Entails.refl _) hVen
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 0) (ccId := 0) (nArgs := 1) (nRets := 1)
    (abiSpec := aioCloseSpec) hLinked rfl (Nat.le_refl 0)
    (fun _ => emp) (fun xs rs => match xs, rs with | [x0], [r0] => ⌜r0 = x0⌝ | _, _ => ⌜False⌝)
    (fun _ => by dsimp only [aioCloseSpec]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, aioCloseSpec]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  prog_inline; intro ab _; prog_steps
  dsimp only [matchGprList]
  exact pure_intro rfl

/-- Symbol-addressed ProofLib V5 proof of `MuslRust.aio_closeAtom` at `"__aio_close"`. -/
theorem aio_close_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : AioClosePlacement pl) :
    AbiCallOk onExit (pl.symAddr "__aio_close") (aioCloseCtx pl) aioCloseSpec :=
  AbiCallOk.of_sym_eq hpl aio_close_atom_ok

/-- Loaded code atom for any dummy `__aio_close` `CodeAtom` matching `aio_closeAtom`. -/
@[expose] def aioCloseCodeAtomCtx (atom : CodeAtom) (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded atom pl

instance instSepPersistentAioCloseCodeAtomCtx (atom : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (aioCloseCodeAtomCtx atom pl) := by
  unfold aioCloseCodeAtomCtx; infer_instance

/-- Placement hypothesis for any dummy `__aio_close` `CodeAtom`. -/
@[expose] def AioCloseCodeAtomPlacement (atom : CodeAtom) (pl : LinkPlacement) : Prop :=
  pl.symAddr "__aio_close" = pl.atomAddr atom.id

/-- Template-transported ProofLib V5 proof for any `CodeAtom` matching `aio_closeAtom` (e.g.
    the weak dummy `ret` inside `__stdio_close.lo`). -/
theorem aio_close_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (atom : CodeAtom)
    (hMatch : Extra.matchesNoRelocAtom aio_closeAtom atom = true := by decide)
    (hpl : AioCloseCodeAtomPlacement atom pl) :
    AbiCallOk onExit (pl.symAddr "__aio_close") (aioCloseCodeAtomCtx atom pl) aioCloseSpec := by
  rw [hpl]
  have hCode : aioCloseCodeAtomCtx atom pl ⊢
      aioCloseCtx (Extra.constAtomAddrPlacement atom.id pl) :=
    Extra.codeAtomLoaded_of_matchesNoRelocAtom (canon := aio_closeAtom) (atom := atom) (pl := pl) rfl rfl hMatch
  exact AbiCallOk.mono_ctx hCode (aio_close_atom_ok (pl := Extra.constAtomAddrPlacement atom.id pl))

end -- public section

end VerifiedLibraries.MuslRust.Interactive
