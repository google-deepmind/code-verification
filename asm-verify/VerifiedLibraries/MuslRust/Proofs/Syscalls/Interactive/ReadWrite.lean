/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Core

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Generated.ReadDecomp
import VerifiedLibraries.MuslRust.Generated.WriteDecomp
import VerifiedLibraries.MuslRust.Generated.ReadvDecomp

/-!
# Interactive Musl `read`, `write`, and `readv` Wrappers (`VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.ReadWrite`)

Placement-generic ProofLib V5 (`MidProg`) proofs for musl's `read`, `write`, and `readv`
wrappers over `ReadDecomp`, `WriteDecomp`, `ReadvDecomp`, `syscall_cp_generic_sym_ok`, and
`syscall_ret_sym_fast_ok`, together with interactive stdio-channel and local-file
specializations:
- `read`: `read_generic_sym_ok`, `read_stdin_interactive_sym_ok`,
  `read_stdin_interactive_ptsTo_sym_ok`, `read_stdio_dup_interactive_sym_ok`,
  `read_file_uninit_sym_ok`, `read_file_ptsTo_sym_ok`
- `write`: `write_generic_sym_ok`, `write_stdout_channel_sym_ok`,
  `write_stderr_channel_sym_ok`, `write_file_sym_ok`
- `readv`: `readv_generic_sym_ok`, `readv2_stdin_interactive_sym_ok`,
  `readv2_stdio_dup_interactive_sym_ok`, `readv2_file_sym_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Interactive

open Arm64 Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.MuslRust.Generated.ReadDecomp
open VerifiedLibraries.MuslRust.Generated.WriteDecomp
open VerifiedLibraries.MuslRust.Generated.ReadvDecomp

/-! ## Shared Private Helpers -/

private theorem sxtw_shl_ashr_eq_signExtend (x : BitVec 64) :
    (x <<< 32).sshiftRight 32 = (x.truncate 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
    BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 32
  · have h1 : 32 + i < 64 := by omega
    have h2 : ¬ (32 + i < 32) := by omega
    have h3 : 32 + i - 32 = i := by omega
    simp [hi, h, h1, h2, h3]
  · have h1 : ¬ (32 + i < 64) := by omega
    simp [hi, h, h1]

private theorem truncate32_signExtend64 (w : BitVec 32) :
    (w.signExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    hi, show i < 64 by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem bv64_lt_syscallErrThreshold_of_toNat_le {x : BitVec 64}
    (h : x.toNat ≤ MAX_RW_COUNT) : x < syscallErrThreshold := by
  have hlt := ofNat_lt_syscallErrThreshold h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hlt

private def syscallRetOkPreFn : List (BitVec 64) → SepProp
  | [x0] => ⌜x0 < syscallErrThreshold⌝
  | _ => ⌜False⌝

private def syscallRetOkPostFn : List (BitVec 64) → List (BitVec 64) → SepProp
  | [x0], [r0] => ⌜r0 = x0⌝
  | _, _ => ⌜False⌝

private def sccpRwPreFn (nr a0 a1 a2 : BitVec 64) (P0 : SepProp) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4, x5, x6] =>
      ⌜x0 = nr ∧ x1 = a0 ∧ x2 = a1 ∧ x3 = a2 ∧ x4 = 0#64 ∧ x5 = 0#64 ∧ x6 = 0#64⌝ ∗ P0
  | _ => ⌜False⌝

private def sccpRwPostFn (retVal0 : BitVec 64) (Q0 : SepProp) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = retVal0⌝ ∗ Q0
  | _, _ => ⌜False⌝

private def rwFixedPreFn (rb0 : MachineRegs) (P0 : SepProp) : List (BitVec 64) → SepProp
  | [x0, x1, x2] => ⌜x0 = rb0.x0 ∧ x1 = rb0.x1 ∧ x2 = rb0.x2⌝ ∗ P0
  | _ => ⌜False⌝

private def rwFixedPostFn (retVal0 : BitVec 64) (Q0 : SepProp) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] => ⌜r0 = retVal0⌝ ∗ Q0
  | _, _ => ⌜False⌝

private theorem sccp_rw_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCtxCp : ctx ⊢ syscallCpCtx pl)
    (hpl : SyscallCpPlacement pl)
    (nr a0 a1 a2 retVal0 : BitVec 64) (P0 Q0 : SepProp)
    [SepNoTpidr P0] [SepNoTpidr Q0]
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs), pc.toNat % 4 = 0 →
      rSvc.x8 = nr → rSvc.x0 = a0 → rSvc.x1 = a1 → rSvc.x2 = a2 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P0))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rSvc with x0 := retVal0 } ∗ Q0)) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = nr ∧ rb.x1 = a0 ∧ rb.x2 = a1 ∧ rb.x3 = a2 ∧
            rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ P0
        post := fun _ rb' => ⌜rb'.x0 = retVal0⌝ ∗ Q0 } := by
  refine AbiCallOk.mono_ctx hCtxCp (syscall_cp_generic_sym_ok
    (P := fun rb =>
      ⌜rb.x0 = nr ∧ rb.x1 = a0 ∧ rb.x2 = a1 ∧ rb.x3 = a2 ∧
        rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ P0)
    (Q := fun _ ret => ⌜ret = retVal0⌝ ∗ Q0) hpl ?_)
  intro pc rb rSvc hAlign hx8 hx0 hx1 hx2 _ _ _
  refine Reaches.mono_pre
    (by sep_perm :
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗
        (⌜rb.x0 = nr ∧ rb.x1 = a0 ∧ rb.x2 = a1 ∧ rb.x3 = a2 ∧
          rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗ P0))) ⊢
      (⌜rb.x0 = nr ∧ rb.x1 = a0 ∧ rb.x2 = a1 ∧ rb.x3 = a2 ∧
        rb.x4 = 0#64 ∧ rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P0))))
    (Reaches.pure_left fun ⟨hnr, ha0, ha1, ha2, _, _, _⟩ => ?_)
  refine Reaches.conseq (Entails.refl _) (fun pc' => ?_)
    (hsvc pc rSvc hAlign (by rw [hx8, hnr]) (by rw [hx0, ha0]) (by rw [hx1, ha1]) (by rw [hx2, ha2]))
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ retVal0)
  exact sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))

/-! ## 1. `read` -/

public section

/-- Loaded code atoms for `read`, `__syscall_cp` / `__syscall_cp_c`, and `__syscall_ret`. -/
@[expose] def readCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded readAtom pl ∗
  syscallCpCtx pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentReadCtx (pl : LinkPlacement) : SepPersistent (readCtx pl) := by
  unfold readCtx; infer_instance

/-- Placement hypotheses for `read`. -/
@[expose] def ReadPlacement (pl : LinkPlacement) : Prop :=
  SyscallCpPlacement pl ∧
  pl.symAddr "read" = pl.atomAddr readAtom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.veneerAt readAtom.id 0x28 = none ∧
  pl.veneerAt readAtom.id 0x30 = none

end -- public section

private theorem read_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (rb0 : MachineRegs) (P0 : SepProp) (retVal0 : BitVec 64) (Q0 : SepProp)
    [SepNoTpidr P0] [SepNoTpidr Q0]
    (hpl : ReadPlacement pl)
    (hret_ok : retVal0 < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs), pc.toNat % 4 = 0 →
      rSvc.x8 = SYS_READ → rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb0.x1 → rSvc.x2 = rb0.x2 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P0))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rSvc with x0 := retVal0 } ∗ Q0)) :
    AbiCallOk onExit (pl.atomAddr readAtom.id) (readCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2⌝ ∗ P0
        post := fun _ rb' => ⌜rb'.x0 = retVal0⌝ ∗ Q0 } := by
  rcases hpl with ⟨hCpPl, _, hsym_ret, hven28, hven30⟩
  let ctx := readCtx pl
  have hCode : ctx ⊢ CodeAtomLoaded readAtom pl := sepConj_elim_left _ _
  have hCtxCp : ctx ⊢ syscallCpCtx pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hCtxRet : ctx ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  have hVen : ctx ⊢ AtomVeneersLoaded readAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _; simp only [readAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact hven28; exact hven30
  have hCp := sccp_rw_sym_ok hCtxCp hCpPl SYS_READ ((rb0.x0.truncate 32).signExtend 64)
    rb0.x1 rb0.x2 retVal0 P0 Q0 hsvc
  have hRet := AbiCallOk.mono_ctx hCtxRet (syscall_ret_sym_fast_ok (onExit := onExit) hsym_ret)
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__syscall_cp"
    | 1 => pl.symAddr "__syscall_ret"
    | _ => pl.atomAddr readAtom.id
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => 32
    | _ => 32
  let sccpV4 := mkV4GprSpec 1 7 1
    (sccpRwPreFn SYS_READ ((rb0.x0.truncate 32).signExtend 64) rb0.x1 rb0.x2 P0)
    (sccpRwPostFn retVal0 Q0)
  let retV4 := mkV4GprSpec 2 1 1 syscallRetOkPreFn syscallRetOkPostFn
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr read_ccTable).withCall 0 1 sccpV4).withCall 1 2 retV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty symAddr read_ccTable stackOf)
        rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hCp)
      rfl (Nat.le_refl 32) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRet
  let P : MidProg := MidProg.add MidProg.empty 2 { fn := read_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    refine read_lowerSound onExit pl ctx envCtx hCode hVen ?_
    intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [read_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp") (V4CallSpec.toCallSpec sig spec) at hFn
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
    · have hFn := hEnv 1 2 calleeCc sig spec hLk hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret") (V4CallSpec.toCallSpec sig spec) at hFn
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl 32) (rwFixedPreFn rb0 P0) (rwFixedPostFn retVal0 Q0)
    (fun _ => by dsimp only [aapcs64GprVals, rwFixedPreFn]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, rwFixedPostFn]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  rcases hx0 with rfl; rcases hx1 with rfl; rcases hx2 with rfl
  prog_inline; intro ab _; prog_steps
  refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext)
    (preFn := sccpRwPreFn SYS_READ ((rb0.x0.truncate 32).signExtend 64) rb0.x1 rb0.x2 P0)
    (postFn := sccpRwPostFn retVal0 Q0)
    (xs := [SYS_READ, (rb0.x0.truncate 32).signExtend 64, rb0.x1, rb0.x2, 0#64, 0#64, 0#64]) (F := emp)
    (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
    (by simp [envGetList, envGet, SYS_READ, sxtw_shl_ashr_eq_signExtend]) rfl ?_ ?_
  · refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (Entails.refl _))
  · intro r0; refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr0 => ?_)
    rcases hr0 with rfl; prog_steps
    refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
      (preFn := syscallRetOkPreFn) (postFn := syscallRetOkPostFn) (xs := [r0]) (F := Q0) (by decide)
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
      (pure_sepConj_intro_left hret_ok (Entails.refl _)) ?_
    intro r1; refine pure_sepConj_elim_left fun hr1 => ?_; rcases hr1 with rfl
    dsimp only [matchGprList, rwFixedPostFn]; exact pure_sepConj_intro_left rfl (Entails.refl _)

public section

/-- Placement-generic ProofLib V5 (`MidProg`) combinator for `read` over any non-error `SYS_read`
    transition. -/
theorem read_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {φ : MachineRegs → Prop} {P : MachineRegs → SepProp}
    {retVal : MachineRegs → BitVec 64} {Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : ReadPlacement pl)
    (hret_ok : ∀ rb, φ rb → retVal rb < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs), pc.toNat % 4 = 0 → φ rb →
      rSvc.x8 = SYS_READ → rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb.x1 → rSvc.x2 = rb.x2 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rSvc with x0 := retVal rb } ∗ Q rb)) :
    AbiCallOk onExit (pl.symAddr "read") (readCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜φ rb⌝ ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = retVal rb⌝ ∗ Q rb } := by
  rw [hpl.2.1, AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  refine Reaches.mono_pre
    (by sep_perm :
      (readCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ (⌜φ rb0⌝ ∗ P rb0)) ⊢
      (⌜φ rb0⌝ ∗ (readCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ P rb0)))
    (Reaches.pure_left fun hphi => ?_)
  have hFix := read_fixed_ok pl rb0 (P rb0) (retVal rb0) (Q rb0) hpl (hret_ok rb0 hphi)
    (fun pc rSvc hAlign hx8 hx0 hx1 hx2 => hsvc pc rb0 rSvc hAlign hphi hx8 hx0 hx1 hx2)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (Entails.refl _))))

/-- `read` on open interactive `stdin` (`W0 = 0`) into an uninitialized buffer. -/
theorem read_stdin_interactive_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : ReadPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "read") (readCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧
            (closed &&& 1#3) = 0#3 ∧ (rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (ptsToUninit rb.x1 rb.x2.toNat ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          let res := interactiveReadStep avail queue rb.x2.toNat
          let chunk := res.1
          ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
          (ptsTo rb.x1 .full chunk ∗
            ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
            stdinInteractive (pos + chunk.length) res.2.1 res.2.2 kIn kOut kErr closed allBytes ∗
            channelTrace (evs ++ chunk.map .stdinByte)) } := by
  refine read_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, hmax, _, _⟩
    exact ofNat_lt_syscallErrThreshold (Nat.le_trans (interactiveReadStep_len_le avail queue rb.x2.toNat) hmax)
  · intro pc rb rSvc hAlign ⟨hfd, hmax, hopen, hzero⟩ hx8 hx0 hx1 hx2
    have hfd' : rSvc.x0.truncate 32 = 0#32 := by rw [hx0, truncate32_signExtend64, hfd]
    have hstep := Reaches.step_sys_read_stdin_interactive (onExit := onExit) (pc := pc) (rb := rSvc)
      (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
      (closed := closed) (evs := evs) (allBytes := allBytes)
      hAlign hx8 hfd' (by rw [hx2]; exact hmax) hopen (by rw [hx1, hx2]; exact hzero)
    rw [← hx1, ← hx2]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-- `read` on open interactive `stdin` (`W0 = 0`) into an initialized buffer. -/
theorem read_stdin_interactive_ptsTo_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (pos : Nat) (oldBs avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : ReadPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "read") (readCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ oldBs.length = rb.x2.toNat ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧
            (closed &&& 1#3) = 0#3 ∧ (rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (ptsTo rb.x1 .full oldBs ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          let res := interactiveReadStep avail queue rb.x2.toNat
          let chunk := res.1
          ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
          (ptsTo rb.x1 .full chunk ∗
            ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
            stdinInteractive (pos + chunk.length) res.2.1 res.2.2 kIn kOut kErr closed allBytes ∗
            channelTrace (evs ++ chunk.map .stdinByte)) } := by
  refine read_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, _, hmax, _, _⟩
    exact ofNat_lt_syscallErrThreshold (Nat.le_trans (interactiveReadStep_len_le avail queue rb.x2.toNat) hmax)
  · intro pc rb rSvc hAlign ⟨hfd, hlen, hmax, hopen, hzero⟩ hx8 hx0 hx1 hx2
    have hfd' : rSvc.x0.truncate 32 = 0#32 := by rw [hx0, truncate32_signExtend64, hfd]
    have hstep := Reaches.step_sys_read_stdin_interactive_ptsTo (onExit := onExit) (pc := pc)
      (rb := rSvc) (pos := pos) (oldBs := oldBs) (avail := avail) (queue := queue)
      (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes) hAlign hx8 hfd' (by rw [hx2]; exact hlen) (by rw [hx2]; exact hmax)
      hopen (by rw [hx1, hx2]; exact hzero)
    rw [← hx1, ← hx2]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-- `read` on a dup'd `.stdio` `stdin` descriptor (`fd < 2^31`) in interactive mode. -/
theorem read_stdio_dup_interactive_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : ReadPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "read") (readCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
            desc.kind = .stdio ∧ desc.accMode.canRead = true ∧ desc.offset ≤ allBytes.elim pos List.length ∧
            rb.x2.toNat ≤ MAX_RW_COUNT ∧ (rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (ptsToUninit rb.x1 rb.x2.toNat ∗ fdOwn fd .full desc ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          let res := interactiveReadStep avail queue rb.x2.toNat
          let chunk := res.1
          let newOff := if (avail.isEmpty && decide (rb.x2.toNat > 0)) && queue.isEmpty
                        then desc.offset else pos + chunk.length
          ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
          (ptsTo rb.x1 .full chunk ∗
            ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
            fdOwn fd .full { desc with offset := newOff } ∗
            stdinInteractive (pos + chunk.length) res.2.1 res.2.2 kIn kOut kErr closed allBytes ∗
            channelTrace (evs ++ chunk.map .stdinByte)) } := by
  refine read_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, _, _, _, _, hmax, _⟩
    exact ofNat_lt_syscallErrThreshold (Nat.le_trans (interactiveReadStep_len_le avail queue rb.x2.toNat) hmax)
  · intro pc rb rSvc hAlign ⟨hfd, hfd_lt, hkind, hread, _, hmax, hzero⟩ hx8 hx0 hx1 hx2
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, truncate32_signExtend64, hfd]
    have hstep := Reaches.step_sys_read_stdio_dup_interactive (onExit := onExit) (pc := pc)
      (rb := rSvc) (fd := fd) (desc := desc) (pos := pos) (avail := avail) (queue := queue)
      (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes) hAlign hx8 hfd' hfd_lt hkind hread (by rw [hx2]; exact hmax)
      (by rw [hx1, hx2]; exact hzero)
    rw [← hx1, ← hx2]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-- `read` on an open readable `.localFile` descriptor (`3 ≤ fd`) into an uninitialized buffer. -/
theorem read_file_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (inode : FsInode) (content : List (BitVec 8))
    (hpl : ReadPlacement pl) :
    AbiCallOk onExit (pl.symAddr "read") (readCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
            desc.kind = .localFile ∧ desc.accMode.canRead = true ∧
            tree.inodes desc.ino = some inode ∧
            inode.content = .file content ∧
            desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧
            (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗ ptsToUninit rb.x1 rb.x2.toNat)
        post := fun rb rb' =>
          let chunk := (content.drop desc.offset).take rb.x2.toNat
          ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
          (fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
            fsTreeOwn dqFs tree ∗
            ptsTo rb.x1 .full chunk ∗
            ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) } := by
  refine read_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, _, _, _, _, _, _, _, hmax, _⟩
    exact ofNat_lt_syscallErrThreshold (by simp only [List.length_take]; omega)
  · intro pc rb rSvc hAlign ⟨hfd, hfd3, hfdlt, hkind, hread, hino, hcontent, hlfs, hmax, hzero⟩
        hx8 hx0 hx1 hx2
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, truncate32_signExtend64, hfd]
    have hstep := Reaches.step_sys_read_file_uninit (onExit := onExit) (pc := pc) (rb := rSvc)
      (fd := fd) (dqFs := dqFs) (desc := desc) (tree := tree) (inode := inode) (content := content)
      hAlign hx8 hfd' hfd3 hfdlt hkind hread hino hcontent (by rw [hx2]; exact hlfs)
      (by rw [hx2]; exact hmax) (by rw [hx1, hx2]; exact hzero)
    rw [← hx1, ← hx2]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-- `read` on an open readable `.localFile` descriptor (`3 ≤ fd`) into an initialized buffer. -/
theorem read_file_ptsTo_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dqFs : Dfrac) (desc : FdEntry)
    (tree : FsTree) (inode : FsInode) (content oldBuf : List (BitVec 8))
    (hpl : ReadPlacement pl) :
    AbiCallOk onExit (pl.symAddr "read") (readCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
            desc.kind = .localFile ∧ desc.accMode.canRead = true ∧
            tree.inodes desc.ino = some inode ∧
            inode.content = .file content ∧
            oldBuf.length = rb.x2.toNat ∧
            desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧
            (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (fdOwn fd .full desc ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x1 .full oldBuf)
        post := fun rb rb' =>
          let chunk := (content.drop desc.offset).take rb.x2.toNat
          ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
          (fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
            fsTreeOwn dqFs tree ∗
            ptsTo rb.x1 .full chunk ∗
            ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) } := by
  refine read_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, _, _, _, _, _, _, _, _, hmax, _⟩
    exact ofNat_lt_syscallErrThreshold (by simp only [List.length_take]; omega)
  · intro pc rb rSvc hAlign ⟨hfd, hfd3, hfdlt, hkind, hread, hino, hcontent, hlen, hlfs, hmax, hzero⟩
        hx8 hx0 hx1 hx2
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, truncate32_signExtend64, hfd]
    have hstep := Reaches.step_sys_read_file (onExit := onExit) (pc := pc) (rb := rSvc)
      (fd := fd) (dqFs := dqFs) (desc := desc) (tree := tree) (inode := inode) (content := content)
      (oldBuf := oldBuf) hAlign hx8 hfd' hfd3 hfdlt hkind hread hino hcontent
      (by rw [hx2]; exact hlen) (by rw [hx2]; exact hlfs) (by rw [hx2]; exact hmax)
      (by rw [hx1, hx2]; exact hzero)
    rw [← hx1, ← hx2]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-! ## 2. `write` -/

/-- Loaded code atoms for `write`, `__syscall_cp` / `__syscall_cp_c`, and `__syscall_ret`. -/
@[expose] def writeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded writeAtom pl ∗
  syscallCpCtx pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentWriteCtx (pl : LinkPlacement) : SepPersistent (writeCtx pl) := by
  unfold writeCtx; infer_instance

/-- Placement hypotheses for `write`. -/
@[expose] def WritePlacement (pl : LinkPlacement) : Prop :=
  SyscallCpPlacement pl ∧
  pl.symAddr "write" = pl.atomAddr writeAtom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.veneerAt writeAtom.id 0x28 = none ∧
  pl.veneerAt writeAtom.id 0x30 = none

end -- public section

private theorem write_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (rb0 : MachineRegs) (P0 : SepProp) (retVal0 : BitVec 64) (Q0 : SepProp)
    [SepNoTpidr P0] [SepNoTpidr Q0]
    (hpl : WritePlacement pl)
    (hret_ok : retVal0 < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs), pc.toNat % 4 = 0 →
      rSvc.x8 = SYS_WRITE → rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb0.x1 → rSvc.x2 = rb0.x2 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P0))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rSvc with x0 := retVal0 } ∗ Q0)) :
    AbiCallOk onExit (pl.atomAddr writeAtom.id) (writeCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2⌝ ∗ P0
        post := fun _ rb' => ⌜rb'.x0 = retVal0⌝ ∗ Q0 } := by
  rcases hpl with ⟨hCpPl, _, hsym_ret, hven28, hven30⟩
  let ctx := writeCtx pl
  have hCode : ctx ⊢ CodeAtomLoaded writeAtom pl := sepConj_elim_left _ _
  have hCtxCp : ctx ⊢ syscallCpCtx pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hCtxRet : ctx ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  have hVen : ctx ⊢ AtomVeneersLoaded writeAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _; simp only [writeAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact hven28; exact hven30
  have hCp := sccp_rw_sym_ok hCtxCp hCpPl SYS_WRITE ((rb0.x0.truncate 32).signExtend 64)
    rb0.x1 rb0.x2 retVal0 P0 Q0 hsvc
  have hRet := AbiCallOk.mono_ctx hCtxRet (syscall_ret_sym_fast_ok (onExit := onExit) hsym_ret)
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__syscall_cp"
    | 1 => pl.symAddr "__syscall_ret"
    | _ => pl.atomAddr writeAtom.id
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => 32
    | _ => 32
  let sccpV4 := mkV4GprSpec 1 7 1
    (sccpRwPreFn SYS_WRITE ((rb0.x0.truncate 32).signExtend 64) rb0.x1 rb0.x2 P0)
    (sccpRwPostFn retVal0 Q0)
  let retV4 := mkV4GprSpec 2 1 1 syscallRetOkPreFn syscallRetOkPostFn
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr write_ccTable).withCall 0 1 sccpV4).withCall 1 2 retV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty symAddr write_ccTable stackOf)
        rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hCp)
      rfl (Nat.le_refl 32) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRet
  let P : MidProg := MidProg.add MidProg.empty 2 { fn := write_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    refine write_lowerSound onExit pl ctx envCtx hCode hVen ?_
    intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [write_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp") (V4CallSpec.toCallSpec sig spec) at hFn
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
    · have hFn := hEnv 1 2 calleeCc sig spec hLk hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret") (V4CallSpec.toCallSpec sig spec) at hFn
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl 32) (rwFixedPreFn rb0 P0) (rwFixedPostFn retVal0 Q0)
    (fun _ => by dsimp only [aapcs64GprVals, rwFixedPreFn]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, rwFixedPostFn]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  rcases hx0 with rfl; rcases hx1 with rfl; rcases hx2 with rfl
  prog_inline; intro ab _; prog_steps
  refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext)
    (preFn := sccpRwPreFn SYS_WRITE ((rb0.x0.truncate 32).signExtend 64) rb0.x1 rb0.x2 P0)
    (postFn := sccpRwPostFn retVal0 Q0)
    (xs := [SYS_WRITE, (rb0.x0.truncate 32).signExtend 64, rb0.x1, rb0.x2, 0#64, 0#64, 0#64]) (F := emp)
    (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
    (by simp [envGetList, envGet, SYS_WRITE, sxtw_shl_ashr_eq_signExtend]) rfl ?_ ?_
  · refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (Entails.refl _))
  · intro r0; refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr0 => ?_)
    rcases hr0 with rfl; prog_steps
    refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
      (preFn := syscallRetOkPreFn) (postFn := syscallRetOkPostFn) (xs := [r0]) (F := Q0) (by decide)
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
      (pure_sepConj_intro_left hret_ok (Entails.refl _)) ?_
    intro r1; refine pure_sepConj_elim_left fun hr1 => ?_; rcases hr1 with rfl
    dsimp only [matchGprList, rwFixedPostFn]; exact pure_sepConj_intro_left rfl (Entails.refl _)

public section

/-- Placement-generic ProofLib V5 (`MidProg`) combinator for `write` over any non-error `SYS_write`
    transition. -/
theorem write_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {φ : MachineRegs → Prop} {P : MachineRegs → SepProp}
    {retVal : MachineRegs → BitVec 64} {Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : WritePlacement pl)
    (hret_ok : ∀ rb, φ rb → retVal rb < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs), pc.toNat % 4 = 0 → φ rb →
      rSvc.x8 = SYS_WRITE → rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb.x1 → rSvc.x2 = rb.x2 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rSvc with x0 := retVal rb } ∗ Q rb)) :
    AbiCallOk onExit (pl.symAddr "write") (writeCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜φ rb⌝ ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = retVal rb⌝ ∗ Q rb } := by
  rw [hpl.2.1, AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  refine Reaches.mono_pre
    (by sep_perm :
      (writeCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ (⌜φ rb0⌝ ∗ P rb0)) ⊢
      (⌜φ rb0⌝ ∗ (writeCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ P rb0)))
    (Reaches.pure_left fun hphi => ?_)
  have hFix := write_fixed_ok pl rb0 (P rb0) (retVal rb0) (Q rb0) hpl (hret_ok rb0 hphi)
    (fun pc rSvc hAlign hx8 hx0 hx1 hx2 => hsvc pc rb0 rSvc hAlign hphi hx8 hx0 hx1 hx2)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (Entails.refl _))))

/-- `write` on open `stdout` (`W0 = 1`) in interactive channel mode. -/
theorem write_stdout_channel_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (dq : Dfrac) (pos : Nat) (bs avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : WritePlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "write") (writeCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 1#32 ∧ rb.x2.toNat = bs.length ∧ bs.length ≤ MAX_RW_COUNT ∧
            (closed &&& 2#3) = 0#3 ∧ (bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (ptsTo rb.x1 dq bs ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x2⌝ ∗
          (ptsTo rb.x1 dq bs ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
            channelTrace (evs ++ bs.map .stdoutByte)) } := by
  refine write_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, hlen, hmax, _, _⟩
    exact bv64_lt_syscallErrThreshold_of_toNat_le (hlen ▸ hmax)
  · intro pc rb rSvc hAlign ⟨hfd, hlen, hmax, hopen, hzero⟩ hx8 hx0 hx1 hx2
    have hfd' : rSvc.x0.truncate 32 = 1#32 := by rw [hx0, truncate32_signExtend64, hfd]
    have hstep := Reaches.step_sys_write_stdout_channel (onExit := onExit) (pc := pc) (rb := rSvc)
      (dq := dq) (pos := pos) (bs := bs) (avail := avail) (queue := queue)
      (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes) hAlign hx8 hfd' (by rw [hx2]; exact hlen) hmax hopen
      (by rw [hx1]; exact hzero)
    rw [← hx1, ← hx2]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-- `write` on open `stderr` (`W0 = 2`) in interactive channel mode. -/
theorem write_stderr_channel_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (dq : Dfrac) (pos : Nat) (bs avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : WritePlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "write") (writeCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 2#32 ∧ rb.x2.toNat = bs.length ∧ bs.length ≤ MAX_RW_COUNT ∧
            (closed &&& 4#3) = 0#3 ∧ (bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (ptsTo rb.x1 dq bs ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x2⌝ ∗
          (ptsTo rb.x1 dq bs ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
            channelTrace (evs ++ bs.map .stderrByte)) } := by
  refine write_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, hlen, hmax, _, _⟩
    exact bv64_lt_syscallErrThreshold_of_toNat_le (hlen ▸ hmax)
  · intro pc rb rSvc hAlign ⟨hfd, hlen, hmax, hopen, hzero⟩ hx8 hx0 hx1 hx2
    have hfd' : rSvc.x0.truncate 32 = 2#32 := by rw [hx0, truncate32_signExtend64, hfd]
    have hstep := Reaches.step_sys_write_stderr_channel (onExit := onExit) (pc := pc) (rb := rSvc)
      (dq := dq) (pos := pos) (bs := bs) (avail := avail) (queue := queue)
      (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes) hAlign hx8 hfd' (by rw [hx2]; exact hlen) hmax hopen
      (by rw [hx1]; exact hzero)
    rw [← hx1, ← hx2]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-- `write` on an open writable non-append `.localFile` descriptor (`3 ≤ fd`). -/
theorem write_file_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dqBuf : Dfrac) (desc : FdEntry)
    (tree : FsTree) (inode : FsInode) (content writeBytes : List (BitVec 8))
    (hpl : WritePlacement pl) :
    AbiCallOk onExit (pl.symAddr "write") (writeCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
            desc.kind = .localFile ∧ desc.accMode.canWrite = true ∧ desc.append = false ∧
            tree.inodes desc.ino = some inode ∧
            inode.content = .file content ∧
            (∀ p, tree.pathOf desc.ino = some p → p.isEmpty = false ∧ tree.lookupName p = some desc.ino) ∧
            writeBytes.length = rb.x2.toNat ∧
            desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE ∧
            writeBytes.length ≤ MAX_RW_COUNT ∧
            (writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (fdOwn fd .full desc ∗ fsTreeOwn .full tree ∗ ptsTo rb.x1 dqBuf writeBytes)
        post := fun rb rb' =>
          let newContent := spliceFileWrite content desc.offset writeBytes
          let tree' := tree.setInode desc.ino (some { inode with content := .file newContent })
          ⌜rb'.x0 = rb.x2⌝ ∗
          (fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
            fsTreeOwn .full tree' ∗
            ptsTo rb.x1 dqBuf writeBytes) } := by
  refine write_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, _, _, _, _, _, _, _, _, hlen, _, hmax, _⟩
    exact bv64_lt_syscallErrThreshold_of_toNat_le (hlen ▸ hmax)
  · intro pc rb rSvc hAlign ⟨hfd, hfd3, hfdlt, hkind, hwrite, happend, hino, hcontent, hpath,
        hlen, hsafe, hmax, hzero⟩ hx8 hx0 hx1 hx2
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, truncate32_signExtend64, hfd]
    have hstep := Reaches.step_sys_write_file (onExit := onExit) (pc := pc) (rb := rSvc)
      (fd := fd) (dqBuf := dqBuf) (desc := desc) (tree := tree) (inode := inode)
      (content := content) (writeBytes := writeBytes)
      hAlign hx8 hfd' hfd3 hfdlt hkind hwrite happend hino hcontent hpath
      (by rw [hx2]; exact hlen) hsafe hmax (by rw [hx1]; exact hzero)
    rw [← hx1, ← hx2]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-! ## 3. `readv` -/

/-- Loaded code atoms for `readv`, `__syscall_cp` / `__syscall_cp_c`, and `__syscall_ret`. -/
@[expose] def readvCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded readvAtom pl ∗
  syscallCpCtx pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentReadvCtx (pl : LinkPlacement) : SepPersistent (readvCtx pl) := by
  unfold readvCtx; infer_instance

/-- Placement hypotheses for `readv`. -/
@[expose] def ReadvPlacement (pl : LinkPlacement) : Prop :=
  SyscallCpPlacement pl ∧
  pl.symAddr "readv" = pl.atomAddr readvAtom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.veneerAt readvAtom.id 0x24 = none ∧
  pl.veneerAt readvAtom.id 0x2c = none

end -- public section

private theorem readv_fixed_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (rb0 : MachineRegs) (P0 : SepProp) (retVal0 : BitVec 64) (Q0 : SepProp)
    [SepNoTpidr P0] [SepNoTpidr Q0]
    (hpl : ReadvPlacement pl)
    (hret_ok : retVal0 < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rSvc : MachineRegs), pc.toNat % 4 = 0 →
      rSvc.x8 = SYS_READV → rSvc.x0 = (rb0.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb0.x1 → rSvc.x2 = (rb0.x2.truncate 32).signExtend 64 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P0))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rSvc with x0 := retVal0 } ∗ Q0)) :
    AbiCallOk onExit (pl.atomAddr readvAtom.id) (readvCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜rb.x0 = rb0.x0 ∧ rb.x1 = rb0.x1 ∧ rb.x2 = rb0.x2⌝ ∗ P0
        post := fun _ rb' => ⌜rb'.x0 = retVal0⌝ ∗ Q0 } := by
  rcases hpl with ⟨hCpPl, _, hsym_ret, hven24, hven2c⟩
  let ctx := readvCtx pl
  have hCode : ctx ⊢ CodeAtomLoaded readvAtom pl := sepConj_elim_left _ _
  have hCtxCp : ctx ⊢ syscallCpCtx pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hCtxRet : ctx ⊢ CodeAtomLoaded syscall_retAtom pl :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  have hVen : ctx ⊢ AtomVeneersLoaded readvAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _; simp only [readvAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl; exact hven24; exact hven2c
  have hCp := sccp_rw_sym_ok hCtxCp hCpPl SYS_READV ((rb0.x0.truncate 32).signExtend 64)
    rb0.x1 ((rb0.x2.truncate 32).signExtend 64) retVal0 P0 Q0 hsvc
  have hRet := AbiCallOk.mono_ctx hCtxRet (syscall_ret_sym_fast_ok (onExit := onExit) hsym_ret)
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "__syscall_cp"
    | 1 => pl.symAddr "__syscall_ret"
    | _ => pl.atomAddr readvAtom.id
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => 32
    | _ => 32
  let sccpV4 := mkV4GprSpec 1 7 1
    (sccpRwPreFn SYS_READV ((rb0.x0.truncate 32).signExtend 64) rb0.x1
      ((rb0.x2.truncate 32).signExtend 64) P0)
    (sccpRwPostFn retVal0 Q0)
  let retV4 := mkV4GprSpec 2 1 1 syscallRetOkPreFn syscallRetOkPostFn
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr readv_ccTable).withCall 0 1 sccpV4).withCall 1 2 retV4
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty symAddr readv_ccTable stackOf)
        rfl (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hCp)
      rfl (Nat.le_refl 32) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hRet
  let P : MidProg := MidProg.add MidProg.empty 2 { fn := readv_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinked_single hExt rfl fun envCtx _ _ _ hEnv => ?_
    refine readv_lowerSound onExit pl ctx envCtx hCode hVen ?_
    intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [readv_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · have hFn := hEnv 0 1 calleeCc sig spec hLk hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_cp") (V4CallSpec.toCallSpec sig spec) at hFn
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
    · have hFn := hEnv 1 2 calleeCc sig spec hLk hSig hCall
      change ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret") (V4CallSpec.toCallSpec sig spec) at hFn
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hFn⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl 32) (rwFixedPreFn rb0 P0) (rwFixedPostFn retVal0 Q0)
    (fun _ => by dsimp only [aapcs64GprVals, rwFixedPreFn]; exact Entails.refl _)
    (fun _ _ => by dsimp only [aapcs64GprVals, rwFixedPostFn]; exact Entails.refl _) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hLen
  refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  rcases hx0 with rfl; rcases hx1 with rfl; rcases hx2 with rfl
  prog_inline; intro ab _; prog_steps
  refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext)
    (preFn := sccpRwPreFn SYS_READV ((rb0.x0.truncate 32).signExtend 64) rb0.x1
      ((rb0.x2.truncate 32).signExtend 64) P0)
    (postFn := sccpRwPostFn retVal0 Q0)
    (xs := [SYS_READV, (rb0.x0.truncate 32).signExtend 64, rb0.x1,
      (rb0.x2.truncate 32).signExtend 64, 0#64, 0#64, 0#64]) (F := emp)
    (by decide)
    (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
    (by simp [envGetList, envGet, SYS_READV, sxtw_shl_ashr_eq_signExtend]) rfl ?_ ?_
  · refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (Entails.refl _))
  · intro r0; refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr0 => ?_)
    rcases hr0 with rfl; prog_steps
    refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext)
      (preFn := syscallRetOkPreFn) (postFn := syscallRetOkPostFn) (xs := [r0]) (F := Q0) (by decide)
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
      (pure_sepConj_intro_left hret_ok (Entails.refl _)) ?_
    intro r1; refine pure_sepConj_elim_left fun hr1 => ?_; rcases hr1 with rfl
    dsimp only [matchGprList, rwFixedPostFn]; exact pure_sepConj_intro_left rfl (Entails.refl _)

public section

/-- Placement-generic ProofLib V5 (`MidProg`) combinator for `readv` over any non-error `SYS_readv`
    transition. -/
theorem readv_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {φ : MachineRegs → Prop} {P : MachineRegs → SepProp}
    {retVal : MachineRegs → BitVec 64} {Q : MachineRegs → SepProp}
    [∀ rb, SepNoTpidr (P rb)] [∀ rb, SepNoTpidr (Q rb)]
    (hpl : ReadvPlacement pl)
    (hret_ok : ∀ rb, φ rb → retVal rb < syscallErrThreshold)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs), pc.toNat % 4 = 0 → φ rb →
      rSvc.x8 = SYS_READV → rSvc.x0 = (rb.x0.truncate 32).signExtend 64 →
      rSvc.x1 = rb.x1 → rSvc.x2 = (rb.x2.truncate 32).signExtend 64 →
      Reaches onExit pc (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rSvc with x0 := retVal rb } ∗ Q rb)) :
    AbiCallOk onExit (pl.symAddr "readv") (readvCtx pl)
      { stackNeed := 32
        pre := fun rb => ⌜φ rb⌝ ∗ P rb
        post := fun rb rb' => ⌜rb'.x0 = retVal rb⌝ ∗ Q rb } := by
  rw [hpl.2.1, AbiCallOk.def_iff]
  intro rb0 cap hsp hcap
  refine Reaches.mono_pre
    (by sep_perm :
      (readvCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ (⌜φ rb0⌝ ∗ P rb0)) ⊢
      (⌜φ rb0⌝ ∗ (readvCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ P rb0)))
    (Reaches.pure_left fun hphi => ?_)
  have hFix := readv_fixed_ok pl rb0 (P rb0) (retVal rb0) (Q rb0) hpl (hret_ok rb0 hphi)
    (fun pc rSvc hAlign hx8 hx0 hx1 hx2 => hsvc pc rb0 rSvc hAlign hphi hx8 hx0 hx1 hx2)
  rw [AbiCallOk.def_iff] at hFix
  refine Reaches.mono_pre ?_ (hFix rb0 cap hsp hcap)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (Entails.refl _))))

/-- Two-segment `readv` on open interactive `stdin` (`W0 = 0`). -/
theorem readv2_stdin_interactive_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (dqIov : Dfrac) (b0 b1 : BitVec 64) (l0 l1 pos : Nat)
    (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : ReadvPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "readv") (readvCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3 ∧
            (rb.x2.truncate 32).toNat = 2 ∧ rb.x1.toNat + 32 ≤ USER_VA_LIMIT ∧
            l0 + l1 ≤ MAX_RW_COUNT ∧
            (l0 = 0 → b0.toNat ≤ USER_VA_LIMIT) ∧ (l1 = 0 → b1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
            ptsToUninit b0 l0 ∗ ptsToUninit b1 l1 ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          let res := interactiveReadv2Step avail queue l0 l1
          let c0 := res.1
          let c1 := res.2.1
          ⌜rb'.x0 = BitVec.ofNat 64 (c0.length + c1.length)⌝ ∗
          (ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
            ptsTo b0 .full c0 ∗ ptsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) ∗
            ptsTo b1 .full c1 ∗ ptsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) ∗
            stdinInteractive (pos + c0.length + c1.length) res.2.2.1 res.2.2.2 kIn kOut kErr closed allBytes ∗
            channelTrace (evs ++ (c0 ++ c1).map .stdinByte)) } := by
  refine readv_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, _, _, _, htotal, _, _⟩
    exact ofNat_lt_syscallErrThreshold (Nat.le_trans (interactiveReadv2Step_len_le avail queue l0 l1) htotal)
  · intro pc rb rSvc hAlign ⟨hfd, hopen, hvlen, hvec_va, htotal, hz0, hz1⟩ hx8 hx0 hx1 hx2
    have hfd' : rSvc.x0.truncate 32 = 0#32 := by rw [hx0, truncate32_signExtend64, hfd]
    have hvlen' : (rSvc.x2.truncate 32).toNat = 2 := by rw [hx2, truncate32_signExtend64, hvlen]
    have hstep := Reaches.step_sys_readv2_stdin_interactive (onExit := onExit) (pc := pc)
      (rb := rSvc) (dqIov := dqIov) (b0 := b0) (b1 := b1) (l0 := l0) (l1 := l1)
      (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
      (closed := closed) (evs := evs) (allBytes := allBytes)
      hAlign hx8 hfd' hopen hvlen' (by rw [hx1]; exact hvec_va) htotal hz0 hz1
    rw [← hx1]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-- Two-segment `readv` on a dup'd `.stdio` `stdin` descriptor (`fd < 2^31`) in interactive mode. -/
theorem readv2_stdio_dup_interactive_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (dqIov : Dfrac) (b0 b1 : BitVec 64) (l0 l1 pos : Nat)
    (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : ReadvPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "readv") (readvCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
            desc.kind = .stdio ∧ desc.accMode.canRead = true ∧ desc.offset ≤ allBytes.elim pos List.length ∧
            (rb.x2.truncate 32).toNat = 2 ∧ rb.x1.toNat + 32 ≤ USER_VA_LIMIT ∧
            l0 + l1 ≤ MAX_RW_COUNT ∧
            (l0 = 0 → b0.toNat ≤ USER_VA_LIMIT) ∧ (l1 = 0 → b1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
            ptsToUninit b0 l0 ∗ ptsToUninit b1 l1 ∗ fdOwn fd .full desc ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs)
        post := fun rb rb' =>
          let res := interactiveReadv2Step avail queue l0 l1
          let c0 := res.1
          let c1 := res.2.1
          let newOff := if decide (l0 + l1 = 0) || ((avail.isEmpty && decide (l0 > 0)) && queue.isEmpty)
                        then desc.offset else pos + c0.length + c1.length
          ⌜rb'.x0 = BitVec.ofNat 64 (c0.length + c1.length)⌝ ∗
          (ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
            ptsTo b0 .full c0 ∗ ptsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) ∗
            ptsTo b1 .full c1 ∗ ptsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) ∗
            fdOwn fd .full { desc with offset := newOff } ∗
            stdinInteractive (pos + c0.length + c1.length) res.2.2.1 res.2.2.2 kIn kOut kErr closed allBytes ∗
            channelTrace (evs ++ (c0 ++ c1).map .stdinByte)) } := by
  refine readv_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, _, _, _, _, _, _, htotal, _, _⟩
    exact ofNat_lt_syscallErrThreshold (Nat.le_trans (interactiveReadv2Step_len_le avail queue l0 l1) htotal)
  · intro pc rb rSvc hAlign ⟨hfd, hfd_lt, hkind, hread, _, hvlen, hvec_va, htotal, hz0, hz1⟩
        hx8 hx0 hx1 hx2
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, truncate32_signExtend64, hfd]
    have hvlen' : (rSvc.x2.truncate 32).toNat = 2 := by rw [hx2, truncate32_signExtend64, hvlen]
    have hstep := Reaches.step_sys_readv2_stdio_dup_interactive (onExit := onExit) (pc := pc)
      (rb := rSvc) (fd := fd) (desc := desc) (dqIov := dqIov) (b0 := b0) (b1 := b1)
      (l0 := l0) (l1 := l1) (pos := pos) (avail := avail) (queue := queue)
      (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes) hAlign hx8 hfd' hfd_lt hkind hread hvlen'
      (by rw [hx1]; exact hvec_va) htotal hz0 hz1
    rw [← hx1]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

/-- Two-segment `readv` on an open readable `.localFile` descriptor (`3 ≤ fd`). -/
theorem readv2_file_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dqFs dqIov : Dfrac) (desc : FdEntry)
    (tree : FsTree) (inode : FsInode) (content : List (BitVec 8))
    (b0 b1 : BitVec 64) (l0 l1 : Nat)
    (hpl : ReadvPlacement pl) :
    AbiCallOk onExit (pl.symAddr "readv") (readvCtx pl)
      { stackNeed := 32
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
            desc.kind = .localFile ∧ desc.accMode.canRead = true ∧
            tree.inodes desc.ino = some inode ∧
            inode.content = .file content ∧
            (rb.x2.truncate 32).toNat = 2 ∧ rb.x1.toNat + 32 ≤ USER_VA_LIMIT ∧
            l0 + l1 ≤ MAX_RW_COUNT ∧ desc.offset + (l0 + l1) ≤ MAX_LFS_FILESIZE ∧
            (l0 = 0 → b0.toNat ≤ USER_VA_LIMIT) ∧ (l1 = 0 → b1.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
            ptsToUninit b0 l0 ∗ ptsToUninit b1 l1 ∗ fdOwn fd .full desc ∗ fsTreeOwn dqFs tree)
        post := fun rb rb' =>
          let c0 := (content.drop desc.offset).take l0
          let c1 := (content.drop (desc.offset + c0.length)).take l1
          ⌜rb'.x0 = BitVec.ofNat 64 (c0.length + c1.length)⌝ ∗
          (ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
            ptsTo b0 .full c0 ∗ ptsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) ∗
            ptsTo b1 .full c1 ∗ ptsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) ∗
            fdOwn fd .full { desc with offset := desc.offset + c0.length + c1.length } ∗
            fsTreeOwn dqFs tree) } := by
  refine readv_generic_sym_ok hpl ?_ ?_
  · intro rb ⟨_, _, _, _, _, _, _, _, _, htotal, _, _, _⟩
    exact ofNat_lt_syscallErrThreshold (by simp only [List.length_take]; omega)
  · intro pc rb rSvc hAlign ⟨hfd, hfd3, hfdlt, hkind, hread, hino, hcontent, hvlen, hvec_va,
        htotal, hlfs, hz0, hz1⟩ hx8 hx0 hx1 hx2
    have hfd' : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by rw [hx0, truncate32_signExtend64, hfd]
    have hvlen' : (rSvc.x2.truncate 32).toNat = 2 := by rw [hx2, truncate32_signExtend64, hvlen]
    have hstep := Reaches.step_sys_readv2_file (onExit := onExit) (pc := pc) (rb := rSvc)
      (fd := fd) (dqFs := dqFs) (dqIov := dqIov) (desc := desc) (tree := tree) (inode := inode)
      (content := content) (b0 := b0) (b1 := b1) (l0 := l0) (l1 := l1)
      hAlign hx8 hfd' hfd3 hfdlt hkind hread hino hcontent hvlen'
      (by rw [hx1]; exact hvec_va) htotal hlfs hz0 hz1
    rw [← hx1]
    exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hstep

end -- public section

end VerifiedLibraries.MuslRust.Interactive
