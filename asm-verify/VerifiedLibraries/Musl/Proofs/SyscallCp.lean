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
import VerifiedLibraries.Musl.Proofs.V5Helpers
import VerifiedLibraries.Musl.Generated.SyscallCpCV4
import VerifiedLibraries.Musl.Generated.SyscallCpV4

/-!
# Musl `__syscall_cp` / `sccp` Proofs (`VerifiedLibraries.Musl.Proofs.SyscallCp`)

Verifies `syscall_cp_cAtom` (`sccp`) and the `.jump26` trampoline `syscall_cpAtom` (`__syscall_cp`)
for Linux `SYS_read` (`fd = 0`) and `SYS_write` (`fd = 1`) using out-of-source generated V4
certificates (`Generated/{SyscallCpCV4,SyscallCpV4}`) and ProofLib V5 Tier 0 `MidProg`
(`abiCallOk_of_wpProgCall_tpidr_eff`, `wpMidOps_syscall_read_stdin`,
`wpMidOps_syscall_write_stdout`, `prog_steps`, `prog_ext_call!`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.V5Helpers
open VerifiedLibraries.Musl.Generated.SyscallCpCV4
open VerifiedLibraries.Musl.Generated.SyscallCpV4

private def sccpReadV4Spec (ccId : CallConvId) (rem : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        ⌜x0 = 63#64 ∧ x1.truncate 32 = 0#32 ∧ (x3 = 0#64 → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
        ptsToUninit x2 x3.toNat ∗
        stdinStream rem
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 _, .int .w64 x2, .int .w64 x3,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min x3.toNat MAX_RW_COUNT
            let chunk := rem.take n
            ⌜ret = BitVec.ofNat 64 chunk.length⌝ ∗
            ptsTo x2 .full chunk ∗
            ptsToUninit (x2 + BitVec.ofNat 64 chunk.length) (x3.toNat - chunk.length) ∗
            stdinStream (rem.drop n)
        | _ => ⌜False⌝
    | _ => ⌜False⌝

private def sccpWriteV4Spec (ccId : CallConvId) (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        ⌜x0 = 64#64 ∧ x1.truncate 32 = 1#32 ∧ x3.toNat = bs.length ∧
          (bs = [] → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
        ptsTo x2 dq bs ∗
        stdoutStream outBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 _, .int .w64 x2, .int .w64 _,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min bs.length MAX_RW_COUNT
            ⌜ret = BitVec.ofNat 64 n⌝ ∗
            ptsTo x2 dq bs ∗
            stdoutStream (outBytes ++ bs.take n)
        | _ => ⌜False⌝
    | _ => ⌜False⌝

private instance sepNoTpidr_sccpReadV4Spec_pre (ccId : CallConvId) (rem : List (BitVec 8))
    (args : List Val) :
    SepNoTpidr ((sccpReadV4Spec ccId rem).pre args) := by
  dsimp only [sccpReadV4Spec]; split <;> infer_instance

private instance sepNoTpidr_sccpReadV4Spec_post (ccId : CallConvId) (rem : List (BitVec 8))
    (args rets : List Val) :
    SepNoTpidr ((sccpReadV4Spec ccId rem).post args rets) := by
  dsimp only [sccpReadV4Spec]
  split
  · split <;> infer_instance
  · infer_instance

private instance sepNoTpidr_sccpWriteV4Spec_pre (ccId : CallConvId) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) (args : List Val) :
    SepNoTpidr ((sccpWriteV4Spec ccId dq bs outBytes).pre args) := by
  dsimp only [sccpWriteV4Spec]; split <;> infer_instance

private instance sepNoTpidr_sccpWriteV4Spec_post (ccId : CallConvId) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) (args rets : List Val) :
    SepNoTpidr ((sccpWriteV4Spec ccId dq bs outBytes).post args rets) := by
  dsimp only [sccpWriteV4Spec]
  split
  · split <;> infer_instance
  · infer_instance

private theorem syscallCpC_progLinked (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    let ctx := CodeAtomLoaded syscall_cp_cAtom pl
    let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr syscall_cp_cAtom.id
    let stackOf : SymId → Nat := fun _ => 0
    let ext : Arm64EnvCtx := Arm64EnvCtx.empty symAddr syscallCpC_ccTable
    let P : MidProg :=
      MidProg.add MidProg.empty 0 { fn := syscallCpC_l2, cc := 0, abPred := fun _ => True }
    Arm64ProgLinkedTpidr onExit ctx P ext stackOf .sysv := by
  intro ctx symAddr stackOf ext P
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_empty symAddr syscallCpC_ccTable stackOf
  exact (arm64ProgLinkedTpidr_empty hExt).add (sym := 0) rfl fun ctx' _ envCtx hSub _ _ _ _ =>
    arm64Tpidr_to_with (syscallCpC_lowerSound onExit pl ctx' envCtx hSub
      (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))

public section

/-! ## 1. `sccp` / `__syscall_cp` Specifications (`SYS_read` & `SYS_write`) -/

/-- Contract for `__syscall_cp(SYS_read, 0, buf, count, ...)` reading from `stdinStream rem` into
    `ptsToUninit buf count`, clamped to `MAX_RW_COUNT`. -/
@[expose] def sccpReadSpec (rem : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 63#64 ∧ rb.x1.truncate 32 = 0#32 ∧ (rb.x3 = 0#64 → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsToUninit rb.x2 rb.x3.toNat ∗
    stdinStream rem
  post := fun rb rb' =>
    let n := min rb.x3.toNat MAX_RW_COUNT
    let chunk := rem.take n
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    ptsTo rb.x2 .full chunk ∗
    ptsToUninit (rb.x2 + BitVec.ofNat 64 chunk.length) (rb.x3.toNat - chunk.length) ∗
    stdinStream (rem.drop n)

#derive_abi_frames sccpReadSpec

/-- Contract for `__syscall_cp(SYS_write, 1, buf, count, ...)` writing `ptsTo buf dq bs`
    (`count = bs.length`) to `stdoutStream outBytes`, clamped to `MAX_RW_COUNT`. -/
@[expose] def sccpWriteSpec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3.toNat = bs.length ∧
      (bs = [] → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stdoutStream outBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stdoutStream (outBytes ++ bs.take n)

#derive_abi_frames sccpWriteSpec

/-! ## 2. `syscall_cp_cAtom` (`sccp`) Proofs via ProofLib V5 `MidProg` -/

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpReadSpec rem`. -/
theorem syscall_cp_c_read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpReadSpec rem) := by
  have hLinked := syscallCpC_progLinked onExit pl
  have hAbi := abiCallOk_of_wpProgCall_tpidr_eff (spec := sccpReadV4Spec 0 rem) hLinked
    (sym := 0) (ccId := 0) rfl rfl fun tp args => by
    dsimp only [sccpReadV4Spec]
    split
    · rename_i x0 x1 x2 x3 x4 x5 x6
      refine Entails.trans (by sep_perm :
        (effErased ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
          ⌜x0 = 63#64 ∧ x1.truncate 32 = 0#32 ∧ (x3 = 0#64 → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
          ptsToUninit x2 x3.toNat ∗ stdinStream rem) ⊢
        ⌜x0 = 63#64 ∧ x1.truncate 32 = 0#32 ∧ (x3 = 0#64 → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
        (effErased ∗ ptsToUninit x2 x3.toNat ∗ stdinStream rem ∗
          CodeAtomLoaded syscall_cp_cAtom pl)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hzero⟩ => ?_
      prog_inline; intro ab _; prog_steps
      refine wpMidOps_syscall_read_stdin
        (hNr := by simp [envGet, Val.as64, hx0]; rfl)
        (hFd := by simpa [envGet, Val.as64] using hx1)
        (hBuf := by simp [envGet, Val.as64])
        (hCnt := by simp [envGet, Val.as64])
        hzero ?_
      dsimp only [wpOps]
      prog_steps
      refine Entails.trans (Q := (effErased ∗ CodeAtomLoaded syscall_cp_cAtom pl) ∗
        (ptsTo x2 .full (rem.take (min x3.toNat MAX_RW_COUNT)) ∗
          ptsToUninit (x2 + BitVec.ofNat 64 (rem.take (min x3.toNat MAX_RW_COUNT)).length)
            (x3.toNat - (rem.take (min x3.toNat MAX_RW_COUNT)).length) ∗
          stdinStream (rem.drop (min x3.toNat MAX_RW_COUNT)))) (by sep_perm) ?_
      exact Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left rfl (Entails.refl _))
    · exact Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
  exact AbiCallOk.conseq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpReadSpec rem) := by
  rw [hsym]; exact syscall_cp_c_read_atom_ok onExit pl rem

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpWriteSpec dq bs outBytes`. -/
theorem syscall_cp_c_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteSpec dq bs outBytes) := by
  have hLinked := syscallCpC_progLinked onExit pl
  have hAbi := abiCallOk_of_wpProgCall_tpidr_eff (spec := sccpWriteV4Spec 0 dq bs outBytes) hLinked
    (sym := 0) (ccId := 0) rfl rfl fun tp args => by
    dsimp only [sccpWriteV4Spec]
    split
    · rename_i x0 x1 x2 x3 x4 x5 x6
      refine Entails.trans (by sep_perm :
        (effErased ∗ CodeAtomLoaded syscall_cp_cAtom pl ∗
          ⌜x0 = 64#64 ∧ x1.truncate 32 = 1#32 ∧ x3.toNat = bs.length ∧
            (bs = [] → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
          ptsTo x2 dq bs ∗ stdoutStream outBytes) ⊢
        ⌜x0 = 64#64 ∧ x1.truncate 32 = 1#32 ∧ x3.toNat = bs.length ∧
          (bs = [] → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
        (effErased ∗ ptsTo x2 dq bs ∗ stdoutStream outBytes ∗
          CodeAtomLoaded syscall_cp_cAtom pl)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hlen, hzero⟩ => ?_
      prog_inline; intro ab _; prog_steps
      refine wpMidOps_syscall_write_stdout
        (hNr := by simp [envGet, Val.as64, hx0]; rfl)
        (hFd := by simpa [envGet, Val.as64] using hx1)
        (hBuf := by simp [envGet, Val.as64])
        (hCnt := by simpa [envGet, Val.as64] using hlen)
        hzero ?_
      dsimp only [wpOps]
      prog_steps
      refine Entails.trans (Q := (effErased ∗ CodeAtomLoaded syscall_cp_cAtom pl) ∗
        (ptsTo x2 dq bs ∗ stdoutStream (outBytes ++ bs.take (min bs.length MAX_RW_COUNT))))
        (by sep_perm) ?_
      exact Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left rfl (Entails.refl _))
    · exact Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
  exact AbiCallOk.conseq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteSpec dq bs outBytes) := by
  rw [hsym]; exact syscall_cp_c_write_atom_ok onExit pl dq bs outBytes

/-! ## 3. `syscall_cpAtom` (`__syscall_cp` `.jump26` Trampoline) Proofs via ProofLib V5 `MidProg` -/

private theorem syscall_cp_trampoline_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAbiEq : V4CallSpec.toAbiSpec syscallCp_cc 0 v4Spec = spec)
    (hPreLen : ∀ args, args.length ≠ 7 → v4Spec.pre args ⊢ ⌜False⌝)
    (hCallee : AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) spec)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) spec := by
  let ctx := CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 0 then pl.symAddr "__syscall_cp_c" else pl.atomAddr syscall_cpAtom.id
  let stackOf : SymId → Nat := fun _ => 0
  let ext : Arm64EnvCtx := (Arm64EnvCtx.empty symAddr syscallCp_ccTable).withCall 0 1 v4Spec
  let P : MidProg :=
    MidProg.add MidProg.empty 1
      { fn := syscallCp_l2, cc := 0,
        abPred := FrameChunksAbLayout syscallCp_hints.frameSize syscallCp_hints.chunks }
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_cpAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [syscall_cpAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact hven)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall (arm64ExtSound_empty symAddr syscallCp_ccTable stackOf)
      (cc := syscallCp_cc) rfl rfl
      (fnSpecAt_of_abiCallOk_v5 (cc := syscallCp_cc) rfl rfl
        (by rw [← hAbiEq]; exact Nat.le_refl _)
        (fun _ => by rw [← hAbiEq]; exact Entails.refl _)
        (fun _ _ => by rw [← hAbiEq]; exact Entails.refl _)
        (hCallee.mono_ctx (sepConj_elim_right _ _)))
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (sym := 1) rfl fun envCtx _ _ _ hEnvCalls =>
      syscallCp_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
        (sepConj_elim_left _ _) hVen (fun _ _ => Nat.le_refl 0)
        (fun desc calleeCc sig s hMem hLu hSig hCall => by
          simp only [syscallCp_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          subst hMem
          exact ⟨hndef, by
            simp only [LinkPlacement.resolveTarget_sym_zero]
            exact hEnvCalls 0 1 calleeCc sig s hLu hSig hCall⟩)
  rw [← hAbiEq]
  refine abiCallOk_of_wpProgCall_ctx (tp := 0#64) hLinked (sym := 1) (ccId := 0) rfl rfl fun args => ?_
  by_cases hLen : args.length = 7
  · obtain ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩ :
        ∃ v0 v1 v2 v3 v4 v5 v6, args = [v0, v1, v2, v3, v4, v5, v6] := by
      rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩⟩
      all_goals simp at hLen
      exact ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩
    refine Entails.trans (sepConj_elim_right _ _) ?_
    prog_inline; intro ab _; prog_steps
    refine wpProgTerm_tailCall_ext_noFrame (A := arm64V4Arch) (spec := v4Spec) rfl
      (Or.inl ⟨rfl, rfl, rfl⟩ : ext.calls 0 1 v4Spec) ?_ ?_
    · exact Entails.refl _
    · intro _; exact Entails.refl _
  · exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (hPreLen args hLen) (pure_elim False.elim))

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpReadSpec rem`. -/
theorem syscall_cp_read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpReadSpec rem) :=
  syscall_cp_trampoline_ok (v4Spec := sccpReadV4Spec 1 rem) rfl
    (fun args hne => by
      dsimp only [sccpReadV4Spec]; split
      · exact absurd rfl hne
      · exact Entails.refl _)
    (syscall_cp_c_read_sym_ok (onExit := onExit) rem hsym_c) hndef hven

@[fn_spec "__syscall_cp"]
theorem syscall_cp_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpReadSpec rem) := by
  rw [hsym]; exact syscall_cp_read_atom_ok onExit pl rem hsym_c hndef hven

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpWriteSpec dq bs outBytes`. -/
theorem syscall_cp_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpWriteSpec dq bs outBytes) :=
  syscall_cp_trampoline_ok (v4Spec := sccpWriteV4Spec 1 dq bs outBytes) rfl
    (fun args hne => by
      dsimp only [sccpWriteV4Spec]; split
      · exact absurd rfl hne
      · exact Entails.refl _)
    (syscall_cp_c_write_sym_ok (onExit := onExit) dq bs outBytes hsym_c) hndef hven

@[fn_spec "__syscall_cp"]
theorem syscall_cp_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpWriteSpec dq bs outBytes) := by
  rw [hsym]; exact syscall_cp_write_atom_ok onExit pl dq bs outBytes hsym_c hndef hven

end

end VerifiedLibraries.Musl
