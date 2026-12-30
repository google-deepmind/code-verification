/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Read
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.SyscallCp
import VerifiedLibraries.Musl.Proofs.SyscallRet
import VerifiedLibraries.Musl.Proofs.V5Helpers
import VerifiedLibraries.Musl.Generated.WriteV4

/-!
# Musl `write` Proof & `MuslStdioIface` Packaging (`VerifiedLibraries.Musl.Proofs.Write`)

Verifies `writeAtom` (`write(1, buf, count)` on standard output) against
`muslStdoutWriteSpec dq bs outBytes` using the out-of-source generated `NoTpidr` V4 certificate
(`Generated/WriteV4`) and ProofLib V5 Tier 0 `MidProg` (`Arm64EnvCtx.withCall`, `Arm64ProgLinked`,
`prog_ext_call!`), composing `syscall_cp_write_sym_ok` (`bl __syscall_cp`) and
`syscall_ret_sym_fast_ok` (`b __syscall_ret` tail-call), and packages `read_sym_ok` and
`write_sym_ok` into `MuslStdioIface`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.V5Helpers
open VerifiedLibraries.Musl.Generated.WriteV4

private def writeV4Spec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 fd, .int .w64 buf, .int .w64 cnt] =>
        ⌜fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧ cnt < Pure.syscallErrThreshold ∧
          (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
        ptsTo buf dq bs ∗
        stdoutStream outBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 buf, .int .w64 _] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min bs.length MAX_RW_COUNT
            ⌜ret = BitVec.ofNat 64 n⌝ ∗
            ptsTo buf dq bs ∗
            stdoutStream (outBytes ++ bs.take n)
        | _ => ⌜False⌝
    | _ => ⌜False⌝

private def writeSccpV4Spec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 nr, .int .w64 fd, .int .w64 buf, .int .w64 cnt,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        ⌜nr = 64#64 ∧ fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧
          (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
        ptsTo buf dq bs ∗
        stdoutStream outBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 _, .int .w64 buf, .int .w64 _,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min bs.length MAX_RW_COUNT
            ⌜ret = BitVec.ofNat 64 n⌝ ∗
            ptsTo buf dq bs ∗
            stdoutStream (outBytes ++ bs.take n)
        | _ => ⌜False⌝
    | _ => ⌜False⌝

private def writeRetOkV4Spec : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    match args with
    | [.int .w64 r] => ⌜r < Pure.syscallErrThreshold⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 r], [.int .w64 ret] => ⌜ret = r⌝
    | _, _ => ⌜False⌝

private theorem truncate32_sxtw (fd : BitVec 64) :
    (BitVec.sshiftRight (fd <<< (32#64).toNat) (32#64).toNat).truncate 32 = fd.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  have h32 : (32#64).toNat = 32 := rfl
  rw [h32]
  have hLt : 32 + i < 64 := by omega
  have hNotGe : ¬ (64 ≤ i) := by omega
  have hNotLt : ¬ (32 + i < 32) := by omega
  simp [hLt, hNotGe, hNotLt]

private theorem clamped_len_lt_syscallErrThreshold {len : Nat} {cnt : BitVec 64}
    (hlen : cnt.toNat = len) (hcnt : cnt < Pure.syscallErrThreshold) :
    BitVec.ofNat 64 (min len MAX_RW_COUNT) < Pure.syscallErrThreshold := by
  rw [BitVec.lt_def] at hcnt ⊢
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := Pure.syscallErrThreshold.isLt; omega)]
  omega

public section

/-- `writeAtom` satisfies `muslStdoutWriteSpec dq bs outBytes`. -/
theorem write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr writeAtom.id)
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  let ctx :=
    CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
    CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  let symAddr : SymId → BitVec 64 := fun s =>
    if s = 0 then pl.symAddr "__syscall_cp"
    else if s = 1 then pl.symAddr "__syscall_ret"
    else pl.atomAddr writeAtom.id
  let stackOf : SymId → Nat := fun s => if s = 0 ∨ s = 1 then 0 else 16
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty symAddr write_ccTable).withCall 0 1 (writeSccpV4Spec dq bs outBytes)).withCall
      1 2 writeRetOkV4Spec
  let P : MidProg :=
    MidProg.add MidProg.empty 2
      { fn := write_l2, cc := 0,
        abPred := FrameChunksAbLayout write_hints.frameSize write_hints.chunks }
  have hVen : ctx ⊢ AtomVeneersLoaded writeAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [writeAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption)
  have hExt0 : Arm64ExtSound onExit ctx
      ((Arm64EnvCtx.empty symAddr write_ccTable).withCall 0 1 (writeSccpV4Spec dq bs outBytes))
      stackOf .sysv :=
    arm64ExtSound_withCall (arm64ExtSound_empty symAddr write_ccTable stackOf)
      (cc := aapcs64CallConv 7 1 0 0 false) rfl rfl
      (fnSpecAt_of_abiCallOk_v5 (cc := aapcs64CallConv 7 1 0 0 false) rfl rfl (Nat.le_refl 0)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        ((syscall_cp_write_sym_ok dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hven_cp_c).mono_ctx
          (Entails.trans (sepConj_elim_right _ _)
            (by rw [← sepConj_assoc]; exact sepConj_elim_left _ _))))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall hExt0 (cc := aapcs64CallConv 1 1 0 0 false) rfl rfl
      (fnSpecAt_of_abiCallOk_v5 (cc := aapcs64CallConv 1 1 0 0 false) rfl rfl (Nat.le_refl 0)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        ((syscall_ret_sym_fast_ok (onExit := onExit) hsym_ret).mono_ctx
          (Entails.trans (sepConj_elim_right _ _)
            (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))))
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    (arm64ProgLinked_empty hExt).add (sym := 2) rfl fun envCtx _ _ _ hEnvCalls =>
      write_lowerSoundWith onExit pl ctx envCtx 0 (fun _ => 0)
        (sepConj_elim_left _ _) hVen (fun _ _ => Nat.le_refl 0)
        (fun desc calleeCc sig s hMem hLu hSig hCall => by
          dsimp only [write_hints] at hMem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · exact ⟨rfl, by
              simp only [LinkPlacement.resolveTarget_sym_zero]
              exact hEnvCalls 0 1 calleeCc sig s hLu hSig hCall⟩
          · exact ⟨rfl, by
              simp only [LinkPlacement.resolveTarget_sym_zero]
              exact hEnvCalls 1 2 calleeCc sig s hLu hSig hCall⟩)
  have hAbi : AbiCallOk onExit (ext.symAddr 2) ctx
      (V4CallSpec.toAbiSpec write_cc 16 (writeV4Spec dq bs outBytes)) .sysv := by
    refine abiCallOk_of_wpProgCall_ctx (tp := 0#64) hLinked (sym := 2) (ccId := 0) rfl rfl fun args => ?_
    dsimp only [writeV4Spec]
    split
    · rename_i fd buf cnt
      refine Entails.trans (sepConj_elim_right _ _)
        (pure_sepConj_elim_left fun ⟨hfd, hlen, hcnt, hzero⟩ => ?_)
      prog_inline; intro ab _; prog_steps
      refine wpProgOps_call_ext (A := arm64V4Arch) (spec := writeSccpV4Spec dq bs outBytes) (F := emp)
        rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩) : ext.calls 0 1 (writeSccpV4Spec dq bs outBytes)) ?_ ?_
      · simp only [writeSccpV4Spec, envGetList, envGet, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.getD_cons_succ]
        change _ ⊢ _ ∗ emp; rw [sepConj_emp]
        exact pure_sepConj_intro_left ⟨trivial, (truncate32_sxtw fd).trans hfd, hlen, hzero⟩ (Entails.refl _)
      · intro rets
        simp only [writeSccpV4Spec, envGetList, envGet, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.getD_cons_succ]
        change _ ∗ emp ⊢ _; rw [sepConj_emp]
        split
        · rename_i ret
          refine pure_sepConj_elim_left fun hret => ?_
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          dsimp only [wpOps]
          refine wpProgTerm_tailCall_ext (A := arm64V4Arch) (spec := writeRetOkV4Spec)
            (F := ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take (min bs.length MAX_RW_COUNT)))
            rfl (Or.inl ⟨rfl, rfl, rfl⟩ : ext.calls 1 2 writeRetOkV4Spec) ?_ ?_
          · simp only [writeRetOkV4Spec, envGetList, envGet, List.map_cons, List.map_nil,
              List.getD_cons_zero]
            change _ ⊢ _ ∗ _
            exact pure_sepConj_intro_left
              (by rw [hret]; exact clamped_len_lt_syscallErrThreshold hlen hcnt)
              (Entails.refl _)
          · intro tailRets
            simp only [writeRetOkV4Spec, envGetList, envGet, List.map_cons, List.map_nil,
              List.getD_cons_zero]
            change _ ∗ _ ⊢ _
            split
            · rename_i r1 r2 hEq
              cases hEq
              refine pure_sepConj_elim_left fun hr => ?_
              exact pure_sepConj_intro_left (hr.trans hret) (Entails.refl _)
            · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
        · exact pure_elim False.elim
    · exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
  exact AbiCallOk.conseq (Nat.le_refl 16) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "write"]
theorem write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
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
    (hven_read_cp : pl.veneerAt readAtom.id 0x28 = none := by rfl)
    (hven_read_ret : pl.veneerAt readAtom.id 0x30 = none := by rfl)
    (hven_write_cp : pl.veneerAt writeAtom.id 0x28 = none := by rfl)
    (hven_write_ret : pl.veneerAt writeAtom.id 0x30 = none := by rfl) :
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

end

end VerifiedLibraries.Musl
