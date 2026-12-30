/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.TopX86

import ProofLib.X86.Process.StaticCarve
import CaseStudies.Ryu.Generated.RyuBinX86Placement
import CaseStudies.Ryu.Proofs.X86.Memmove
import CaseStudies.Ryu.Proofs.X86.WriteMantissaLong
import CaseStudies.Ryu.Proofs.X86.Format32
import CaseStudies.Ryu.Proofs.X86.Format64
import CaseStudies.Ryu.Proofs.X86.Main
import VerifiedLibraries.MuslX86

/-!
# Whole-Binary x86-64 Static ELF Linking (`CaseStudies.Ryu.Proofs.X86.Link`)

Bridges `ryuCliX86Bytes` (`CaseStudies/Ryu/Implementation/ryu_cli_x86_64.elf`) to `ryuBinX86Pl`
via `elab_x86_static_carve` and closes the trusted whole-binary contract `RyuCliStmtX86` using
`VerifiedLibraries.MuslX86.crt_elfRunsTo_of_carve_static_full` together with the x86-64
subroutine proofs (`memmove`, `write_mantissa_long`, `format32`, `ryu_format_f32`, `format64`,
`ryu_format_f64`, and `main`).
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.X86

open AsmCore.Process X86.Process ProofLib.X86.ABI VerifiedLibraries.MuslX86
open CaseStudies.Ryu CaseStudies.Ryu.X86
open scoped X86.SepNotation

elab_x86_static_carve ryuX86 from ryuCliX86Bytes using ryuBinX86StaticConfig

private theorem ryuX86_crtPlacement : MuslX86CrtPlacement ryuBinX86Pl := by
  constructor
  · constructor <;> decide
  all_goals decide

private theorem ryuX86_tlsPlacement : MuslX86TlsPlacement ryuBinX86Pl := {}

private theorem ryuX86_ioPlacement : MuslX86IoPlacement ryuBinX86Pl := by
  constructor <;> decide

private theorem ryuX86_memmoveGot :
    ryuX86LoadedCtx ⊢
      X86.ptsTo (ryuBinX86Pl.gotSlot (.sym "memmove" false)) .discarded
        (AsmCore.leBytes64 (ryuBinX86Pl.symAddr "memmove")) := by
  have hGot : ryuX86LoadedCtx ⊢ X86.ObjLink.GotSlotFrozen ryuBinX86Pl (.sym "memmove" false) :=
    ryuX86LoadedCtx_extract _
  have hBytes :
      AsmCore.Obj.bytesLE 8 (ryuBinX86Pl.targetBase (.sym "memmove" false)) =
        AsmCore.leBytes64 (ryuBinX86Pl.symAddr "memmove") := by
    decide
  change ryuX86LoadedCtx ⊢
    X86.ptsTo (ryuBinX86Pl.gotSlot (.sym "memmove" false)) .discarded
      (AsmCore.Obj.bytesLE 8 (ryuBinX86Pl.targetBase (.sym "memmove" false))) at hGot
  rwa [hBytes] at hGot

private theorem ryuX86_roStrs :
    ryuX86LoadedCtx ⊢ RyuRoStrsCtx ryuBinX86Pl := by
  unfold RyuRoStrsCtx
  exact ryuX86LoadedCtx_extract _

private theorem ryuX86_main_fnSpecAt
    (onExit : ProcessOutcome → Prop) (oom : X86.State → Prop)
    (inputs : ProcessInputs) :
    let cfg := pureMemCfg onExit oom (fun _ => False)
    let F := X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries
    FnSpecAt cfg (ryuBinX86Pl.symAddr "main") ryuX86LoadedCtx
      ((ryuCliMainFnSpec inputs.stdin []).withFrame F) := by
  intro cfg F
  have hMainAddr : ryuBinX86Pl.symAddr "main" = ryuBinX86Pl.atomAddr mainAtom.id := by
    decide
  have hF64Addr :
      ryuBinX86Pl.symAddr "ryu_format_f64" = ryuBinX86Pl.atomAddr ryu_format_f64Atom.id := by
    decide
  have hF32Addr :
      ryuBinX86Pl.symAddr "ryu_format_f32" = ryuBinX86Pl.atomAddr ryu_format_f32Atom.id := by
    decide
  have hFmt64Addr :
      ryuBinX86Pl.symAddr "_RNvNtCshBn3uuIH8zE_3ryu6pretty8format64" =
        ryuBinX86Pl.atomAddr rNvNtCshBn3uuIH8zE_3ryu6pretty8format64Atom.id := by
    decide
  have hFmt32Addr :
      ryuBinX86Pl.symAddr "_RNvNtCshBn3uuIH8zE_3ryu6pretty8format32" =
        ryuBinX86Pl.atomAddr rNvNtCshBn3uuIH8zE_3ryu6pretty8format32Atom.id := by
    decide
  have hMemmoveAddr :
      ryuBinX86Pl.symAddr "memmove" = ryuBinX86Pl.atomAddr memmoveAtom.id := by
    decide
  have hMemmove : ∀ buf bs dstOff srcOff,
      FnSpecAt cfg (ryuBinX86Pl.symAddr "memmove") ryuX86LoadedCtx
        (memmoveFnSpec buf bs dstOff srcOff none) := by
    intro buf bs dstOff srcOff
    rw [hMemmoveAddr]
    exact memmove_fnSpecAt buf bs dstOff srcOff (ryuX86LoadedCtx_extract _) (fun _ => rfl)
  have hWm : ∀ buf bs d off,
      FnSpecAt cfg
        (ryuBinX86Pl.atomAddr
          rNvNtNtCshBn3uuIH8zE_3ryu6pretty8mantissa19write_mantissa_longAtom.id)
        ryuX86LoadedCtx (writeMantissaLongFnSpec buf bs d off none) := by
    intro buf bs d off
    exact write_mantissa_long_fnSpecAt buf bs d off
      (ryuX86LoadedCtx_extract _) (ryuX86LoadedCtx_extract _) (fun _ => rfl)
  rw [hMainAddr]
  refine FnSpec.frame F ?_
  refine main_fnSpecAt inputs.stdin [] (ryuX86LoadedCtx_extract _) (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_
  · intro buf bufLen rem
    rw [ryuX86_ioPlacement.read_addr]
    exact FnSpecAt.mono_ctx (ryuX86LoadedCtx_extract _)
      (read_stdin_uninit_fnSpecAt ryuX86_ioPlacement buf bufLen rem)
  · intro buf q bufBs out'
    rw [ryuX86_ioPlacement.write_addr]
    exact FnSpecAt.mono_ctx (ryuX86LoadedCtx_extract _)
      (write_stdout_fnSpecAt ryuX86_ioPlacement buf q bufBs out')
  · intro x buf0
    rw [hF64Addr]
    refine ryu_format_f64_fnSpecAt x buf0 (ryuX86LoadedCtx_extract _) ryuX86_roStrs
      (fun _ => rfl) (by decide) ?_
    intro b0
    rw [hFmt64Addr]
    exact format64_fnSpecAt x b0 (ryuX86LoadedCtx_extract _) (ryuX86LoadedCtx_extract _)
      (ryuX86LoadedCtx_extract _) (ryuX86LoadedCtx_extract _) (fun _ => rfl) (by decide)
      ryuX86_memmoveGot hMemmove hWm
  · intro x buf0
    rw [hF32Addr]
    refine ryu_format_f32_fnSpecAt x buf0 (ryuX86LoadedCtx_extract _) ryuX86_roStrs
      (fun _ => rfl) (by decide) ?_
    intro b0
    rw [hFmt32Addr]
    exact format32_fnSpecAt x b0 (ryuX86LoadedCtx_extract _) (ryuX86LoadedCtx_extract _)
      (ryuX86LoadedCtx_extract _) (ryuX86LoadedCtx_extract _) (fun _ => rfl) (by decide)
      ryuX86_memmoveGot hMemmove

public section

/-- End-to-end whole-binary `ElfRunsTo` proof for `ryu_cli_x86_64.elf`. -/
theorem ryu_cli_x86_correct_proof : RyuCliStmtX86 := by
  obtain ⟨img, hparse, _, hentry, hphdr, hphent, hphnum, hbrk⟩ := ryuX86_parse_ok
  have hentry' : img.entry = ryuBinX86Pl.atomAddr startAtomId := by
    rw [hentry]; decide
  refine X86.Process.ElfRunsTo.toBaseline ?_
  refine crt_elfRunsTo_of_carve_static_full
    (pl := ryuBinX86Pl)
    (LoadedCtx := ryuX86LoadedCtx)
    (WritableInit :=
      X86.ptsTo ryuX86PhdrVaddr .discarded ryuX86PhdrBytes ∗ ryuX86WritableInit)
    (MainWritableInit := X86.emp)
    (mainCtx := ryuX86LoadedCtx)
    (mainSpec := fun inputs _ =>
      (ryuCliMainFnSpec inputs.stdin []).withFrame
        (X86.stderrOwn [] ∗ X86.fsOwn .full (initFsState inputs).entries))
    (phdrVaddr := ryuX86PhdrVaddr)
    (ePhnum := 8)
    (phdrBytes := ryuX86PhdrBytes)
    hparse hentry' hphdr hphent hphnum hbrk
    ryuX86_crtPlacement ryuX86_tlsPlacement
    (fun _ hv => hv)
    (by decide)
    ryuX86PhdrBytes_length
    (by decide)
    ryuX86PhdrBytes_no_pt_tls
    (fun _ _ hp hl => by
      refine X86.Entails.trans (ryuX86_carve_static hp hl) (X86.bupd_mono ?_)
      have hdup := ryuX86LoadedCtx_extract
        (ryuX86LoadedCtx ∗ X86.ptsTo ryuX86PhdrVaddr .discarded ryuX86PhdrBytes)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hdup) ?_
      rw [X86.sepConj_assoc]
      exact X86.Entails.rfl)
    (ryuX86LoadedCtx_extract _)
    (X86.sepConj_mono_right _ (by
      rw [X86.sepConj_emp]
      exact ryuX86WritableInit_extract _))
    (fun inputs s0 hv hs0 => by
      have hprops := loadState_state_props hv hbrk hs0
      have hcap64k : 0x10000 ≤ (execveInitialSp inputs).toNat - execveStackBaseNat inputs :=
        ElfInitCore.execveStackCap_ge_0x10000_for (by decide) hv
      rw [hprops.2.2.2.1]
      dsimp only [FnSpec.withFrame, ryuCliMainFnSpec]
      exact Nat.le_trans (by decide) hcap64k)
    (fun _ _ => rfl)
    (fun inputs _ _ => ryuX86_main_fnSpecAt _ _ inputs)
    (fun inputs _ _ => by
      dsimp only [FnSpec.withFrame, ryuCliMainFnSpec, ryuCliMainSpec, tlsRes,
        ProofLib.X86.V4.x86V4Arch, ProofLib.X86.V4.x86V4ArchWith]
      simp only [X86.emp_sepConj]
      refine X86.sepForall_intro fun _ => X86.sepImp_intro ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      rw [X86.sepConj_assoc]
      exact X86.Entails.rfl)
    (fun inputs _ _ retCode _ _ _ _ => by
      dsimp only [FnSpec.withFrame, ryuCliMainFnSpec, ryuCliMainSpec]
      generalize hev : evalRyuStream inputs.stdin = ev
      obtain ⟨ok, expected⟩ := ev
      rw [List.nil_append, X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rem => ?_
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun ⟨hret, _⟩ => ?_
      have hcode : retCode = (if ok then 0#64 else 1#64) := by
        have := congrArg List.head? hret
        simp only [List.head?_cons, Option.some.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq] at this
        exact this.2
      rw [X86.sepConj_assoc]
      refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ expected)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ [])
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ .full)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ (initFsState inputs).entries)
      refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
      intro fs hfs
      refine ⟨?_, rfl, rfl, rfl, hfs⟩
      subst hcode
      cases ok <;> (simp only [Bool.false_eq_true, ↓reduceIte]; decide))

end

end CaseStudies.Ryu.Proofs.X86
