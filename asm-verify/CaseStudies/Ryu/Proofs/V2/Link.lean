/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Top
import ProofLib.Arm64
import CaseStudies.Ryu.Generated.RyuAtoms
import CaseStudies.Ryu.Generated.RyuCliMainAtoms
import CaseStudies.Ryu.Generated.RyuCliBinPlacement
import VerifiedLibraries.Musl.Generated.MuslAtoms
import VerifiedLibraries.Musl.Proofs.StartupStandalone
import VerifiedLibraries.Musl.Proofs.Write
import CaseStudies.Ryu.Proofs.Shared.Interfaces
import CaseStudies.Ryu.Proofs.Shared.RoTables
import CaseStudies.Ryu.Proofs.V2.Memmove
import CaseStudies.Ryu.Proofs.V2.WriteMantissa
import CaseStudies.Ryu.Proofs.V2.Format64.Top
import CaseStudies.Ryu.Proofs.V2.Format32.Top
import CaseStudies.Ryu.Proofs.V2.RyuFormatF64
import CaseStudies.Ryu.Proofs.V2.RyuFormatF32
import CaseStudies.Ryu.Proofs.V2.CliMain

/-!
# Whole-Binary ELF64 Linking & End-to-End Proof (`CaseStudies.Ryu.Proofs.Link`)

- **Role:** `Role::Proof` (untrusted).
- **Purpose:** Bridges `ryuCliBytes` (`CaseStudies/Ryu/Implementation/ryu_cli.elf`) to
  `ryuCliBinPl` (`CaseStudies.Ryu.Generated.RyuCliBinPlacement`) via `elab_static_carve`,
  verifies `@[fn_spec]` completeness across all 7 Ryu + CLI code atoms, instantiates every
  existential subsystem interface (`VerifiedLibraries.Musl.Proofs.{StartupStandalone,Write}`,
  `Memmove`, `WriteMantissa`, `Format64`, `Format32`, `RyuEntryIface`, `CliMain`), and discharges
  `ryu_cli_correct_proof : RyuCliStmt` via `musl_crt_execve_start_reaches`.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.Proofs.V2
open CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process VerifiedLibraries.Musl

#check_fn_specs [
  CaseStudies.Ryu.memmoveAtom,
  CaseStudies.Ryu.Proofs.V2.writeMantissaLongAtom,
  CaseStudies.Ryu.Proofs.V2.format64Atom,
  CaseStudies.Ryu.Proofs.V2.format32Atom,
  CaseStudies.Ryu.ryu_format_f64Atom,
  CaseStudies.Ryu.ryu_format_f32Atom,
  CaseStudies.Ryu.mainAtom
]

elab_static_carve ryuCli from ryuCliBytes using ryuCliBinStaticConfig

private def ryuCliStdioIface (onExit : ProcessOutcome → Prop) :
    MuslStdioIface onExit (ryuCliBinPl.symAddr "read") (ryuCliBinPl.symAddr "write") :=
  muslStdioIface onExit ryuCliBinPl

private def ryuCliMemmoveIface (onExit : ProcessOutcome → Prop) :
    RyuMemmoveIface onExit (ryuCliBinPl.symAddr "memmove") :=
  ryuMemmoveIface onExit ryuCliBinPl

private def ryuCliWriteMantissaIface (onExit : ProcessOutcome → Prop) :
    RyuWriteMantissaIface onExit (ryuCliBinPl.atomAddr writeMantissaLongAtomId) :=
  ryuWriteMantissaIface onExit ryuCliBinPl

private def ryuCliFormat64Iface (onExit : ProcessOutcome → Prop) :
    RyuFormat64Iface onExit (ryuCliBinPl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format64") :=
  ryuFormat64Iface onExit ryuCliBinPl (ryuCliMemmoveIface onExit) (ryuCliWriteMantissaIface onExit)

private def ryuCliFormat32Iface (onExit : ProcessOutcome → Prop) :
    RyuFormat32Iface onExit (ryuCliBinPl.symAddr "_RNvNtCsjwhwT8Uq2Ur_3ryu6pretty8format32") :=
  ryuFormat32Iface onExit ryuCliBinPl (ryuCliMemmoveIface onExit)

private def ryuCliEntryIface (onExit : ProcessOutcome → Prop) :
    RyuEntryIface onExit (ryuCliBinPl.symAddr "ryu_format_f64")
      (ryuCliBinPl.symAddr "ryu_format_f32") where
  Ctx := ryuCliLoadedCtx
  f64_ok := fun x buf0 =>
    AbiCallOk.mono_ctx (ryuCliLoadedCtx_extract _)
      (ryu_format_f64_sym_ok (ryuCliFormat64Iface onExit) rfl rfl x buf0)
  f32_ok := fun x buf0 =>
    AbiCallOk.mono_ctx (ryuCliLoadedCtx_extract _)
      (ryu_format_f32_sym_ok (ryuCliFormat32Iface onExit) rfl rfl x buf0)

private theorem ryuCli_main_sym_ok (onExit : ProcessOutcome → Prop)
    (rem outBytes : List (BitVec 8)) :
    AbiCallOk onExit (ryuCliBinPl.symAddr "main")
      ryuCliLoadedCtx
      (ryuCliMainSpec rem outBytes) :=
  AbiCallOk.mono_ctx (ryuCliLoadedCtx_extract _)
    (main_sym_ok (ryuCliStdioIface onExit) (ryuCliEntryIface onExit) rfl {} rem outBytes)

/-- Whole-binary `ElfRunsTo` total-correctness proof for `ryu_cli.elf` across every valid
    `CpuProfile`. -/
public theorem ryu_cli_correct_proof : RyuCliStmt := by
  obtain ⟨img, hparse, _hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := ryuCli_parse_ok
  suffices hrun :
      ElfRunsTo ryuCliBytes
        (fun inputs => inputs.Valid)
        (fun inputs out =>
          let (ok, expected) := evalRyuStream inputs.stdin
          out.exitCode = (if ok then 0#64 else 1#64) ∧
          out.signal = none ∧
          out.stdout = expected ∧
          out.stderr = [] ∧
          out.fs.entries = (initFsState inputs).entries)
        (fun _ _ => False)
        Program.pureMem by
    intro cpu hcpu
    dsimp only [RyuCliStmt, RyuStmtFor, AsmCore.Process.ElfRunsTo, arm64MachineFor]
    rcases hrun with ⟨img', hparse', hrun'⟩
    refine ⟨img', hparse', fun inputs ⟨hv, haux⟩ => ?_⟩
    rcases hrun' cpu hcpu inputs hv haux with ⟨s0, hload, hproc⟩
    refine ⟨MtState.ofSingle s0, ?_, hproc⟩
    show (img'.loadState inputs cpu).map MtState.ofSingle = .ok (MtState.ofSingle s0)
    rw [hload]; rfl
  refine elfRunsTo_of_loadState_reaches hparse hbrk (fun _ hv => hv) fun inputs s0 hv hload => ?_
  rw [hentry]
  refine Reaches.bupd_left
    (ryuCli_world_init hparse hentry hphdr hphent hphnum hbrk hv hload) ?_
  have hprops := loadState_state_props hv hbrk hload
  have hcap_64k : 0x10000 ≤ s0.sp.toNat - execveStackBaseNat inputs := hprops.2.2.2.2.2.1
  have hcap :
      max 528 (48 + max 64 (ryuCliMainSpec inputs.stdin []).stackNeed) ≤
        s0.sp.toNat - execveStackBaseNat inputs := by
    have hneed : max 528 (48 + max 64 (ryuCliMainSpec inputs.stdin []).stackNeed) = 528 := rfl
    omega
  let R_io : SepProp :=
    stdinStream inputs.stdin ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    fsEntries .full (initFsState inputs).entries
  refine Reaches.mono_pre
    (P' := ryuCliLoadedCtx ∗
      regsOwn (initMachineRegs s0.sp) ∗
      ExecveStackLayout s0.sp inputs ryuCliPhdrVaddr 56 8
        (ryuCliBinPl.atomAddr startAtom.id) ∗
      StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
      ptsTo ryuCliPhdrVaddr .discarded ryuCliPhdrBytes ∗
      MuslCrtGlobalsInit ryuCliBinPl ∗
      tpidrOwn .full 0#64 ∗
      R_io)
    (by
      sep_rw [ryuCliLoadedCtx_extract
        (ryuCliLoadedCtx ∗ ptsTo ryuCliPhdrVaddr .discarded ryuCliPhdrBytes)]
      sep_rw [ryuCliWritableInit_extract (MuslCrtGlobalsInit ryuCliBinPl)]
      dsimp only [R_io]
      sep_cancel)
    ?_
  generalize hev : evalRyuStream inputs.stdin = ev
  obtain ⟨ok, expected⟩ := ev
  exact musl_crt_execve_start_reaches
    (hpl := ({} : MuslCrtPlacement ryuCliBinPl))
    (hctx := ryuCliLoadedCtx_extract _)
    (R := R_io)
    (R_main := stderrStream [] ∗ fsEntries .full (initFsState inputs).entries)
    (outBytes := expected)
    (errBytes := [])
    (dq := .full)
    (entries := (initFsState inputs).entries)
    hcap
    (by decide)
    ryuCliPhdrBytes_length
    (by decide)
    ryuCliPhdrBytes_no_pt_tls
    (ryuCli_main_sym_ok _ inputs.stdin [])
    (ryuCliMainSpec_frameX30 inputs.stdin [])
    (fun rb_in _ _ _ _ => by
      dsimp only [ryuCliMainSpec, R_io]
      sep_cancel)
    (fun rb_in rb_main _ _ _ _ _ => by
      dsimp only [ryuCliMainSpec]
      rw [hev, List.nil_append]
      sym_open_inv as ⟨rem', hx0⟩
      refine pure_sepConj_intro_left ?_ (by sep_cancel)
      intro fs hfs
      refine ⟨?_, rfl, rfl, rfl, hfs⟩
      cases ok
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx0 ⊢
        rw [hx0]; decide
      · simp only [↓reduceIte] at hx0 ⊢
        rw [hx0]; decide)

end CaseStudies.Ryu.Proofs.V2
