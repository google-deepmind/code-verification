/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug04.Witness
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RealSetup
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.Calls0to2
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.Calls3to5

/-!
# Real-Primitive Direct-ELF Implementation-Half Trace Proof for `synthetic-keep-opk`

Chains `Calls0to2.calls0to2_traces_real` and `Calls3to5.calls3to5_traces_real` with
`koTrace_invertsGuarded_any` and `RealSetup.keepOpkCompFitsRealPinned_satisfiable` (backed by
`RealPrimsWitness.real_prims_admissible_witness` and `compRecordsReal`) to prove
`impl_half_real_pinned_of_six_calls_elf` and `impl_half_real_of_six_calls_elf` at
`cliCompShapeReal addrs` from ONLY `ValidStepFiles` and the 6 `cliRunElf H addrs` runs.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (CliTurn CliTraces elfRel initDirs realCliHooks)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open Symbolic.BugInjection (CliSetupMatchesReal cliCompShapeReal)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup
  (keepOpkCompFitsRealPinned keepOpkCompFitsRealPinned_satisfiable)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Calls0to2
  (koInp0 koInp1 koInp2 koOut0 koOut1 koOut2 koOutBytes1 koOutBytes2 calls0to2_traces_real)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Calls3to5
  (koInp3 koInp4 koInp5 koOut3 koOut4 koOut5 koOutBytes4 koOutBytes5
   koTrace_invertsGuarded koTrace_invertsGuarded_any calls3to5_traces_real)

abbrev FileList := List (String × HwBytes)

export Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Calls0to2
  (koInp0 koInp1 koInp2 koOut0 koOut1 koOut2 koOutBytes1 koOutBytes2)

export Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.Calls3to5
  (koInp3 koInp4 koInp5 koOut3 koOut4 koOut5 koOutBytes4 koOutBytes5 koTrace_invertsGuarded)

/-- Computable step-file validity guard across all 6 CLI calls of `KeepOpkCli`. -/
def ValidStepFiles (f0 f1 f2 f3 f4 f5 : FileList) : Bool :=
  Calls0to2.validFileList f0 && Calls0to2.validFileList f1 && Calls0to2.validFileList f2 &&
  Calls3to5.validFileList f3 && Calls3to5.validFileList f4 && Calls3to5.validFileList f5 &&
  Calls0to2.hasNonEmptySession (Calls0to2.scrubList f0) Calls0to2.koAliceSessPath &&
  Calls3to5.hasNonEmptySession (Calls3to5.scrubList f3) Calls3to5.koAliceSessPath

private structure StepFilesOK (f0 f1 f2 f3 f4 f5 : FileList) : Prop where
  hv0 : Calls0to2.validFileList f0 = true
  hv1_0 : Calls0to2.validFileList f1 = true
  hv2_0 : Calls0to2.validFileList f2 = true
  hv1_3 : Calls3to5.validFileList f1 = true
  hv2_3 : Calls3to5.validFileList f2 = true
  hv3 : Calls3to5.validFileList f3 = true
  hv4 : Calls3to5.validFileList f4 = true
  hv5 : Calls3to5.validFileList f5 = true
  hs0 : Calls0to2.hasNonEmptySession (Calls0to2.scrubList f0) Calls0to2.koAliceSessPath = true
  hs3 : Calls3to5.hasNonEmptySession (Calls3to5.scrubList f3) Calls3to5.koAliceSessPath = true

private theorem validFileList_02_eq_35 (l : FileList) :
    Calls0to2.validFileList l = Calls3to5.validFileList l := rfl

private theorem ValidStepFiles.unpack {f0 f1 f2 f3 f4 f5 : FileList}
    (h : ValidStepFiles f0 f1 f2 f3 f4 f5 = true) : StepFilesOK f0 f1 f2 f3 f4 f5 := by
  unfold ValidStepFiles at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    validFileList_02_eq_35 f1 ▸ h.1.1.1.1.1.1.2,
    validFileList_02_eq_35 f2 ▸ h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Real-primitive pinned direct-ELF implementation-half builder**: reduces
`(cliCompShapeReal addrs).ImplHalf keepOpkCompFitsRealPinned` on `H` to `ValidStepFiles` and the 6
individual `cliRunElf H addrs` runs, with zero `RealHooksAgreeOnInput` hypotheses. -/
theorem impl_half_real_pinned_of_six_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 files5 : FileList)
    (hValid : ValidStepFiles files0 files1 files2 files3 files4 files5 = true)
    (hRun0 : cliRunElf H addrs koInp0 = some (koOut0 files0))
    (hRun1 : cliRunElf H addrs (koInp1 files0) = some (koOut1 files1))
    (hRun2 : cliRunElf H addrs koInp2 = some (koOut2 files2))
    (hRun3 : cliRunElf H addrs (koInp3 files1) = some (koOut3 files3))
    (hRun4 : cliRunElf H addrs (koInp4 files3) = some (koOut4 files4))
    (hRun5 : cliRunElf H addrs (koInp5 files2) = some (koOut5 files5)) :
    (cliCompShapeReal addrs).ImplHalf keepOpkCompFitsRealPinned H
      Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace := by
  have ok := ValidStepFiles.unpack hValid
  obtain ⟨interp, hc, hReal, hPin⟩ := keepOpkCompFitsRealPinned_satisfiable
  let r := compRecordsReal interp Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.setup
  refine ⟨(interp, realCliHooks), r, hPin, ⟨hc, hReal⟩, ?_,
    koTrace_invertsGuarded_any interp r⟩
  change CliTraces (elfRel H) interp r
    (CliTurn.init (initDirs interp r))
    Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace
  rw [← List.take_append_drop 3 Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace]
  refine calls0to2_traces_real hPin.1.1 hReal rfl rfl ok.hv0 ok.hv1_0 ok.hv2_0 ok.hs0
    hRun0 hRun1 hRun2 ?_
  exact calls3to5_traces_real hPin.1.1 hReal rfl rfl ok.hv1_3 ok.hv2_3 ok.hv3 ok.hv4 ok.hs3
    (by cases sentBody koOutBytes1 <;> simp)
    hRun3 hRun4 hRun5

/-- **Real-primitive direct-ELF implementation-half builder** at
`CliSetupMatchesReal KeepOpkCli.setup`. -/
theorem impl_half_real_of_six_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 files5 : FileList)
    (hValid : ValidStepFiles files0 files1 files2 files3 files4 files5 = true)
    (hRun0 : cliRunElf H addrs koInp0 = some (koOut0 files0))
    (hRun1 : cliRunElf H addrs (koInp1 files0) = some (koOut1 files1))
    (hRun2 : cliRunElf H addrs koInp2 = some (koOut2 files2))
    (hRun3 : cliRunElf H addrs (koInp3 files1) = some (koOut3 files3))
    (hRun4 : cliRunElf H addrs (koInp4 files3) = some (koOut4 files4))
    (hRun5 : cliRunElf H addrs (koInp5 files2) = some (koOut5 files5)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesReal Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.setup) H
      Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace := by
  obtain ⟨iw, r, hpin, hcontracts, htr⟩ :=
    impl_half_real_pinned_of_six_calls_elf H addrs
      files0 files1 files2 files3 files4 files5 hValid
      hRun0 hRun1 hRun2 hRun3 hRun4 hRun5
  exact ⟨iw, r, hpin.1, hcontracts, htr⟩

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace
