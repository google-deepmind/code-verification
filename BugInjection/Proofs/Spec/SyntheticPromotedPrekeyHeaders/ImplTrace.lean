/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug06.Witness
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.SyntheticPromotedPrekeyHeaders.ImplTraceSteps
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Direct-ELF Real-Primitive 5-Call CLI Implementation Trace Builder for `PromotedPrekeyHeadersCli`

Re-exports the 5-call `Inputs`, `Outcome`s, wire payloads, and computable `ValidStepFiles` check
from `ImplTraceSteps`, proves satisfiability of `CliSetupMatchesRealPinned` via `RealPrimsAdmissibleLegacy`,
and proves `impl_half_real_of_five_calls_elf` reducing `(cliCompShapeReal addrs).ImplHalf` on any
`H : Arm64.Process.ElfImage` under `elfRel` (zero `RealHooksAgreeOnInput` guards) to the 5
concrete `cliRunElf H addrs` outcomes plus `ValidStepFiles`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.ImplTrace

open CryptoVerification.SignalSession (CliElfAddrs cliRunElf)
open DY.Libsignal.Composed.Refinement.Cli (realCliHooks)
open Symbolic.BugInjection (CliSetupMatchesReal cliCompShapeReal)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal cliSetupMatchesRealPinned_of_plausible)
open Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.ImplTraceSteps
  (FileList ValidStepFiles pphSetup
   pphInp0 pphInp1 pphInp2 pphInp3 pphInp4
   pphOut0 pphOut1 pphOut2 pphOut3 pphOut4
   c1Out c2Out pt3Out pt4Out
   pphTrace_invertsGuarded_any cliTraces_real_of_five_calls_elf)

public section

set_option autoImplicit false

export Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
export Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.ImplTraceSteps
  (FileList ValidStepFiles
   pphInp0 pphInp1 pphInp2 pphInp3 pphInp4
   pphOut0 pphOut1 pphOut2 pphOut3 pphOut4
   c1Out c2Out pt3Out pt4Out)

/-- Satisfiability of `CliSetupMatchesRealPinned` on `PromotedPrekeyHeadersCli.setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned
      Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli.setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    pphSetup (by decide +kernel)

/-- Satisfiability of `CliSetupMatchesReal` on `PromotedPrekeyHeadersCli.setup`. -/
theorem cliSetupMatchesReal_satisfiable :
    ∃ iw r, CliSetupMatchesReal
      Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli.setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesReal_satisfiable
    pphSetup (by decide +kernel)

/-- **Main direct-ELF real-primitive implementation-half builder**: reduces
`(cliCompShapeReal addrs).ImplHalf` at `CliSetupMatchesRealPinned PromotedPrekeyHeadersCli.setup` on
`H` (under `elfRel`, zero `RealHooksAgreeOnInput` guards) to the 5 individual `cliRunElf H addrs`
runs plus `ValidStepFiles`. -/
theorem impl_half_real_of_five_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 : FileList)
    (hValid : ValidStepFiles files0 files1 files2 files3 files4 = true)
    (hRun0 : cliRunElf H addrs pphInp0 = some (pphOut0 files0))
    (hRun1 : cliRunElf H addrs (pphInp1 files0) = some (pphOut1 files1))
    (hRun2 : cliRunElf H addrs (pphInp2 files1) = some (pphOut2 files2))
    (hRun3 : cliRunElf H addrs pphInp3 = some (pphOut3 files3))
    (hRun4 : cliRunElf H addrs (pphInp4 files3) = some (pphOut4 files4)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli.trace := by
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp pphSetup
  have hPin := cliSetupMatchesRealPinned_of_plausible pphSetup (by decide +kernel) hc hReal
  exact ⟨(interp, realCliHooks), r, hPin, ⟨hc, hReal⟩,
    cliTraces_real_of_five_calls_elf H addrs hPin.1.1 hReal rfl rfl
      files0 files1 files2 files3 files4 hValid hRun0 hRun1 hRun2 hRun3 hRun4,
    pphTrace_invertsGuarded_any interp r⟩

end

end Symbolic.BugInjection.Proofs.SyntheticPromotedPrekeyHeaders.ImplTrace
