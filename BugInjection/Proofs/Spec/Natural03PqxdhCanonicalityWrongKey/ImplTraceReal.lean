/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug03.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproof

/-!
# Direct-ELF Real-Primitive 3-Call CLI Implementation Trace Builder for `N03PqxdhCanonicalityWrongKeyCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` at
`CliSetupMatchesRealPinned N03PqxdhCanonicalityWrongKeyCli.setup` on any `H : Arm64.Process.ElfImage`
to three `cliRunElf H addrs` call outcomes (`n03Inp0`, `n03Inp1`, `n03Inp2` → `n03Out0`, `n03Out1`,
`n03Out2`) validated by `ValidCall0Files` and `ValidCall1Files`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural03PqxdhCanonicalityWrongKey.ImplTraceReal

open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf)
open DY.Libsignal (HwBytes)
open Symbolic.BugInjection (cliCompShapeReal)
open Symbolic.BugInjection.NaturalMutants.Witnesses
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files hbInp0 hbInp1 hbInp2 hbOut0 hbOut1 hbOut2)

def n03Inp0 : Inputs := hbInp0
def n03Inp1 (files0 : List (String × HwBytes)) : Inputs := hbInp1 files0
def n03Inp2 : Inputs := hbInp2

def n03Out0 (files0 : List (String × HwBytes)) : Outcome := hbOut0 files0
def n03Out1 (files1 : List (String × HwBytes)) : Outcome := hbOut1 files1
def n03Out2 (files2 : List (String × HwBytes)) : Outcome := hbOut2 files2

private theorem setup_eq :
    N03PqxdhCanonicalityWrongKeyCli.setup =
      Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup := rfl

private theorem trace_eq :
    N03PqxdhCanonicalityWrongKeyCli.trace =
      Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.trace := rfl

/-- Direct-ELF real-primitive `ImplHalf` for `N03PqxdhCanonicalityWrongKeyCli` from three concrete CLI runs. -/
theorem impl_half_real_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs n03Inp0 = some (n03Out0 files0))
    (hRun1 : cliRunElf H addrs (n03Inp1 files0) = some (n03Out1 files1))
    (hRun2 : cliRunElf H addrs n03Inp2 = some (n03Out2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned N03PqxdhCanonicalityWrongKeyCli.setup)
      H N03PqxdhCanonicalityWrongKeyCli.trace := by
  rw [setup_eq, trace_eq]
  exact Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof.impl_half_real_of_three_calls_elf
    H addrs files0 files1 files2 hValid0 hRun0 hRun1 hRun2

end Symbolic.BugInjection.Proofs.Natural03PqxdhCanonicalityWrongKey.ImplTraceReal
