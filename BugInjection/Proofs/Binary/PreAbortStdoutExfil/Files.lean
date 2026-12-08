/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Proofs.Spec.SyntheticPreAbortStdoutExfil.ImplTrace
public import LibsignalBinary.Specifications.SignalSession.Run
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.FastInputs
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits

/-!
Re-exports the pre-elaborated `keygen`-bootstrapped `FastInputs` definitions for
`PreAbortStdoutExfil` (`CallK0`, `CallK1`, `Call0`, `Call1`) and proves the `SampleNTT` seed
termination lemmas for `paAllowedMlkemSeed`.
-/

namespace Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.Files

public section

set_option autoImplicit false

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.SignalSession (Inputs)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (toCliInputs)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (mlkemSeed0 mlkemSeed0_length)
open Symbolic.BugInjection.Proofs.SyntheticPreAbortStdoutExfil.ImplTrace
  (mlkem768FromSeedTerminates_mlkemSeed0)
open Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.FastInputs (
  paFastKgInpARaw paFastKgInpBRaw paFastInp0Raw paFastInp1Raw paAllowedMlkemSeed
)

export Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.FastInputs (
  paKgFilesA paKgFilesB paFiles0 paSampleNttAddrs paAllowedMlkemSeed
)

@[expose] def paFastKgInpA : Inputs := toCliInputs paFastKgInpARaw
@[expose] def paFastKgInpB : Inputs := toCliInputs paFastKgInpBRaw
@[expose] def paFastInp0 : Inputs := toCliInputs paFastInp0Raw
@[expose] def paFastInp1 : Inputs := toCliInputs paFastInp1Raw

theorem paAllowedMlkemSeed_eq : paAllowedMlkemSeed = mlkemSeed0 := by rfl_kernel

theorem paAllowedMlkemSeed_len : paAllowedMlkemSeed.length = 64 := by
  rw [paAllowedMlkemSeed_eq]
  exact mlkemSeed0_length

theorem paAllowedMlkemSeed_terminates :
    Mlkem768FromSeedTerminates ⟨paAllowedMlkemSeed, paAllowedMlkemSeed_len⟩ := by
  have hvec : (⟨paAllowedMlkemSeed, paAllowedMlkemSeed_len⟩ : List.Vector (BitVec 8) 64) =
      ⟨mlkemSeed0, mlkemSeed0_length⟩ :=
    List.Vector.eq _ _ paAllowedMlkemSeed_eq
  rw [hvec]
  exact mlkem768FromSeedTerminates_mlkemSeed0

end

end Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.Files
