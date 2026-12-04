/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug33.Witness
import BugInjection.Proofs.Spec.SyntheticKeepOpk.NoFullExplains.Trace

/-!
# Real-Primitive Full-Trace Explanation Disproof for `natural-33-prekey-omitted-otpk-removal`

Proves `not_explains_full_real`: no symbolic execution `(ss, vis)` under `(S, g)` can explain all 6
CLI calls of `N33PrekeyOmittedOtpkRemovalCli.trace` under `CliSetupMatchesReal`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.NoFullExplains

open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry Explains)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.Trace
  (not_explains_keepOpk_generic)

/-- Real-primitive full-trace explanation disproof under
`CliSetupMatchesReal N33PrekeyOmittedOtpkRemovalCli.setup`. -/
theorem not_explains_full_real
    {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (_hfit : Symbolic.BugInjection.CliSetupMatchesReal
      Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.setup iw r) :
    ∀ g ss vis,
      ¬ Explains iw.1 r S g ss vis
          Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli.trace :=
  fun g ss vis => not_explains_keepOpk_generic r S g ss vis

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.NoFullExplains
