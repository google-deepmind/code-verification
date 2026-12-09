/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug04.Witness
import BugInjection.Proofs.Spec.SyntheticKeepOpk.NoFullExplains.Trace

/-!
# Full-Trace Explanation Disproof for `KeepOpkCli` (`NoFullExplains.lean`)

Proves `not_explains_full_real`: no symbolic execution `(ss, vis)` under `(S, g)` can explain all
6 CLI calls of `KeepOpkCli.trace` under `CliSetupMatchesReal KeepOpkCli.setup`.
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains

open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry Explains)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.Trace
  (not_explains_keepOpk_generic)

/-- Real-primitive full-trace explanation disproof under `CliSetupMatchesReal KeepOpkCli.setup`. -/
public theorem not_explains_full_real
    {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (_hfit : Symbolic.BugInjection.CliSetupMatchesReal
      Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.setup iw r) :
    ∀ g ss vis,
      ¬ Explains iw.1 r S g ss vis
          Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace :=
  fun g ss vis => not_explains_keepOpk_generic r S g ss vis

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains
