/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.BI.RAB.Defs
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.UA.Xport

/-!
# Parameter-Override Invariance of Explanations and Collisions

Proves `xport : UAXportSpecB` by instantiating `Symbolic.Proofs.Swarm.UA.Xport` at `UAMode.full`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.BI.RAB.Xport

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY.Libsignal.Composed.Refinement (Explains)
open _root_.DY.Libsignal.Composed.Refinement.Cli (CollisionAfterExplainedPrefix)
open CryptoVerification.E2E (PEParams)
open Symbolic.Swarm.CREF.Cli (interpOfParams)
open Symbolic.Proofs.Swarm.UA.BI.RAB.Defs (UAXportSpecB)

theorem explains_interpOfParams_eq (interp : ExternInterpretation) (P : PEParams) :
    Explains (interpOfParams interp P) = Explains interp :=
  Symbolic.Proofs.Swarm.UA.Xport.explainsM_interpOfParams_eq .full interp P

theorem collisionAtCli_interpOfParams_eq (interp : ExternInterpretation) (P : PEParams) :
    CollisionAfterExplainedPrefix (interpOfParams interp P) =
      CollisionAfterExplainedPrefix interp :=
  Symbolic.Proofs.Swarm.UA.Xport.collisionAtCliM_interpOfParams_eq .full interp P

/-- `Explains` and `CollisionAfterExplainedPrefix` are invariant under `interpOfParams`. -/
theorem xport : UAXportSpecB :=
  Symbolic.Proofs.Swarm.UA.Xport.xportM .full

end Symbolic.Proofs.Swarm.UA.BI.RAB.Xport
