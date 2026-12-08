/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (barrel re-export of AutoAbsIntV2 unified engine)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (barrel re-export of AutoAbsIntV2 unified engine)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe
-- proof-setup: allow-public-import (barrel re-export of AutoAbsIntV2 unified engine)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.MasterCert
-- proof-setup: allow-public-import (barrel re-export of AutoAbsIntV2 unified engine)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
-- proof-setup: allow-public-import (barrel re-export of AutoAbsIntV2 end-to-end smoke suite)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.SmokeTests

/-!
# Unified Relational Abstract-Interpretation Engine v2 (`Compile/AutoAbsIntV2`)

Barrel module re-exporting the additive Wave 3A unified Word-RAM compilation verification engine
and its end-to-end smoke suite:
1. `RelAbsDomain`: relational-refinement abstract certificates (`AutoExprOKRel`, `AutoOKRel`,
   `AutoOKRelAcc`), `RelOpHooks`, `shpBaseAbs` / `levBaseAbs` bridges, and complete 32+-`Expr` /
   13-`Comp` soundness rules.
2. `LoweringPipe`: generalized `PipeBundle` with 1-shot dynamic (`compFitsW`, `gsupp`,
   `compQFit`/`WireQDom`, `dynX`/`exactX`, `AutoOKRel`) and static (`astCompM`, `compLen`,
   `compReq`, `compOpW`, `compLitW`, `compNodes`, `cDepth`, `Comp.queries`, `(qSites, hSites)`)
   transport across E2E, Session, and PQXDH pipelines.
3. `MasterCert`: single master soundness theorems `ramPhaseBundle_of_autoCert`,
   `ramPhaseBundle_of_pipeCert`, `ramRed1Bundle_of_autoCert`, and `ramRed2Bundle_of_autoCert`.
4. `UnifiedWalker`: proof-producing `MetaM` walkers `auto_expr_v2`, `auto_comp_v2`, and
   `auto_static_v2` with explicit `@`-argument emission, `(op, absVal)` / `(tag, absVal)` /
   `(samp, absVal)` memoization, large-constant-safe `solveArithV2`, transparent `PipeBundle`
   unwrapping, and clean `+residual` subgoal mode.
5. `SmokeTests`: real end-to-end smoke checks exercising every tactic, lowering pipeline,
   relational invariant mode, and master certificate theorem (`std3` axioms only).
-/
