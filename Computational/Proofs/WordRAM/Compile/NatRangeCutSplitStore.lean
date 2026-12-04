/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Part store for `sok_split` (`NatRangeCutSplitStore`)

Untrusted proof automation. The walk configurations and recorded part statements that the
`sok_split` command (`NatRangeCutSplit`) hands from its statement phase to the `theorem` commands
it emits. A separate module because `initialize` declarations cannot be evaluated in the module
that declares them.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeCutSplitStore

open Lean Meta Elab

/-- The walk configuration shared by every part of one `sok_split`. -/
structure SplitCfg where
  H : Term
  hH : Term
  cap : Term
  leaf : TSyntax `tactic
  cond : TSyntax `tactic
  caps : TSyntax `tactic
  pre : TSyntax `tactic
  maxDepth : Nat
  /-- Cut `ret (letE …)` with `sok_retLetE` (the `let_split` keyword). -/
  letSplit : Bool := false

/-- A recorded part: closed statement, number of leading binders, walk levels, depth, the names of
its child parts in walk order, and the root it belongs to. -/
structure PartData where
  type : Expr
  nIntro : Nat
  B : Term
  N : Term
  e : Term
  depth : Nat
  children : Array Name
  root : Name

/-- Recorded part statements, by part name. -/
meta initialize partStore : IO.Ref (NameMap PartData) ← IO.mkRef {}

/-- Walk configurations, by root name. -/
meta initialize cfgStore : IO.Ref (NameMap SplitCfg) ← IO.mkRef {}

/-- Next part index, by root name. -/
meta initialize counterStore : IO.Ref (NameMap Nat) ← IO.mkRef {}

end Computational.Proofs.WordRAM.Compile.NatRangeCutSplitStore
