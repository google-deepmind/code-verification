/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Chunked Kernel-Reflexivity Certificate Command (`cert_range_shard`)

Splits a `[lo, hi)` range certificate into independent top-level `private theorem` chunks of size
`step` checked by kernel reflexivity (`rfl_k`) via macro expansion (`mkNullNode`), so Lean 4's
parallel command elaborator checks all chunks concurrently and frees each chunk's kernel WHNF cache,
then balances them via `transId` into a single theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagCertMacro

open Lean Elab Tactic Meta

scoped elab "rfl_k" : tactic => do
  let g ← getMainGoal
  let some (_, lhs, _) := (← instantiateMVars (← g.getType)).eq?
    | throwError "rfl_k: expected equality goal"
  g.assign (← mkEqRefl lhs)
  replaceMainGoal []

private meta partial def combineTree (transId : Ident) (chunks : Array Ident)
    (a b : Nat) : MacroM (TSyntax `term) := do
  if b - a ≤ 1 then
    return chunks[a]!
  else
    let mid := a + (b - a) / 2
    let t1 ← combineTree transId chunks a mid
    let t2 ← combineTree transId chunks mid b
    `($transId $t1 $t2 (by decide) (by decide))

scoped macro "cert_range_shard " outId:ident " : " pred:term " , " transId:ident " , " lo:num " , " hi:num " , " step:num : command => do
  let loN := lo.getNat
  let hiN := hi.getNat
  let stN := max 1 step.getNat
  if hiN ≤ loN then
    Macro.throwError "cert_range_shard: expected lo < hi"
  let mut cmds : Array (TSyntax `command) := #[]
  let mut chunks : Array Ident := #[]
  let mut cur := loN
  let mut idx := 0
  while cur < hiN do
    let nxt := min (cur + stN) hiN
    let cname := mkIdent (Name.mkSimple s!"{outId.getId}_c{idx}")
    let loS := Syntax.mkNumLit (toString cur)
    let hiS := Syntax.mkNumLit (toString nxt)
    let cmd ← `(private theorem $cname : $pred $loS $hiS = true := by rfl_k)
    cmds := cmds.push cmd
    chunks := chunks.push cname
    cur := nxt
    idx := idx + 1
  let comb ← combineTree transId chunks 0 chunks.size
  let loAll := Syntax.mkNumLit (toString loN)
  let hiAll := Syntax.mkNumLit (toString hiN)
  let finalCmd ← `(private theorem $outId : $pred $loAll $hiAll = true := $comb)
  cmds := cmds.push finalCmd
  return ⟨mkNullNode cmds⟩

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagCertMacro
