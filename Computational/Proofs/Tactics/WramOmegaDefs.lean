/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean.Elab.Tactic.Omega

/-!
# `@[wram_arith]` Attribute and Heartbeat-Bounded `omega` Helper

Adapted from `cslib-frontier` (`CslibFrontier.Tactic.WramOmega.{Init,Prove}`). Declares the
`@[wram_arith]` attribute in a dedicated `*Defs` module so downstream tactics (`WramOmega`,
`StrideOmega`, `Fits`, `UpdateSimp`) and user developments can tag arithmetic definitions without
importing the full tactic implementations.

## Main definitions

* `@[wram_arith]`: marks a non-recursive `Nat`/`Int`/`Prop` arithmetic definition to be unfolded by
  `wram_omega` and `stride_omega`.
* `isPowerOfTwo`: syntactic predicate recognizing `2 ^ k` on `Nat`.
* `proveOmega?`: heartbeat-bounded `Omega.omega` attempt returning `Option Expr` with state
  rollback on failure or timeout.
-/

public meta section

set_option autoImplicit false

namespace Computational.Proofs.Tactics.WramOmegaDefs

open Lean Meta Elab Elab.Tactic

/-- What a `@[wram_arith]` definition returns once applied to all its arguments. -/
inductive Kind where
  /-- A natural number or an integer: `wram_omega` unfolds each application. -/
  | number
  /-- A proposition: `wram_omega` unfolds it in the goal and in the hypotheses. -/
  | predicate
  deriving Inhabited, BEq

/-- The definitions tagged `@[wram_arith]`, each with what it returns. -/
initialize wramArithExt : SimpleScopedEnvExtension (Name × Kind) (NameMap Kind) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun tagged (name, kind) => tagged.insert name kind
    initial := {}
  }

/-- What the definition `declName` returns, if `@[wram_arith]` accepts it: `Nat`, `Int`, or `Prop`,
after all the arguments its type names. -/
private def arithKind? (declName : Name) : MetaM (Option Kind) := do
  forallTelescope (← getConstInfo declName).type fun _ result => do
    let result ← whnfR result
    if result.isConstOf ``Nat || result.isConstOf ``Int then return some .number
    if result.isProp then return some .predicate
    return none

/-- Whether `e` is a power of two `2 ^ k` on natural numbers. `omega` reads such a power as an
unknown without knowing that it is positive, so `wram_omega` and `fits` add that fact for each one
they meet. -/
def isPowerOfTwo (e : Expr) : Bool :=
  match_expr e with
  | HPow.hPow α β _ _ b _ => α.isConstOf ``Nat && β.isConstOf ``Nat && b.nat? == some 2
  | _ => false

/-- `@[wram_arith]` marks a non-recursive arithmetic definition (`Nat`/`Int`/`Prop`) whose body
`wram_omega` and `stride_omega` unfold automatically. -/
syntax (name := wramArith) "wram_arith" : attr

initialize registerBuiltinAttribute {
  name := `wramArith
  descr := "an arithmetic definition of a word-RAM development, which `wram_omega` unfolds"
  applicationTime := .afterTypeChecking
  add := fun declName stx kind => do
    unless stx.isOfKind ``wramArith do throwUnsupportedSyntax
    let result ← withoutExporting do
      unless (← getConstInfo declName).hasValue do
        throwError "@[wram_arith]: `{.ofConstName declName}` is not a definition whose body is \
          visible here, so `wram_omega` could not unfold it."
      if ← isRecursiveDefinition declName then
        throwError "@[wram_arith]: `{.ofConstName declName}` is defined by recursion, so it has \
          no body that `wram_omega` could unfold."
      let some result ← MetaM.run' (arithKind? declName)
        | throwError "@[wram_arith]: `{.ofConstName declName}` returns neither a natural number, \
            an integer nor a proposition; `wram_omega` reasons by linear arithmetic over `Nat` and \
            `Int`."
      pure result
    wramArithExt.add (declName, result) kind
}

/-- Attempt to prove `goalType` by `omega` from `hyps` within `maxHeartbeats` (in thousands, as for
the `maxHeartbeats` option), returning `none` and restoring the `MetaM` state if `omega` fails or
exhausts the budget. -/
def proveOmega? (maxHeartbeats : Nat) (hyps : List Expr) (goalType : Expr) :
    MetaM (Option Expr) := do
  if goalType.hasLooseBVars then return none
  let saved ← saveState
  let restore : MetaM (Option Expr) := do saved.restore; return none
  let budget (x : MetaM (Option Expr)) : MetaM (Option Expr) :=
    withCurrHeartbeats <| withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats := maxHeartbeats * 1000 }) x
  let attempt : MetaM (Option Expr) := do
    let g ← mkFreshExprSyntheticOpaqueMVar goalType
    if let some g' ← g.mvarId!.falseOrByContra then
      g'.withContext do
        let some neg := (← getLCtx).lastDecl | failure
        Omega.omega (neg.toExpr :: hyps) g'
    let prf ← instantiateMVars g
    if prf.hasExprMVar then restore else return some prf
  tryCatchRuntimeEx (try budget attempt catch _ => restore) fun _ => restore

end Computational.Proofs.Tactics.WramOmegaDefs
