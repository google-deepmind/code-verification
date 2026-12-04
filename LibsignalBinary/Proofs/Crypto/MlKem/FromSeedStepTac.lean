/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Let-Detachment Tactic for Latched SIMD Chunks (`FromSeedStepTac`)

Provides `detach_let_vals`, which converts local `let`-declarations (`x : T := val`, such as
`v*_chunk` created by `ntt768_chunk_steps (latch := true)`) in reverse dependency order into plain
hypotheses `(x : T)` and `(hx : x = val)` via `MVarId.clearValue`. This prevents `symStepCore`'s
`simp` (`zeta := true`) on subsequent `stp`/`stur`/`str` instructions from exponentially
tree-expanding shared AdvSIMD DAGs (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac

open Lean Meta Elab Tactic

private def isBv128Type (ty : Expr) : Bool :=
  let c := ty.cleanupAnnotations
  c.isAppOfArity ``BitVec 1 && c.getArg! 0 == mkNatLit 128

/-- Detach values of all `BitVec 128` local `let`-bindings in reverse context order,
    recording `h_<name> : x = val` before calling `MVarId.clearValue`. -/
def detachLetValsCore (mvarId0 : MVarId) : MetaM MVarId := do
  let lctx0 ← mvarId0.withContext getLCtx
  let mut letFVars : Array FVarId := #[]
  for decl in lctx0 do
    if !decl.isImplementationDetail && decl.isLet && isBv128Type decl.type then
      letFVars := letFVars.push decl.fvarId
  let mut g := mvarId0
  for i in [0 : letFVars.size] do
    let fvarId := letFVars[letFVars.size - 1 - i]!
    g ← g.withContext do
      let decl ← fvarId.getDecl
      let some val := decl.value? | return g
      let eqTy ← mkEq (mkFVar fvarId) val
      let eqPrf ← mkEqRefl (mkFVar fvarId)
      let hName ← mkFreshUserName (decl.userName.appendBefore "h_")
      let g1 ← g.assert hName eqTy eqPrf
      let (_, g2) ← g1.intro1P
      try
        g2.clearValue fvarId
      catch _ =>
        return g
  return g

elab "detach_let_vals" : tactic => withMainContext do
  replaceMainGoal [← detachLetValsCore (← getMainGoal)]

/-- Substitute all plain hypotheses `h : x = val` where `x` is a `BitVec 128` FVar. -/
partial def substDetachedLetsCore (mvarId : MVarId) : MetaM MVarId := do
  let next? ← mvarId.withContext do
    let lctx ← getLCtx
    let mut found? : Option FVarId := none
    for decl in lctx do
      if !decl.isImplementationDetail && !decl.isLet &&
         decl.userName.toString.startsWith "h_" then
        let ty := decl.type.cleanupAnnotations
        if ty.isAppOfArity ``Eq 3 && isBv128Type (ty.getArg! 0) then
          let lhs := (ty.getArg! 1).cleanupAnnotations
          if lhs.isFVar then
            found? := some lhs.fvarId!
            break
    Pure.pure found?
  match next? with
  | none => return mvarId
  | some xFVar =>
    let g' ← subst mvarId xFVar
    substDetachedLetsCore g'

elab "subst_detached_lets" : tactic => withMainContext do
  replaceMainGoal [← substDetachedLetsCore (← getMainGoal)]

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac
