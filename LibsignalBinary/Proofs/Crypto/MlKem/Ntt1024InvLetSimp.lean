/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public meta import Lean
public meta import ProofLib

/-!
# Linear DAG `let`-Folding Simplifier for Unrolled `InvNTT` Segments (`Ntt1024InvLetSimp`)

Simplifies `sym_inv_seg`'s `BitVec 128` / `BitVec 64` chunk `let`-bindings in forward topological
order (`zetaDelta := false`), binding a single local equality hypothesis `_hlet_i : v_chunk = e'`
per chunk register so neither `simp` nor the Lean kernel ever unfolds shared butterfly DAGs across
micro-chunks (`LibsignalBinary`).
-/

set_option autoImplicit false

public meta section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLetSimp

open Lean Meta Elab Tactic

private def isBv64Or128 (ty : Expr) : Bool :=
  let c := ty.cleanupAnnotations
  if c.isAppOfArity ``BitVec 1 then
    match (c.getArg! 0).nat? with
    | some 64 | some 128 => true
    | _ => false
  else
    false

elab "simp_inv_lets" "[" terms:term,* "]" : tactic =>
  withMainContext do
    let mut curGoal ← getMainGoal
    let cfg : Simp.Config := {
      zetaDelta := false
      proj := true
      iota := true
      beta := true
      zeta := true
      decide := false
    }
    let simprocs ← Simp.getSimprocs
    let mut thms : SimpTheorems := {}
    let elems := terms.getElems
    for i in [0 : elems.size] do
      let prf ← elabTerm elems[i]! none
      thms ← thms.add (.other (Name.num `_inv_rule i)) #[] prf
    let mut letDecls : Array (FVarId × Nat × Expr) := #[]
    for decl in (← getLCtx) do
      if decl.isLet then
        let ty ← instantiateMVars decl.type
        if isBv64Or128 ty then
          if let some val := decl.value? then
            letDecls := letDecls.push (decl.fvarId, decl.index, ← instantiateMVars val)
    let targetExpr ← instantiateMVars (← curGoal.getType)
    let mut liveSt := Lean.collectFVars {} targetExpr
    let mut iRev := letDecls.size
    while iRev > 0 do
      iRev := iRev - 1
      let (fid, _, val) := letDecls[iRev]!
      if liveSt.fvarSet.contains fid then
        liveSt := Lean.collectFVars liveSt val
    for (letFid, idx, val) in letDecls do
      if liveSt.fvarSet.contains letFid then
        let (gNext, thmsNext) ← curGoal.withContext do
          let ctx ← Simp.mkContext cfg #[thms] {}
          let (res, _) ← Lean.Meta.simp val ctx #[simprocs]
          if res.expr.containsFVar letFid then
            Pure.pure (curGoal, thms)
          else
            let prfVal ← match res.proof? with
              | some p => Pure.pure p
              | none => mkEqRefl val
            let eqTy ← mkEq (.fvar letFid) res.expr
            let prfTyped ← mkExpectedTypeHint prfVal eqTy
            let g1 ← curGoal.assert (Name.num `_hlet idx) eqTy prfTyped
            let (hFid, g2) ← g1.intro1P
            let thms' ← g2.withContext do
              thms.add (.fvar hFid) #[] (.fvar hFid)
            Pure.pure (g2, thms')
        curGoal := gNext
        thms := thmsNext
    curGoal.withContext do
      let ctxFinal ← Simp.mkContext cfg #[thms] {}
      let (res?, _) ← simpGoal curGoal ctxFinal #[simprocs]
        (simplifyTarget := true) (fvarIdsToSimp := #[])
      match res? with
      | none => replaceMainGoal []
      | some (_, gFinal) => replaceMainGoal [gFinal]

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvLetSimp
