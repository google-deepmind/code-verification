/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`Expr.renameM`/`Comp.renameM` in exported signatures)
public import Computational.Proofs.ReductionDsl.MacroLift
-- proof-setup: allow-public-import (`Comp.inlR`/`RestQ`/`qFree` in exported signatures)
public import Computational.Proofs.ReductionDsl.OpQuery
-- proof-setup: allow-public-import (`Comp.inlR` in exported signatures)
public import Computational.Proofs.ReductionDsl.OpQueryRest
-- proof-setup: allow-public-import (`reSampC`/`reSampI` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.ReSamp
-- proof-setup: allow-public-import (`CompOps`/`ExprOps` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth

/-!
# Generic Additive & `qFree`-Aware AST Metric Engine (`Compile/Auto/AstMetric`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL signature `S`,
operator table `O`, and interface `I`.

Unifies all static additive & `qFree`-aware AST metrics across `Session/TightAdvice*`,
`Form1/Pqxdh/`, `Form1/Composition/`, and `Form1/Cli/` (`tightExprLen`/`tightCompLen`,
`macroExprLen`/`macroCompLen`, `qfExprLen`/`qfCompLen`, `liftExprLen`/`liftCompLen`,
`exprOpW`/`compOpW`, `exprLitW`/`compLitW`, `exprVarCount`/`compVarCount`,
`compSmallCtrlNodes`/`compLoopCtrlNodes`, `compQWeight`/`compSQWeight`, `compQueries`):

1. **`AstCostSpec S O I`, `astExprM`, `astCompM`** (§1): parametric additive structural metric over
   all 27 `Expr` and all 13 `Comp` constructors.
2. **`exprQFree`, `astExprQF`, `astCompQF`** (§2): generic `qFree`-aware pair of `AstCostSpec`s
   unifying `qfExprLen`/`qfCompLen` and `liftExprLen`/`liftCompLen`.
3. **Universal Transform Preservation** (§3): proved ONCE for EVERY metric across `renameM`,
   `reSampC`, `Comp.inlR`, monotonicity, and `ExprOps`/`CompOps`.
4. **O(1) Structural Cut & Branch-Max Lemmas** (§4): zero-kernel-unfolding lemmas consumed by
   `Auto/AstTactic.lean` (`auto_ast`) for O(|DAG|) proof synthesis.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.AstMetric

open OracleSpec
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ qFree)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)

/-! ## §1. Parametric Additive AST Metric (`AstCostSpec`, `astExprM`, `astCompM`) -/

/-- Node-cost specification for any additive structural metric over `Expr O Γ t` and
`Comp O I Γ t`. -/
structure AstCostSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) where
  cVar : Nat := 0
  cUnit : Nat := 0
  cBool : Nat := 0
  cNat : Nat → Nat := fun _ => 0
  cOp : O.Op → Nat := fun _ => 0
  cNot : Nat := 0
  cFst : Nat := 0
  cSnd : Nat := 0
  cInl : Nat := 0
  cInr : Nat := 0
  cSome : Nat := 0
  cLen : Nat := 0
  cTconst : Nat := 0
  cNone : Nat := 0
  cNil : Nat := 0
  cMulK : Nat → Nat := fun _ => 0
  cDivK : Nat → Nat := fun _ => 0
  cModK : Nat → Nat := fun _ => 0
  cAdd : Nat := 0
  cSub : Nat := 0
  cLt : Nat := 0
  cEqN : Nat := 0
  cAnd : Nat := 0
  cPair : Nat := 0
  cCons : Nat := 0
  cTake : Nat := 0
  cTget : Nat := 0
  cLetE : Nat := 0
  cAppendL : Nat → Nat := fun _ => 0
  cFindB : Nat → Nat := fun _ => 0
  cAnyB : Nat → Nat := fun _ => 0
  cMapB : Nat → Nat := fun _ => 0
  cIte : Nat := 0
  cCaseOpt : Nat := 0
  cCaseSum : Nat := 0
  cTset : Nat := 0
  cFoldrB : Nat → Nat := fun _ => 0
  -- Comp constructors:
  cRet : Nat := 0
  cBind : Nat := 0
  cCIte : Nat := 0
  cCCaseOpt : Nat := 0
  cCCaseSum : Nat := 0
  cSample : I.smp.Samp → Nat := fun _ => 0
  cQuery : I.Tag → Nat := fun _ => 0
  cIter : Nat → Nat := fun _ => 0
  cFindM : Nat → Nat := fun _ => 0
  cAnyM : Nat → Nat := fun _ => 0
  cMapM : Nat → Nat := fun _ => 0
  cConsumeFirstM : Nat → Nat := fun _ => 0
  cFoldM : Nat → Nat := fun _ => 0

/-- Pointwise dominance between two `AstCostSpec`s on expression costs (needed for unconditional
`astExprQF` cut lemmas when `exprQFree` is symbolic). -/
structure AstCostSpec.ExprLe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sp₁ sp₂ : AstCostSpec S O I) : Prop where
  leVar : sp₁.cVar ≤ sp₂.cVar
  leUnit : sp₁.cUnit ≤ sp₂.cUnit
  leBool : sp₁.cBool ≤ sp₂.cBool
  leNat : ∀ n, sp₁.cNat n ≤ sp₂.cNat n
  leNone : sp₁.cNone ≤ sp₂.cNone
  leNil : sp₁.cNil ≤ sp₂.cNil
  leOp : ∀ o, sp₁.cOp o ≤ sp₂.cOp o
  leNot : sp₁.cNot ≤ sp₂.cNot
  leFst : sp₁.cFst ≤ sp₂.cFst
  leSnd : sp₁.cSnd ≤ sp₂.cSnd
  leInl : sp₁.cInl ≤ sp₂.cInl
  leInr : sp₁.cInr ≤ sp₂.cInr
  leSome : sp₁.cSome ≤ sp₂.cSome
  leLen : sp₁.cLen ≤ sp₂.cLen
  leTconst : sp₁.cTconst ≤ sp₂.cTconst
  leMulK : ∀ k, sp₁.cMulK k ≤ sp₂.cMulK k
  leDivK : ∀ k, sp₁.cDivK k ≤ sp₂.cDivK k
  leModK : ∀ k, sp₁.cModK k ≤ sp₂.cModK k
  leAdd : sp₁.cAdd ≤ sp₂.cAdd
  leSub : sp₁.cSub ≤ sp₂.cSub
  leLt : sp₁.cLt ≤ sp₂.cLt
  leEqN : sp₁.cEqN ≤ sp₂.cEqN
  leAnd : sp₁.cAnd ≤ sp₂.cAnd
  lePair : sp₁.cPair ≤ sp₂.cPair
  leCons : sp₁.cCons ≤ sp₂.cCons
  leTake : sp₁.cTake ≤ sp₂.cTake
  leTget : sp₁.cTget ≤ sp₂.cTget
  leLetE : sp₁.cLetE ≤ sp₂.cLetE
  leAppendL : ∀ k, sp₁.cAppendL k ≤ sp₂.cAppendL k
  leFindB : ∀ k, sp₁.cFindB k ≤ sp₂.cFindB k
  leAnyB : ∀ k, sp₁.cAnyB k ≤ sp₂.cAnyB k
  leMapB : ∀ k, sp₁.cMapB k ≤ sp₂.cMapB k
  leIte : sp₁.cIte ≤ sp₂.cIte
  leCaseOpt : sp₁.cCaseOpt ≤ sp₂.cCaseOpt
  leCaseSum : sp₁.cCaseSum ≤ sp₂.cCaseSum
  leTset : sp₁.cTset ≤ sp₂.cTset
  leFoldrB : ∀ k, sp₁.cFoldrB k ≤ sp₂.cFoldrB k

/-- Pointwise dominance on computation control-node costs (`sp₁ ≤ sp₂` on `cCIte`, etc.). -/
structure AstCostSpec.CompLe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sp₁ sp₂ : AstCostSpec S O I) : Prop extends sp₁.ExprLe sp₂ where
  leCIte : sp₁.cCIte ≤ sp₂.cCIte
  leCCaseOpt : sp₁.cCCaseOpt ≤ sp₂.cCCaseOpt
  leCCaseSum : sp₁.cCCaseSum ≤ sp₂.cCCaseSum
  leIter : ∀ k, sp₁.cIter k ≤ sp₂.cIter k
  leFindM : ∀ k, sp₁.cFindM k ≤ sp₂.cFindM k
  leAnyM : ∀ k, sp₁.cAnyM k ≤ sp₂.cAnyM k
  leMapM : ∀ k, sp₁.cMapM k ≤ sp₂.cMapM k
  leConsumeFirstM : ∀ k, sp₁.cConsumeFirstM k ≤ sp₂.cConsumeFirstM k
  leFoldM : ∀ k, sp₁.cFoldM k ≤ sp₂.cFoldM k

section MetricDefs

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Additive structural weight of an expression under `sp : AstCostSpec S O I`. -/
@[expose] def astExprM (sp : AstCostSpec S O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ => sp.cVar
  | _, _, .unit => sp.cUnit
  | _, _, .bool _ => sp.cBool
  | _, _, .nat n => sp.cNat n
  | _, _, .none => sp.cNone
  | _, _, .nil => sp.cNil
  | _, _, .op o a => sp.cOp o + astExprM sp a
  | _, _, .not a => sp.cNot + astExprM sp a
  | _, _, .fst a => sp.cFst + astExprM sp a
  | _, _, .snd a => sp.cSnd + astExprM sp a
  | _, _, .inl a => sp.cInl + astExprM sp a
  | _, _, .inr a => sp.cInr + astExprM sp a
  | _, _, .some a => sp.cSome + astExprM sp a
  | _, _, .len a => sp.cLen + astExprM sp a
  | _, _, .tconst a => sp.cTconst + astExprM sp a
  | _, _, .mulK k a => sp.cMulK k + astExprM sp a
  | _, _, .divK k a => sp.cDivK k + astExprM sp a
  | _, _, .modK k a => sp.cModK k + astExprM sp a
  | _, _, .add a b => sp.cAdd + astExprM sp a + astExprM sp b
  | _, _, .sub a b => sp.cSub + astExprM sp a + astExprM sp b
  | _, _, .lt a b => sp.cLt + astExprM sp a + astExprM sp b
  | _, _, .eqN a b => sp.cEqN + astExprM sp a + astExprM sp b
  | _, _, .and a b => sp.cAnd + astExprM sp a + astExprM sp b
  | _, _, .pair a b => sp.cPair + astExprM sp a + astExprM sp b
  | _, _, .cons a b => sp.cCons + astExprM sp a + astExprM sp b
  | _, _, .take a b => sp.cTake + astExprM sp a + astExprM sp b
  | _, _, .tget a b => sp.cTget + astExprM sp a + astExprM sp b
  | _, _, .letE a b => sp.cLetE + astExprM sp a + astExprM sp b
  | _, _, .appendL k a b => sp.cAppendL k + astExprM sp a + astExprM sp b
  | _, _, .findB k a b => sp.cFindB k + astExprM sp a + astExprM sp b
  | _, _, .anyB k a b => sp.cAnyB k + astExprM sp a + astExprM sp b
  | _, _, .mapB k a b => sp.cMapB k + astExprM sp a + astExprM sp b
  | _, _, .ite c a b => sp.cIte + astExprM sp c + astExprM sp a + astExprM sp b
  | _, _, .caseOpt e n s => sp.cCaseOpt + astExprM sp e + astExprM sp n + astExprM sp s
  | _, _, .caseSum e l r => sp.cCaseSum + astExprM sp e + astExprM sp l + astExprM sp r
  | _, _, .tset m i v => sp.cTset + astExprM sp m + astExprM sp i + astExprM sp v
  | _, _, .foldrB k l z f => sp.cFoldrB k + astExprM sp l + astExprM sp z + astExprM sp f

/-- Additive structural weight of a computation under `sp : AstCostSpec S O I`. -/
@[expose] def astCompM (sp : AstCostSpec S O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => sp.cRet + astExprM sp e
  | _, _, .bind c k => sp.cBind + astCompM sp c + astCompM sp k
  | _, _, .ite b c d => sp.cCIte + astExprM sp b + astCompM sp c + astCompM sp d
  | _, _, .caseOpt e n s => sp.cCCaseOpt + astExprM sp e + astCompM sp n + astCompM sp s
  | _, _, .caseSum e l r => sp.cCCaseSum + astExprM sp e + astCompM sp l + astCompM sp r
  | _, _, .sample s e => sp.cSample s + astExprM sp e
  | _, _, .query g e => sp.cQuery g + astExprM sp e
  | _, _, .iter n e b => sp.cIter n + astExprM sp e + astCompM sp b
  | _, _, .findM k l p => sp.cFindM k + astExprM sp l + astCompM sp p
  | _, _, .anyM k l p => sp.cAnyM k + astExprM sp l + astCompM sp p
  | _, _, .mapM k l f => sp.cMapM k + astExprM sp l + astCompM sp f
  | _, _, .consumeFirstM k l p mk =>
      sp.cConsumeFirstM k + astExprM sp l + astCompM sp p + astExprM sp mk
  | _, _, .foldM k l z f => sp.cFoldM k + astExprM sp l + astExprM sp z + astCompM sp f

/-! ## §2. Generic `qFree`-Aware AST Metric (`exprQFree`, `astExprQF`, `astCompQF`) -/

/-- Generic boolean predicate: `true` iff `e` contains no operator `o` with `qOp o = true`. -/
@[expose] def exprQFree (qOp : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => !qOp o && exprQFree qOp a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a =>
      exprQFree qOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      exprQFree qOp a && exprQFree qOp b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b =>
      exprQFree qOp c && exprQFree qOp a && exprQFree qOp b

/-- `qFree`-aware expression cost: uses `astExprM spT` whenever `exprQFree qOp e = true`, else
pays `spM` node costs and recurses with `astExprQF` on children. Unifies `qfExprLen` and
`liftExprLen`. -/
@[expose] def astExprQF (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Nat :=
  if exprQFree qOp e then astExprM spT e else
  match e with
  | .var _ => spM.cVar
  | .unit => spM.cUnit
  | .bool _ => spM.cBool
  | .nat n => spM.cNat n
  | .none => spM.cNone
  | .nil => spM.cNil
  | .op o a => spM.cOp o + astExprQF qOp spT spM a
  | .not a => spM.cNot + astExprQF qOp spT spM a
  | .fst a => spM.cFst + astExprQF qOp spT spM a
  | .snd a => spM.cSnd + astExprQF qOp spT spM a
  | .inl a => spM.cInl + astExprQF qOp spT spM a
  | .inr a => spM.cInr + astExprQF qOp spT spM a
  | .some a => spM.cSome + astExprQF qOp spT spM a
  | .len a => spM.cLen + astExprQF qOp spT spM a
  | .tconst a => spM.cTconst + astExprQF qOp spT spM a
  | .mulK k a => spM.cMulK k + astExprQF qOp spT spM a
  | .divK k a => spM.cDivK k + astExprQF qOp spT spM a
  | .modK k a => spM.cModK k + astExprQF qOp spT spM a
  | .add a b => spM.cAdd + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .sub a b => spM.cSub + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .lt a b => spM.cLt + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .eqN a b => spM.cEqN + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .and a b => spM.cAnd + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .pair a b => spM.cPair + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .cons a b => spM.cCons + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .take a b => spM.cTake + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .tget a b => spM.cTget + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .letE a b => spM.cLetE + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .appendL k a b => spM.cAppendL k + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .findB k a b => spM.cFindB k + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .anyB k a b => spM.cAnyB k + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .mapB k a b => spM.cMapB k + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .ite c a b => spM.cIte + astExprQF qOp spT spM c + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .caseOpt e n s => spM.cCaseOpt + astExprQF qOp spT spM e + astExprQF qOp spT spM n + astExprQF qOp spT spM s
  | .caseSum e l r => spM.cCaseSum + astExprQF qOp spT spM e + astExprQF qOp spT spM l + astExprQF qOp spT spM r
  | .tset m i v => spM.cTset + astExprQF qOp spT spM m + astExprQF qOp spT spM i + astExprQF qOp spT spM v
  | .foldrB k l z f => spM.cFoldrB k + astExprQF qOp spT spM l + astExprQF qOp spT spM z + astExprQF qOp spT spM f

/-- `qFree`-aware computation cost: chooses `spT` vs `spM` control overhead according to
`exprQFree qOp` on each condition/list expression. Unifies `qfCompLen` and `liftCompLen`. -/
@[expose] def astCompQF (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => spM.cRet + astExprQF qOp spT spM e
  | _, _, .bind c k => spM.cBind + astCompQF qOp spT spM c + astCompQF qOp spT spM k
  | _, _, .ite b c d =>
      (if exprQFree qOp b then spT.cCIte else spM.cCIte) +
        astExprQF qOp spT spM b + astCompQF qOp spT spM c + astCompQF qOp spT spM d
  | _, _, .caseOpt e n s =>
      (if exprQFree qOp e then spT.cCCaseOpt else spM.cCCaseOpt) +
        astExprQF qOp spT spM e + astCompQF qOp spT spM n + astCompQF qOp spT spM s
  | _, _, .caseSum e l r =>
      (if exprQFree qOp e then spT.cCCaseSum else spM.cCCaseSum) +
        astExprQF qOp spT spM e + astCompQF qOp spT spM l + astCompQF qOp spT spM r
  | _, _, .sample s e => spM.cSample s + astExprQF qOp spT spM e
  | _, _, .query g e => spM.cQuery g + astExprQF qOp spT spM e
  | _, _, .iter n e b =>
      (if exprQFree qOp e then spT.cIter n else spM.cIter n) +
        astExprQF qOp spT spM e + astCompQF qOp spT spM b
  | _, _, .findM k l p =>
      (if exprQFree qOp l then spT.cFindM k else spM.cFindM k) +
        astExprQF qOp spT spM l + astCompQF qOp spT spM p
  | _, _, .anyM k l p =>
      (if exprQFree qOp l then spT.cAnyM k else spM.cAnyM k) +
        astExprQF qOp spT spM l + astCompQF qOp spT spM p
  | _, _, .mapM k l f =>
      (if exprQFree qOp l then spT.cMapM k else spM.cMapM k) +
        astExprQF qOp spT spM l + astCompQF qOp spT spM f
  | _, _, .consumeFirstM k l p mk =>
      (if exprQFree qOp l && exprQFree qOp mk then spT.cConsumeFirstM k else spM.cConsumeFirstM k) +
        astExprQF qOp spT spM l + astCompQF qOp spT spM p + astExprQF qOp spT spM mk
  | _, _, .foldM k l z f =>
      (if exprQFree qOp l && exprQFree qOp z then spT.cFoldM k else spM.cFoldM k) +
        astExprQF qOp spT spM l + astExprQF qOp spT spM z + astCompQF qOp spT spM f

theorem astExprM_le_astExprQF {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    (hTM : spT.ExprLe spM) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM spT e ≤ astExprQF qOp spT spM e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      dsimp only [astExprQF, exprQFree, ↓reduceIte]; exact Nat.le_refl _
  | op o _ ih =>
      unfold astExprQF; split_ifs
      · exact Nat.le_refl _
      · exact Nat.add_le_add (hTM.leOp o) ih
  | not _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add hTM.leNot ih]
  | fst _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add hTM.leFst ih]
  | snd _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add hTM.leSnd ih]
  | inl _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add hTM.leInl ih]
  | inr _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add hTM.leInr ih]
  | some _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add hTM.leSome ih]
  | len _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add hTM.leLen ih]
  | tconst _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add hTM.leTconst ih]
  | mulK k _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (hTM.leMulK k) ih]
  | divK k _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (hTM.leDivK k) ih]
  | modK k _ ih => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (hTM.leModK k) ih]
  | add _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.leAdd ih1) ih2]
  | sub _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.leSub ih1) ih2]
  | lt _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.leLt ih1) ih2]
  | eqN _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.leEqN ih1) ih2]
  | and _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.leAnd ih1) ih2]
  | pair _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.lePair ih1) ih2]
  | cons _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.leCons ih1) ih2]
  | take _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.leTake ih1) ih2]
  | tget _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.leTget ih1) ih2]
  | letE _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add hTM.leLetE ih1) ih2]
  | appendL k _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add (hTM.leAppendL k) ih1) ih2]
  | findB k _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add (hTM.leFindB k) ih1) ih2]
  | anyB k _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add (hTM.leAnyB k) ih1) ih2]
  | mapB k _ _ ih1 ih2 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add (hTM.leMapB k) ih1) ih2]
  | ite _ _ _ ih1 ih2 ih3 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leIte ih1) ih2) ih3]
  | caseOpt _ _ _ ih1 ih2 ih3 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leCaseOpt ih1) ih2) ih3]
  | caseSum _ _ _ ih1 ih2 ih3 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leCaseSum ih1) ih2) ih3]
  | tset _ _ _ ih1 ih2 ih3 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leTset ih1) ih2) ih3]
  | foldrB k _ _ _ ih1 ih2 ih3 => unfold astExprQF; split_ifs <;> [exact Nat.le_refl _; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hTM.leFoldrB k) ih1) ih2) ih3]

theorem astExprQF_le_astExprM {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    (hTM : spT.ExprLe spM) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprQF qOp spT spM e ≤ astExprM spM e := by
  have hM : ∀ {Γ t} (x : Expr O Γ t), astExprM spT x ≤ astExprM spM x := by
    intro Γ t x
    induction x with
    | var _ => exact hTM.leVar
    | unit => exact hTM.leUnit
    | bool _ => exact hTM.leBool
    | nat n => exact hTM.leNat n
    | none => exact hTM.leNone
    | nil => exact hTM.leNil
    | op o _ ih => exact Nat.add_le_add (hTM.leOp o) ih
    | not _ ih => exact Nat.add_le_add hTM.leNot ih
    | fst _ ih => exact Nat.add_le_add hTM.leFst ih
    | snd _ ih => exact Nat.add_le_add hTM.leSnd ih
    | inl _ ih => exact Nat.add_le_add hTM.leInl ih
    | inr _ ih => exact Nat.add_le_add hTM.leInr ih
    | some _ ih => exact Nat.add_le_add hTM.leSome ih
    | len _ ih => exact Nat.add_le_add hTM.leLen ih
    | tconst _ ih => exact Nat.add_le_add hTM.leTconst ih
    | mulK k _ ih => exact Nat.add_le_add (hTM.leMulK k) ih
    | divK k _ ih => exact Nat.add_le_add (hTM.leDivK k) ih
    | modK k _ ih => exact Nat.add_le_add (hTM.leModK k) ih
    | add _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.leAdd ih1) ih2
    | sub _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.leSub ih1) ih2
    | lt _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.leLt ih1) ih2
    | eqN _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.leEqN ih1) ih2
    | and _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.leAnd ih1) ih2
    | pair _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.lePair ih1) ih2
    | cons _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.leCons ih1) ih2
    | take _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.leTake ih1) ih2
    | tget _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.leTget ih1) ih2
    | letE _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add hTM.leLetE ih1) ih2
    | appendL k _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add (hTM.leAppendL k) ih1) ih2
    | findB k _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add (hTM.leFindB k) ih1) ih2
    | anyB k _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add (hTM.leAnyB k) ih1) ih2
    | mapB k _ _ ih1 ih2 => exact Nat.add_le_add (Nat.add_le_add (hTM.leMapB k) ih1) ih2
    | ite _ _ _ ih1 ih2 ih3 => exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leIte ih1) ih2) ih3
    | caseOpt _ _ _ ih1 ih2 ih3 => exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leCaseOpt ih1) ih2) ih3
    | caseSum _ _ _ ih1 ih2 ih3 => exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leCaseSum ih1) ih2) ih3
    | tset _ _ _ ih1 ih2 ih3 => exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leTset ih1) ih2) ih3
    | foldrB k _ _ _ ih1 ih2 ih3 => exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hTM.leFoldrB k) ih1) ih2) ih3
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      dsimp only [astExprQF, exprQFree, ↓reduceIte]; exact hM _
  | op _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      unfold astExprQF; split_ifs
      · exact hM _
      · exact Nat.add_le_add_left ih _
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 =>
      unfold astExprQF; split_ifs
      · exact hM _
      · exact Nat.add_le_add (Nat.add_le_add_left ih1 _) ih2
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      unfold astExprQF; split_ifs
      · exact hM _
      · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ih1 _) ih2) ih3

/-! ## §3. Universal Preservation Across `renameM`, `reSampC`, `qFree`, & `ExprOps`/`CompOps` -/

theorem astExprM_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      astExprM sp (e.renameM r) = astExprM sp e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, r, _, .op _ a | _, _, r, _, .not a | _, _, r, _, .fst a | _, _, r, _, .snd a
  | _, _, r, _, .inl a | _, _, r, _, .inr a | _, _, r, _, .some a | _, _, r, _, .len a
  | _, _, r, _, .tconst a | _, _, r, _, .mulK _ a | _, _, r, _, .divK _ a
  | _, _, r, _, .modK _ a => by
      dsimp only [Expr.renameM, astExprM]
      rw [astExprM_renameM sp r a]
  | _, _, r, _, .add a b | _, _, r, _, .sub a b | _, _, r, _, .lt a b | _, _, r, _, .eqN a b
  | _, _, r, _, .and a b | _, _, r, _, .pair a b | _, _, r, _, .cons a b | _, _, r, _, .take a b
  | _, _, r, _, .tget a b | _, _, r, _, .appendL _ a b => by
      dsimp only [Expr.renameM, astExprM]
      rw [astExprM_renameM sp r a, astExprM_renameM sp r b]
  | _, _, r, _, .letE a b | _, _, r, _, .findB _ a b | _, _, r, _, .anyB _ a b
  | _, _, r, _, .mapB _ a b => by
      dsimp only [Expr.renameM, astExprM]
      rw [astExprM_renameM sp r a, astExprM_renameM sp _ b]
  | _, _, r, _, .ite c a b | _, _, r, _, .tset c a b => by
      dsimp only [Expr.renameM, astExprM]
      rw [astExprM_renameM sp r c, astExprM_renameM sp r a, astExprM_renameM sp r b]
  | _, _, r, _, .caseOpt e n s => by
      dsimp only [Expr.renameM, astExprM]
      rw [astExprM_renameM sp r e, astExprM_renameM sp r n, astExprM_renameM sp _ s]
  | _, _, r, _, .caseSum e l r' => by
      dsimp only [Expr.renameM, astExprM]
      rw [astExprM_renameM sp r e, astExprM_renameM sp _ l, astExprM_renameM sp _ r']
  | _, _, r, _, .foldrB _ l z f => by
      dsimp only [Expr.renameM, astExprM]
      rw [astExprM_renameM sp r l, astExprM_renameM sp r z, astExprM_renameM sp _ f]

theorem astCompM_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (c : Comp O I Γ t),
      astCompM sp (c.renameM r) = astCompM sp c
  | _, _, r, _, .ret e => congrArg (sp.cRet + ·) (astExprM_renameM sp r e)
  | _, _, r, _, .bind c k => by
      dsimp only [Comp.renameM, astCompM]
      rw [astCompM_renameM sp r c, astCompM_renameM sp _ k]
  | _, _, r, _, .ite b c d => by
      dsimp only [Comp.renameM, astCompM]
      rw [astExprM_renameM sp r b, astCompM_renameM sp r c, astCompM_renameM sp r d]
  | _, _, r, _, .caseOpt e n s => by
      dsimp only [Comp.renameM, astCompM]
      rw [astExprM_renameM sp r e, astCompM_renameM sp r n, astCompM_renameM sp _ s]
  | _, _, r, _, .caseSum e l r' => by
      dsimp only [Comp.renameM, astCompM]
      rw [astExprM_renameM sp r e, astCompM_renameM sp _ l, astCompM_renameM sp _ r']
  | _, _, r, _, .sample _ e | _, _, r, _, .query _ e => by
      dsimp only [Comp.renameM, astCompM]
      rw [astExprM_renameM sp r e]
  | _, _, r, _, .iter _ e b | _, _, r, _, .findM _ e b | _, _, r, _, .anyM _ e b
  | _, _, r, _, .mapM _ e b => by
      dsimp only [Comp.renameM, astCompM]
      rw [astExprM_renameM sp r e, astCompM_renameM sp _ b]
  | _, _, r, _, .consumeFirstM _ l p mk => by
      dsimp only [Comp.renameM, astCompM]
      rw [astExprM_renameM sp r l, astCompM_renameM sp _ p, astExprM_renameM sp _ mk]
  | _, _, r, _, .foldM _ l z f => by
      dsimp only [Comp.renameM, astCompM]
      rw [astExprM_renameM sp r l, astExprM_renameM sp r z, astCompM_renameM sp _ f]

theorem exprQFree_renameM (qOp : O.Op → Bool) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      exprQFree qOp (e.renameM r) = exprQFree qOp e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, r, _, .op _ a => by dsimp only [Expr.renameM, exprQFree]; rw [exprQFree_renameM qOp r a]
  | _, _, r, _, .not a | _, _, r, _, .fst a | _, _, r, _, .snd a | _, _, r, _, .inl a
  | _, _, r, _, .inr a | _, _, r, _, .some a | _, _, r, _, .len a | _, _, r, _, .tconst a
  | _, _, r, _, .mulK _ a | _, _, r, _, .divK _ a | _, _, r, _, .modK _ a =>
      exprQFree_renameM qOp r a
  | _, _, r, _, .add a b | _, _, r, _, .sub a b | _, _, r, _, .lt a b | _, _, r, _, .eqN a b
  | _, _, r, _, .and a b | _, _, r, _, .pair a b | _, _, r, _, .cons a b | _, _, r, _, .take a b
  | _, _, r, _, .tget a b | _, _, r, _, .appendL _ a b => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp r a, exprQFree_renameM qOp r b]
  | _, _, r, _, .letE a b | _, _, r, _, .findB _ a b | _, _, r, _, .anyB _ a b
  | _, _, r, _, .mapB _ a b => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp r a, exprQFree_renameM qOp _ b]
  | _, _, r, _, .ite c a b | _, _, r, _, .tset c a b => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp r c, exprQFree_renameM qOp r a, exprQFree_renameM qOp r b]
  | _, _, r, _, .caseOpt e n s => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp r e, exprQFree_renameM qOp r n, exprQFree_renameM qOp _ s]
  | _, _, r, _, .caseSum e l r' => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp r e, exprQFree_renameM qOp _ l, exprQFree_renameM qOp _ r']
  | _, _, r, _, .foldrB _ l z f => by
      dsimp only [Expr.renameM, exprQFree]
      rw [exprQFree_renameM qOp r l, exprQFree_renameM qOp r z, exprQFree_renameM qOp _ f]

theorem astExprQF_renameM (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      astExprQF qOp spT spM (e.renameM r) = astExprQF qOp spT spM e := by
  intro Γ Δ r t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil =>
      dsimp only [Expr.renameM, astExprQF, exprQFree, ↓reduceIte]; rfl
  | op _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      unfold astExprQF; rw [exprQFree_renameM]; split_ifs
      · exact astExprM_renameM spT r _
      · dsimp only [Expr.renameM]; rw [ih r]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | tget _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 =>
      unfold astExprQF; rw [exprQFree_renameM]; split_ifs
      · exact astExprM_renameM spT r _
      · dsimp only [Expr.renameM]; rw [ih1 r, ih2 r]
  | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      unfold astExprQF; rw [exprQFree_renameM]; split_ifs
      · exact astExprM_renameM spT r _
      · dsimp only [Expr.renameM]; rw [ih1 r, ih2 _]
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      unfold astExprQF; rw [exprQFree_renameM]; split_ifs
      · exact astExprM_renameM spT r _
      · dsimp only [Expr.renameM]; rw [ih1 r, ih2 r, ih3 r]
  | caseOpt _ _ _ ih1 ih2 ih3 =>
      unfold astExprQF; rw [exprQFree_renameM]; split_ifs
      · exact astExprM_renameM spT r _
      · dsimp only [Expr.renameM]; rw [ih1 r, ih2 r, ih3 _]
  | caseSum _ _ _ ih1 ih2 ih3 =>
      unfold astExprQF; rw [exprQFree_renameM]; split_ifs
      · exact astExprM_renameM spT r _
      · dsimp only [Expr.renameM]; rw [ih1 r, ih2 _, ih3 _]
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
      unfold astExprQF; rw [exprQFree_renameM]; split_ifs
      · exact astExprM_renameM spT r _
      · dsimp only [Expr.renameM]; rw [ih1 r, ih2 r, ih3 _]

theorem astCompQF_renameM (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (c : Comp O I Γ t),
      astCompQF qOp spT spM (c.renameM r) = astCompQF qOp spT spM c
  | _, _, r, _, .ret e => congrArg (spM.cRet + ·) (astExprQF_renameM qOp spT spM r e)
  | _, _, r, _, .bind c k => by
      dsimp only [Comp.renameM, astCompQF]
      rw [astCompQF_renameM qOp spT spM r c, astCompQF_renameM qOp spT spM _ k]
  | _, _, r, _, .ite b c d => by
      dsimp only [Comp.renameM, astCompQF]
      rw [exprQFree_renameM qOp r b, astExprQF_renameM qOp spT spM r b,
        astCompQF_renameM qOp spT spM r c, astCompQF_renameM qOp spT spM r d]
  | _, _, r, _, .caseOpt e n s => by
      dsimp only [Comp.renameM, astCompQF]
      rw [exprQFree_renameM qOp r e, astExprQF_renameM qOp spT spM r e,
        astCompQF_renameM qOp spT spM r n, astCompQF_renameM qOp spT spM _ s]
  | _, _, r, _, .caseSum e l r' => by
      dsimp only [Comp.renameM, astCompQF]
      rw [exprQFree_renameM qOp r e, astExprQF_renameM qOp spT spM r e,
        astCompQF_renameM qOp spT spM _ l, astCompQF_renameM qOp spT spM _ r']
  | _, _, r, _, .sample _ e | _, _, r, _, .query _ e => by
      dsimp only [Comp.renameM, astCompQF]
      rw [astExprQF_renameM qOp spT spM r e]
  | _, _, r, _, .iter _ e b | _, _, r, _, .findM _ e b | _, _, r, _, .anyM _ e b
  | _, _, r, _, .mapM _ e b => by
      dsimp only [Comp.renameM, astCompQF]
      rw [exprQFree_renameM qOp r e, astExprQF_renameM qOp spT spM r e,
        astCompQF_renameM qOp spT spM _ b]
  | _, _, r, _, .consumeFirstM _ l p mk => by
      dsimp only [Comp.renameM, astCompQF]
      rw [exprQFree_renameM qOp r l, exprQFree_renameM qOp _ mk,
        astExprQF_renameM qOp spT spM r l, astCompQF_renameM qOp spT spM _ p,
        astExprQF_renameM qOp spT spM _ mk]
  | _, _, r, _, .foldM _ l z f => by
      dsimp only [Comp.renameM, astCompQF]
      rw [exprQFree_renameM qOp r l, exprQFree_renameM qOp r z,
        astExprQF_renameM qOp spT spM r l, astExprQF_renameM qOp spT spM r z,
        astCompQF_renameM qOp spT spM _ f]

/-- Transport an `AstCostSpec` across `reSampI I f` (identical costs). -/
@[expose] def AstCostSpec.reSamp (sp : AstCostSpec S O I) (f : SampFn I) :
    AstCostSpec S O (reSampI I f) where
  cVar := sp.cVar; cUnit := sp.cUnit; cBool := sp.cBool; cNat := sp.cNat; cOp := sp.cOp
  cNot := sp.cNot; cFst := sp.cFst; cSnd := sp.cSnd; cInl := sp.cInl; cInr := sp.cInr
  cSome := sp.cSome; cLen := sp.cLen; cTconst := sp.cTconst; cNone := sp.cNone; cNil := sp.cNil
  cMulK := sp.cMulK; cDivK := sp.cDivK; cModK := sp.cModK; cAdd := sp.cAdd; cSub := sp.cSub
  cLt := sp.cLt; cEqN := sp.cEqN; cAnd := sp.cAnd; cPair := sp.cPair; cCons := sp.cCons
  cTake := sp.cTake; cTget := sp.cTget; cLetE := sp.cLetE; cAppendL := sp.cAppendL
  cFindB := sp.cFindB; cAnyB := sp.cAnyB; cMapB := sp.cMapB; cIte := sp.cIte
  cCaseOpt := sp.cCaseOpt; cCaseSum := sp.cCaseSum; cTset := sp.cTset; cFoldrB := sp.cFoldrB
  cRet := sp.cRet; cBind := sp.cBind; cCIte := sp.cCIte; cCCaseOpt := sp.cCCaseOpt
  cCCaseSum := sp.cCCaseSum; cSample := sp.cSample; cQuery := sp.cQuery; cIter := sp.cIter
  cFindM := sp.cFindM; cAnyM := sp.cAnyM; cMapM := sp.cMapM; cConsumeFirstM := sp.cConsumeFirstM
  cFoldM := sp.cFoldM

theorem astExprM_reSamp (sp : AstCostSpec S O I) (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (sp.reSamp f) e = astExprM sp e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a
  | _, _, .modK _ a => by
      dsimp only [astExprM]; rw [astExprM_reSamp sp f a]; rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [astExprM]; rw [astExprM_reSamp sp f a, astExprM_reSamp sp f b]; rfl
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => by
      dsimp only [astExprM]
      rw [astExprM_reSamp sp f c, astExprM_reSamp sp f a, astExprM_reSamp sp f b]; rfl

theorem astCompM_reSampC (sp : AstCostSpec S O I) (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (sp.reSamp f) (reSampC f c) = astCompM sp c
  | _, _, .ret e => congrArg (_ + ·) (astExprM_reSamp sp f e)
  | _, _, .bind c k => by
      dsimp only [reSampC, astCompM]
      rw [astCompM_reSampC sp f c, astCompM_reSampC sp f k]; rfl
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [reSampC, astCompM]
      rw [astExprM_reSamp sp f b, astCompM_reSampC sp f c, astCompM_reSampC sp f d]; rfl
  | _, _, .sample _ e | _, _, .query _ e =>
      congrArg (_ + ·) (astExprM_reSamp sp f e)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [reSampC, astCompM]
      rw [astExprM_reSamp sp f e, astCompM_reSampC sp f b]; rfl
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [reSampC, astCompM]
      rw [astExprM_reSamp sp f l, astCompM_reSampC sp f p, astExprM_reSamp sp f mk]; rfl
  | _, _, .foldM _ l z f' => by
      dsimp only [reSampC, astCompM]
      rw [astExprM_reSamp sp f l, astExprM_reSamp sp f z, astCompM_reSampC sp f f']; rfl

/-- Exact invariance of `qFree` under `Expr.renameM`. -/
theorem qFree_renameM {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      qFree tbl (e.renameM r) = qFree tbl e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, r, _, .op o a => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl r a]
  | _, _, r, _, .mulK _ a | _, _, r, _, .divK _ a | _, _, r, _, .modK _ a
  | _, _, r, _, .not a | _, _, r, _, .fst a | _, _, r, _, .snd a
  | _, _, r, _, .inl a | _, _, r, _, .inr a | _, _, r, _, .some a
  | _, _, r, _, .len a | _, _, r, _, .tconst a => qFree_renameM tbl r a
  | _, _, r, _, .add a b | _, _, r, _, .sub a b | _, _, r, _, .lt a b | _, _, r, _, .eqN a b
  | _, _, r, _, .and a b | _, _, r, _, .pair a b | _, _, r, _, .cons a b | _, _, r, _, .take a b
  | _, _, r, _, .tget a b | _, _, r, _, .appendL _ a b => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl r a, qFree_renameM tbl r b]
  | _, _, r, _, .letE a b | _, _, r, _, .findB _ a b | _, _, r, _, .anyB _ a b
  | _, _, r, _, .mapB _ a b => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl r a, qFree_renameM tbl _ b]
  | _, _, r, _, .ite c a b | _, _, r, _, .tset c a b => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl r c, qFree_renameM tbl r a, qFree_renameM tbl r b]
  | _, _, r, _, .caseOpt e n s => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl r e, qFree_renameM tbl r n, qFree_renameM tbl _ s]
  | _, _, r, _, .caseSum e l r' => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl r e, qFree_renameM tbl _ l, qFree_renameM tbl _ r']
  | _, _, r, _, .foldrB _ l z f => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl r l, qFree_renameM tbl r z, qFree_renameM tbl _ f]

/-- Exact invariance of `ExprOps` under `Expr.renameM`. -/
theorem exprOps_renameM {P : O.Op → Prop} :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      ExprOps P (e.renameM r) ↔ ExprOps P e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => Iff.rfl
  | _, _, r, _, .op _ a => and_congr_right fun _ => exprOps_renameM r a
  | _, _, r, _, .mulK _ a | _, _, r, _, .divK _ a | _, _, r, _, .modK _ a
  | _, _, r, _, .not a | _, _, r, _, .fst a | _, _, r, _, .snd a
  | _, _, r, _, .inl a | _, _, r, _, .inr a | _, _, r, _, .some a
  | _, _, r, _, .len a | _, _, r, _, .tconst a => exprOps_renameM r a
  | _, _, r, _, .add a b | _, _, r, _, .sub a b | _, _, r, _, .lt a b | _, _, r, _, .eqN a b
  | _, _, r, _, .and a b | _, _, r, _, .pair a b | _, _, r, _, .cons a b | _, _, r, _, .take a b
  | _, _, r, _, .tget a b | _, _, r, _, .appendL _ a b =>
      and_congr (exprOps_renameM r a) (exprOps_renameM r b)
  | _, _, r, _, .letE a b | _, _, r, _, .findB _ a b | _, _, r, _, .anyB _ a b
  | _, _, r, _, .mapB _ a b =>
      and_congr (exprOps_renameM r a) (exprOps_renameM _ b)
  | _, _, r, _, .ite c a b | _, _, r, _, .tset c a b =>
      and_congr (exprOps_renameM r c) (and_congr (exprOps_renameM r a) (exprOps_renameM r b))
  | _, _, r, _, .caseOpt e n s =>
      and_congr (exprOps_renameM r e) (and_congr (exprOps_renameM r n) (exprOps_renameM _ s))
  | _, _, r, _, .caseSum e l r' =>
      and_congr (exprOps_renameM r e) (and_congr (exprOps_renameM _ l) (exprOps_renameM _ r'))
  | _, _, r, _, .foldrB _ l z f =>
      and_congr (exprOps_renameM r l) (and_congr (exprOps_renameM r z) (exprOps_renameM _ f))

/-- Exact invariance of `CompOps` under `Comp.renameM`. -/
theorem compOps_renameM {P : O.Op → Prop} :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (c : Comp O I Γ t),
      CompOps P (c.renameM r) ↔ CompOps P c
  | _, _, r, _, .ret e | _, _, r, _, .sample _ e | _, _, r, _, .query _ e => exprOps_renameM r e
  | _, _, r, _, .bind c k => and_congr (compOps_renameM r c) (compOps_renameM _ k)
  | _, _, r, _, .ite b c d =>
      and_congr (exprOps_renameM r b) (and_congr (compOps_renameM r c) (compOps_renameM r d))
  | _, _, r, _, .caseOpt e n s =>
      and_congr (exprOps_renameM r e) (and_congr (compOps_renameM r n) (compOps_renameM _ s))
  | _, _, r, _, .caseSum e l r' =>
      and_congr (exprOps_renameM r e) (and_congr (compOps_renameM _ l) (compOps_renameM _ r'))
  | _, _, r, _, .iter _ e b | _, _, r, _, .findM _ e b | _, _, r, _, .anyM _ e b
  | _, _, r, _, .mapM _ e b =>
      and_congr (exprOps_renameM r e) (compOps_renameM _ b)
  | _, _, r, _, .consumeFirstM _ l p mk =>
      and_congr (exprOps_renameM r l) (and_congr (compOps_renameM _ p) (exprOps_renameM _ mk))
  | _, _, r, _, .foldM _ l z f =>
      and_congr (exprOps_renameM r l) (and_congr (exprOps_renameM r z) (compOps_renameM _ f))

/-! ## §4. O(1) Structural Cut & Branch-Max Lemmas for `MetaM` O(|DAG|) Tactic Synthesis -/

theorem astExprM_le_trans {sp : AstCostSpec S O I} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    {m n : Nat} (h1 : astExprM sp e ≤ m) (h2 : m ≤ n) : astExprM sp e ≤ n :=
  Nat.le_trans h1 h2

theorem astCompM_le_trans {sp : AstCostSpec S O I} {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t}
    {m n : Nat} (h1 : astCompM sp c ≤ m) (h2 : m ≤ n) : astCompM sp c ≤ n :=
  Nat.le_trans h1 h2

theorem astExprQF_le_trans {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {m n : Nat}
    (h1 : astExprQF qOp spT spM e ≤ m) (h2 : m ≤ n) : astExprQF qOp spT spM e ≤ n :=
  Nat.le_trans h1 h2

theorem astCompQF_le_trans {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {m n : Nat}
    (h1 : astCompQF qOp spT spM c ≤ m) (h2 : m ≤ n) : astCompQF qOp spT spM c ≤ n :=
  Nat.le_trans h1 h2

-- Arithmetic helpers for O(1) proof emission:
theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem nat_add1_le {c x nc nx n : Nat} (hc : c ≤ nc) (hx : x ≤ nx) (hs : nc + nx ≤ n) :
    c + x ≤ n := Nat.le_trans (Nat.add_le_add hc hx) hs

theorem nat_add2_le {c x y nc nx ny n : Nat} (hc : c ≤ nc) (hx : x ≤ nx) (hy : y ≤ ny)
    (hs : nc + nx + ny ≤ n) : c + x + y ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add hc hx) hy) hs

theorem nat_add3_le {c x y z nc nx ny nz n : Nat}
    (hc : c ≤ nc) (hx : x ≤ nx) (hy : y ≤ ny) (hz : z ≤ nz)
    (hs : nc + nx + ny + nz ≤ n) : c + x + y + z ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc hx) hy) hz) hs

-- Generic branch-max combinators (works for ANY metric `f : α → Nat`):
theorem metric_ite_le {α : Type _} (f : α → Nat) {P : Prop} [Decidable P] {a b : α} {n1 n2 n : Nat}
    (h1 : f a ≤ n1) (h2 : f b ≤ n2) (hm1 : n1 ≤ n) (hm2 : n2 ≤ n) :
    f (if P then a else b) ≤ n := by
  split_ifs
  · exact Nat.le_trans h1 hm1
  · exact Nat.le_trans h2 hm2

theorem metric_dite_le {α : Type _} (f : α → Nat) {P : Prop} [Decidable P]
    {a : P → α} {b : ¬ P → α} {n1 n2 n : Nat}
    (h1 : ∀ h, f (a h) ≤ n1) (h2 : ∀ h, f (b h) ≤ n2) (hm1 : n1 ≤ n) (hm2 : n2 ≤ n) :
    f (if h : P then a h else b h) ≤ n := by
  split_ifs with h
  · exact Nat.le_trans (h1 h) hm1
  · exact Nat.le_trans (h2 h) hm2

theorem metric_cond_le {α : Type _} (f : α → Nat) {b : Bool} {a1 a2 : α} {n1 n2 n : Nat}
    (h1 : f a1 ≤ n1) (h2 : f a2 ≤ n2) (hm1 : n1 ≤ n) (hm2 : n2 ≤ n) :
    f (cond b a1 a2) ≤ n := by
  cases b
  · exact Nat.le_trans h2 hm2
  · exact Nat.le_trans h1 hm1

theorem metric_bool_casesOn_le {α : Type _} (f : α → Nat) (b : Bool) {a0 a1 : α} {n0 n1 n : Nat}
    (h0 : f a0 ≤ n0) (h1 : f a1 ≤ n1) (hm0 : n0 ≤ n) (hm1 : n1 ≤ n) :
    f (Bool.casesOn (motive := fun _ => α) b a0 a1) ≤ n := by
  cases b
  · exact Nat.le_trans h0 hm0
  · exact Nat.le_trans h1 hm1

theorem metric_option_casesOn_le {β : Type _} {α : Type _} (f : α → Nat) (o : Option β)
    {a0 : α} {a1 : β → α} {n0 n1 n : Nat}
    (h0 : f a0 ≤ n0) (h1 : ∀ x, f (a1 x) ≤ n1) (hm0 : n0 ≤ n) (hm1 : n1 ≤ n) :
    f (Option.casesOn (motive := fun _ => α) o a0 a1) ≤ n := by
  cases o with
  | none => exact Nat.le_trans h0 hm0
  | some x => exact Nat.le_trans (h1 x) hm1

theorem metric_sum_casesOn_le {β γ : Type _} {α : Type _} (f : α → Nat) (s : β ⊕ γ)
    {a0 : β → α} {a1 : γ → α} {n0 n1 n : Nat}
    (h0 : ∀ x, f (a0 x) ≤ n0) (h1 : ∀ y, f (a1 y) ≤ n1) (hm0 : n0 ≤ n) (hm1 : n1 ≤ n) :
    f (Sum.casesOn (motive := fun _ => α) s a0 a1) ≤ n := by
  cases s with
  | inl x => exact Nat.le_trans (h0 x) hm0
  | inr y => exact Nat.le_trans (h1 y) hm1

-- `renameM` & `reSampC` cut lemmas:
theorem astExprM_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (h : astExprM sp e ≤ n) : astExprM sp (e.renameM r) ≤ n := by
  rw [astExprM_renameM]; exact h

theorem astCompM_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {c : Comp O I Γ t} {n : Nat}
    (h : astCompM sp c ≤ n) : astCompM sp (c.renameM r) ≤ n := by
  rw [astCompM_renameM]; exact h

theorem astExprQF_renameM_le {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {Γ Δ : List (Ty S)} {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (h : astExprQF qOp spT spM e ≤ n) : astExprQF qOp spT spM (e.renameM r) ≤ n := by
  rw [astExprQF_renameM]; exact h

theorem astCompQF_renameM_le {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {Γ Δ : List (Ty S)} {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {c : Comp O I Γ t} {n : Nat}
    (h : astCompQF qOp spT spM c ≤ n) : astCompQF qOp spT spM (c.renameM r) ≤ n := by
  rw [astCompQF_renameM]; exact h

theorem exprQFree_renameM_true {qOp : O.Op → Bool} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {e : Expr O Γ t}
    (h : exprQFree qOp e = true) : exprQFree qOp (e.renameM r) = true := by
  rw [exprQFree_renameM]; exact h

-- `exprQFree` cut lemmas:
theorem exprQFree_op_true {qOp : O.Op → Bool} {Γ} {o : O.Op} {a : Expr O Γ (O.dom o)}
    (ho : qOp o = false) (ha : exprQFree qOp a = true) : exprQFree qOp (.op o a) = true := by
  dsimp only [exprQFree]; rw [ho, ha]; rfl

theorem exprQFree_and2_true {b1 b2 : Bool} (h1 : b1 = true) (h2 : b2 = true) : (b1 && b2) = true := by
  rw [h1, h2]; rfl

theorem exprQFree_and3_true {b1 b2 b3 : Bool} (h1 : b1 = true) (h2 : b2 = true) (h3 : b3 = true) :
    (b1 && b2 && b3) = true := by
  rw [h1, h2, h3]; rfl

theorem exprQFree_ite_true {qOp : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S}
    (p : Prop) [Decidable p] {a b : Expr O Γ t}
    (ha : exprQFree qOp a = true) (hb : exprQFree qOp b = true) :
    exprQFree qOp (if p then a else b) = true := by
  split_ifs <;> assumption

theorem exprQFree_cond_true {qOp : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S}
    (c : Bool) {a b : Expr O Γ t}
    (ha : exprQFree qOp a = true) (hb : exprQFree qOp b = true) :
    exprQFree qOp (cond c a b) = true := by
  cases c <;> assumption

-- `astExprQF` sharp & unconditional cut lemmas:
theorem astExprQF_of_qFree_le {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (hqf : exprQFree qOp e = true) (ht : astExprM spT e ≤ n) :
    astExprQF qOp spT spM e ≤ n := by
  unfold astExprQF; rw [hqf]; exact ht

theorem astExprQF_op_le {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    (hTM : spT.ExprLe spM) {Γ} {o : O.Op} {a : Expr O Γ (O.dom o)} {nc na n : Nat}
    (hc : spM.cOp o ≤ nc) (ha : astExprQF qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.op o a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (hTM.leOp o) (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

-- Direct per-constructor `astExprQF` cut lemmas (zero higher-order unification overhead!):
theorem astExprQF_not_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ} {a : Expr O Γ .bool}
    {nc na n : Nat} (hc : spM.cNot ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.not a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hTM.leNot (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_fst_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t₁ t₂} {a : Expr O Γ (.prod t₁ t₂)}
    {nc na n : Nat} (hc : spM.cFst ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.fst a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hTM.leFst (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_snd_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t₁ t₂} {a : Expr O Γ (.prod t₁ t₂)}
    {nc na n : Nat} (hc : spM.cSnd ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.snd a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hTM.leSnd (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_inl_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t₁ t₂} {a : Expr O Γ t₁}
    {nc na n : Nat} (hc : spM.cInl ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.inl (u := t₂) a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hTM.leInl (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_inr_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t₁ t₂} {a : Expr O Γ t₂}
    {nc na n : Nat} (hc : spM.cInr ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.inr (t := t₁) a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hTM.leInr (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_some_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t} {a : Expr O Γ t}
    {nc na n : Nat} (hc : spM.cSome ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.some a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hTM.leSome (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_len_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t} {a : Expr O Γ (.list t)}
    {nc na n : Nat} (hc : spM.cLen ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.len a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hTM.leLen (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_tconst_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t} {a : Expr O Γ t}
    {nc na n : Nat} (hc : spM.cTconst ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.tconst a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hTM.leTconst (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_mulK_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ} {k : Nat} {a : Expr O Γ .nat}
    {nc na n : Nat} (hc : spM.cMulK k ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.mulK k a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (hTM.leMulK k) (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_divK_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ} {k : Nat} {a : Expr O Γ .nat}
    {nc na n : Nat} (hc : spM.cDivK k ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.divK k a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (hTM.leDivK k) (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_modK_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ} {k : Nat} {a : Expr O Γ .nat}
    {nc na n : Nat} (hc : spM.cModK k ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n) :
    astExprQF qOp spT spM (.modK k a) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (hTM.leModK k) (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

theorem astExprQF_add_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ} {a b : Expr O Γ .nat}
    {nc na nb n : Nat} (hc : spM.cAdd ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.add a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.leAdd (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_sub_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ} {a b : Expr O Γ .nat}
    {nc na nb n : Nat} (hc : spM.cSub ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.sub a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.leSub (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_lt_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ} {a b : Expr O Γ .nat}
    {nc na nb n : Nat} (hc : spM.cLt ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.lt a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.leLt (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_eqN_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ} {a b : Expr O Γ .nat}
    {nc na nb n : Nat} (hc : spM.cEqN ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.eqN a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.leEqN (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_and_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ} {a b : Expr O Γ .bool}
    {nc na nb n : Nat} (hc : spM.cAnd ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.and a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.leAnd (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_pair_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t₁ t₂}
    {a : Expr O Γ t₁} {b : Expr O Γ t₂}
    {nc na nb n : Nat} (hc : spM.cPair ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.pair a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.lePair (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_cons_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t}
    {a : Expr O Γ t} {b : Expr O Γ (.list t)}
    {nc na nb n : Nat} (hc : spM.cCons ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.cons a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.leCons (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_take_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t}
    {a : Expr O Γ .nat} {b : Expr O Γ (.list t)}
    {nc na nb n : Nat} (hc : spM.cTake ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.take a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.leTake (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_tget_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t}
    {a : Expr O Γ (.tbl t)} {b : Expr O Γ .nat}
    {nc na nb n : Nat} (hc : spM.cTget ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.tget a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.leTget (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_letE_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t₁ t₂}
    {a : Expr O Γ t₁} {b : Expr O (t₁ :: Γ) t₂}
    {nc na nb n : Nat} (hc : spM.cLetE ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.letE a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hTM.leLetE (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_appendL_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t} {k : Nat}
    {a b : Expr O Γ (.list t)}
    {nc na nb n : Nat} (hc : spM.cAppendL k ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.appendL k a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (hTM.leAppendL k) (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_findB_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t} {k : Nat}
    {a : Expr O Γ (.list t)} {b : Expr O (t :: Γ) .bool}
    {nc na nb n : Nat} (hc : spM.cFindB k ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.findB k a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (hTM.leFindB k) (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_anyB_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t} {k : Nat}
    {a : Expr O Γ (.list t)} {b : Expr O (t :: Γ) .bool}
    {nc na nb n : Nat} (hc : spM.cAnyB k ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.anyB k a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (hTM.leAnyB k) (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_mapB_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t₁ t₂} {k : Nat}
    {a : Expr O Γ (.list t₁)} {b : Expr O (t₁ :: Γ) t₂}
    {nc na nb n : Nat} (hc : spM.cMapB k ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na)
    (hb : astExprQF qOp spT spM b ≤ nb) (hs : nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.mapB k a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (hTM.leMapB k) (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add2_le hc ha hb hs)
  · exact nat_add2_le hc ha hb hs

theorem astExprQF_ite_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t}
    {c : Expr O Γ .bool} {a b : Expr O Γ t}
    {nk nc na nb n : Nat} (hk : spM.cIte ≤ nk) (hc : astExprQF (I := I) qOp spT spM c ≤ nc)
    (ha : astExprQF qOp spT spM a ≤ na) (hb : astExprQF qOp spT spM b ≤ nb)
    (hs : nk + nc + na + nb ≤ n) :
    astExprQF qOp spT spM (.ite c a b) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leIte
      (astExprM_le_astExprQF hTM c)) (astExprM_le_astExprQF hTM a))
      (astExprM_le_astExprQF hTM b)) (nat_add3_le hk hc ha hb hs)
  · exact nat_add3_le hk hc ha hb hs

theorem astExprQF_caseOpt_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t u}
    {e : Expr O Γ (.opt t)} {en : Expr O Γ u} {es : Expr O (t :: Γ) u}
    {nk ne nn ns n : Nat} (hk : spM.cCaseOpt ≤ nk) (he : astExprQF (I := I) qOp spT spM e ≤ ne)
    (hn : astExprQF qOp spT spM en ≤ nn) (hs' : astExprQF qOp spT spM es ≤ ns)
    (hsum : nk + ne + nn + ns ≤ n) :
    astExprQF qOp spT spM (.caseOpt e en es) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leCaseOpt
      (astExprM_le_astExprQF hTM e)) (astExprM_le_astExprQF hTM en))
      (astExprM_le_astExprQF hTM es)) (nat_add3_le hk he hn hs' hsum)
  · exact nat_add3_le hk he hn hs' hsum

theorem astExprQF_caseSum_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t₁ t₂ u}
    {e : Expr O Γ (.sum t₁ t₂)} {el : Expr O (t₁ :: Γ) u} {er : Expr O (t₂ :: Γ) u}
    {nk ne nl nr n : Nat} (hk : spM.cCaseSum ≤ nk) (he : astExprQF (I := I) qOp spT spM e ≤ ne)
    (hl : astExprQF qOp spT spM el ≤ nl) (hr : astExprQF qOp spT spM er ≤ nr)
    (hsum : nk + ne + nl + nr ≤ n) :
    astExprQF qOp spT spM (.caseSum e el er) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leCaseSum
      (astExprM_le_astExprQF hTM e)) (astExprM_le_astExprQF hTM el))
      (astExprM_le_astExprQF hTM er)) (nat_add3_le hk he hl hr hsum)
  · exact nat_add3_le hk he hl hr hsum

theorem astExprQF_tset_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {v : Expr O Γ t}
    {nk nm ni nv n : Nat} (hk : spM.cTset ≤ nk) (hm : astExprQF (I := I) qOp spT spM m ≤ nm)
    (hi : astExprQF qOp spT spM i ≤ ni) (hv : astExprQF qOp spT spM v ≤ nv)
    (hsum : nk + nm + ni + nv ≤ n) :
    astExprQF qOp spT spM (.tset m i v) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTM.leTset
      (astExprM_le_astExprQF hTM m)) (astExprM_le_astExprQF hTM i))
      (astExprM_le_astExprQF hTM v)) (nat_add3_le hk hm hi hv hsum)
  · exact nat_add3_le hk hm hi hv hsum

theorem astExprQF_foldrB_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) {Γ t u} {k : Nat}
    {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Expr O (t :: u :: Γ) u}
    {nk nl nz nf n : Nat} (hk : spM.cFoldrB k ≤ nk) (hl : astExprQF (I := I) qOp spT spM l ≤ nl)
    (hz : astExprQF qOp spT spM z ≤ nz) (hf : astExprQF qOp spT spM f ≤ nf)
    (hsum : nk + nl + nz + nf ≤ n) :
    astExprQF qOp spT spM (.foldrB k l z f) ≤ n := by
  unfold astExprQF; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hTM.leFoldrB k)
      (astExprM_le_astExprQF hTM l)) (astExprM_le_astExprQF hTM z))
      (astExprM_le_astExprQF hTM f)) (nat_add3_le hk hl hz hf hsum)
  · exact nat_add3_le hk hl hz hf hsum

-- `astCompQF` cut lemmas (sharp when `exprQFree = true`, unconditional when `spT.CompLe spM`):
theorem astCompQF_ite_true_le {qOp spT spM} {Γ t} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {nk nb nc nd n : Nat} (hqf : exprQFree qOp b = true)
    (hk : spT.cCIte ≤ nk) (hb : astExprM spT b ≤ nb)
    (hc : astCompQF qOp spT spM c ≤ nc) (hd : astCompQF qOp spT spM d ≤ nd)
    (hs : nk + nb + nc + nd ≤ n) : astCompQF qOp spT spM (.ite b c d) ≤ n := by
  dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
  exact nat_add3_le hk (astExprQF_of_qFree_le hqf hb) hc hd hs

theorem astCompQF_ite_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM)
    {Γ t} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {nk nb nc nd n : Nat} (hk : spM.cCIte ≤ nk) (hb : astExprQF qOp spT spM b ≤ nb)
    (hc : astCompQF qOp spT spM c ≤ nc) (hd : astCompQF qOp spT spM d ≤ nd)
    (hs : nk + nb + nc + nd ≤ n) : astCompQF qOp spT spM (.ite b c d) ≤ n := by
  dsimp only [astCompQF]
  have h1 : (if exprQFree qOp b then spT.cCIte else spM.cCIte) ≤ nk := by
    split_ifs; · exact Nat.le_trans hTM.leCIte hk
    · exact hk
  exact nat_add3_le h1 hb hc hd hs

theorem astCompQF_caseOpt_true_le {qOp spT spM} {Γ t u} {e : Expr O Γ (.opt t)}
    {cn : Comp O I Γ u} {cs : Comp O I (t :: Γ) u}
    {nk ne nn ns n : Nat} (hqf : exprQFree qOp e = true)
    (hk : spT.cCCaseOpt ≤ nk) (he : astExprM spT e ≤ ne)
    (hn : astCompQF qOp spT spM cn ≤ nn) (hs' : astCompQF qOp spT spM cs ≤ ns)
    (hsum : nk + ne + nn + ns ≤ n) : astCompQF qOp spT spM (.caseOpt e cn cs) ≤ n := by
  dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
  exact nat_add3_le hk (astExprQF_of_qFree_le hqf he) hn hs' hsum

theorem astCompQF_caseOpt_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM)
    {Γ t u} {e : Expr O Γ (.opt t)} {cn : Comp O I Γ u} {cs : Comp O I (t :: Γ) u}
    {nk ne nn ns n : Nat} (hk : spM.cCCaseOpt ≤ nk) (he : astExprQF qOp spT spM e ≤ ne)
    (hn : astCompQF qOp spT spM cn ≤ nn) (hs' : astCompQF qOp spT spM cs ≤ ns)
    (hsum : nk + ne + nn + ns ≤ n) : astCompQF qOp spT spM (.caseOpt e cn cs) ≤ n := by
  dsimp only [astCompQF]
  have h1 : (if exprQFree qOp e then spT.cCCaseOpt else spM.cCCaseOpt) ≤ nk := by
    split_ifs; · exact Nat.le_trans hTM.leCCaseOpt hk
    · exact hk
  exact nat_add3_le h1 he hn hs' hsum

theorem astCompQF_caseSum_true_le {qOp spT spM} {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)}
    {cl : Comp O I (t₁ :: Γ) u} {cr : Comp O I (t₂ :: Γ) u}
    {nk ne nl nr n : Nat} (hqf : exprQFree qOp e = true)
    (hk : spT.cCCaseSum ≤ nk) (he : astExprM spT e ≤ ne)
    (hl : astCompQF qOp spT spM cl ≤ nl) (hr : astCompQF qOp spT spM cr ≤ nr)
    (hsum : nk + ne + nl + nr ≤ n) : astCompQF qOp spT spM (.caseSum e cl cr) ≤ n := by
  dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
  exact nat_add3_le hk (astExprQF_of_qFree_le hqf he) hl hr hsum

theorem astCompQF_caseSum_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM)
    {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)} {cl : Comp O I (t₁ :: Γ) u} {cr : Comp O I (t₂ :: Γ) u}
    {nk ne nl nr n : Nat} (hk : spM.cCCaseSum ≤ nk) (he : astExprQF qOp spT spM e ≤ ne)
    (hl : astCompQF qOp spT spM cl ≤ nl) (hr : astCompQF qOp spT spM cr ≤ nr)
    (hsum : nk + ne + nl + nr ≤ n) : astCompQF qOp spT spM (.caseSum e cl cr) ≤ n := by
  dsimp only [astCompQF]
  have h1 : (if exprQFree qOp e then spT.cCCaseSum else spM.cCCaseSum) ≤ nk := by
    split_ifs; · exact Nat.le_trans hTM.leCCaseSum hk
    · exact hk
  exact nat_add3_le h1 he hl hr hsum

theorem astCompQF_iter_true_le {qOp spT spM} {Γ t} {k : Nat}
    {e : Expr O Γ t} {b : Comp O I (t :: Γ) t}
    {nk ne nb n : Nat} (hqf : exprQFree qOp e = true)
    (hk : spT.cIter k ≤ nk) (he : astExprM spT e ≤ ne) (hb : astCompQF qOp spT spM b ≤ nb)
    (hs : nk + ne + nb ≤ n) : astCompQF qOp spT spM (.iter k e b) ≤ n := by
  dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
  exact nat_add2_le hk (astExprQF_of_qFree_le hqf he) hb hs

theorem astCompQF_iter_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t} {k : Nat}
    {e : Expr O Γ t} {b : Comp O I (t :: Γ) t}
    {nk ne nb n : Nat} (hk : spM.cIter k ≤ nk) (he : astExprQF qOp spT spM e ≤ ne)
    (hb : astCompQF qOp spT spM b ≤ nb) (hs : nk + ne + nb ≤ n) :
    astCompQF qOp spT spM (.iter k e b) ≤ n := by
  dsimp only [astCompQF]
  have h1 : (if exprQFree qOp e then spT.cIter k else spM.cIter k) ≤ nk := by
    split_ifs; · exact Nat.le_trans (hTM.leIter k) hk
    · exact hk
  exact nat_add2_le h1 he hb hs

theorem astCompQF_findM_true_le {qOp spT spM} {Γ t} {k : Nat}
    {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {nk nl np n : Nat} (hqf : exprQFree qOp l = true)
    (hk : spT.cFindM k ≤ nk) (hl : astExprM spT l ≤ nl) (hp : astCompQF qOp spT spM p ≤ np)
    (hs : nk + nl + np ≤ n) : astCompQF qOp spT spM (.findM k l p) ≤ n := by
  dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
  exact nat_add2_le hk (astExprQF_of_qFree_le hqf hl) hp hs

theorem astCompQF_findM_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t} {k : Nat}
    {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {nk nl np n : Nat} (hk : spM.cFindM k ≤ nk) (hl : astExprQF qOp spT spM l ≤ nl)
    (hp : astCompQF qOp spT spM p ≤ np) (hs : nk + nl + np ≤ n) :
    astCompQF qOp spT spM (.findM k l p) ≤ n := by
  dsimp only [astCompQF]
  have h1 : (if exprQFree qOp l then spT.cFindM k else spM.cFindM k) ≤ nk := by
    split_ifs; · exact Nat.le_trans (hTM.leFindM k) hk
    · exact hk
  exact nat_add2_le h1 hl hp hs

theorem astCompQF_anyM_true_le {qOp spT spM} {Γ t} {k : Nat}
    {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {nk nl np n : Nat} (hqf : exprQFree qOp l = true)
    (hk : spT.cAnyM k ≤ nk) (hl : astExprM spT l ≤ nl) (hp : astCompQF qOp spT spM p ≤ np)
    (hs : nk + nl + np ≤ n) : astCompQF qOp spT spM (.anyM k l p) ≤ n := by
  dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
  exact nat_add2_le hk (astExprQF_of_qFree_le hqf hl) hp hs

theorem astCompQF_anyM_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t} {k : Nat}
    {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {nk nl np n : Nat} (hk : spM.cAnyM k ≤ nk) (hl : astExprQF qOp spT spM l ≤ nl)
    (hp : astCompQF qOp spT spM p ≤ np) (hs : nk + nl + np ≤ n) :
    astCompQF qOp spT spM (.anyM k l p) ≤ n := by
  dsimp only [astCompQF]
  have h1 : (if exprQFree qOp l then spT.cAnyM k else spM.cAnyM k) ≤ nk := by
    split_ifs; · exact Nat.le_trans (hTM.leAnyM k) hk
    · exact hk
  exact nat_add2_le h1 hl hp hs

theorem astCompQF_mapM_true_le {qOp spT spM} {Γ t₁ t₂} {k : Nat}
    {l : Expr O Γ (.list t₁)} {f : Comp O I (t₁ :: Γ) t₂}
    {nk nl nf n : Nat} (hqf : exprQFree qOp l = true)
    (hk : spT.cMapM k ≤ nk) (hl : astExprM spT l ≤ nl) (hf : astCompQF qOp spT spM f ≤ nf)
    (hs : nk + nl + nf ≤ n) : astCompQF qOp spT spM (.mapM k l f) ≤ n := by
  dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
  exact nat_add2_le hk (astExprQF_of_qFree_le hqf hl) hf hs

theorem astCompQF_mapM_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t₁ t₂} {k : Nat}
    {l : Expr O Γ (.list t₁)} {f : Comp O I (t₁ :: Γ) t₂}
    {nk nl nf n : Nat} (hk : spM.cMapM k ≤ nk) (hl : astExprQF qOp spT spM l ≤ nl)
    (hf : astCompQF qOp spT spM f ≤ nf) (hs : nk + nl + nf ≤ n) :
    astCompQF qOp spT spM (.mapM k l f) ≤ n := by
  dsimp only [astCompQF]
  have h1 : (if exprQFree qOp l then spT.cMapM k else spM.cMapM k) ≤ nk := by
    split_ifs; · exact Nat.le_trans (hTM.leMapM k) hk
    · exact hk
  exact nat_add2_le h1 hl hf hs

theorem astCompQF_consumeFirstM_true_le {qOp spT spM} {Γ t} {k : Nat}
    {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {nk nl np nm n : Nat} (hqfl : exprQFree qOp l = true) (hqfm : exprQFree qOp mk = true)
    (hk : spT.cConsumeFirstM k ≤ nk) (hl : astExprM spT l ≤ nl)
    (hp : astCompQF qOp spT spM p ≤ np) (hm : astExprM spT mk ≤ nm)
    (hs : nk + nl + np + nm ≤ n) : astCompQF qOp spT spM (.consumeFirstM k l p mk) ≤ n := by
  dsimp only [astCompQF]; simp only [hqfl, hqfm, Bool.and_self, ↓reduceIte]
  exact nat_add3_le hk (astExprQF_of_qFree_le hqfl hl) hp (astExprQF_of_qFree_le hqfm hm) hs

theorem astCompQF_consumeFirstM_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t} {k : Nat}
    {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {nk nl np nm n : Nat} (hk : spM.cConsumeFirstM k ≤ nk) (hl : astExprQF qOp spT spM l ≤ nl)
    (hp : astCompQF qOp spT spM p ≤ np) (hm : astExprQF qOp spT spM mk ≤ nm)
    (hs : nk + nl + np + nm ≤ n) : astCompQF qOp spT spM (.consumeFirstM k l p mk) ≤ n := by
  dsimp only [astCompQF]
  have h1 : (if exprQFree qOp l && exprQFree qOp mk then spT.cConsumeFirstM k else spM.cConsumeFirstM k) ≤ nk := by
    split_ifs; · exact Nat.le_trans (hTM.leConsumeFirstM k) hk
    · exact hk
  exact nat_add3_le h1 hl hp hm hs

theorem astCompQF_foldM_true_le {qOp spT spM} {Γ t u} {k : Nat}
    {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u}
    {nk nl nz nf n : Nat} (hqfl : exprQFree qOp l = true) (hqfz : exprQFree qOp z = true)
    (hk : spT.cFoldM k ≤ nk) (hl : astExprM spT l ≤ nl) (hz : astExprM spT z ≤ nz)
    (hf : astCompQF qOp spT spM f ≤ nf) (hs : nk + nl + nz + nf ≤ n) :
    astCompQF qOp spT spM (.foldM k l z f) ≤ n := by
  dsimp only [astCompQF]; simp only [hqfl, hqfz, Bool.and_self, ↓reduceIte]
  exact nat_add3_le hk (astExprQF_of_qFree_le hqfl hl) (astExprQF_of_qFree_le hqfz hz) hf hs

theorem astCompQF_foldM_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t u} {k : Nat}
    {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u}
    {nk nl nz nf n : Nat} (hk : spM.cFoldM k ≤ nk) (hl : astExprQF qOp spT spM l ≤ nl)
    (hz : astExprQF qOp spT spM z ≤ nz) (hf : astCompQF qOp spT spM f ≤ nf)
    (hs : nk + nl + nz + nf ≤ n) : astCompQF qOp spT spM (.foldM k l z f) ≤ n := by
  dsimp only [astCompQF]
  have h1 : (if exprQFree qOp l && exprQFree qOp z then spT.cFoldM k else spM.cFoldM k) ≤ nk := by
    split_ifs; · exact Nat.le_trans (hTM.leFoldM k) hk
    · exact hk
  exact nat_add3_le h1 hl hz hf hs

-- Standard `AstCostSpec` constructors for all common Reduction-DSL metrics:
/-- `AstCostSpec` for `compVarCount` / `exprVarCount` (`cVar = 1`, all else `0`). -/
@[expose] def varCountSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cVar := 1

/-- `AstCostSpec` for `compOpW opW` / `exprOpW opW` (`cOp = opW`, all else `0`). -/
@[expose] def opWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) : AstCostSpec S O I where
  cOp := opW

/-- `AstCostSpec` for `compQWeight qW` (`cQuery = qW`, all else `0`). -/
@[expose] def qWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (qW : I.Tag → Nat) : AstCostSpec S O I where
  cQuery := qW

/-- `AstCostSpec` for `compSQWeight sW qW`. -/
@[expose] def sqWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I where
  cSample := sW
  cQuery := qW

/-- `AstCostSpec` for `compSmallCtrlNodes`. -/
@[expose] def smallCtrlSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := fun _ => 1; cQuery := fun _ => 1

/-- `AstCostSpec` for `compLoopCtrlNodes`. -/
@[expose] def loopCtrlSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cIter := fun _ => 1; cFindM := fun _ => 1; cAnyM := fun _ => 1
  cMapM := fun _ => 1; cConsumeFirstM := fun _ => 1; cFoldM := fun _ => 1

/-- `AstCostSpec` matching `tightExprLen` / `tightCompLen` exactly. -/
@[expose] def tightLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opL : O.Op → Nat) (sL : I.smp.Samp → Nat) (qL : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 6; cUnit := 4; cBool := 4; cNat := fun _ => 4; cNone := 4; cNil := 11
  cOp := opL
  cNot := 8; cFst := 9; cSnd := 9; cInl := 16; cInr := 16; cSome := 16; cLen := 5; cTconst := 13
  cMulK := fun _ => 8; cDivK := fun _ => 8; cModK := fun _ => 8
  cAdd := 10; cSub := 10; cLt := 11; cEqN := 15; cAnd := 10
  cPair := 18; cCons := 28; cTake := 19; cTget := 26; cLetE := 6
  cAppendL := fun _ => 37; cFindB := fun _ => 49; cAnyB := fun _ => 52; cMapB := fun _ => 52
  cIte := 6; cCaseOpt := 21; cCaseSum := 39; cTset := 52; cFoldrB := fun _ => 38
  cRet := 0; cBind := 6; cCIte := 6; cCCaseOpt := 21; cCCaseSum := 39
  cSample := sL; cQuery := qL
  cIter := fun _ => 28; cFindM := fun _ => 47; cAnyM := fun _ => 47; cMapM := fun _ => 52
  cConsumeFirstM := fun _ => 104; cFoldM := fun _ => 47

/-- `AstCostSpec` matching `macroExprLen` / `macroCompLen` (and the `else` branch of `qfExprLen` /
`qfCompLen`) exactly. -/
@[expose] def macroLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 6; cUnit := 4; cBool := 4; cNat := fun _ => 4; cNone := 4; cNil := 11
  cOp := opW
  cNot := 20; cFst := 21; cSnd := 21; cInl := 28; cInr := 28; cSome := 28; cLen := 17; cTconst := 25
  cMulK := fun _ => 20; cDivK := fun _ => 20; cModK := fun _ => 20
  cAdd := 34; cSub := 34; cLt := 35; cEqN := 39; cAnd := 34
  cPair := 42; cCons := 52; cTake := 43; cTget := 50; cLetE := 6
  cAppendL := fun _ => 61; cFindB := fun _ => 59; cAnyB := fun _ => 59; cMapB := fun _ => 64
  cIte := 18; cCaseOpt := 33; cCaseSum := 51; cTset := 88; cFoldrB := fun _ => 181
  cRet := 0; cBind := 6; cCIte := 18; cCCaseOpt := 33; cCCaseSum := 51
  cSample := sW; cQuery := qW
  cIter := fun _ => 40; cFindM := fun _ => 59; cAnyM := fun _ => 59; cMapM := fun _ => 64
  cConsumeFirstM := fun _ => 406; cFoldM := fun _ => 71

theorem tightLenSpec_compLe_macroLenSpec {opL opW : O.Op → Nat} {sL sW : I.smp.Samp → Nat}
    {qL qW : I.Tag → Nat} (hop : ∀ o, opL o ≤ opW o) :
    (tightLenSpec I opL sL qL).CompLe (macroLenSpec I opW sW qW) := by
  refine
    { leVar := Nat.le_refl _, leUnit := Nat.le_refl _, leBool := Nat.le_refl _
      leNat := fun _ => Nat.le_refl _, leNone := Nat.le_refl _, leNil := Nat.le_refl _
      leOp := hop
      leNot := Nat.le_of_ble_eq_true rfl, leFst := Nat.le_of_ble_eq_true rfl
      leSnd := Nat.le_of_ble_eq_true rfl, leInl := Nat.le_of_ble_eq_true rfl
      leInr := Nat.le_of_ble_eq_true rfl, leSome := Nat.le_of_ble_eq_true rfl
      leLen := Nat.le_of_ble_eq_true rfl, leTconst := Nat.le_of_ble_eq_true rfl
      leMulK := fun _ => Nat.le_of_ble_eq_true rfl, leDivK := fun _ => Nat.le_of_ble_eq_true rfl
      leModK := fun _ => Nat.le_of_ble_eq_true rfl
      leAdd := Nat.le_of_ble_eq_true rfl, leSub := Nat.le_of_ble_eq_true rfl
      leLt := Nat.le_of_ble_eq_true rfl, leEqN := Nat.le_of_ble_eq_true rfl
      leAnd := Nat.le_of_ble_eq_true rfl, lePair := Nat.le_of_ble_eq_true rfl
      leCons := Nat.le_of_ble_eq_true rfl, leTake := Nat.le_of_ble_eq_true rfl
      leTget := Nat.le_of_ble_eq_true rfl, leLetE := Nat.le_refl _
      leAppendL := fun _ => Nat.le_of_ble_eq_true rfl, leFindB := fun _ => Nat.le_of_ble_eq_true rfl
      leAnyB := fun _ => Nat.le_of_ble_eq_true rfl, leMapB := fun _ => Nat.le_of_ble_eq_true rfl
      leIte := Nat.le_of_ble_eq_true rfl, leCaseOpt := Nat.le_of_ble_eq_true rfl
      leCaseSum := Nat.le_of_ble_eq_true rfl, leTset := Nat.le_of_ble_eq_true rfl
      leFoldrB := fun _ => Nat.le_of_ble_eq_true rfl
      leCIte := Nat.le_of_ble_eq_true rfl, leCCaseOpt := Nat.le_of_ble_eq_true rfl
      leCCaseSum := Nat.le_of_ble_eq_true rfl, leIter := fun _ => Nat.le_of_ble_eq_true rfl
      leFindM := fun _ => Nat.le_of_ble_eq_true rfl, leAnyM := fun _ => Nat.le_of_ble_eq_true rfl
      leMapM := fun _ => Nat.le_of_ble_eq_true rfl
      leConsumeFirstM := fun _ => Nat.le_of_ble_eq_true rfl
      leFoldM := fun _ => Nat.le_of_ble_eq_true rfl }

/-! ## §5. Generic Bad-Op Filter & Max/Loop-Weighted Work Metric (`astExprW`, `astCompW`) -/

/-- `AstCostSpec` assigning `0` to ops satisfying `p` and `1` to violating ops. -/
@[expose] def badOpSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (p : O.Op → Bool) : AstCostSpec S O I where
  cOp o := if p o then 0 else 1

/-- `AstCostSpec` assigning `0` to query tags satisfying `p` and `1` to violating tags. -/
@[expose] def badQuerySpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (p : I.Tag → Bool) : AstCostSpec S O I where
  cQuery g := if p g then 0 else 1

theorem exprOps_of_badOp_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (badOpSpec I p) e ≤ 0 → ExprOps (fun o => p o = true) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => by
      dsimp only [astExprM] at h
      have ho : p o = true := by
        dsimp only [badOpSpec] at h
        cases hb : p o <;> simp [hb] at h ⊢
      exact ⟨ho, exprOps_of_badOp_zero (I := I) p a (by omega)⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => by
      dsimp only [astExprM] at h
      exact exprOps_of_badOp_zero (I := I) p a (by omega)
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      dsimp only [astExprM] at h
      exact ⟨exprOps_of_badOp_zero (I := I) p a (by omega),
        exprOps_of_badOp_zero (I := I) p b (by omega)⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      dsimp only [astExprM] at h
      exact ⟨exprOps_of_badOp_zero (I := I) p a (by omega),
        exprOps_of_badOp_zero (I := I) p b (by omega),
        exprOps_of_badOp_zero (I := I) p c (by omega)⟩

theorem compOps_of_badOp_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (badOpSpec I p) c ≤ 0 → CompOps (fun o => p o = true) c
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => by
      dsimp only [astCompM] at h
      exact exprOps_of_badOp_zero (I := I) p e (by omega)
  | _, _, .bind c k, h => by
      dsimp only [astCompM] at h
      exact ⟨compOps_of_badOp_zero (I := I) p c (by omega),
        compOps_of_badOp_zero (I := I) p k (by omega)⟩
  | _, _, .ite e c d, h | _, _, .caseOpt e c d, h | _, _, .caseSum e c d, h => by
      dsimp only [astCompM] at h
      exact ⟨exprOps_of_badOp_zero (I := I) p e (by omega),
        compOps_of_badOp_zero (I := I) p c (by omega),
        compOps_of_badOp_zero (I := I) p d (by omega)⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h => by
      dsimp only [astCompM] at h
      exact ⟨exprOps_of_badOp_zero (I := I) p e (by omega),
        compOps_of_badOp_zero (I := I) p b (by omega)⟩
  | _, _, .consumeFirstM _ l b mk, h => by
      dsimp only [astCompM] at h
      exact ⟨exprOps_of_badOp_zero (I := I) p l (by omega),
        compOps_of_badOp_zero (I := I) p b (by omega),
        exprOps_of_badOp_zero (I := I) p mk (by omega)⟩
  | _, _, .foldM _ l z b, h => by
      dsimp only [astCompM] at h
      exact ⟨exprOps_of_badOp_zero (I := I) p l (by omega),
        exprOps_of_badOp_zero (I := I) p z (by omega),
        compOps_of_badOp_zero (I := I) p b (by omega)⟩

/-- Generic worst-case work metric on `Expr`: takes `max` on `ite`/`caseOpt`/`caseSum` branches
and multiplies loop bodies by their static cap `K` (`findB`/`anyB`/`mapB`/`foldrB`). -/
@[expose] def astExprW (sp : AstCostSpec S O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Nat
  | _, _, .var _ => sp.cVar
  | _, _, .unit => sp.cUnit
  | _, _, .bool _ => sp.cBool
  | _, _, .nat n => sp.cNat n
  | _, _, .none => sp.cNone
  | _, _, .nil => sp.cNil
  | _, _, .op o a => sp.cOp o + astExprW sp a
  | _, _, .not a => sp.cNot + astExprW sp a
  | _, _, .fst a => sp.cFst + astExprW sp a
  | _, _, .snd a => sp.cSnd + astExprW sp a
  | _, _, .inl a => sp.cInl + astExprW sp a
  | _, _, .inr a => sp.cInr + astExprW sp a
  | _, _, .some a => sp.cSome + astExprW sp a
  | _, _, .len a => sp.cLen + astExprW sp a
  | _, _, .tconst a => sp.cTconst + astExprW sp a
  | _, _, .mulK k a => sp.cMulK k + astExprW sp a
  | _, _, .divK k a => sp.cDivK k + astExprW sp a
  | _, _, .modK k a => sp.cModK k + astExprW sp a
  | _, _, .add a b => sp.cAdd + astExprW sp a + astExprW sp b
  | _, _, .sub a b => sp.cSub + astExprW sp a + astExprW sp b
  | _, _, .lt a b => sp.cLt + astExprW sp a + astExprW sp b
  | _, _, .eqN a b => sp.cEqN + astExprW sp a + astExprW sp b
  | _, _, .and a b => sp.cAnd + astExprW sp a + astExprW sp b
  | _, _, .pair a b => sp.cPair + astExprW sp a + astExprW sp b
  | _, _, .cons a b => sp.cCons + astExprW sp a + astExprW sp b
  | _, _, .take a b => sp.cTake + astExprW sp a + astExprW sp b
  | _, _, .tget a b => sp.cTget + astExprW sp a + astExprW sp b
  | _, _, .letE a b => sp.cLetE + astExprW sp a + astExprW sp b
  | _, _, .appendL k a b => sp.cAppendL k + astExprW sp a + astExprW sp b
  | _, _, .findB k a b => sp.cFindB k + astExprW sp a + k * astExprW sp b
  | _, _, .anyB k a b => sp.cAnyB k + astExprW sp a + k * astExprW sp b
  | _, _, .mapB k a b => sp.cMapB k + astExprW sp a + k * astExprW sp b
  | _, _, .ite a b c => sp.cIte + astExprW sp a + max (astExprW sp b) (astExprW sp c)
  | _, _, .caseOpt a b c => sp.cCaseOpt + astExprW sp a + max (astExprW sp b) (astExprW sp c)
  | _, _, .caseSum a b c => sp.cCaseSum + astExprW sp a + max (astExprW sp b) (astExprW sp c)
  | _, _, .tset a b c => sp.cTset + astExprW sp a + astExprW sp b + astExprW sp c
  | _, _, .foldrB k a b c => sp.cFoldrB k + astExprW sp a + astExprW sp b + k * astExprW sp c

/-- Generic worst-case work metric on `Comp`: takes `max` on `ite`/`caseOpt`/`caseSum` branches
and multiplies loop bodies by their static cap `K` (`iter`/`findM`/`anyM`/`mapM`/`consumeFirstM`/`foldM`). -/
@[expose] def astCompW (sp : AstCostSpec S O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Nat
  | _, _, .ret e => sp.cRet + astExprW sp e
  | _, _, .bind c k => sp.cBind + astCompW sp c + astCompW sp k
  | _, _, .sample s e => sp.cSample s + astExprW sp e
  | _, _, .query g e => sp.cQuery g + astExprW sp e
  | _, _, .ite e c d => sp.cCIte + astExprW sp e + max (astCompW sp c) (astCompW sp d)
  | _, _, .caseOpt e c d => sp.cCCaseOpt + astExprW sp e + max (astCompW sp c) (astCompW sp d)
  | _, _, .caseSum e c d => sp.cCCaseSum + astExprW sp e + max (astCompW sp c) (astCompW sp d)
  | _, _, .iter k e b => sp.cIter k + astExprW sp e + k * astCompW sp b
  | _, _, .findM k e b => sp.cFindM k + astExprW sp e + k * astCompW sp b
  | _, _, .anyM k e b => sp.cAnyM k + astExprW sp e + k * astCompW sp b
  | _, _, .mapM k e b => sp.cMapM k + astExprW sp e + k * astCompW sp b
  | _, _, .consumeFirstM k l p mk => sp.cConsumeFirstM k + astExprW sp l + k * (astCompW sp p + astExprW sp mk)
  | _, _, .foldM k l z f => sp.cFoldM k + astExprW sp l + astExprW sp z + k * astCompW sp f

theorem astExprW_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      astExprW sp (e.renameM r) = astExprW sp e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, r, _, .op _ a | _, _, r, _, .not a | _, _, r, _, .fst a | _, _, r, _, .snd a
  | _, _, r, _, .inl a | _, _, r, _, .inr a | _, _, r, _, .some a | _, _, r, _, .len a
  | _, _, r, _, .tconst a | _, _, r, _, .mulK _ a | _, _, r, _, .divK _ a
  | _, _, r, _, .modK _ a => by
      dsimp only [Expr.renameM, astExprW]; rw [astExprW_renameM sp r a]
  | _, _, r, _, .add a b | _, _, r, _, .sub a b | _, _, r, _, .lt a b | _, _, r, _, .eqN a b
  | _, _, r, _, .and a b | _, _, r, _, .pair a b | _, _, r, _, .cons a b | _, _, r, _, .take a b
  | _, _, r, _, .tget a b | _, _, r, _, .appendL _ a b => by
      dsimp only [Expr.renameM, astExprW]
      rw [astExprW_renameM sp r a, astExprW_renameM sp r b]
  | _, _, r, _, .letE a b | _, _, r, _, .findB _ a b | _, _, r, _, .anyB _ a b
  | _, _, r, _, .mapB _ a b => by
      dsimp only [Expr.renameM, astExprW]
      rw [astExprW_renameM sp r a, astExprW_renameM sp (ReductionDsl.liftRen r) b]
  | _, _, r, _, .ite a b c | _, _, r, _, .tset a b c => by
      dsimp only [Expr.renameM, astExprW]
      rw [astExprW_renameM sp r a, astExprW_renameM sp r b, astExprW_renameM sp r c]
  | _, _, r, _, .caseOpt a b c => by
      dsimp only [Expr.renameM, astExprW]
      rw [astExprW_renameM sp r a, astExprW_renameM sp r b,
        astExprW_renameM sp (ReductionDsl.liftRen r) c]
  | _, _, r, _, .caseSum a b c => by
      dsimp only [Expr.renameM, astExprW]
      rw [astExprW_renameM sp r a, astExprW_renameM sp (ReductionDsl.liftRen r) b,
        astExprW_renameM sp (ReductionDsl.liftRen r) c]
  | _, _, r, _, .foldrB _ a b c => by
      dsimp only [Expr.renameM, astExprW]
      rw [astExprW_renameM sp r a, astExprW_renameM sp r b,
        astExprW_renameM sp (ReductionDsl.liftRen (ReductionDsl.liftRen r)) c]

theorem astCompW_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      astCompW sp (c.renameM r) = astCompW sp c
  | _, _, r, _, .ret e | _, _, r, _, .sample _ e | _, _, r, _, .query _ e => by
      dsimp only [Comp.renameM, astCompW]; rw [astExprW_renameM sp r e]
  | _, _, r, _, .bind c k => by
      dsimp only [Comp.renameM, astCompW]
      rw [astCompW_renameM sp r c, astCompW_renameM sp (ReductionDsl.liftRen r) k]
  | _, _, r, _, .ite e c d => by
      dsimp only [Comp.renameM, astCompW]
      rw [astExprW_renameM sp r e, astCompW_renameM sp r c, astCompW_renameM sp r d]
  | _, _, r, _, .caseOpt e c d => by
      dsimp only [Comp.renameM, astCompW]
      rw [astExprW_renameM sp r e, astCompW_renameM sp r c,
        astCompW_renameM sp (ReductionDsl.liftRen r) d]
  | _, _, r, _, .caseSum e c d => by
      dsimp only [Comp.renameM, astCompW]
      rw [astExprW_renameM sp r e, astCompW_renameM sp (ReductionDsl.liftRen r) c,
        astCompW_renameM sp (ReductionDsl.liftRen r) d]
  | _, _, r, _, .iter _ e b | _, _, r, _, .findM _ e b | _, _, r, _, .anyM _ e b
  | _, _, r, _, .mapM _ e b => by
      dsimp only [Comp.renameM, astCompW]
      rw [astExprW_renameM sp r e, astCompW_renameM sp (ReductionDsl.liftRen r) b]
  | _, _, r, _, .consumeFirstM _ l p mk => by
      dsimp only [Comp.renameM, astCompW]
      rw [astExprW_renameM sp r l, astCompW_renameM sp (ReductionDsl.liftRen r) p,
        astExprW_renameM sp (ReductionDsl.liftRen r) mk]
  | _, _, r, _, .foldM _ l z f => by
      dsimp only [Comp.renameM, astCompW]
      rw [astExprW_renameM sp r l, astExprW_renameM sp r z,
        astCompW_renameM sp (ReductionDsl.liftRen (ReductionDsl.liftRen r)) f]

theorem astExprW_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (h : astExprW sp e ≤ n) : astExprW sp (e.renameM r) ≤ n := by
  rw [astExprW_renameM]; exact h

theorem astCompW_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} {c : Comp O I Γ t} {n : Nat}
    (h : astCompW sp c ≤ n) : astCompW sp (c.renameM r) ≤ n := by
  rw [astCompW_renameM]; exact h

theorem nat_add_max2_le {c e a b nc ne na nb nm n : Nat}
    (hc : c ≤ nc) (he : e ≤ ne) (ha : a ≤ na) (hb : b ≤ nb)
    (hm1 : na ≤ nm) (hm2 : nb ≤ nm) (hs : nc + ne + nm ≤ n) :
    c + e + max a b ≤ n := by
  have hm : max a b ≤ nm := Nat.max_le.2 ⟨Nat.le_trans ha hm1, Nat.le_trans hb hm2⟩
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hc he) hm) hs

theorem nat_add_mul_le {c e b nc ne k nb n : Nat}
    (hc : c ≤ nc) (he : e ≤ ne) (hb : b ≤ nb) (hs : nc + ne + k * nb ≤ n) :
    c + e + k * b ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add hc he) (Nat.mul_le_mul_left k hb)) hs

theorem nat_add2_mul_le {c e1 e2 b nc n1 n2 k nb n : Nat}
    (hc : c ≤ nc) (h1 : e1 ≤ n1) (h2 : e2 ≤ n2) (hb : b ≤ nb)
    (hs : nc + n1 + n2 + k * nb ≤ n) :
    c + e1 + e2 + k * b ≤ n :=
  Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc h1) h2) (Nat.mul_le_mul_left k hb)) hs

theorem nat_add_mul_add_le {c l p mk nc nl k np nmk n : Nat}
    (hc : c ≤ nc) (hl : l ≤ nl) (hp : p ≤ np) (hmk : mk ≤ nmk)
    (hs : nc + nl + k * (np + nmk) ≤ n) :
    c + l + k * (p + mk) ≤ n :=
  Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add hc hl) (Nat.mul_le_mul_left k (Nat.add_le_add hp hmk))) hs

end MetricDefs

end Computational.Proofs.WordRAM.Compile.Auto.AstMetric
