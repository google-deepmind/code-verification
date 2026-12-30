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

@[expose] def astExprM (sp : AstCostSpec S O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ => sp.cVar | _, _, .unit => sp.cUnit | _, _, .bool _ => sp.cBool
  | _, _, .nat n => sp.cNat n | _, _, .none => sp.cNone | _, _, .nil => sp.cNil
  | _, _, .op o a => sp.cOp o + astExprM sp a | _, _, .not a => sp.cNot + astExprM sp a
  | _, _, .fst a => sp.cFst + astExprM sp a | _, _, .snd a => sp.cSnd + astExprM sp a
  | _, _, .inl a => sp.cInl + astExprM sp a | _, _, .inr a => sp.cInr + astExprM sp a
  | _, _, .some a => sp.cSome + astExprM sp a | _, _, .len a => sp.cLen + astExprM sp a
  | _, _, .tconst a => sp.cTconst + astExprM sp a
  | _, _, .mulK k a => sp.cMulK k + astExprM sp a | _, _, .divK k a => sp.cDivK k + astExprM sp a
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
  | _, _, .foldrB _ c a b => exprQFree qOp c && exprQFree qOp a && exprQFree qOp b

@[expose] def astExprQF (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Nat :=
  if exprQFree qOp e then astExprM spT e else
  match e with
  | .var _ => spM.cVar | .unit => spM.cUnit | .bool _ => spM.cBool
  | .nat n => spM.cNat n | .none => spM.cNone | .nil => spM.cNil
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
  | .ite c a b =>
      spM.cIte + astExprQF qOp spT spM c + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .caseOpt e n s =>
      spM.cCaseOpt + astExprQF qOp spT spM e + astExprQF qOp spT spM n + astExprQF qOp spT spM s
  | .caseSum e l r =>
      spM.cCaseSum + astExprQF qOp spT spM e + astExprQF qOp spT spM l + astExprQF qOp spT spM r
  | .tset m i v =>
      spM.cTset + astExprQF qOp spT spM m + astExprQF qOp spT spM i + astExprQF qOp spT spM v
  | .foldrB k l z f =>
      spM.cFoldrB k + astExprQF qOp spT spM l + astExprQF qOp spT spM z + astExprQF qOp spT spM f

@[expose] def astCompQF (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => spM.cRet + astExprQF qOp spT spM e
  | _, _, .bind c k => spM.cBind + astCompQF qOp spT spM c + astCompQF qOp spT spM k
  | _, _, .ite b c d => (if exprQFree qOp b then spT.cCIte else spM.cCIte) +
      astExprQF qOp spT spM b + astCompQF qOp spT spM c + astCompQF qOp spT spM d
  | _, _, .caseOpt e n s => (if exprQFree qOp e then spT.cCCaseOpt else spM.cCCaseOpt) +
      astExprQF qOp spT spM e + astCompQF qOp spT spM n + astCompQF qOp spT spM s
  | _, _, .caseSum e l r => (if exprQFree qOp e then spT.cCCaseSum else spM.cCCaseSum) +
      astExprQF qOp spT spM e + astCompQF qOp spT spM l + astCompQF qOp spT spM r
  | _, _, .sample s e => spM.cSample s + astExprQF qOp spT spM e
  | _, _, .query g e => spM.cQuery g + astExprQF qOp spT spM e
  | _, _, .iter n e b => (if exprQFree qOp e then spT.cIter n else spM.cIter n) +
      astExprQF qOp spT spM e + astCompQF qOp spT spM b
  | _, _, .findM k l p => (if exprQFree qOp l then spT.cFindM k else spM.cFindM k) +
      astExprQF qOp spT spM l + astCompQF qOp spT spM p
  | _, _, .anyM k l p => (if exprQFree qOp l then spT.cAnyM k else spM.cAnyM k) +
      astExprQF qOp spT spM l + astCompQF qOp spT spM p
  | _, _, .mapM k l f => (if exprQFree qOp l then spT.cMapM k else spM.cMapM k) +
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
  intro Γ t e; induction e <;> (unfold astExprQF; split_ifs)
  all_goals try exact Nat.le_refl _
  all_goals dsimp only [astExprM]; repeat apply Nat.add_le_add
  all_goals first
    | assumption | exact hTM.leVar | exact hTM.leUnit | exact hTM.leBool | exact hTM.leNat _
    | exact hTM.leNone | exact hTM.leNil | exact hTM.leOp _ | exact hTM.leNot | exact hTM.leFst
    | exact hTM.leSnd | exact hTM.leInl | exact hTM.leInr | exact hTM.leSome | exact hTM.leLen
    | exact hTM.leTconst | exact hTM.leMulK _ | exact hTM.leDivK _ | exact hTM.leModK _
    | exact hTM.leAdd | exact hTM.leSub | exact hTM.leLt | exact hTM.leEqN | exact hTM.leAnd
    | exact hTM.lePair | exact hTM.leCons | exact hTM.leTake | exact hTM.leTget
    | exact hTM.leLetE | exact hTM.leAppendL _ | exact hTM.leFindB _ | exact hTM.leAnyB _
    | exact hTM.leMapB _ | exact hTM.leIte | exact hTM.leCaseOpt | exact hTM.leCaseSum
    | exact hTM.leTset | exact hTM.leFoldrB _

/-! ## §3. Universal Preservation Across `renameM`, `reSampC`, `qFree`, & `ExprOps`/`CompOps` -/

theorem astExprM_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      astExprM sp (e.renameM r) = astExprM sp e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, astExprM] <;> simp only [*]

theorem astCompM_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (c : Comp O I Γ t),
      astCompM sp (c.renameM r) = astCompM sp c := by
  intro Γ Δ r t c; revert r
  induction c generalizing Δ <;> intro r <;>
    dsimp only [Comp.renameM, astCompM] <;> simp only [astExprM_renameM, *]

theorem exprQFree_renameM (qOp : O.Op → Bool) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      exprQFree qOp (e.renameM r) = exprQFree qOp e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, exprQFree] <;> simp only [*]

theorem astExprQF_renameM (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      astExprQF qOp spT spM (e.renameM r) = astExprQF qOp spT spM e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;>
    (unfold astExprQF; rw [exprQFree_renameM]; split_ifs)
  all_goals try exact astExprM_renameM spT r _
  all_goals dsimp only [Expr.renameM]
  all_goals simp only [*]

theorem astCompQF_renameM (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (c : Comp O I Γ t),
      astCompQF qOp spT spM (c.renameM r) = astCompQF qOp spT spM c := by
  intro Γ Δ r t c; revert r
  induction c generalizing Δ <;> intro r <;>
    dsimp only [Comp.renameM, astCompQF] <;> simp only [exprQFree_renameM, astExprQF_renameM, *]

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
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), astExprM (sp.reSamp f) e = astExprM sp e := by
  intro Γ t e; induction e <;> (dsimp only [astExprM]; try simp only [*]); all_goals rfl

theorem astCompM_reSampC (sp : AstCostSpec S O I) (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (sp.reSamp f) (reSampC f c) = astCompM sp c := by
  intro Γ t c
  induction c with
  | sample s e => exact congrArg (sp.cSample s + ·) (astExprM_reSamp sp f e)
  | query g e => exact congrArg (sp.cQuery g + ·) (astExprM_reSamp sp f e)
  | _ => simp only [reSampC, astCompM, astExprM_reSamp, *]; rfl

theorem qFree_renameM {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      qFree tbl (e.renameM r) = qFree tbl e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, qFree] <;> simp only [*]

theorem exprOps_renameM {P : O.Op → Prop} :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      ExprOps P (e.renameM r) ↔ ExprOps P e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, ExprOps] <;> simp only [*]

theorem compOps_renameM {P : O.Op → Prop} :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (c : Comp O I Γ t),
      CompOps P (c.renameM r) ↔ CompOps P c := by
  intro Γ Δ r t c; revert r
  induction c generalizing Δ <;> intro r <;>
    dsimp only [Comp.renameM, CompOps] <;> simp only [exprOps_renameM, *]

/-! ## §4. O(1) Structural Cut & Branch-Max Lemmas for `MetaM` O(|DAG|) Tactic Synthesis -/

theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem nat_add1_le {c x nc nx n : Nat} (hc : c ≤ nc) (hx : x ≤ nx) (hs : nc + nx ≤ n) :
    c + x ≤ n := Nat.le_trans (Nat.add_le_add hc hx) hs

theorem nat_add2_le {c x y nc nx ny n : Nat} (hc : c ≤ nc) (hx : x ≤ nx) (hy : y ≤ ny)
    (hs : nc + nx + ny ≤ n) : c + x + y ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add hc hx) hy) hs

theorem nat_add3_le {c x y z nc nx ny nz n : Nat}
    (hc : c ≤ nc) (hx : x ≤ nx) (hy : y ≤ ny) (hz : z ≤ nz) (hs : nc + nx + ny + nz ≤ n) :
    c + x + y + z ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc hx) hy) hz) hs

theorem metric_ite_le {α : Type _} (f : α → Nat) {P : Prop} [Decidable P] {a b : α} {n1 n2 n : Nat}
    (h1 : f a ≤ n1) (h2 : f b ≤ n2) (hm1 : n1 ≤ n) (hm2 : n2 ≤ n) :
    f (if P then a else b) ≤ n := by
  split_ifs; · exact Nat.le_trans h1 hm1
  · exact Nat.le_trans h2 hm2

theorem metric_dite_le {α : Type _} (f : α → Nat) {P : Prop} [Decidable P]
    {a : P → α} {b : ¬ P → α} {n1 n2 n : Nat}
    (h1 : ∀ h, f (a h) ≤ n1) (h2 : ∀ h, f (b h) ≤ n2) (hm1 : n1 ≤ n) (hm2 : n2 ≤ n) :
    f (if h : P then a h else b h) ≤ n := by
  split_ifs with h; · exact Nat.le_trans (h1 h) hm1
  · exact Nat.le_trans (h2 h) hm2

theorem metric_cond_le {α : Type _} (f : α → Nat) {b : Bool} {a1 a2 : α} {n1 n2 n : Nat}
    (h1 : f a1 ≤ n1) (h2 : f a2 ≤ n2) (hm1 : n1 ≤ n) (hm2 : n2 ≤ n) :
    f (cond b a1 a2) ≤ n := by
  cases b; · exact Nat.le_trans h2 hm2
  · exact Nat.le_trans h1 hm1

theorem metric_bool_casesOn_le {α : Type _} (f : α → Nat) (b : Bool) {a0 a1 : α} {n0 n1 n : Nat}
    (h0 : f a0 ≤ n0) (h1 : f a1 ≤ n1) (hm0 : n0 ≤ n) (hm1 : n1 ≤ n) :
    f (Bool.casesOn (motive := fun _ => α) b a0 a1) ≤ n := by
  cases b; · exact Nat.le_trans h0 hm0
  · exact Nat.le_trans h1 hm1

theorem metric_option_casesOn_le {β α : Type _} (f : α → Nat) (o : Option β)
    {a0 : α} {a1 : β → α} {n0 n1 n : Nat}
    (h0 : f a0 ≤ n0) (h1 : ∀ x, f (a1 x) ≤ n1) (hm0 : n0 ≤ n) (hm1 : n1 ≤ n) :
    f (Option.casesOn (motive := fun _ => α) o a0 a1) ≤ n := by
  cases o with
  | none => exact Nat.le_trans h0 hm0
  | some x => exact Nat.le_trans (h1 x) hm1

theorem metric_sum_casesOn_le {β γ α : Type _} (f : α → Nat) (s : β ⊕ γ)
    {a0 : β → α} {a1 : γ → α} {n0 n1 n : Nat}
    (h0 : ∀ x, f (a0 x) ≤ n0) (h1 : ∀ y, f (a1 y) ≤ n1) (hm0 : n0 ≤ n) (hm1 : n1 ≤ n) :
    f (Sum.casesOn (motive := fun _ => α) s a0 a1) ≤ n := by
  cases s with
  | inl x => exact Nat.le_trans (h0 x) hm0
  | inr y => exact Nat.le_trans (h1 y) hm1

theorem astExprM_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (h : astExprM sp e ≤ n) : astExprM sp (e.renameM r) ≤ n := by rw [astExprM_renameM]; exact h

theorem astCompM_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {c : Comp O I Γ t} {n : Nat}
    (h : astCompM sp c ≤ n) : astCompM sp (c.renameM r) ≤ n := by rw [astCompM_renameM]; exact h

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

theorem exprQFree_op_true {qOp : O.Op → Bool} {Γ} {o : O.Op} {a : Expr O Γ (O.dom o)}
    (ho : qOp o = false) (ha : exprQFree qOp a = true) : exprQFree qOp (.op o a) = true := by
  dsimp only [exprQFree]; rw [ho, ha]; rfl

theorem exprQFree_and2_true {b1 b2 : Bool} (h1 : b1 = true) (h2 : b2 = true) :
    (b1 && b2) = true := by rw [h1, h2]; rfl

theorem exprQFree_and3_true {b1 b2 b3 : Bool} (h1 : b1 = true) (h2 : b2 = true) (h3 : b3 = true) :
    (b1 && b2 && b3) = true := by rw [h1, h2, h3]; rfl

theorem exprQFree_ite_true {qOp : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S}
    (p : Prop) [Decidable p] {a b : Expr O Γ t}
    (ha : exprQFree qOp a = true) (hb : exprQFree qOp b = true) :
    exprQFree qOp (if p then a else b) = true := by split_ifs <;> assumption

theorem exprQFree_cond_true {qOp : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S}
    (c : Bool) {a b : Expr O Γ t}
    (ha : exprQFree qOp a = true) (hb : exprQFree qOp b = true) :
    exprQFree qOp (cond c a b) = true := by cases c <;> assumption

theorem astExprQF_of_qFree_le {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (hqf : exprQFree qOp e = true) (ht : astExprM spT e ≤ n) :
    astExprQF qOp spT spM e ≤ n := by unfold astExprQF; rw [hqf]; exact ht

private theorem astExprQF_ite1_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM)
    {Γ Γ₁ t t₁} {e : Expr O Γ t} {a : Expr O Γ₁ t₁} {cT cM nc na n : Nat}
    (hct : cT ≤ cM) (hc : cM ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n)
    (heq : astExprQF (I := I) qOp spT spM e =
      if exprQFree qOp e then cT + astExprM spT a else cM + astExprQF qOp spT spM a) :
    astExprQF qOp spT spM e ≤ n := by
  rw [heq]; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hct (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

private theorem astExprQF_ite2_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM)
    {Γ Γ₁ Γ₂ t t₁ t₂} {e : Expr O Γ t} {a₁ : Expr O Γ₁ t₁} {a₂ : Expr O Γ₂ t₂}
    {cT cM nc n₁ n₂ n : Nat} (hct : cT ≤ cM) (hc : cM ≤ nc)
    (h₁ : astExprQF (I := I) qOp spT spM a₁ ≤ n₁) (h₂ : astExprQF qOp spT spM a₂ ≤ n₂)
    (hs : nc + n₁ + n₂ ≤ n)
    (heq : astExprQF (I := I) qOp spT spM e =
      if exprQFree qOp e then cT + astExprM spT a₁ + astExprM spT a₂
      else cM + astExprQF qOp spT spM a₁ + astExprQF qOp spT spM a₂) :
    astExprQF qOp spT spM e ≤ n := by
  rw [heq]; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hct (astExprM_le_astExprQF hTM a₁))
      (astExprM_le_astExprQF hTM a₂)) (nat_add2_le hc h₁ h₂ hs)
  · exact nat_add2_le hc h₁ h₂ hs

private theorem astExprQF_ite3_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM)
    {Γ Γ₁ Γ₂ Γ₃ t t₁ t₂ t₃} {e : Expr O Γ t} {a₁ : Expr O Γ₁ t₁} {a₂ : Expr O Γ₂ t₂}
    {a₃ : Expr O Γ₃ t₃} {cT cM nc n₁ n₂ n₃ n : Nat} (hct : cT ≤ cM) (hc : cM ≤ nc)
    (h₁ : astExprQF (I := I) qOp spT spM a₁ ≤ n₁) (h₂ : astExprQF qOp spT spM a₂ ≤ n₂)
    (h₃ : astExprQF qOp spT spM a₃ ≤ n₃) (hs : nc + n₁ + n₂ + n₃ ≤ n)
    (heq : astExprQF (I := I) qOp spT spM e =
      if exprQFree qOp e then cT + astExprM spT a₁ + astExprM spT a₂ + astExprM spT a₃
      else cM + astExprQF qOp spT spM a₁ + astExprQF qOp spT spM a₂ + astExprQF qOp spT spM a₃) :
    astExprQF qOp spT spM e ≤ n := by
  rw [heq]; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hct
      (astExprM_le_astExprQF hTM a₁)) (astExprM_le_astExprQF hTM a₂))
      (astExprM_le_astExprQF hTM a₃)) (nat_add3_le hc h₁ h₂ h₃ hs)
  · exact nat_add3_le hc h₁ h₂ h₃ hs

private theorem ite_cost_le {b : Bool} {cT cM nc : Nat} (hct : cT ≤ cM) (hc : cM ≤ nc) :
    (if b then cT else cM) ≤ nc := by split_ifs; · exact Nat.le_trans hct hc
                                      · exact hc

local macro "mk_qf1" nm:ident cf:ident lf:ident a:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nc na n : Nat}
      (hc : spM.$cf ≤ nc) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hs : nc + na ≤ n) : astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite1_le hTM hTM.$lf hc ha hs rfl)

local macro "mk_qf1k" nm:ident cf:ident lf:ident k:ident a:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nc na n : Nat}
      (hc : spM.$cf $k ≤ nc) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hs : nc + na ≤ n) : astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite1_le hTM (hTM.$lf $k) hc ha hs rfl)

local macro "mk_qf2" nm:ident cf:ident lf:ident a:ident b:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nc na nb n : Nat}
      (hc : spM.$cf ≤ nc) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hb : astExprQF qOp spT spM $b ≤ nb) (hs : nc + na + nb ≤ n) :
      astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite2_le hTM hTM.$lf hc ha hb hs rfl)

local macro "mk_qf2k" nm:ident cf:ident lf:ident k:ident a:ident b:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nc na nb n : Nat}
      (hc : spM.$cf $k ≤ nc) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hb : astExprQF qOp spT spM $b ≤ nb) (hs : nc + na + nb ≤ n) :
      astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite2_le hTM (hTM.$lf $k) hc ha hb hs rfl)

local macro "mk_qf3" nm:ident cf:ident lf:ident a:ident b:ident c:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nk na nb nc n : Nat}
      (hk : spM.$cf ≤ nk) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hb : astExprQF qOp spT spM $b ≤ nb) (hc : astExprQF qOp spT spM $c ≤ nc)
      (hsum : nk + na + nb + nc ≤ n) : astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite3_le hTM hTM.$lf hk ha hb hc hsum rfl)

mk_qf1k astExprQF_op_le cOp leOp o a {Γ} {o : O.Op} {a : Expr O Γ (O.dom o)} : (.op o a)
mk_qf1 astExprQF_not_le cNot leNot a {Γ} {a : Expr O Γ .bool} : (.not a)
mk_qf1 astExprQF_fst_le cFst leFst a {Γ t₁ t₂} {a : Expr O Γ (.prod t₁ t₂)} : (.fst a)
mk_qf1 astExprQF_snd_le cSnd leSnd a {Γ t₁ t₂} {a : Expr O Γ (.prod t₁ t₂)} : (.snd a)
mk_qf1 astExprQF_inl_le cInl leInl a {Γ t₁ t₂} {a : Expr O Γ t₁} : (.inl (u := t₂) a)
mk_qf1 astExprQF_inr_le cInr leInr a {Γ t₁ t₂} {a : Expr O Γ t₂} : (.inr (t := t₁) a)
mk_qf1 astExprQF_some_le cSome leSome a {Γ t} {a : Expr O Γ t} : (.some a)
mk_qf1 astExprQF_len_le cLen leLen a {Γ t} {a : Expr O Γ (.list t)} : (.len a)
mk_qf1 astExprQF_tconst_le cTconst leTconst a {Γ t} {a : Expr O Γ t} : (.tconst a)
mk_qf1k astExprQF_mulK_le cMulK leMulK k a {Γ} {k : Nat} {a : Expr O Γ .nat} : (.mulK k a)
mk_qf1k astExprQF_divK_le cDivK leDivK k a {Γ} {k : Nat} {a : Expr O Γ .nat} : (.divK k a)
mk_qf1k astExprQF_modK_le cModK leModK k a {Γ} {k : Nat} {a : Expr O Γ .nat} : (.modK k a)
mk_qf2 astExprQF_add_le cAdd leAdd a b {Γ} {a b : Expr O Γ .nat} : (.add a b)
mk_qf2 astExprQF_sub_le cSub leSub a b {Γ} {a b : Expr O Γ .nat} : (.sub a b)
mk_qf2 astExprQF_lt_le cLt leLt a b {Γ} {a b : Expr O Γ .nat} : (.lt a b)
mk_qf2 astExprQF_eqN_le cEqN leEqN a b {Γ} {a b : Expr O Γ .nat} : (.eqN a b)
mk_qf2 astExprQF_and_le cAnd leAnd a b {Γ} {a b : Expr O Γ .bool} : (.and a b)
mk_qf2 astExprQF_pair_le cPair lePair a b {Γ t₁ t₂} {a : Expr O Γ t₁} {b : Expr O Γ t₂} : (.pair a b)
mk_qf2 astExprQF_cons_le cCons leCons a b {Γ t} {a : Expr O Γ t} {b : Expr O Γ (.list t)} : (.cons a b)
mk_qf2 astExprQF_take_le cTake leTake a b {Γ t} {a : Expr O Γ .nat} {b : Expr O Γ (.list t)} : (.take a b)
mk_qf2 astExprQF_tget_le cTget leTget m i {Γ t} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} : (.tget m i)
mk_qf2 astExprQF_letE_le cLetE leLetE a b {Γ t₁ t₂} {a : Expr O Γ t₁} {b : Expr O (t₁ :: Γ) t₂} : (.letE a b)
mk_qf2k astExprQF_appendL_le cAppendL leAppendL k a b {Γ t} {k : Nat} {a b : Expr O Γ (.list t)} : (.appendL k a b)
mk_qf2k astExprQF_findB_le cFindB leFindB k l p {Γ t} {k : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool} : (.findB k l p)
mk_qf2k astExprQF_anyB_le cAnyB leAnyB k l p {Γ t} {k : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool} : (.anyB k l p)
mk_qf2k astExprQF_mapB_le cMapB leMapB k l f {Γ t₁ t₂} {k : Nat} {l : Expr O Γ (.list t₁)} {f : Expr O (t₁ :: Γ) t₂} : (.mapB k l f)
mk_qf3 astExprQF_ite_le cIte leIte c a b {Γ t} {c : Expr O Γ .bool} {a b : Expr O Γ t} : (.ite c a b)
mk_qf3 astExprQF_caseOpt_le cCaseOpt leCaseOpt e en es {Γ t u} {e : Expr O Γ (.opt t)} {en : Expr O Γ u} {es : Expr O (t :: Γ) u} : (.caseOpt e en es)
mk_qf3 astExprQF_caseSum_le cCaseSum leCaseSum e el er {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)} {el : Expr O (t₁ :: Γ) u} {er : Expr O (t₂ :: Γ) u} : (.caseSum e el er)
mk_qf3 astExprQF_tset_le cTset leTset m i v {Γ t} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {v : Expr O Γ t} : (.tset m i v)

theorem astExprQF_foldrB_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM)
    {Γ t u} {k : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Expr O (t :: u :: Γ) u}
    {nk nl nz nf n : Nat} (hk : spM.cFoldrB k ≤ nk) (hl : astExprQF (I := I) qOp spT spM l ≤ nl)
    (hz : astExprQF qOp spT spM z ≤ nz) (hf : astExprQF qOp spT spM f ≤ nf)
    (hsum : nk + nl + nz + nf ≤ n) : astExprQF qOp spT spM (.foldrB k l z f) ≤ n :=
  astExprQF_ite3_le hTM (hTM.leFoldrB k) hk hl hz hf hsum rfl

local macro "mk_cqf_branch" nmT:ident nmG:ident cf:ident lf:ident e:ident c1:ident c2:ident
    bs:bracketedBinder* ":" cm:term : command => `(
  theorem $nmT {qOp spT spM} $bs* {nk ne n1 n2 n : Nat} (hqf : exprQFree qOp $e = true)
      (hk : spT.$cf ≤ nk) (he : astExprM spT $e ≤ ne)
      (h1 : astCompQF qOp spT spM $c1 ≤ n1) (h2 : astCompQF qOp spT spM $c2 ≤ n2)
      (hsum : nk + ne + n1 + n2 ≤ n) : astCompQF qOp spT spM $cm ≤ n := by
    dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
    exact nat_add3_le hk (astExprQF_of_qFree_le hqf he) h1 h2 hsum
  theorem $nmG {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) $bs* {nk ne n1 n2 n : Nat}
      (hk : spM.$cf ≤ nk) (he : astExprQF qOp spT spM $e ≤ ne)
      (h1 : astCompQF qOp spT spM $c1 ≤ n1) (h2 : astCompQF qOp spT spM $c2 ≤ n2)
      (hsum : nk + ne + n1 + n2 ≤ n) : astCompQF qOp spT spM $cm ≤ n :=
    nat_add3_le (ite_cost_le hTM.$lf hk) he h1 h2 hsum)

local macro "mk_cqf_loop" nmT:ident nmG:ident cf:ident lf:ident k:ident e:ident b:ident
    bs:bracketedBinder* ":" cm:term : command => `(
  theorem $nmT {qOp spT spM} $bs* {nk ne nb n : Nat} (hqf : exprQFree qOp $e = true)
      (hk : spT.$cf $k ≤ nk) (he : astExprM spT $e ≤ ne)
      (hb : astCompQF qOp spT spM $b ≤ nb) (hs : nk + ne + nb ≤ n) :
      astCompQF qOp spT spM $cm ≤ n := by
    dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
    exact nat_add2_le hk (astExprQF_of_qFree_le hqf he) hb hs
  theorem $nmG {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) $bs* {nk ne nb n : Nat}
      (hk : spM.$cf $k ≤ nk) (he : astExprQF qOp spT spM $e ≤ ne)
      (hb : astCompQF qOp spT spM $b ≤ nb) (hs : nk + ne + nb ≤ n) :
      astCompQF qOp spT spM $cm ≤ n :=
    nat_add2_le (ite_cost_le (hTM.$lf $k) hk) he hb hs)

mk_cqf_branch astCompQF_ite_true_le astCompQF_ite_le cCIte leCIte b c d
  {Γ t} {b : Expr O Γ .bool} {c d : Comp O I Γ t} : (.ite b c d)
mk_cqf_branch astCompQF_caseOpt_true_le astCompQF_caseOpt_le cCCaseOpt leCCaseOpt e cn cs
  {Γ t u} {e : Expr O Γ (.opt t)} {cn : Comp O I Γ u} {cs : Comp O I (t :: Γ) u} : (.caseOpt e cn cs)
mk_cqf_branch astCompQF_caseSum_true_le astCompQF_caseSum_le cCCaseSum leCCaseSum e cl cr
  {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)} {cl : Comp O I (t₁ :: Γ) u} {cr : Comp O I (t₂ :: Γ) u} : (.caseSum e cl cr)

mk_cqf_loop astCompQF_iter_true_le astCompQF_iter_le cIter leIter nIter e b
  {Γ t} {nIter : Nat} {e : Expr O Γ t} {b : Comp O I (t :: Γ) t} : (.iter nIter e b)
mk_cqf_loop astCompQF_findM_true_le astCompQF_findM_le cFindM leFindM k l p
  {Γ t} {k : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} : (.findM k l p)
mk_cqf_loop astCompQF_anyM_true_le astCompQF_anyM_le cAnyM leAnyM k l p
  {Γ t} {k : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} : (.anyM k l p)
mk_cqf_loop astCompQF_mapM_true_le astCompQF_mapM_le cMapM leMapM k l f
  {Γ t₁ t₂} {k : Nat} {l : Expr O Γ (.list t₁)} {f : Comp O I (t₁ :: Γ) t₂} : (.mapM k l f)

theorem astCompQF_consumeFirstM_true_le {qOp spT spM} {Γ t} {k : Nat} {l : Expr O Γ (.list t)}
    {p : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t} {nk nl np nm n : Nat}
    (hqfl : exprQFree qOp l = true) (hqfm : exprQFree qOp mk = true)
    (hk : spT.cConsumeFirstM k ≤ nk) (hl : astExprM spT l ≤ nl)
    (hp : astCompQF qOp spT spM p ≤ np) (hm : astExprM spT mk ≤ nm)
    (hs : nk + nl + np + nm ≤ n) : astCompQF qOp spT spM (.consumeFirstM k l p mk) ≤ n := by
  dsimp only [astCompQF]; simp only [hqfl, hqfm, Bool.and_self, ↓reduceIte]
  exact nat_add3_le hk (astExprQF_of_qFree_le hqfl hl) hp (astExprQF_of_qFree_le hqfm hm) hs

theorem astCompQF_consumeFirstM_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t} {k : Nat}
    {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {nk nl np nm n : Nat} (hk : spM.cConsumeFirstM k ≤ nk)
    (hl : astExprQF qOp spT spM l ≤ nl) (hp : astCompQF qOp spT spM p ≤ np)
    (hm : astExprQF qOp spT spM mk ≤ nm) (hs : nk + nl + np + nm ≤ n) :
    astCompQF qOp spT spM (.consumeFirstM k l p mk) ≤ n :=
  nat_add3_le (ite_cost_le (hTM.leConsumeFirstM k) hk) hl hp hm hs

theorem astCompQF_foldM_true_le {qOp spT spM} {Γ t u} {k : Nat} {l : Expr O Γ (.list t)}
    {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u} {nk nl nz nf n : Nat}
    (hqfl : exprQFree qOp l = true) (hqfz : exprQFree qOp z = true)
    (hk : spT.cFoldM k ≤ nk) (hl : astExprM spT l ≤ nl) (hz : astExprM spT z ≤ nz)
    (hf : astCompQF qOp spT spM f ≤ nf) (hs : nk + nl + nz + nf ≤ n) :
    astCompQF qOp spT spM (.foldM k l z f) ≤ n := by
  dsimp only [astCompQF]; simp only [hqfl, hqfz, Bool.and_self, ↓reduceIte]
  exact nat_add3_le hk (astExprQF_of_qFree_le hqfl hl) (astExprQF_of_qFree_le hqfz hz) hf hs

theorem astCompQF_foldM_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t u} {k : Nat}
    {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u}
    {nk nl nz nf n : Nat} (hk : spM.cFoldM k ≤ nk) (hl : astExprQF qOp spT spM l ≤ nl)
    (hz : astExprQF qOp spT spM z ≤ nz) (hf : astCompQF qOp spT spM f ≤ nf)
    (hs : nk + nl + nz + nf ≤ n) : astCompQF qOp spT spM (.foldM k l z f) ≤ n :=
  nat_add3_le (ite_cost_le (hTM.leFoldM k) hk) hl hz hf hs

-- Standard `AstCostSpec` constructors for all common Reduction-DSL metrics:
@[expose] def varCountSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where cVar := 1

@[expose] def opWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) : AstCostSpec S O I where cOp := opW

@[expose] def qWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (qW : I.Tag → Nat) : AstCostSpec S O I where cQuery := qW

@[expose] def sqWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I where
  cSample := sW; cQuery := qW

@[expose] def smallCtrlSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := fun _ => 1; cQuery := fun _ => 1

@[expose] def loopCtrlSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cIter := fun _ => 1; cFindM := fun _ => 1; cAnyM := fun _ => 1
  cMapM := fun _ => 1; cConsumeFirstM := fun _ => 1; cFoldM := fun _ => 1

@[expose] def tightLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opL : O.Op → Nat) (sL : I.smp.Samp → Nat) (qL : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 6; cUnit := 4; cBool := 4; cNat := fun _ => 4; cNone := 4; cNil := 11; cOp := opL
  cNot := 8; cFst := 9; cSnd := 9; cInl := 16; cInr := 16; cSome := 16; cLen := 5; cTconst := 13
  cMulK := fun _ => 8; cDivK := fun _ => 8; cModK := fun _ => 8
  cAdd := 10; cSub := 10; cLt := 11; cEqN := 15; cAnd := 10
  cPair := 18; cCons := 28; cTake := 19; cTget := 26; cLetE := 6
  cAppendL := fun _ => 37; cFindB := fun _ => 49; cAnyB := fun _ => 52; cMapB := fun _ => 52
  cIte := 6; cCaseOpt := 21; cCaseSum := 39; cTset := 52; cFoldrB := fun _ => 38
  cRet := 0; cBind := 6; cCIte := 6; cCCaseOpt := 21; cCCaseSum := 39; cSample := sL; cQuery := qL
  cIter := fun _ => 28; cFindM := fun _ => 47; cAnyM := fun _ => 47; cMapM := fun _ => 52
  cConsumeFirstM := fun _ => 104; cFoldM := fun _ => 47

@[expose] def macroLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 6; cUnit := 4; cBool := 4; cNat := fun _ => 4; cNone := 4; cNil := 11; cOp := opW
  cNot := 20; cFst := 21; cSnd := 21; cInl := 28; cInr := 28; cSome := 28; cLen := 17; cTconst := 25
  cMulK := fun _ => 20; cDivK := fun _ => 20; cModK := fun _ => 20
  cAdd := 34; cSub := 34; cLt := 35; cEqN := 39; cAnd := 34
  cPair := 42; cCons := 52; cTake := 43; cTget := 50; cLetE := 6
  cAppendL := fun _ => 61; cFindB := fun _ => 59; cAnyB := fun _ => 59; cMapB := fun _ => 64
  cIte := 18; cCaseOpt := 33; cCaseSum := 51; cTset := 88; cFoldrB := fun _ => 181
  cRet := 0; cBind := 6; cCIte := 18; cCCaseOpt := 33; cCCaseSum := 51; cSample := sW; cQuery := qW
  cIter := fun _ => 40; cFindM := fun _ => 59; cAnyM := fun _ => 59; cMapM := fun _ => 64
  cConsumeFirstM := fun _ => 406; cFoldM := fun _ => 71

theorem tightLenSpec_compLe_macroLenSpec {opL opW : O.Op → Nat} {sL sW : I.smp.Samp → Nat}
    {qL qW : I.Tag → Nat} (hop : ∀ o, opL o ≤ opW o) :
    (tightLenSpec I opL sL qL).CompLe (macroLenSpec I opW sW qW) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros; exact Nat.le_of_ble_eq_true rfl

/-! ## §5. Generic Bad-Op Filter & Max/Loop-Weighted Work Metric (`astExprW`, `astCompW`) -/

@[expose] def badOpSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (p : O.Op → Bool) : AstCostSpec S O I where cOp o := if p o then 0 else 1

theorem exprOps_of_badOp_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (badOpSpec I p) e ≤ 0 → ExprOps (fun o => p o = true) e := by
  intro Γ t e h; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
      dsimp only [astExprM, badOpSpec] at h
      exact ⟨by cases hb : p o <;> simp [hb] at h ⊢, ih (Nat.le_trans (Nat.le_add_left _ _) h)⟩
  | _ =>
      dsimp only [astExprM, badOpSpec, ExprOps] at h ⊢
      simp only [Nat.zero_add, Nat.le_zero, Nat.add_eq_zero_iff] at h
      first | exact ‹∀ _, _› h.le | exact ⟨‹∀ _, _› h.1.le, ‹∀ _, _› h.2.le⟩
            | exact ⟨‹∀ _, _› h.1.1.le, ‹∀ _, _› h.1.2.le, ‹∀ _, _› h.2.le⟩

theorem compOps_of_badOp_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (badOpSpec I p) c ≤ 0 → CompOps (fun o => p o = true) c := by
  intro Γ t c h
  induction c <;> dsimp only [astCompM, badOpSpec, CompOps] at h ⊢ <;>
    simp only [Nat.zero_add, Nat.le_zero, Nat.add_eq_zero_iff] at h
  all_goals first
    | exact exprOps_of_badOp_zero (I := I) p _ h.le
    | exact ⟨‹∀ _, _› h.1.le, ‹∀ _, _› h.2.le⟩
    | exact ⟨exprOps_of_badOp_zero (I := I) p _ h.1.le, ‹∀ _, _› h.2.le⟩
    | exact ⟨exprOps_of_badOp_zero (I := I) p _ h.1.1.le, ‹∀ _, _› h.1.2.le, ‹∀ _, _› h.2.le⟩
    | exact ⟨exprOps_of_badOp_zero (I := I) p _ h.1.1.le, ‹∀ _, _› h.1.2.le,
        exprOps_of_badOp_zero (I := I) p _ h.2.le⟩
    | exact ⟨exprOps_of_badOp_zero (I := I) p _ h.1.1.le,
        exprOps_of_badOp_zero (I := I) p _ h.1.2.le, ‹∀ _, _› h.2.le⟩

@[expose] def astExprW (sp : AstCostSpec S O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Nat
  | _, _, .var _ => sp.cVar | _, _, .unit => sp.cUnit | _, _, .bool _ => sp.cBool
  | _, _, .nat n => sp.cNat n | _, _, .none => sp.cNone | _, _, .nil => sp.cNil
  | _, _, .op o a => sp.cOp o + astExprW sp a | _, _, .not a => sp.cNot + astExprW sp a
  | _, _, .fst a => sp.cFst + astExprW sp a | _, _, .snd a => sp.cSnd + astExprW sp a
  | _, _, .inl a => sp.cInl + astExprW sp a | _, _, .inr a => sp.cInr + astExprW sp a
  | _, _, .some a => sp.cSome + astExprW sp a | _, _, .len a => sp.cLen + astExprW sp a
  | _, _, .tconst a => sp.cTconst + astExprW sp a
  | _, _, .mulK k a => sp.cMulK k + astExprW sp a | _, _, .divK k a => sp.cDivK k + astExprW sp a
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
  | _, _, .consumeFirstM k l p mk =>
      sp.cConsumeFirstM k + astExprW sp l + k * (astCompW sp p + astExprW sp mk)
  | _, _, .foldM k l z f => sp.cFoldM k + astExprW sp l + astExprW sp z + k * astCompW sp f

theorem astExprW_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      astExprW sp (e.renameM r) = astExprW sp e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, astExprW] <;> simp only [*]

theorem astCompW_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      astCompW sp (c.renameM r) = astCompW sp c := by
  intro Γ Δ r t c; revert r
  induction c generalizing Δ <;> intro r <;>
    dsimp only [Comp.renameM, astCompW] <;> simp only [astExprW_renameM, *]

theorem astExprW_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (h : astExprW sp e ≤ n) : astExprW sp (e.renameM r) ≤ n := by rw [astExprW_renameM]; exact h

theorem astCompW_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} {c : Comp O I Γ t} {n : Nat}
    (h : astCompW sp c ≤ n) : astCompW sp (c.renameM r) ≤ n := by rw [astCompW_renameM]; exact h

theorem nat_add_max2_le {c e a b nc ne na nb nm n : Nat}
    (hc : c ≤ nc) (he : e ≤ ne) (ha : a ≤ na) (hb : b ≤ nb)
    (hm1 : na ≤ nm) (hm2 : nb ≤ nm) (hs : nc + ne + nm ≤ n) : c + e + max a b ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add hc he)
    (Nat.max_le.2 ⟨Nat.le_trans ha hm1, Nat.le_trans hb hm2⟩)) hs

theorem nat_add_mul_le {c e b nc ne k nb n : Nat}
    (hc : c ≤ nc) (he : e ≤ ne) (hb : b ≤ nb) (hs : nc + ne + k * nb ≤ n) :
    c + e + k * b ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add hc he) (Nat.mul_le_mul_left k hb)) hs

theorem nat_add2_mul_le {c e1 e2 b nc n1 n2 k nb n : Nat}
    (hc : c ≤ nc) (h1 : e1 ≤ n1) (h2 : e2 ≤ n2) (hb : b ≤ nb) (hs : nc + n1 + n2 + k * nb ≤ n) :
    c + e1 + e2 + k * b ≤ n :=
  Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc h1) h2) (Nat.mul_le_mul_left k hb)) hs

theorem nat_add_mul_add_le {c l p mk nc nl k np nmk n : Nat}
    (hc : c ≤ nc) (hl : l ≤ nl) (hp : p ≤ np) (hmk : mk ≤ nmk)
    (hs : nc + nl + k * (np + nmk) ≤ n) : c + l + k * (p + mk) ≤ n :=
  Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add hc hl) (Nat.mul_le_mul_left k (Nat.add_le_add hp hmk))) hs

/-! ## §6. Kernel-Fast Zero-`brecOn`, FVar-Free Nat & `ExprZero` Short-Circuit Lemmas -/

theorem nat_nle_of_ble {a b : Nat} (h : Nat.ble a b = true) : Nat.le a b := Nat.le_of_ble_eq_true h
theorem nat_nle_of_eq {a b : Nat} (h : a = b) : Nat.le a b := Nat.le_of_eq h
theorem nat_nle_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) : Nat.le a c := Nat.le_trans h1 h2
theorem nat_nle_add {a b c d : Nat} (h1 : Nat.le a b) (h2 : Nat.le c d) : Nat.le (Nat.add a c) (Nat.add b d) := Nat.add_le_add h1 h2
theorem nat_nle_add_right {a b : Nat} (h : Nat.le a b) (c : Nat) : Nat.le (Nat.add a c) (Nat.add b c) := Nat.add_le_add_right h c
theorem nat_nle_zero_add (a : Nat) : Nat.le (Nat.add 0 a) a := Nat.le_of_eq (Nat.zero_add a)
theorem nat_nle_add_zero (a : Nat) : Nat.le (Nat.add a 0) a := Nat.le_of_eq (Nat.add_zero a)
theorem nat_nle_mul_left (k : Nat) {a b : Nat} (h : Nat.le a b) : Nat.le (Nat.mul k a) (Nat.mul k b) := Nat.mul_le_mul_left k h
theorem nat_nle_zero_mul (a : Nat) : Nat.le (Nat.mul 0 a) 0 := Nat.le_of_eq (Nat.zero_mul a)
theorem nat_nle_mul_zero (k : Nat) : Nat.le (Nat.mul k 0) 0 := Nat.le_of_eq (Nat.mul_zero k)
theorem nat_nle_one_mul (a : Nat) : Nat.le (Nat.mul 1 a) a := Nat.le_of_eq (Nat.one_mul a)
theorem nat_nle_max_left (a b : Nat) : Nat.le a (max a b) := Nat.le_max_left a b
theorem nat_nle_max_right (a b : Nat) : Nat.le b (max a b) := Nat.le_max_right a b
theorem nat_nle_add_left_self (a b : Nat) : Nat.le a (Nat.add a b) := Nat.le_add_right a b
theorem nat_nle_add_right_self (a b : Nat) : Nat.le b (Nat.add a b) := Nat.le_add_left b a
theorem nat_nle_mul {a b c d : Nat} (h1 : Nat.le a b) (h2 : Nat.le c d) : Nat.le (Nat.mul a c) (Nat.mul b d) := Nat.mul_le_mul h1 h2
theorem nat_nle_add_assoc_lit (c1 c2 x s : Nat) (hs : Nat.add c1 c2 = s) : Nat.le (Nat.add c1 (Nat.add c2 x)) (Nat.add s x) := by subst hs; exact Nat.le_of_eq (Nat.add_assoc c1 c2 x).symm
theorem nat_nle_add_lit_right (c1 x c2 s : Nat) (hs : Nat.add c1 c2 = s) : Nat.le (Nat.add (Nat.add c1 x) c2) (Nat.add s x) := by subst hs; exact Nat.le_of_eq (Nat.add_right_comm c1 x c2)
theorem nat_nle_add_comm_lit (x c : Nat) : Nat.le (Nat.add x c) (Nat.add c x) := Nat.le_of_eq (Nat.add_comm x c)
theorem nat_nle_add_lit_add (c1 x c2 y s : Nat) (hs : Nat.add c1 c2 = s) : Nat.le (Nat.add (Nat.add c1 x) (Nat.add c2 y)) (Nat.add s (Nat.add x y)) := by subst hs; exact Nat.le_of_eq (Nat.add_add_add_comm c1 x c2 y)
theorem nat_nle_add_lit_sym (c1 x y : Nat) : Nat.le (Nat.add (Nat.add c1 x) y) (Nat.add c1 (Nat.add x y)) := Nat.le_of_eq (Nat.add_assoc c1 x y)
theorem nat_nle_add_sym_lit (x c2 y : Nat) : Nat.le (Nat.add x (Nat.add c2 y)) (Nat.add c2 (Nat.add x y)) := Nat.le_of_eq (Nat.add_left_comm x c2 y)

theorem nat_eq_add {a b na nb n : Nat} (ha : a = na) (hb : b = nb) (hs : Nat.add na nb = n) : Nat.add a b = n := by subst ha; subst hb; exact hs
theorem nat_eq_mul {a b na nb n : Nat} (ha : a = na) (hb : b = nb) (hs : Nat.mul na nb = n) : Nat.mul a b = n := by subst ha; subst hb; exact hs
theorem nat_eq_sub {a b na nb n : Nat} (ha : a = na) (hb : b = nb) (hs : Nat.sub na nb = n) : Nat.sub a b = n := by subst ha; subst hb; exact hs
theorem nat_eq_div {a b na nb n : Nat} (ha : a = na) (hb : b = nb) (hs : Nat.div na nb = n) : Nat.div a b = n := by subst ha; subst hb; exact hs
theorem nat_eq_mod {a b na nb n : Nat} (ha : a = na) (hb : b = nb) (hs : Nat.mod na nb = n) : Nat.mod a b = n := by subst ha; subst hb; exact hs
theorem nat_eq_pow {a b na nb n : Nat} (ha : a = na) (hb : b = nb) (hs : Nat.pow na nb = n) : Nat.pow a b = n := by subst ha; subst hb; exact hs
theorem nat_eq_succ {a na n : Nat} (ha : a = na) (hs : Nat.succ na = n) : Nat.succ a = n := by subst ha; exact hs
theorem nat_eq_max {a b na nb n : Nat} (ha : a = na) (hb : b = nb) (hs : max na nb = n) : max a b = n := by subst ha; subst hb; exact hs
theorem nat_eq_min {a b na nb n : Nat} (ha : a = na) (hb : b = nb) (hs : min na nb = n) : min a b = n := by subst ha; subst hb; exact hs

theorem metric_ite_nle {α : Type _} (f : α → Nat) {P : Prop} [Decidable P] {a b : α} {n1 n2 n : Nat} (h1 : Nat.le (f a) n1) (h2 : Nat.le (f b) n2) (hm1 : Nat.le n1 n) (hm2 : Nat.le n2 n) : Nat.le (f (if P then a else b)) n := metric_ite_le f h1 h2 hm1 hm2
theorem metric_dite_nle {α : Type _} (f : α → Nat) {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} {n1 n2 n : Nat} (h1 : ∀ h, Nat.le (f (a h)) n1) (h2 : ∀ h, Nat.le (f (b h)) n2) (hm1 : Nat.le n1 n) (hm2 : Nat.le n2 n) : Nat.le (f (if h : P then a h else b h)) n := metric_dite_le f h1 h2 hm1 hm2
theorem metric_cond_nle {α : Type _} (f : α → Nat) {b : Bool} {a1 a2 : α} {n1 n2 n : Nat} (h1 : Nat.le (f a1) n1) (h2 : Nat.le (f a2) n2) (hm1 : Nat.le n1 n) (hm2 : Nat.le n2 n) : Nat.le (f (cond b a1 a2)) n := metric_cond_le f h1 h2 hm1 hm2
theorem metric_bool_casesOn_nle {α : Type _} (f : α → Nat) (b : Bool) {a0 a1 : α} {n0 n1 n : Nat} (h0 : Nat.le (f a0) n0) (h1 : Nat.le (f a1) n1) (hm0 : Nat.le n0 n) (hm1 : Nat.le n1 n) : Nat.le (f (Bool.casesOn (motive := fun _ => α) b a0 a1)) n := metric_bool_casesOn_le f b h0 h1 hm0 hm1
theorem metric_option_casesOn_nle {β α : Type _} (f : α → Nat) (o : Option β) {a0 : α} {a1 : β → α} {n0 n1 n : Nat} (h0 : Nat.le (f a0) n0) (h1 : ∀ x, Nat.le (f (a1 x)) n1) (hm0 : Nat.le n0 n) (hm1 : Nat.le n1 n) : Nat.le (f (Option.casesOn (motive := fun _ => α) o a0 a1)) n := metric_option_casesOn_le f o h0 h1 hm0 hm1
theorem metric_sum_casesOn_nle {β γ α : Type _} (f : α → Nat) (s : β ⊕ γ) {a0 : β → α} {a1 : γ → α} {n0 n1 n : Nat} (h0 : ∀ x, Nat.le (f (a0 x)) n0) (h1 : ∀ y, Nat.le (f (a1 y)) n1) (hm0 : Nat.le n0 n) (hm1 : Nat.le n1 n) : Nat.le (f (Sum.casesOn (motive := fun _ => α) s a0 a1)) n := metric_sum_casesOn_le f s h0 h1 hm0 hm1

inductive AstCostSpec.ExprZero (sp : AstCostSpec S O I) : Prop
  | mk (zVar : sp.cVar = 0) (zUnit : sp.cUnit = 0) (zBool : sp.cBool = 0)
       (zNat : ∀ n, sp.cNat n = 0) (zNone : sp.cNone = 0) (zNil : sp.cNil = 0)
       (zOp : ∀ o, sp.cOp o = 0) (zNot : sp.cNot = 0) (zFst : sp.cFst = 0) (zSnd : sp.cSnd = 0)
       (zInl : sp.cInl = 0) (zInr : sp.cInr = 0) (zSome : sp.cSome = 0) (zLen : sp.cLen = 0)
       (zTconst : sp.cTconst = 0) (zMulK : ∀ k, sp.cMulK k = 0) (zDivK : ∀ k, sp.cDivK k = 0)
       (zModK : ∀ k, sp.cModK k = 0) (zAdd : sp.cAdd = 0) (zSub : sp.cSub = 0) (zLt : sp.cLt = 0)
       (zEqN : sp.cEqN = 0) (zAnd : sp.cAnd = 0) (zPair : sp.cPair = 0) (zCons : sp.cCons = 0)
       (zTake : sp.cTake = 0) (zTget : sp.cTget = 0) (zLetE : sp.cLetE = 0)
       (zAppendL : ∀ k, sp.cAppendL k = 0) (zFindB : ∀ k, sp.cFindB k = 0)
       (zAnyB : ∀ k, sp.cAnyB k = 0) (zMapB : ∀ k, sp.cMapB k = 0)
       (zIte : sp.cIte = 0) (zCaseOpt : sp.cCaseOpt = 0) (zCaseSum : sp.cCaseSum = 0)
       (zTset : sp.cTset = 0) (zFoldrB : ∀ k, sp.cFoldrB k = 0)

theorem astExprM_of_exprZero {sp : AstCostSpec S O I} (hz : sp.ExprZero)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Nat.le (astExprM sp e) 0 := by
  cases hz; refine Nat.le_of_eq ?_
  induction e <;> simp only [astExprM, *, Nat.add_zero]

theorem astExprW_of_exprZero {sp : AstCostSpec S O I} (hz : sp.ExprZero)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Nat.le (astExprW sp e) 0 := by
  cases hz; refine Nat.le_of_eq ?_
  induction e <;> simp only [astExprW, *, Nat.add_zero, Nat.mul_zero, Nat.max_self]

theorem astExprM_qWeightSpec_zero (qW : I.Tag → Nat) {Γ t} (e : Expr O Γ t) : Nat.le (astExprM (qWeightSpec I qW) e) 0 := Nat.le_of_eq (by induction e <;> simp only [astExprM, *, Nat.add_zero] <;> rfl)
theorem astExprM_sqWeightSpec_zero (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t} (e : Expr O Γ t) : Nat.le (astExprM (sqWeightSpec I sW qW) e) 0 := Nat.le_of_eq (by induction e <;> simp only [astExprM, *, Nat.add_zero] <;> rfl)
theorem astExprM_smallCtrlSpec_zero {Γ t} (e : Expr O Γ t) : Nat.le (astExprM (smallCtrlSpec S O I) e) 0 := Nat.le_of_eq (by induction e <;> simp only [astExprM, *, Nat.add_zero] <;> rfl)
theorem astExprM_loopCtrlSpec_zero {Γ t} (e : Expr O Γ t) : Nat.le (astExprM (loopCtrlSpec S O I) e) 0 := Nat.le_of_eq (by induction e <;> simp only [astExprM, *, Nat.add_zero] <;> rfl)
theorem astExprW_qWeightSpec_zero (qW : I.Tag → Nat) {Γ t} (e : Expr O Γ t) : Nat.le (astExprW (qWeightSpec I qW) e) 0 := Nat.le_of_eq (by induction e <;> simp only [astExprW, *, Nat.add_zero, Nat.mul_zero, Nat.max_self] <;> rfl)
theorem astExprW_sqWeightSpec_zero (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t} (e : Expr O Γ t) : Nat.le (astExprW (sqWeightSpec I sW qW) e) 0 := Nat.le_of_eq (by induction e <;> simp only [astExprW, *, Nat.add_zero, Nat.mul_zero, Nat.max_self] <;> rfl)
theorem astExprW_smallCtrlSpec_zero {Γ t} (e : Expr O Γ t) : Nat.le (astExprW (smallCtrlSpec S O I) e) 0 := Nat.le_of_eq (by induction e <;> simp only [astExprW, *, Nat.add_zero, Nat.mul_zero, Nat.max_self] <;> rfl)
theorem astExprW_loopCtrlSpec_zero {Γ t} (e : Expr O Γ t) : Nat.le (astExprW (loopCtrlSpec S O I) e) 0 := Nat.le_of_eq (by induction e <;> simp only [astExprW, *, Nat.add_zero, Nat.mul_zero, Nat.max_self] <;> rfl)

theorem astExprQF_of_qFree_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {n : Nat} (hqf : exprQFree qOp e = true) (ht : Nat.le (astExprM spT e) n) : Nat.le (astExprQF qOp spT spM e) n := astExprQF_of_qFree_le hqf ht
theorem astExprM_renameM_nle {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)} {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {e : Expr O Γ t} {n : Nat} (h : Nat.le (astExprM sp e) n) : Nat.le (astExprM sp (e.renameM r)) n := astExprM_renameM_le h
theorem astCompM_renameM_nle {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)} {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {c : Comp O I Γ t} {n : Nat} (h : Nat.le (astCompM sp c) n) : Nat.le (astCompM sp (c.renameM r)) n := astCompM_renameM_le h
theorem astExprQF_renameM_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ Δ : List (Ty S)} {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {e : Expr O Γ t} {n : Nat} (h : Nat.le (astExprQF qOp spT spM e) n) : Nat.le (astExprQF qOp spT spM (e.renameM r)) n := astExprQF_renameM_le h
theorem astCompQF_renameM_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ Δ : List (Ty S)} {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {c : Comp O I Γ t} {n : Nat} (h : Nat.le (astCompQF qOp spT spM c) n) : Nat.le (astCompQF qOp spT spM (c.renameM r)) n := astCompQF_renameM_le h
theorem astExprW_renameM_nle {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)} {r : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} {e : Expr O Γ t} {n : Nat} (h : Nat.le (astExprW sp e) n) : Nat.le (astExprW sp (e.renameM r)) n := astExprW_renameM_le h
theorem astCompW_renameM_nle {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)} {r : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} {c : Comp O I Γ t} {n : Nat} (h : Nat.le (astCompW sp c) n) : Nat.le (astCompW sp (c.renameM r)) n := astCompW_renameM_le h

local macro "mk_el0" nmM:ident nmW:ident nmQ:ident cf:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nmM {sp : AstCostSpec S O I} $bs* {n} (h : Nat.le sp.$cf n) :
      Nat.le (astExprM sp $e) n := h
  theorem $nmW {sp : AstCostSpec S O I} $bs* {n} (h : Nat.le sp.$cf n) :
      Nat.le (astExprW sp $e) n := h
  theorem $nmQ (qOp : O.Op → Bool) $bs* : exprQFree qOp $e = true := rfl)

local macro "mk_el1" nmM:ident nmW:ident nmQ:ident cf:ident a:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nmM {sp : AstCostSpec S O I} $bs* {nc na n}
      (hc : Nat.le sp.$cf nc) (ha : Nat.le (astExprM sp $a) na)
      (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp $e) n := nat_add1_le hc ha hs
  theorem $nmW {sp : AstCostSpec S O I} $bs* {nc na n}
      (hc : Nat.le sp.$cf nc) (ha : Nat.le (astExprW sp $a) na)
      (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprW sp $e) n := nat_add1_le hc ha hs
  theorem $nmQ (qOp : O.Op → Bool) $bs* (ha : exprQFree qOp $a = true) :
      exprQFree qOp $e = true := ha)

local macro "mk_el1k" nmM:ident nmW:ident nmQ:ident cf:ident k:ident a:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nmM {sp : AstCostSpec S O I} $bs* {nc na n}
      (hc : Nat.le (sp.$cf $k) nc) (ha : Nat.le (astExprM sp $a) na)
      (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp $e) n := nat_add1_le hc ha hs
  theorem $nmW {sp : AstCostSpec S O I} $bs* {nc na n}
      (hc : Nat.le (sp.$cf $k) nc) (ha : Nat.le (astExprW sp $a) na)
      (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprW sp $e) n := nat_add1_le hc ha hs
  theorem $nmQ (qOp : O.Op → Bool) $bs* (ha : exprQFree qOp $a = true) :
      exprQFree qOp $e = true := ha)

local macro "mk_el2" nmM:ident nmW:ident nmQ:ident cf:ident a:ident b:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nmM {sp : AstCostSpec S O I} $bs* {nc na nb n}
      (hc : Nat.le sp.$cf nc) (ha : Nat.le (astExprM sp $a) na) (hb : Nat.le (astExprM sp $b) nb)
      (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp $e) n := nat_add2_le hc ha hb hs
  theorem $nmW {sp : AstCostSpec S O I} $bs* {nc na nb n}
      (hc : Nat.le sp.$cf nc) (ha : Nat.le (astExprW sp $a) na) (hb : Nat.le (astExprW sp $b) nb)
      (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprW sp $e) n := nat_add2_le hc ha hb hs
  theorem $nmQ (qOp : O.Op → Bool) $bs* (ha : exprQFree qOp $a = true) (hb : exprQFree qOp $b = true) :
      exprQFree qOp $e = true := exprQFree_and2_true ha hb)

local macro "mk_el2w" nmM:ident nmW:ident nmQ:ident cf:ident k:ident a:ident b:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nmM {sp : AstCostSpec S O I} $bs* {nc na nb n}
      (hc : Nat.le (sp.$cf $k) nc) (ha : Nat.le (astExprM sp $a) na) (hb : Nat.le (astExprM sp $b) nb)
      (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp $e) n := nat_add2_le hc ha hb hs
  theorem $nmW {sp : AstCostSpec S O I} $bs* {nc na nb n}
      (hc : Nat.le (sp.$cf $k) nc) (ha : Nat.le (astExprW sp $a) na) (hb : Nat.le (astExprW sp $b) nb)
      (hs : Nat.le (Nat.add (Nat.add nc na) (Nat.mul $k nb)) n) :
      Nat.le (astExprW sp $e) n := nat_add_mul_le hc ha hb hs
  theorem $nmQ (qOp : O.Op → Bool) $bs* (ha : exprQFree qOp $a = true) (hb : exprQFree qOp $b = true) :
      exprQFree qOp $e = true := exprQFree_and2_true ha hb)

local macro "mk_el3b" nmM:ident nmW:ident nmQ:ident cf:ident a:ident b:ident c:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nmM {sp : AstCostSpec S O I} $bs* {nc na nb nd n}
      (hc : Nat.le sp.$cf nc) (ha : Nat.le (astExprM sp $a) na) (hb : Nat.le (astExprM sp $b) nb)
      (hd : Nat.le (astExprM sp $c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) :
      Nat.le (astExprM sp $e) n := nat_add3_le hc ha hb hd hs
  theorem $nmW {sp : AstCostSpec S O I} $bs* {nc na nb nd nm n}
      (hc : Nat.le sp.$cf nc) (ha : Nat.le (astExprW sp $a) na) (hb : Nat.le (astExprW sp $b) nb)
      (hd : Nat.le (astExprW sp $c) nd) (hm1 : Nat.le nb nm) (hm2 : Nat.le nd nm)
      (hs : Nat.le (Nat.add (Nat.add nc na) nm) n) :
      Nat.le (astExprW sp $e) n := nat_add_max2_le hc ha hb hd hm1 hm2 hs
  theorem $nmQ (qOp : O.Op → Bool) $bs* (ha : exprQFree qOp $a = true) (hb : exprQFree qOp $b = true)
      (hc : exprQFree qOp $c = true) : exprQFree qOp $e = true := exprQFree_and3_true ha hb hc)

mk_el0 astExprM_var_nle astExprW_var_nle exprQFree_var_true cVar {Γ t} (v : Var Γ t) : (.var v)
mk_el0 astExprM_unit_nle astExprW_unit_nle exprQFree_unit_true cUnit {Γ} : (.unit (O := O) (Γ := Γ))
mk_el0 astExprM_bool_nle astExprW_bool_nle exprQFree_bool_true cBool {Γ} (b : Bool) : (.bool (O := O) (Γ := Γ) b)
theorem astExprM_nat_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) {n} (h : Nat.le (sp.cNat k) n) :
    Nat.le (astExprM sp (.nat (O := O) (Γ := Γ) k)) n := h
theorem astExprW_nat_nle {sp : AstCostSpec S O I} {Γ} (k : Nat) {n} (h : Nat.le (sp.cNat k) n) :
    Nat.le (astExprW sp (.nat (O := O) (Γ := Γ) k)) n := h
theorem exprQFree_nat_true (qOp : O.Op → Bool) {Γ} (k : Nat) :
    exprQFree qOp (.nat (O := O) (Γ := Γ) k) = true := rfl
mk_el0 astExprM_none_nle astExprW_none_nle exprQFree_none_true cNone {Γ t} : (.none (O := O) (Γ := Γ) (t := t))
mk_el0 astExprM_nil_nle astExprW_nil_nle exprQFree_nil_true cNil {Γ t} : (.nil (O := O) (Γ := Γ) (t := t))

theorem astExprM_op_nle {sp : AstCostSpec S O I} {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) {nc na n}
    (hc : Nat.le (sp.cOp o) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) :
    Nat.le (astExprM sp (.op o a)) n := nat_add1_le hc ha hs
theorem astExprW_op_nle {sp : AstCostSpec S O I} {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) {nc na n}
    (hc : Nat.le (sp.cOp o) nc) (ha : Nat.le (astExprW sp a) na) (hs : Nat.le (Nat.add nc na) n) :
    Nat.le (astExprW sp (.op o a)) n := nat_add1_le hc ha hs
mk_el1 astExprM_not_nle astExprW_not_nle exprQFree_not_true cNot a {Γ} (a : Expr O Γ .bool) : (.not a)
mk_el1 astExprM_fst_nle astExprW_fst_nle exprQFree_fst_true cFst a {Γ t u} (a : Expr O Γ (.prod t u)) : (.fst a)
mk_el1 astExprM_snd_nle astExprW_snd_nle exprQFree_snd_true cSnd a {Γ t u} (a : Expr O Γ (.prod t u)) : (.snd a)
mk_el1 astExprM_inl_nle astExprW_inl_nle exprQFree_inl_true cInl a {Γ t u} (a : Expr O Γ t) : (.inl (u := u) a)
mk_el1 astExprM_inr_nle astExprW_inr_nle exprQFree_inr_true cInr a {Γ t u} (a : Expr O Γ u) : (.inr (t := t) a)
mk_el1 astExprM_some_nle astExprW_some_nle exprQFree_some_true cSome a {Γ t} (a : Expr O Γ t) : (.some a)
mk_el1 astExprM_len_nle astExprW_len_nle exprQFree_len_true cLen a {Γ t} (a : Expr O Γ (.list t)) : (.len a)
mk_el1 astExprM_tconst_nle astExprW_tconst_nle exprQFree_tconst_true cTconst a {Γ t} (a : Expr O Γ t) : (.tconst a)
mk_el1k astExprM_mulK_nle astExprW_mulK_nle exprQFree_mulK_true cMulK k a {Γ} (k : Nat) (a : Expr O Γ .nat) : (.mulK k a)
mk_el1k astExprM_divK_nle astExprW_divK_nle exprQFree_divK_true cDivK k a {Γ} (k : Nat) (a : Expr O Γ .nat) : (.divK k a)
mk_el1k astExprM_modK_nle astExprW_modK_nle exprQFree_modK_true cModK k a {Γ} (k : Nat) (a : Expr O Γ .nat) : (.modK k a)

mk_el2 astExprM_add_nle astExprW_add_nle exprQFree_add_true cAdd a b {Γ} (a b : Expr O Γ .nat) : (.add a b)
mk_el2 astExprM_sub_nle astExprW_sub_nle exprQFree_sub_true cSub a b {Γ} (a b : Expr O Γ .nat) : (.sub a b)
mk_el2 astExprM_lt_nle astExprW_lt_nle exprQFree_lt_true cLt a b {Γ} (a b : Expr O Γ .nat) : (.lt a b)
mk_el2 astExprM_eqN_nle astExprW_eqN_nle exprQFree_eqN_true cEqN a b {Γ} (a b : Expr O Γ .nat) : (.eqN a b)
mk_el2 astExprM_and_nle astExprW_and_nle exprQFree_and_true cAnd a b {Γ} (a b : Expr O Γ .bool) : (.and a b)
mk_el2 astExprM_pair_nle astExprW_pair_nle exprQFree_pair_true cPair a b {Γ t u} (a : Expr O Γ t) (b : Expr O Γ u) : (.pair a b)
mk_el2 astExprM_cons_nle astExprW_cons_nle exprQFree_cons_true cCons a b {Γ t} (a : Expr O Γ t) (b : Expr O Γ (.list t)) : (.cons a b)
mk_el2 astExprM_take_nle astExprW_take_nle exprQFree_take_true cTake a b {Γ t} (a : Expr O Γ .nat) (b : Expr O Γ (.list t)) : (.take a b)
mk_el2 astExprM_tget_nle astExprW_tget_nle exprQFree_tget_true cTget a b {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) : (.tget a b)
mk_el2 astExprM_letE_nle astExprW_letE_nle exprQFree_letE_true cLetE a b {Γ t u} (a : Expr O Γ t) (b : Expr O (t :: Γ) u) : (.letE a b)
theorem astExprM_appendL_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (a b : Expr O Γ (.list t)) {nc na nb n}
    (hc : Nat.le (sp.cAppendL k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb)
    (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.appendL k a b)) n := nat_add2_le hc ha hb hs
theorem astExprW_appendL_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (a b : Expr O Γ (.list t)) {nc na nb n}
    (hc : Nat.le (sp.cAppendL k) nc) (ha : Nat.le (astExprW sp a) na) (hb : Nat.le (astExprW sp b) nb)
    (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprW sp (.appendL k a b)) n := nat_add2_le hc ha hb hs
theorem exprQFree_appendL_true (qOp : O.Op → Bool) {Γ t} (k : Nat) (a b : Expr O Γ (.list t))
    (ha : exprQFree qOp a = true) (hb : exprQFree qOp b = true) : exprQFree qOp (.appendL k a b) = true := exprQFree_and2_true ha hb
mk_el2w astExprM_findB_nle astExprW_findB_nle exprQFree_findB_true cFindB k a b {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) : (.findB k a b)
mk_el2w astExprM_anyB_nle astExprW_anyB_nle exprQFree_anyB_true cAnyB k a b {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) : (.anyB k a b)
mk_el2w astExprM_mapB_nle astExprW_mapB_nle exprQFree_mapB_true cMapB k a b {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) u) : (.mapB k a b)

mk_el3b astExprM_ite_nle astExprW_ite_nle exprQFree_ite_ctor_true cIte a b c {Γ t} (a : Expr O Γ .bool) (b c : Expr O Γ t) : (.ite a b c)
mk_el3b astExprM_caseOpt_nle astExprW_caseOpt_nle exprQFree_caseOpt_true cCaseOpt a b c {Γ t u} (a : Expr O Γ (.opt t)) (b : Expr O Γ u) (c : Expr O (t :: Γ) u) : (.caseOpt a b c)
mk_el3b astExprM_caseSum_nle astExprW_caseSum_nle exprQFree_caseSum_true cCaseSum a b c {Γ t₁ t₂ u} (a : Expr O Γ (.sum t₁ t₂)) (b : Expr O (t₁ :: Γ) u) (c : Expr O (t₂ :: Γ) u) : (.caseSum a b c)
theorem astExprM_tset_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) (c : Expr O Γ t) {nc na nb nd n}
    (hc : Nat.le sp.cTset nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb)
    (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) :
    Nat.le (astExprM sp (.tset a b c)) n := nat_add3_le hc ha hb hd hs
theorem astExprW_tset_nle {sp : AstCostSpec S O I} {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) (c : Expr O Γ t) {nc na nb nd n}
    (hc : Nat.le sp.cTset nc) (ha : Nat.le (astExprW sp a) na) (hb : Nat.le (astExprW sp b) nb)
    (hd : Nat.le (astExprW sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) :
    Nat.le (astExprW sp (.tset a b c)) n := nat_add3_le hc ha hb hd hs
theorem exprQFree_tset_true (qOp : O.Op → Bool) {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) (c : Expr O Γ t)
    (ha : exprQFree qOp a = true) (hb : exprQFree qOp b = true) (hc : exprQFree qOp c = true) :
    exprQFree qOp (.tset a b c) = true := exprQFree_and3_true ha hb hc
theorem astExprM_foldrB_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O Γ u) (c : Expr O (t :: u :: Γ) u) {nc na nb nd n}
    (hc : Nat.le (sp.cFoldrB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb)
    (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) :
    Nat.le (astExprM sp (.foldrB k a b c)) n := nat_add3_le hc ha hb hd hs
theorem astExprW_foldrB_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O Γ u) (c : Expr O (t :: u :: Γ) u) {nc na nb nd n}
    (hc : Nat.le (sp.cFoldrB k) nc) (ha : Nat.le (astExprW sp a) na) (hb : Nat.le (astExprW sp b) nb)
    (hd : Nat.le (astExprW sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) (Nat.mul k nd)) n) :
    Nat.le (astExprW sp (.foldrB k a b c)) n := nat_add2_mul_le hc ha hb hd hs
theorem exprQFree_foldrB_true (qOp : O.Op → Bool) {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O Γ u) (c : Expr O (t :: u :: Γ) u)
    (ha : exprQFree qOp a = true) (hb : exprQFree qOp b = true) (hc : exprQFree qOp c = true) :
    exprQFree qOp (.foldrB k a b c) = true := exprQFree_and3_true ha hb hc

local macro "mk_cm1" nmM:ident nmW:ident nmQ:ident cf:ident a0:ident e:ident bs:bracketedBinder* ":" cm:term : command => `(
  theorem $nmM {sp : AstCostSpec S O I} $bs* {nc ne n}
      (hc : Nat.le (sp.$cf $a0) nc) (he : Nat.le (astExprM sp $e) ne) (hs : Nat.le (Nat.add nc ne) n) :
      Nat.le (astCompM sp $cm) n := nat_add1_le hc he hs
  theorem $nmW {sp : AstCostSpec S O I} $bs* {nc ne n}
      (hc : Nat.le (sp.$cf $a0) nc) (he : Nat.le (astExprW sp $e) ne) (hs : Nat.le (Nat.add nc ne) n) :
      Nat.le (astCompW sp $cm) n := nat_add1_le hc he hs
  theorem $nmQ {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} $bs* {nc ne n}
      (hc : Nat.le (spM.$cf $a0) nc) (he : Nat.le (astExprQF qOp spT spM $e) ne) (hs : Nat.le (Nat.add nc ne) n) :
      Nat.le (astCompQF qOp spT spM $cm) n := nat_add1_le hc he hs)

local macro "mk_cm3b" nmM:ident nmW:ident cf:ident e:ident c1:ident c2:ident bs:bracketedBinder* ":" cm:term : command => `(
  theorem $nmM {sp : AstCostSpec S O I} $bs* {nc ne n1 n2 n}
      (hc : Nat.le sp.$cf nc) (he : Nat.le (astExprM sp $e) ne) (h1 : Nat.le (astCompM sp $c1) n1)
      (h2 : Nat.le (astCompM sp $c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) :
      Nat.le (astCompM sp $cm) n := nat_add3_le hc he h1 h2 hs
  theorem $nmW {sp : AstCostSpec S O I} $bs* {nc ne n1 n2 nm n}
      (hc : Nat.le sp.$cf nc) (he : Nat.le (astExprW sp $e) ne) (h1 : Nat.le (astCompW sp $c1) n1)
      (h2 : Nat.le (astCompW sp $c2) n2) (hm1 : Nat.le n1 nm) (hm2 : Nat.le n2 nm)
      (hs : Nat.le (Nat.add (Nat.add nc ne) nm) n) :
      Nat.le (astCompW sp $cm) n := nat_add_max2_le hc he h1 h2 hm1 hm2 hs)

local macro "mk_cm2l" nmM:ident nmW:ident cf:ident k:ident e:ident b:ident bs:bracketedBinder* ":" cm:term : command => `(
  theorem $nmM {sp : AstCostSpec S O I} $bs* {nc ne nb n}
      (hc : Nat.le (sp.$cf $k) nc) (he : Nat.le (astExprM sp $e) ne) (hb : Nat.le (astCompM sp $b) nb)
      (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp $cm) n := nat_add2_le hc he hb hs
  theorem $nmW {sp : AstCostSpec S O I} $bs* {nc ne nb n}
      (hc : Nat.le (sp.$cf $k) nc) (he : Nat.le (astExprW sp $e) ne) (hb : Nat.le (astCompW sp $b) nb)
      (hs : Nat.le (Nat.add (Nat.add nc ne) (Nat.mul $k nb)) n) :
      Nat.le (astCompW sp $cm) n := nat_add_mul_le hc he hb hs)

theorem astCompM_ret_nle {sp : AstCostSpec S O I} {Γ t} (e : Expr O Γ t) {nc ne n}
    (hc : Nat.le sp.cRet nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) :
    Nat.le (astCompM sp (.ret e)) n := nat_add1_le hc he hs
theorem astCompW_ret_nle {sp : AstCostSpec S O I} {Γ t} (e : Expr O Γ t) {nc ne n}
    (hc : Nat.le sp.cRet nc) (he : Nat.le (astExprW sp e) ne) (hs : Nat.le (Nat.add nc ne) n) :
    Nat.le (astCompW sp (.ret e)) n := nat_add1_le hc he hs
theorem astCompQF_ret_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ t} (e : Expr O Γ t) {nc ne n}
    (hc : Nat.le spM.cRet nc) (he : Nat.le (astExprQF qOp spT spM e) ne) (hs : Nat.le (Nat.add nc ne) n) :
    Nat.le (astCompQF qOp spT spM (.ret e)) n := nat_add1_le hc he hs
mk_cm1 astCompM_sample_nle astCompW_sample_nle astCompQF_sample_nle cSample s0 e {Γ} (s0 : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s0)) : (.sample s0 e)
mk_cm1 astCompM_query_nle astCompW_query_nle astCompQF_query_nle cQuery g e {Γ} (g : I.Tag) (e : Expr O Γ (I.dom g)) : (.query g e)
theorem astCompM_bind_nle {sp : AstCostSpec S O I} {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {nc n1 n2 n}
    (hc : Nat.le sp.cBind nc) (h1 : Nat.le (astCompM sp c) n1) (h2 : Nat.le (astCompM sp k) n2)
    (hs : Nat.le (Nat.add (Nat.add nc n1) n2) n) : Nat.le (astCompM sp (.bind c k)) n := nat_add2_le hc h1 h2 hs
theorem astCompW_bind_nle {sp : AstCostSpec S O I} {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {nc n1 n2 n}
    (hc : Nat.le sp.cBind nc) (h1 : Nat.le (astCompW sp c) n1) (h2 : Nat.le (astCompW sp k) n2)
    (hs : Nat.le (Nat.add (Nat.add nc n1) n2) n) : Nat.le (astCompW sp (.bind c k)) n := nat_add2_le hc h1 h2 hs
theorem astCompQF_bind_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {nc n1 n2 n}
    (hc : Nat.le spM.cBind nc) (h1 : Nat.le (astCompQF qOp spT spM c) n1) (h2 : Nat.le (astCompQF qOp spT spM k) n2)
    (hs : Nat.le (Nat.add (Nat.add nc n1) n2) n) : Nat.le (astCompQF qOp spT spM (.bind c k)) n := nat_add2_le hc h1 h2 hs

mk_cm3b astCompM_ite_nle astCompW_ite_nle cCIte e c1 c2 {Γ t} (e : Expr O Γ .bool) (c1 c2 : Comp O I Γ t) : (.ite e c1 c2)
mk_cm3b astCompM_caseOpt_nle astCompW_caseOpt_nle cCCaseOpt e c1 c2 {Γ t u} (e : Expr O Γ (.opt t)) (c1 : Comp O I Γ u) (c2 : Comp O I (t :: Γ) u) : (.caseOpt e c1 c2)
mk_cm3b astCompM_caseSum_nle astCompW_caseSum_nle cCCaseSum e c1 c2 {Γ t₁ t₂ u} (e : Expr O Γ (.sum t₁ t₂)) (c1 : Comp O I (t₁ :: Γ) u) (c2 : Comp O I (t₂ :: Γ) u) : (.caseSum e c1 c2)

mk_cm2l astCompM_iter_nle astCompW_iter_nle cIter k e b {Γ t} (k : Nat) (e : Expr O Γ t) (b : Comp O I (t :: Γ) t) : (.iter k e b)
mk_cm2l astCompM_findM_nle astCompW_findM_nle cFindM k e b {Γ t} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) .bool) : (.findM k e b)
mk_cm2l astCompM_anyM_nle astCompW_anyM_nle cAnyM k e b {Γ t} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) .bool) : (.anyM k e b)
mk_cm2l astCompM_mapM_nle astCompW_mapM_nle cMapM k e b {Γ t u} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) u) : (.mapM k e b)

theorem astCompM_consumeFirstM_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) {nc nl np nm n}
    (hc : Nat.le (sp.cConsumeFirstM k) nc) (hl : Nat.le (astExprM sp l) nl)
    (hp : Nat.le (astCompM sp p) np) (hm : Nat.le (astExprM sp mk) nm)
    (hs : Nat.le (Nat.add (Nat.add (Nat.add nc nl) np) nm) n) :
    Nat.le (astCompM sp (.consumeFirstM k l p mk)) n := nat_add3_le hc hl hp hm hs
theorem astCompW_consumeFirstM_nle {sp : AstCostSpec S O I} {Γ t} (k : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) {nc nl np nm n}
    (hc : Nat.le (sp.cConsumeFirstM k) nc) (hl : Nat.le (astExprW sp l) nl)
    (hp : Nat.le (astCompW sp p) np) (hm : Nat.le (astExprW sp mk) nm)
    (hs : Nat.le (Nat.add (Nat.add nc nl) (Nat.mul k (Nat.add np nm))) n) :
    Nat.le (astCompW sp (.consumeFirstM k l p mk)) n := nat_add_mul_add_le hc hl hp hm hs
theorem astCompM_foldM_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) {nc nl nz nf n}
    (hc : Nat.le (sp.cFoldM k) nc) (hl : Nat.le (astExprM sp l) nl)
    (hz : Nat.le (astExprM sp z) nz) (hf : Nat.le (astCompM sp f) nf)
    (hs : Nat.le (Nat.add (Nat.add (Nat.add nc nl) nz) nf) n) :
    Nat.le (astCompM sp (.foldM k l z f)) n := nat_add3_le hc hl hz hf hs
theorem astCompW_foldM_nle {sp : AstCostSpec S O I} {Γ t u} (k : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) {nc nl nz nf n}
    (hc : Nat.le (sp.cFoldM k) nc) (hl : Nat.le (astExprW sp l) nl)
    (hz : Nat.le (astExprW sp z) nz) (hf : Nat.le (astCompW sp f) nf)
    (hs : Nat.le (Nat.add (Nat.add (Nat.add nc nl) nz) (Nat.mul k nf)) n) :
    Nat.le (astCompW sp (.foldM k l z f)) n := nat_add2_mul_le hc hl hz hf hs

/-! ## §7. Zero-`brecOn` `@Expr.rec` Op-Free Evaluators (`exprOpFree`, `NonOpZero`, `NonOpLe`) -/

@[expose] noncomputable def exprAllOpsRec (okOp : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool :=
  @Expr.rec S O (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ c a b => c && a && b)
    (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun _ a => a)
    true (fun _ a => a)
    (fun _ _ _ e n s => e && n && s)
    (fun _ _ _ e l r => e && l && r)
    (fun _ _ a b => a && b)
    (fun o _ a => okOp o && a)
    true (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ _ l z f => l && z && f)
    (fun _ a => a) (fun _ _ a b => a && b) (fun _ _ _ m i v => m && i && v)

@[expose] noncomputable def exprQFreeRec (qOp : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool :=
  @Expr.rec S O (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ c a b => c && a && b)
    (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun _ a => a)
    true (fun _ a => a)
    (fun _ _ _ e n s => e && n && s)
    (fun _ _ _ e l r => e && l && r)
    (fun _ _ a b => a && b)
    (fun o _ a => !qOp o && a)
    true (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ _ l z f => l && z && f)
    (fun _ a => a) (fun _ _ a b => a && b) (fun _ _ _ m i v => m && i && v)

theorem exprQFree_of_rec {qOp : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : exprQFreeRec qOp e = true) : exprQFree qOp e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ =>
      dsimp only [exprQFreeRec, exprQFree] at *
      simp_all only [Bool.and_eq_true, and_self]

@[expose] noncomputable def exprOpFree : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool :=
  @Expr.rec S O (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ c a b => c && a && b)
    (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ a => a) (fun _ a => a) (fun _ a => a)
    true (fun _ a => a)
    (fun _ _ _ e n s => e && n && s)
    (fun _ _ _ e l r => e && l && r)
    (fun _ _ a b => a && b)
    (fun _ _ _ => false)
    true (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ _ _ l z f => l && z && f)
    (fun _ a => a) (fun _ _ a b => a && b) (fun _ _ _ m i v => m && i && v)

theorem exprQFree_of_opFree {qOp : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : exprOpFree e = true) : exprQFree qOp e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ _ => cases h
  | _ =>
      dsimp only [exprOpFree, exprQFree] at *
      simp_all only [Bool.and_eq_true, and_self]

inductive AstCostSpec.NonOpZero (sp : AstCostSpec S O I) : Prop
  | mk (zVar : sp.cVar = 0) (zUnit : sp.cUnit = 0) (zBool : sp.cBool = 0)
       (zNat : ∀ n, sp.cNat n = 0) (zNone : sp.cNone = 0) (zNil : sp.cNil = 0)
       (zNot : sp.cNot = 0) (zFst : sp.cFst = 0) (zSnd : sp.cSnd = 0)
       (zInl : sp.cInl = 0) (zInr : sp.cInr = 0) (zSome : sp.cSome = 0) (zLen : sp.cLen = 0)
       (zTconst : sp.cTconst = 0) (zMulK : ∀ k, sp.cMulK k = 0) (zDivK : ∀ k, sp.cDivK k = 0)
       (zModK : ∀ k, sp.cModK k = 0) (zAdd : sp.cAdd = 0) (zSub : sp.cSub = 0) (zLt : sp.cLt = 0)
       (zEqN : sp.cEqN = 0) (zAnd : sp.cAnd = 0) (zPair : sp.cPair = 0) (zCons : sp.cCons = 0)
       (zTake : sp.cTake = 0) (zTget : sp.cTget = 0) (zLetE : sp.cLetE = 0)
       (zAppendL : ∀ k, sp.cAppendL k = 0) (zFindB : ∀ k, sp.cFindB k = 0)
       (zAnyB : ∀ k, sp.cAnyB k = 0) (zMapB : ∀ k, sp.cMapB k = 0)
       (zIte : sp.cIte = 0) (zCaseOpt : sp.cCaseOpt = 0) (zCaseSum : sp.cCaseSum = 0)
       (zTset : sp.cTset = 0) (zFoldrB : ∀ k, sp.cFoldrB k = 0)

theorem astExprM_of_nonOpZero {sp : AstCostSpec S O I} (hz : sp.NonOpZero)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : exprOpFree e = true) :
    Nat.le (astExprM sp e) 0 := by
  cases hz; refine Nat.le_of_eq ?_
  induction e with
  | op _ _ _ => cases h
  | _ =>
      dsimp only [exprOpFree, astExprM] at *
      simp_all only [Bool.and_eq_true, Nat.add_zero]

theorem astExprW_of_nonOpZero {sp : AstCostSpec S O I} (hz : sp.NonOpZero)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : exprOpFree e = true) :
    Nat.le (astExprW sp e) 0 := by
  cases hz; refine Nat.le_of_eq ?_
  induction e with
  | op _ _ _ => cases h
  | _ =>
      dsimp only [exprOpFree, astExprW] at *
      simp_all only [Bool.and_eq_true, Nat.add_zero, Nat.mul_zero, Nat.max_self]

theorem astExprM_badOpSpec_of_allOpsRec (p : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : exprAllOpsRec p e = true) : Nat.le (astExprM (badOpSpec I p) e) 0 := by
  refine Nat.le_of_eq ?_
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
      dsimp only [exprAllOpsRec, astExprM, badOpSpec] at *
      simp only [Bool.and_eq_true] at h
      rw [h.1, ih h.2]; rfl
  | _ =>
      dsimp only [exprAllOpsRec, astExprM, badOpSpec] at *
      simp_all only [Bool.and_eq_true, Nat.add_zero]

theorem astExprW_badOpSpec_of_allOpsRec (p : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : exprAllOpsRec p e = true) : Nat.le (astExprW (badOpSpec I p) e) 0 := by
  refine Nat.le_of_eq ?_
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
      dsimp only [exprAllOpsRec, astExprW, badOpSpec] at *
      simp only [Bool.and_eq_true] at h
      rw [h.1, ih h.2]; rfl
  | _ =>
      dsimp only [exprAllOpsRec, astExprW, badOpSpec] at *
      simp_all only [Bool.and_eq_true, Nat.add_zero, Nat.mul_zero, Nat.max_self]

theorem badOpSpec_nonOpZero (p : O.Op → Bool) : (badOpSpec I p).NonOpZero :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem opWSpec_nonOpZero (opW : O.Op → Nat) : (opWSpec I opW).NonOpZero :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

local macro "mk_ez1" nm:ident a:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {sp : AstCostSpec S O I} (hz : sp.NonOpZero) $bs*
      (ha : Nat.le (astExprM sp $a) 0) : Nat.le (astExprM sp $e) 0 := by
    cases hz; dsimp only [astExprM]; simp only [*, Nat.zero_add])

local macro "mk_ez2" nm:ident a:ident b:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {sp : AstCostSpec S O I} (hz : sp.NonOpZero) $bs*
      (ha : Nat.le (astExprM sp $a) 0) (hb : Nat.le (astExprM sp $b) 0) :
      Nat.le (astExprM sp $e) 0 := by
    cases hz; dsimp only [astExprM]; simp only [*, Nat.zero_add]; exact Nat.add_le_add ha hb)

local macro "mk_ez3" nm:ident a:ident b:ident c:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {sp : AstCostSpec S O I} (hz : sp.NonOpZero) $bs*
      (ha : Nat.le (astExprM sp $a) 0) (hb : Nat.le (astExprM sp $b) 0)
      (hc : Nat.le (astExprM sp $c) 0) : Nat.le (astExprM sp $e) 0 := by
    cases hz; dsimp only [astExprM]; simp only [*, Nat.zero_add]
    exact Nat.add_le_add (Nat.add_le_add ha hb) hc)

mk_ez1 astExprM_not_z a {Γ} (a : Expr O Γ .bool) : (.not a)
mk_ez1 astExprM_fst_z a {Γ t u} (a : Expr O Γ (.prod t u)) : (.fst a)
mk_ez1 astExprM_snd_z a {Γ t u} (a : Expr O Γ (.prod t u)) : (.snd a)
mk_ez1 astExprM_inl_z a {Γ t u} (a : Expr O Γ t) : (.inl (u := u) a)
mk_ez1 astExprM_inr_z a {Γ t u} (a : Expr O Γ u) : (.inr (t := t) a)
mk_ez1 astExprM_some_z a {Γ t} (a : Expr O Γ t) : (.some a)
mk_ez1 astExprM_len_z a {Γ t} (a : Expr O Γ (.list t)) : (.len a)
mk_ez1 astExprM_tconst_z a {Γ t} (a : Expr O Γ t) : (.tconst a)
mk_ez2 astExprM_add_z a b {Γ} (a b : Expr O Γ .nat) : (.add a b)
mk_ez2 astExprM_sub_z a b {Γ} (a b : Expr O Γ .nat) : (.sub a b)
mk_ez2 astExprM_lt_z a b {Γ} (a b : Expr O Γ .nat) : (.lt a b)
mk_ez2 astExprM_eqN_z a b {Γ} (a b : Expr O Γ .nat) : (.eqN a b)
mk_ez2 astExprM_and_z a b {Γ} (a b : Expr O Γ .bool) : (.and a b)
mk_ez2 astExprM_pair_z a b {Γ t u} (a : Expr O Γ t) (b : Expr O Γ u) : (.pair a b)
mk_ez2 astExprM_cons_z a b {Γ t} (a : Expr O Γ t) (b : Expr O Γ (.list t)) : (.cons a b)
mk_ez2 astExprM_take_z a b {Γ t} (a : Expr O Γ .nat) (b : Expr O Γ (.list t)) : (.take a b)
mk_ez2 astExprM_tget_z a b {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) : (.tget a b)
mk_ez2 astExprM_letE_z a b {Γ t u} (a : Expr O Γ t) (b : Expr O (t :: Γ) u) : (.letE a b)
mk_ez3 astExprM_ite_z a b c {Γ t} (a : Expr O Γ .bool) (b c : Expr O Γ t) : (.ite a b c)
mk_ez3 astExprM_caseOpt_z a b c {Γ t u} (a : Expr O Γ (.opt t)) (b : Expr O Γ u) (c : Expr O (t :: Γ) u) : (.caseOpt a b c)
mk_ez3 astExprM_caseSum_z a b c {Γ t₁ t₂ u} (a : Expr O Γ (.sum t₁ t₂)) (b : Expr O (t₁ :: Γ) u) (c : Expr O (t₂ :: Γ) u) : (.caseSum a b c)
mk_ez3 astExprM_tset_z a b c {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) (c : Expr O Γ t) : (.tset a b c)

theorem astExprM_badOpSpec_of_opFree (p : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : exprOpFree e = true) : Nat.le (astExprM (badOpSpec I p) e) 0 :=
  astExprM_of_nonOpZero ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ e h

theorem astExprW_badOpSpec_of_opFree (p : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : exprOpFree e = true) : Nat.le (astExprW (badOpSpec I p) e) 0 :=
  astExprW_of_nonOpZero ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ e h

theorem astExprM_opWSpec_of_opFree (opW : O.Op → Nat) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : exprOpFree e = true) : Nat.le (astExprM (opWSpec I opW) e) 0 :=
  astExprM_of_nonOpZero ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ e h

theorem astExprW_opWSpec_of_opFree (opW : O.Op → Nat) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : exprOpFree e = true) : Nat.le (astExprW (opWSpec I opW) e) 0 :=
  astExprW_of_nonOpZero ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ e h

/-- Constant per-constructor cost table for zero-`brecOn` `@Expr.rec` op-free evaluation.
    The 9 `Nat → Nat` fields use `Option Nat` so specs with `k`-dependent fields (e.g. `dslSizeSpec`
    / `dslCostSpec`) still accelerate all 27 constant-cost constructors. -/
structure ExprConstTbl where
  cVar : Nat
  cUnit : Nat
  cBool : Nat
  cNat : Option Nat
  cNone : Nat
  cNil : Nat
  cNot : Nat
  cFst : Nat
  cSnd : Nat
  cInl : Nat
  cInr : Nat
  cSome : Nat
  cLen : Nat
  cTconst : Nat
  cMulK : Option Nat
  cDivK : Option Nat
  cModK : Option Nat
  cAdd : Nat
  cSub : Nat
  cLt : Nat
  cEqN : Nat
  cAnd : Nat
  cPair : Nat
  cCons : Nat
  cTake : Nat
  cTget : Nat
  cLetE : Nat
  cAppendL : Option Nat
  cFindB : Option Nat
  cAnyB : Option Nat
  cMapB : Option Nat
  cIte : Nat
  cCaseOpt : Nat
  cCaseSum : Nat
  cTset : Nat
  cFoldrB : Option Nat

@[expose] def optFieldLe (f : Nat → Nat) : Option Nat → Prop
  | none => True
  | some c => ∀ k, Nat.le (f k) c

inductive AstCostSpec.NonOpLe (sp : AstCostSpec S O I) (t : ExprConstTbl) : Prop
  | mk (leVar : Nat.le sp.cVar t.cVar) (leUnit : Nat.le sp.cUnit t.cUnit)
       (leBool : Nat.le sp.cBool t.cBool) (leNat : optFieldLe sp.cNat t.cNat)
       (leNone : Nat.le sp.cNone t.cNone) (leNil : Nat.le sp.cNil t.cNil)
       (leNot : Nat.le sp.cNot t.cNot) (leFst : Nat.le sp.cFst t.cFst)
       (leSnd : Nat.le sp.cSnd t.cSnd) (leInl : Nat.le sp.cInl t.cInl)
       (leInr : Nat.le sp.cInr t.cInr) (leSome : Nat.le sp.cSome t.cSome)
       (leLen : Nat.le sp.cLen t.cLen) (leTconst : Nat.le sp.cTconst t.cTconst)
       (leMulK : optFieldLe sp.cMulK t.cMulK) (leDivK : optFieldLe sp.cDivK t.cDivK)
       (leModK : optFieldLe sp.cModK t.cModK) (leAdd : Nat.le sp.cAdd t.cAdd)
       (leSub : Nat.le sp.cSub t.cSub) (leLt : Nat.le sp.cLt t.cLt)
       (leEqN : Nat.le sp.cEqN t.cEqN) (leAnd : Nat.le sp.cAnd t.cAnd)
       (lePair : Nat.le sp.cPair t.cPair) (leCons : Nat.le sp.cCons t.cCons)
       (leTake : Nat.le sp.cTake t.cTake) (leTget : Nat.le sp.cTget t.cTget)
       (leLetE : Nat.le sp.cLetE t.cLetE) (leAppendL : optFieldLe sp.cAppendL t.cAppendL)
       (leFindB : optFieldLe sp.cFindB t.cFindB) (leAnyB : optFieldLe sp.cAnyB t.cAnyB)
       (leMapB : optFieldLe sp.cMapB t.cMapB) (leIte : Nat.le sp.cIte t.cIte)
       (leCaseOpt : Nat.le sp.cCaseOpt t.cCaseOpt) (leCaseSum : Nat.le sp.cCaseSum t.cCaseSum)
       (leTset : Nat.le sp.cTset t.cTset) (leFoldrB : optFieldLe sp.cFoldrB t.cFoldrB)

@[expose] def optAdd1 (c : Nat) (a : Option Nat) : Option Nat :=
  match a with | none => none | some na => some (Nat.add c na)
@[expose] def optAdd1? (c a : Option Nat) : Option Nat :=
  match c, a with | some nc, some na => some (Nat.add nc na) | _, _ => none
@[expose] def optAdd2 (c : Nat) (a b : Option Nat) : Option Nat :=
  match a, b with | some na, some nb => some (Nat.add (Nat.add c na) nb) | _, _ => none
@[expose] def optAdd2? (c a b : Option Nat) : Option Nat :=
  match c, a, b with | some nc, some na, some nb => some (Nat.add (Nat.add nc na) nb) | _, _, _ => none
@[expose] def optAdd3 (c : Nat) (a b d : Option Nat) : Option Nat :=
  match a, b, d with | some na, some nb, some nd => some (Nat.add (Nat.add (Nat.add c na) nb) nd) | _, _, _ => none
@[expose] def optAdd3? (c a b d : Option Nat) : Option Nat :=
  match c, a, b, d with | some nc, some na, some nb, some nd => some (Nat.add (Nat.add (Nat.add nc na) nb) nd) | _, _, _, _ => none
@[expose] def natMaxB (a b : Nat) : Nat := Bool.casesOn (Nat.ble a b) a b
@[expose] def optAddMax2 (c : Nat) (e a b : Option Nat) : Option Nat :=
  match e, a, b with | some ne, some na, some nb => some (Nat.add (Nat.add c ne) (natMaxB na nb)) | _, _, _ => none
@[expose] def optAdd2Mul? (c : Option Nat) (k : Nat) (a b : Option Nat) : Option Nat :=
  match c, a, b with | some nc, some na, some nb => some (Nat.add (Nat.add nc na) (Nat.mul k nb)) | _, _, _ => none
@[expose] def optAdd3Mul? (c : Option Nat) (k : Nat) (a b d : Option Nat) : Option Nat :=
  match c, a, b, d with | some nc, some na, some nb, some nd => some (Nat.add (Nat.add (Nat.add nc na) nb) (Nat.mul k nd)) | _, _, _, _ => none
@[expose] def optNatLe (o : Option Nat) (n : Nat) : Bool :=
  match o with | none => false | some c => Nat.ble c n

@[expose] noncomputable def evalExprMRec (t : ExprConstTbl) (opC : O.Op → Option Nat) :
    {Γ : List (Ty S)} → {u : Ty S} → Expr O Γ u → Option Nat :=
  @Expr.rec S O (fun _ _ _ => Option Nat)
    (fun _ => some t.cVar) (some t.cUnit) (fun _ => some t.cBool) (fun _ => t.cNat)
    (fun _ _ a b => optAdd2 t.cAdd a b) (fun _ _ a b => optAdd2 t.cSub a b)
    (fun _ _ a => optAdd1? t.cMulK a) (fun _ _ a => optAdd1? t.cDivK a) (fun _ _ a => optAdd1? t.cModK a)
    (fun _ _ a b => optAdd2 t.cLt a b) (fun _ _ a b => optAdd2 t.cEqN a b)
    (fun _ a => optAdd1 t.cNot a) (fun _ _ a b => optAdd2 t.cAnd a b)
    (fun _ _ _ c a b => optAdd3 t.cIte c a b) (fun _ _ a b => optAdd2 t.cPair a b)
    (fun _ a => optAdd1 t.cFst a) (fun _ a => optAdd1 t.cSnd a)
    (fun _ a => optAdd1 t.cInl a) (fun _ a => optAdd1 t.cInr a)
    (some t.cNone) (fun _ a => optAdd1 t.cSome a)
    (fun _ _ _ e n s => optAdd3 t.cCaseOpt e n s) (fun _ _ _ e l r => optAdd3 t.cCaseSum e l r)
    (fun _ _ a b => optAdd2 t.cLetE a b) (fun o _ a => optAdd1? (opC o) a)
    (some t.cNil) (fun _ _ a b => optAdd2 t.cCons a b) (fun _ a => optAdd1 t.cLen a)
    (fun _ _ a b => optAdd2 t.cTake a b) (fun _ _ _ a b => optAdd2? t.cAppendL a b)
    (fun _ _ _ a b => optAdd2? t.cFindB a b) (fun _ _ _ a b => optAdd2? t.cAnyB a b)
    (fun _ _ _ a b => optAdd2? t.cMapB a b) (fun _ _ _ _ l z f => optAdd3? t.cFoldrB l z f)
    (fun _ a => optAdd1 t.cTconst a) (fun _ _ a b => optAdd2 t.cTget a b)
    (fun _ _ _ m i v => optAdd3 t.cTset m i v)

@[expose] noncomputable def evalExprWRec (t : ExprConstTbl) (opC : O.Op → Option Nat) :
    {Γ : List (Ty S)} → {u : Ty S} → Expr O Γ u → Option Nat :=
  @Expr.rec S O (fun _ _ _ => Option Nat)
    (fun _ => some t.cVar) (some t.cUnit) (fun _ => some t.cBool) (fun _ => t.cNat)
    (fun _ _ a b => optAdd2 t.cAdd a b) (fun _ _ a b => optAdd2 t.cSub a b)
    (fun _ _ a => optAdd1? t.cMulK a) (fun _ _ a => optAdd1? t.cDivK a) (fun _ _ a => optAdd1? t.cModK a)
    (fun _ _ a b => optAdd2 t.cLt a b) (fun _ _ a b => optAdd2 t.cEqN a b)
    (fun _ a => optAdd1 t.cNot a) (fun _ _ a b => optAdd2 t.cAnd a b)
    (fun _ _ _ c a b => optAddMax2 t.cIte c a b) (fun _ _ a b => optAdd2 t.cPair a b)
    (fun _ a => optAdd1 t.cFst a) (fun _ a => optAdd1 t.cSnd a)
    (fun _ a => optAdd1 t.cInl a) (fun _ a => optAdd1 t.cInr a)
    (some t.cNone) (fun _ a => optAdd1 t.cSome a)
    (fun _ _ _ e n s => optAddMax2 t.cCaseOpt e n s) (fun _ _ _ e l r => optAddMax2 t.cCaseSum e l r)
    (fun _ _ a b => optAdd2 t.cLetE a b) (fun o _ a => optAdd1? (opC o) a)
    (some t.cNil) (fun _ _ a b => optAdd2 t.cCons a b) (fun _ a => optAdd1 t.cLen a)
    (fun _ _ a b => optAdd2 t.cTake a b) (fun _ _ _ a b => optAdd2? t.cAppendL a b)
    (fun k _ _ a b => optAdd2Mul? t.cFindB k a b) (fun k _ _ a b => optAdd2Mul? t.cAnyB k a b)
    (fun k _ _ a b => optAdd2Mul? t.cMapB k a b) (fun k _ _ _ l z f => optAdd3Mul? t.cFoldrB k l z f)
    (fun _ a => optAdd1 t.cTconst a) (fun _ _ a b => optAdd2 t.cTget a b)
    (fun _ _ _ m i v => optAdd3 t.cTset m i v)

@[expose] noncomputable def evalExprMOpFree (t : ExprConstTbl) :
    {Γ : List (Ty S)} → {u : Ty S} → Expr O Γ u → Option Nat :=
  evalExprMRec t (fun _ => none)

@[expose] noncomputable def evalExprWOpFree (t : ExprConstTbl) :
    {Γ : List (Ty S)} → {u : Ty S} → Expr O Γ u → Option Nat :=
  evalExprWRec t (fun _ => none)

private theorem natMaxB_eq (a b : Nat) : natMaxB a b = max a b := by
  unfold natMaxB
  cases hb : Nat.ble a b
  · have h : ¬ (a ≤ b) := fun hle => by
      have : Nat.ble a b = true := Nat.ble_eq.mpr hle
      rw [this] at hb; cases hb
    exact (Nat.max_eq_left (Nat.le_of_not_le h)).symm
  · exact (Nat.max_eq_right (Nat.le_of_ble_eq_true hb)).symm

private theorem optAdd1_le {c nc x r : Nat} {oa : Option Nat}
    (hc : Nat.le c nc) (ha : ∀ na, oa = some na → Nat.le x na) (h : optAdd1 nc oa = some r) :
    Nat.le (c + x) r := by
  cases oa with | none => cases h | some na => cases h; exact Nat.add_le_add hc (ha na rfl)

private theorem optAdd1?_le {f : Nat → Nat} {oc oa : Option Nat} {k x r : Nat}
    (hc : optFieldLe f oc) (ha : ∀ na, oa = some na → Nat.le x na) (h : optAdd1? oc oa = some r) :
    Nat.le (f k + x) r := by
  cases oc with | none => cases h | some nc => cases oa with | none => cases h | some na =>
    cases h; exact Nat.add_le_add (hc k) (ha na rfl)

private theorem optAdd2_le {c nc x y r : Nat} {oa ob : Option Nat}
    (hc : Nat.le c nc) (ha : ∀ na, oa = some na → Nat.le x na) (hb : ∀ nb, ob = some nb → Nat.le y nb)
    (h : optAdd2 nc oa ob = some r) : Nat.le (c + x + y) r := by
  cases oa with | none => cases h | some na => cases ob with | none => cases h | some nb =>
    cases h; exact Nat.add_le_add (Nat.add_le_add hc (ha na rfl)) (hb nb rfl)

private theorem optAdd2?_le {f : Nat → Nat} {oc oa ob : Option Nat} {k x y r : Nat}
    (hc : optFieldLe f oc) (ha : ∀ na, oa = some na → Nat.le x na) (hb : ∀ nb, ob = some nb → Nat.le y nb)
    (h : optAdd2? oc oa ob = some r) : Nat.le (f k + x + y) r := by
  cases oc with | none => cases h | some nc => cases oa with | none => cases h | some na =>
    cases ob with | none => cases h | some nb =>
      cases h; exact Nat.add_le_add (Nat.add_le_add (hc k) (ha na rfl)) (hb nb rfl)

private theorem optAdd3_le {c nc x y z r : Nat} {oa ob od : Option Nat}
    (hc : Nat.le c nc) (ha : ∀ na, oa = some na → Nat.le x na)
    (hb : ∀ nb, ob = some nb → Nat.le y nb) (hd : ∀ nd, od = some nd → Nat.le z nd)
    (h : optAdd3 nc oa ob od = some r) : Nat.le (c + x + y + z) r := by
  cases oa with | none => cases h | some na => cases ob with | none => cases h | some nb =>
    cases od with | none => cases h | some nd =>
      cases h; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc (ha na rfl)) (hb nb rfl)) (hd nd rfl)

private theorem optAdd3?_le {f : Nat → Nat} {oc oa ob od : Option Nat} {k x y z r : Nat}
    (hc : optFieldLe f oc) (ha : ∀ na, oa = some na → Nat.le x na)
    (hb : ∀ nb, ob = some nb → Nat.le y nb) (hd : ∀ nd, od = some nd → Nat.le z nd)
    (h : optAdd3? oc oa ob od = some r) : Nat.le (f k + x + y + z) r := by
  cases oc with | none => cases h | some nc => cases oa with | none => cases h | some na =>
    cases ob with | none => cases h | some nb => cases od with | none => cases h | some nd =>
      cases h; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hc k) (ha na rfl)) (hb nb rfl)) (hd nd rfl)

private theorem optAddMax2_le {c nc e x y r : Nat} {oe oa ob : Option Nat}
    (hc : Nat.le c nc) (he : ∀ ne, oe = some ne → Nat.le e ne)
    (ha : ∀ na, oa = some na → Nat.le x na) (hb : ∀ nb, ob = some nb → Nat.le y nb)
    (h : optAddMax2 nc oe oa ob = some r) : Nat.le (c + e + max x y) r := by
  cases oe with | none => cases h | some ne => cases oa with | none => cases h | some na =>
    cases ob with | none => cases h | some nb =>
      cases h; rw [natMaxB_eq]
      exact Nat.add_le_add (Nat.add_le_add hc (he ne rfl))
        (Nat.max_le.2 ⟨Nat.le_trans (ha na rfl) (Nat.le_max_left _ _),
          Nat.le_trans (hb nb rfl) (Nat.le_max_right _ _)⟩)

private theorem optAdd2Mul?_le {f : Nat → Nat} {oc oa ob : Option Nat} {k x y r : Nat}
    (hc : optFieldLe f oc) (ha : ∀ na, oa = some na → Nat.le x na) (hb : ∀ nb, ob = some nb → Nat.le y nb)
    (h : optAdd2Mul? oc k oa ob = some r) : Nat.le (f k + x + k * y) r := by
  cases oc with | none => cases h | some nc => cases oa with | none => cases h | some na =>
    cases ob with | none => cases h | some nb =>
      cases h; exact Nat.add_le_add (Nat.add_le_add (hc k) (ha na rfl)) (Nat.mul_le_mul_left k (hb nb rfl))

private theorem optAdd3Mul?_le {f : Nat → Nat} {oc oa ob od : Option Nat} {k x y z r : Nat}
    (hc : optFieldLe f oc) (ha : ∀ na, oa = some na → Nat.le x na)
    (hb : ∀ nb, ob = some nb → Nat.le y nb) (hd : ∀ nd, od = some nd → Nat.le z nd)
    (h : optAdd3Mul? oc k oa ob od = some r) : Nat.le (f k + x + y + k * z) r := by
  cases oc with | none => cases h | some nc => cases oa with | none => cases h | some na =>
    cases ob with | none => cases h | some nb => cases od with | none => cases h | some nd =>
      cases h; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hc k) (ha na rfl)) (hb nb rfl)) (Nat.mul_le_mul_left k (hd nd rfl))

private theorem optAdd1_of_some {c r : Nat} {oa : Option Nat} {P : Prop}
    (ha : ∀ na, oa = some na → P) (h : optAdd1 c oa = some r) : P := by
  cases oa with | none => cases h | some na => exact ha na rfl

private theorem optAdd1?_of_some {oc oa : Option Nat} {r : Nat} {P : Prop}
    (ha : ∀ na, oa = some na → P) (h : optAdd1? oc oa = some r) : P := by
  cases oc with | none => cases h | some _ => cases oa with | none => cases h | some na => exact ha na rfl

private theorem optAdd2_of_some {c r : Nat} {oa ob : Option Nat} {ba bb : Bool}
    (ha : ∀ na, oa = some na → ba = true) (hb : ∀ nb, ob = some nb → bb = true)
    (h : optAdd2 c oa ob = some r) : (ba && bb) = true := by
  cases oa with | none => cases h | some na => cases ob with | none => cases h | some nb =>
    rw [ha na rfl, hb nb rfl]; rfl

private theorem optAdd2?_of_some {oc oa ob : Option Nat} {r : Nat} {ba bb : Bool}
    (ha : ∀ na, oa = some na → ba = true) (hb : ∀ nb, ob = some nb → bb = true)
    (h : optAdd2? oc oa ob = some r) : (ba && bb) = true := by
  cases oc with | none => cases h | some _ => cases oa with | none => cases h | some na =>
    cases ob with | none => cases h | some nb => rw [ha na rfl, hb nb rfl]; rfl

private theorem optAdd3_of_some {c r : Nat} {oa ob od : Option Nat} {ba bb bd : Bool}
    (ha : ∀ na, oa = some na → ba = true) (hb : ∀ nb, ob = some nb → bb = true)
    (hd : ∀ nd, od = some nd → bd = true) (h : optAdd3 c oa ob od = some r) :
    (ba && bb && bd) = true := by
  cases oa with | none => cases h | some na => cases ob with | none => cases h | some nb =>
    cases od with | none => cases h | some nd => rw [ha na rfl, hb nb rfl, hd nd rfl]; rfl

private theorem optAdd3?_of_some {oc oa ob od : Option Nat} {r : Nat} {ba bb bd : Bool}
    (ha : ∀ na, oa = some na → ba = true) (hb : ∀ nb, ob = some nb → bb = true)
    (hd : ∀ nd, od = some nd → bd = true) (h : optAdd3? oc oa ob od = some r) :
    (ba && bb && bd) = true := by
  cases oc with | none => cases h | some _ => cases oa with | none => cases h | some na =>
    cases ob with | none => cases h | some nb => cases od with | none => cases h | some nd =>
      rw [ha na rfl, hb nb rfl, hd nd rfl]; rfl

private theorem optAdd1?_op_le {c : Nat} {oc oa : Option Nat} {x r : Nat}
    (hc : ∀ nc, oc = some nc → Nat.le c nc) (ha : ∀ na, oa = some na → Nat.le x na)
    (h : optAdd1? oc oa = some r) : Nat.le (c + x) r := by
  cases oc with | none => cases h | some nc => cases oa with | none => cases h | some na =>
    cases h; exact Nat.add_le_add (hc nc rfl) (ha na rfl)

private theorem optAdd1?_op_qfree {q : Bool} {oc oa : Option Nat} {r : Nat} {ba : Bool}
    (hq : ∀ nc, oc = some nc → q = false) (ha : ∀ na, oa = some na → ba = true)
    (h : optAdd1? oc oa = some r) : (!q && ba) = true := by
  cases oc with | none => cases h | some nc => cases oa with | none => cases h | some na =>
    rw [hq nc rfl, ha na rfl]; rfl

private theorem exprQFree_of_evalExprMRec_some {qOp : O.Op → Bool} {t : ExprConstTbl}
    {opC : O.Op → Option Nat} (hq : ∀ o c, opC o = some c → qOp o = false)
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) {c : Nat}
    (h : evalExprMRec t opC e = some c) : exprQFree qOp e = true := by
  induction e generalizing c with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih => exact optAdd1?_op_qfree (hq o) (fun _ => ih) h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      exact optAdd1_of_some (fun _ => ih) h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      exact optAdd1?_of_some (fun _ => ih) h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
      exact optAdd2_of_some (fun _ => iha) (fun _ => ihb) h
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      exact optAdd2?_of_some (fun _ => iha) (fun _ => ihb) h
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
      exact optAdd3_of_some (fun _ => ihc) (fun _ => iha) (fun _ => ihb) h
  | foldrB _ _ _ _ ihl ihz ihf =>
      exact optAdd3?_of_some (fun _ => ihl) (fun _ => ihz) (fun _ => ihf) h

private theorem astExprM_le_of_evalExprMRec {sp : AstCostSpec S O I} {t : ExprConstTbl}
    (ht : sp.NonOpLe t) {opC : O.Op → Option Nat}
    (hop : ∀ o c, opC o = some c → Nat.le (sp.cOp o) c)
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) {c : Nat}
    (h : evalExprMRec t opC e = some c) : Nat.le (astExprM sp e) c := by
  cases ht with
  | mk hVar hUnit hBool hNat hNone hNil hNot hFst hSnd hInl hInr hSome hLen hTconst
       hMulK hDivK hModK hAdd hSub hLt hEqN hAnd hPair hCons hTake hTget hLetE
       hAppendL hFindB hAnyB hMapB hIte hCaseOpt hCaseSum hTset hFoldrB =>
    induction e generalizing c with
    | var _ => cases h; exact hVar
    | unit => cases h; exact hUnit
    | bool _ => cases h; exact hBool
    | nat k => dsimp only [evalExprMRec] at h; rw [h] at hNat; exact hNat k
    | none => cases h; exact hNone
    | nil => cases h; exact hNil
    | op o _ ih => exact optAdd1?_op_le (hop o) (fun _ => ih) h
    | not _ ih => exact optAdd1_le hNot (fun _ => ih) h
    | fst _ ih => exact optAdd1_le hFst (fun _ => ih) h
    | snd _ ih => exact optAdd1_le hSnd (fun _ => ih) h
    | inl _ ih => exact optAdd1_le hInl (fun _ => ih) h
    | inr _ ih => exact optAdd1_le hInr (fun _ => ih) h
    | some _ ih => exact optAdd1_le hSome (fun _ => ih) h
    | len _ ih => exact optAdd1_le hLen (fun _ => ih) h
    | tconst _ ih => exact optAdd1_le hTconst (fun _ => ih) h
    | mulK _ _ ih => exact optAdd1?_le hMulK (fun _ => ih) h
    | divK _ _ ih => exact optAdd1?_le hDivK (fun _ => ih) h
    | modK _ _ ih => exact optAdd1?_le hModK (fun _ => ih) h
    | add _ _ iha ihb => exact optAdd2_le hAdd (fun _ => iha) (fun _ => ihb) h
    | sub _ _ iha ihb => exact optAdd2_le hSub (fun _ => iha) (fun _ => ihb) h
    | lt _ _ iha ihb => exact optAdd2_le hLt (fun _ => iha) (fun _ => ihb) h
    | eqN _ _ iha ihb => exact optAdd2_le hEqN (fun _ => iha) (fun _ => ihb) h
    | and _ _ iha ihb => exact optAdd2_le hAnd (fun _ => iha) (fun _ => ihb) h
    | pair _ _ iha ihb => exact optAdd2_le hPair (fun _ => iha) (fun _ => ihb) h
    | cons _ _ iha ihb => exact optAdd2_le hCons (fun _ => iha) (fun _ => ihb) h
    | take _ _ iha ihb => exact optAdd2_le hTake (fun _ => iha) (fun _ => ihb) h
    | tget _ _ iha ihb => exact optAdd2_le hTget (fun _ => iha) (fun _ => ihb) h
    | letE _ _ iha ihb => exact optAdd2_le hLetE (fun _ => iha) (fun _ => ihb) h
    | appendL _ _ _ iha ihb => exact optAdd2?_le hAppendL (fun _ => iha) (fun _ => ihb) h
    | findB _ _ _ iha ihb => exact optAdd2?_le hFindB (fun _ => iha) (fun _ => ihb) h
    | anyB _ _ _ iha ihb => exact optAdd2?_le hAnyB (fun _ => iha) (fun _ => ihb) h
    | mapB _ _ _ iha ihb => exact optAdd2?_le hMapB (fun _ => iha) (fun _ => ihb) h
    | ite _ _ _ ihc iha ihb => exact optAdd3_le hIte (fun _ => ihc) (fun _ => iha) (fun _ => ihb) h
    | caseOpt _ _ _ ihc iha ihb => exact optAdd3_le hCaseOpt (fun _ => ihc) (fun _ => iha) (fun _ => ihb) h
    | caseSum _ _ _ ihc iha ihb => exact optAdd3_le hCaseSum (fun _ => ihc) (fun _ => iha) (fun _ => ihb) h
    | tset _ _ _ ihc iha ihb => exact optAdd3_le hTset (fun _ => ihc) (fun _ => iha) (fun _ => ihb) h
    | foldrB _ _ _ _ ihl ihz ihf => exact optAdd3?_le hFoldrB (fun _ => ihl) (fun _ => ihz) (fun _ => ihf) h

private theorem astExprW_le_of_evalExprWRec {sp : AstCostSpec S O I} {t : ExprConstTbl}
    (ht : sp.NonOpLe t) {opC : O.Op → Option Nat}
    (hop : ∀ o c, opC o = some c → Nat.le (sp.cOp o) c)
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) {c : Nat}
    (h : evalExprWRec t opC e = some c) : Nat.le (astExprW sp e) c := by
  cases ht with
  | mk hVar hUnit hBool hNat hNone hNil hNot hFst hSnd hInl hInr hSome hLen hTconst
       hMulK hDivK hModK hAdd hSub hLt hEqN hAnd hPair hCons hTake hTget hLetE
       hAppendL hFindB hAnyB hMapB hIte hCaseOpt hCaseSum hTset hFoldrB =>
    induction e generalizing c with
    | var _ => cases h; exact hVar
    | unit => cases h; exact hUnit
    | bool _ => cases h; exact hBool
    | nat k => dsimp only [evalExprWRec] at h; rw [h] at hNat; exact hNat k
    | none => cases h; exact hNone
    | nil => cases h; exact hNil
    | op o _ ih => exact optAdd1?_op_le (hop o) (fun _ => ih) h
    | not _ ih => exact optAdd1_le hNot (fun _ => ih) h
    | fst _ ih => exact optAdd1_le hFst (fun _ => ih) h
    | snd _ ih => exact optAdd1_le hSnd (fun _ => ih) h
    | inl _ ih => exact optAdd1_le hInl (fun _ => ih) h
    | inr _ ih => exact optAdd1_le hInr (fun _ => ih) h
    | some _ ih => exact optAdd1_le hSome (fun _ => ih) h
    | len _ ih => exact optAdd1_le hLen (fun _ => ih) h
    | tconst _ ih => exact optAdd1_le hTconst (fun _ => ih) h
    | mulK _ _ ih => exact optAdd1?_le hMulK (fun _ => ih) h
    | divK _ _ ih => exact optAdd1?_le hDivK (fun _ => ih) h
    | modK _ _ ih => exact optAdd1?_le hModK (fun _ => ih) h
    | add _ _ iha ihb => exact optAdd2_le hAdd (fun _ => iha) (fun _ => ihb) h
    | sub _ _ iha ihb => exact optAdd2_le hSub (fun _ => iha) (fun _ => ihb) h
    | lt _ _ iha ihb => exact optAdd2_le hLt (fun _ => iha) (fun _ => ihb) h
    | eqN _ _ iha ihb => exact optAdd2_le hEqN (fun _ => iha) (fun _ => ihb) h
    | and _ _ iha ihb => exact optAdd2_le hAnd (fun _ => iha) (fun _ => ihb) h
    | pair _ _ iha ihb => exact optAdd2_le hPair (fun _ => iha) (fun _ => ihb) h
    | cons _ _ iha ihb => exact optAdd2_le hCons (fun _ => iha) (fun _ => ihb) h
    | take _ _ iha ihb => exact optAdd2_le hTake (fun _ => iha) (fun _ => ihb) h
    | tget _ _ iha ihb => exact optAdd2_le hTget (fun _ => iha) (fun _ => ihb) h
    | letE _ _ iha ihb => exact optAdd2_le hLetE (fun _ => iha) (fun _ => ihb) h
    | appendL _ _ _ iha ihb => exact optAdd2?_le hAppendL (fun _ => iha) (fun _ => ihb) h
    | findB _ _ _ iha ihb => exact optAdd2Mul?_le hFindB (fun _ => iha) (fun _ => ihb) h
    | anyB _ _ _ iha ihb => exact optAdd2Mul?_le hAnyB (fun _ => iha) (fun _ => ihb) h
    | mapB _ _ _ iha ihb => exact optAdd2Mul?_le hMapB (fun _ => iha) (fun _ => ihb) h
    | ite _ _ _ ihc iha ihb => exact optAddMax2_le hIte (fun _ => ihc) (fun _ => iha) (fun _ => ihb) h
    | caseOpt _ _ _ ihc iha ihb => exact optAddMax2_le hCaseOpt (fun _ => ihc) (fun _ => iha) (fun _ => ihb) h
    | caseSum _ _ _ ihc iha ihb => exact optAddMax2_le hCaseSum (fun _ => ihc) (fun _ => iha) (fun _ => ihb) h
    | tset _ _ _ ihc iha ihb => exact optAdd3_le hTset (fun _ => ihc) (fun _ => iha) (fun _ => ihb) h
    | foldrB _ _ _ _ ihl ihz ihf => exact optAdd3Mul?_le hFoldrB (fun _ => ihl) (fun _ => ihz) (fun _ => ihf) h

theorem astExprM_of_nonOpLe {sp : AstCostSpec S O I} {t : ExprConstTbl} (ht : sp.NonOpLe t)
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) {n : Nat}
    (h : optNatLe (evalExprMOpFree t e) n = true) : Nat.le (astExprM sp e) n := by
  unfold optNatLe evalExprMOpFree at h
  cases he : evalExprMRec t (fun _ => none) e with
  | none => rw [he] at h; cases h
  | some c => rw [he] at h; exact Nat.le_trans (astExprM_le_of_evalExprMRec ht (fun _ _ h => by cases h) e he) (Nat.le_of_ble_eq_true h)

theorem astExprW_of_nonOpLe {sp : AstCostSpec S O I} {t : ExprConstTbl} (ht : sp.NonOpLe t)
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) {n : Nat}
    (h : optNatLe (evalExprWOpFree t e) n = true) : Nat.le (astExprW sp e) n := by
  unfold optNatLe evalExprWOpFree at h
  cases he : evalExprWRec t (fun _ => none) e with
  | none => rw [he] at h; cases h
  | some c => rw [he] at h; exact Nat.le_trans (astExprW_le_of_evalExprWRec ht (fun _ _ h => by cases h) e he) (Nat.le_of_ble_eq_true h)

theorem astExprQF_of_nonOpLe {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {t : ExprConstTbl} (ht : spT.NonOpLe t)
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) {n : Nat}
    (h : optNatLe (evalExprMOpFree t e) n = true) : Nat.le (astExprQF qOp spT spM e) n := by
  unfold optNatLe evalExprMOpFree at h
  cases he : evalExprMRec t (fun _ => none) e with
  | none => rw [he] at h; cases h
  | some c =>
      rw [he] at h
      exact astExprQF_of_qFree_nle (exprQFree_of_evalExprMRec_some (fun _ _ h => by cases h) e he)
        (Nat.le_trans (astExprM_le_of_evalExprMRec ht (fun _ _ h => by cases h) e he) (Nat.le_of_ble_eq_true h))

@[expose] def tightExprConstTbl : ExprConstTbl where
  cVar := 6; cUnit := 4; cBool := 4; cNat := some 4; cNone := 4; cNil := 11
  cNot := 8; cFst := 9; cSnd := 9; cInl := 16; cInr := 16; cSome := 16; cLen := 5; cTconst := 13
  cMulK := some 8; cDivK := some 8; cModK := some 8
  cAdd := 10; cSub := 10; cLt := 11; cEqN := 15; cAnd := 10; cPair := 18
  cCons := 28; cTake := 19; cTget := 26; cLetE := 6
  cAppendL := some 37; cFindB := some 49; cAnyB := some 52; cMapB := some 52
  cIte := 6; cCaseOpt := 21; cCaseSum := 39; cTset := 52; cFoldrB := some 38

@[expose] def macroExprConstTbl : ExprConstTbl where
  cVar := 6; cUnit := 4; cBool := 4; cNat := some 4; cNone := 4; cNil := 11
  cNot := 20; cFst := 21; cSnd := 21; cInl := 28; cInr := 28; cSome := 28; cLen := 17; cTconst := 25
  cMulK := some 20; cDivK := some 20; cModK := some 20
  cAdd := 34; cSub := 34; cLt := 35; cEqN := 39; cAnd := 34; cPair := 42
  cCons := 52; cTake := 43; cTget := 50; cLetE := 6
  cAppendL := some 61; cFindB := some 59; cAnyB := some 59; cMapB := some 64
  cIte := 18; cCaseOpt := 33; cCaseSum := 51; cTset := 88; cFoldrB := some 181

@[expose] def varCountExprConstTbl : ExprConstTbl where
  cVar := 1; cUnit := 0; cBool := 0; cNat := some 0; cNone := 0; cNil := 0
  cNot := 0; cFst := 0; cSnd := 0; cInl := 0; cInr := 0; cSome := 0; cLen := 0; cTconst := 0
  cMulK := some 0; cDivK := some 0; cModK := some 0
  cAdd := 0; cSub := 0; cLt := 0; cEqN := 0; cAnd := 0; cPair := 0
  cCons := 0; cTake := 0; cTget := 0; cLetE := 0
  cAppendL := some 0; cFindB := some 0; cAnyB := some 0; cMapB := some 0
  cIte := 0; cCaseOpt := 0; cCaseSum := 0; cTset := 0; cFoldrB := some 0

theorem tightLenSpec_nonOpLe (opL : O.Op → Nat) (sL : I.smp.Samp → Nat) (qL : I.Tag → Nat) :
    (tightLenSpec I opL sL qL).NonOpLe tightExprConstTbl := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact Nat.le_refl _ | exact fun _ => Nat.le_refl _

theorem macroLenSpec_nonOpLe (opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) :
    (macroLenSpec I opW sW qW).NonOpLe macroExprConstTbl := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact Nat.le_refl _ | exact fun _ => Nat.le_refl _

theorem varCountSpec_nonOpLe :
    (varCountSpec S O I).NonOpLe varCountExprConstTbl := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | exact Nat.le_refl _ | exact fun _ => Nat.le_refl _

theorem astExprM_varCountSpec_of_rec {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) {n : Nat}
    (h : optNatLe (evalExprMRec varCountExprConstTbl (fun _ => some 0) e) n = true) :
    Nat.le (astExprM (varCountSpec S O I) e) n := by
  unfold optNatLe at h
  cases he : evalExprMRec varCountExprConstTbl (fun _ => some 0) e with
  | none => rw [he] at h; cases h
  | some c =>
      rw [he] at h
      exact Nat.le_trans
        (astExprM_le_of_evalExprMRec (varCountSpec_nonOpLe (S := S) (O := O) (I := I))
          (fun _ _ h0 => by cases h0; exact Nat.le_refl 0) e he)
        (Nat.le_of_ble_eq_true h)

theorem astExprM_of_nonOpLe_constOp {sp : AstCostSpec S O I} {t : ExprConstTbl} (ht : sp.NonOpLe t)
    {cOp : Nat} (hOp : ∀ o, Nat.le (sp.cOp o) cOp)
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) {n : Nat}
    (h : optNatLe (evalExprMRec t (fun _ => some cOp) e) n = true) : Nat.le (astExprM sp e) n := by
  unfold optNatLe at h
  cases he : evalExprMRec t (fun _ => some cOp) e with
  | none => rw [he] at h; cases h
  | some c =>
      rw [he] at h
      exact Nat.le_trans
        (astExprM_le_of_evalExprMRec ht (fun o _ h0 => by cases h0; exact hOp o) e he)
        (Nat.le_of_ble_eq_true h)

theorem astExprW_of_nonOpLe_constOp {sp : AstCostSpec S O I} {t : ExprConstTbl} (ht : sp.NonOpLe t)
    {cOp : Nat} (hOp : ∀ o, Nat.le (sp.cOp o) cOp)
    {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u) {n : Nat}
    (h : optNatLe (evalExprWRec t (fun _ => some cOp) e) n = true) : Nat.le (astExprW sp e) n := by
  unfold optNatLe at h
  cases he : evalExprWRec t (fun _ => some cOp) e with
  | none => rw [he] at h; cases h
  | some c =>
      rw [he] at h
      exact Nat.le_trans
        (astExprW_le_of_evalExprWRec ht (fun o _ h0 => by cases h0; exact hOp o) e he)
        (Nat.le_of_ble_eq_true h)

/-! ### Reflective Linear + `max` `Nat` Inequality Checker (Zero `brecOn`) -/

inductive LinTerm where
  | const (n : Nat)
  | var (i : Nat)
  | add (a b : LinTerm)
  | scale (k : Nat) (a : LinTerm)
  | scaleR (a : LinTerm) (k : Nat)
  | max (a b : LinTerm)

@[expose] noncomputable def linEnvLookup (env : List Nat) (n : Nat) : Nat :=
  @List.rec Nat (fun _ => Nat → Nat)
    (fun _ => 0)
    (fun x _ ih k => @Nat.casesOn (fun _ => Nat) k x (fun k' => ih k'))
    env n

@[expose] noncomputable def LinTerm.eval (env : List Nat) (t : LinTerm) : Nat :=
  @LinTerm.rec (fun _ => Nat)
    (fun n => n)
    (fun i => linEnvLookup env i)
    (fun _ _ ia ib => ia + ib)
    (fun k _ ia => k * ia)
    (fun _ k ia => ia * k)
    (fun _ _ ia ib => Max.max ia ib)
    t

@[expose] def natMinB (a b : Nat) : Nat := Bool.casesOn (Nat.ble a b) b a

@[expose] noncomputable def linInsertAdd (v c : Nat) (p : List (Nat × Nat)) : List (Nat × Nat) :=
  @List.rec (Nat × Nat) (fun _ => List (Nat × Nat))
    (Bool.casesOn (Nat.beq c 0) [(v, c)] [])
    (fun hd rest ih =>
      Bool.casesOn (Nat.beq v hd.1)
        (Bool.casesOn (Nat.ble v hd.1)
          (hd :: ih)
          (Bool.casesOn (Nat.beq c 0) ((v, c) :: hd :: rest) (hd :: rest)))
        ((hd.1, Nat.add c hd.2) :: rest))
    p

@[expose] noncomputable def linMapAdd (p q : List (Nat × Nat)) : List (Nat × Nat) :=
  @List.rec (Nat × Nat) (fun _ => List (Nat × Nat)) q (fun hd _ ih => linInsertAdd hd.1 hd.2 ih) p

@[expose] noncomputable def linMapScale (k : Nat) (p : List (Nat × Nat)) : List (Nat × Nat) :=
  Bool.casesOn (Nat.beq k 0)
    (@List.rec (Nat × Nat) (fun _ => List (Nat × Nat)) []
      (fun hd _ ih => (hd.1, Nat.mul k hd.2) :: ih) p)
    []

@[expose] noncomputable def linMapExtract (v : Nat) (p : List (Nat × Nat)) : Nat × List (Nat × Nat) :=
  @List.rec (Nat × Nat) (fun _ => Nat × List (Nat × Nat))
    (0, [])
    (fun hd rest ih =>
      Bool.casesOn (Nat.beq v hd.1) (ih.1, hd :: ih.2) (hd.2, rest))
    p

@[expose] noncomputable def linMapMax (p q : List (Nat × Nat)) : List (Nat × Nat) :=
  @List.rec (Nat × Nat) (fun _ => List (Nat × Nat) → List (Nat × Nat))
    (fun q => q)
    (fun hd _ ih q =>
      let r := linMapExtract hd.1 q
      linInsertAdd hd.1 (natMaxB hd.2 r.1) (ih r.2))
    p q

@[expose] noncomputable def linMapMin (p q : List (Nat × Nat)) : List (Nat × Nat) :=
  @List.rec (Nat × Nat) (fun _ => List (Nat × Nat) → List (Nat × Nat))
    (fun _ => [])
    (fun hd _ ih q =>
      let r := linMapExtract hd.1 q
      linInsertAdd hd.1 (natMinB hd.2 r.1) (ih r.2))
    p q

@[expose] noncomputable def linConsumeNz (v c : Nat) (p : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  @List.rec (Nat × Nat) (fun _ => Option (List (Nat × Nat)))
    none
    (fun hd rest ih =>
      Bool.casesOn (Nat.beq v hd.1)
        (Bool.casesOn (Nat.ble v hd.1)
          (Option.casesOn ih none (fun rest' => some (hd :: rest')))
          none)
        (Bool.casesOn (Nat.ble c hd.2) none (some ((hd.1, Nat.sub hd.2 c) :: rest))))
    p

@[expose] noncomputable def linConsume (v c : Nat) (p : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  Bool.casesOn (Nat.beq c 0) (linConsumeNz v c p) (some p)

@[expose] noncomputable def linMapLe (p q : List (Nat × Nat)) : Bool :=
  @List.rec (Nat × Nat) (fun _ => List (Nat × Nat) → Bool)
    (fun _ => true)
    (fun hd _ ih q => Option.casesOn (linConsume hd.1 hd.2 q) false (fun q' => ih q'))
    p q

@[expose] noncomputable def LinTerm.toUpper (t : LinTerm) : Nat × List (Nat × Nat) :=
  @LinTerm.rec (fun _ => Nat × List (Nat × Nat))
    (fun n => (n, []))
    (fun i => (0, [(i, 1)]))
    (fun _ _ ia ib => (Nat.add ia.1 ib.1, linMapAdd ia.2 ib.2))
    (fun k _ ia => (Nat.mul k ia.1, linMapScale k ia.2))
    (fun _ k ia => (Nat.mul k ia.1, linMapScale k ia.2))
    (fun _ _ ia ib => (natMaxB ia.1 ib.1, linMapMax ia.2 ib.2))
    t

@[expose] noncomputable def LinTerm.toLower (t : LinTerm) : Nat × List (Nat × Nat) :=
  @LinTerm.rec (fun _ => Nat × List (Nat × Nat))
    (fun n => (n, []))
    (fun i => (0, [(i, 1)]))
    (fun _ _ ia ib => (Nat.add ia.1 ib.1, linMapAdd ia.2 ib.2))
    (fun k _ ia => (Nat.mul k ia.1, linMapScale k ia.2))
    (fun _ k ia => (Nat.mul k ia.1, linMapScale k ia.2))
    (fun _ _ ia ib => (natMinB ia.1 ib.1, linMapMin ia.2 ib.2))
    t

@[expose] noncomputable def linPairLe (a b : Nat × List (Nat × Nat)) : Bool :=
  Bool.casesOn (Nat.ble a.1 b.1) false (linMapLe a.2 b.2)

private noncomputable def linMapEval (env : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (v, c) :: ps => c * linEnvLookup env v + linMapEval env ps

private theorem natMinB_le_left (a b : Nat) : natMinB a b ≤ a := by
  unfold natMinB; cases h : Nat.ble a b
  · exact Nat.le_of_lt (Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h))
  · exact Nat.le_refl a

private theorem natMaxB_ge_left (a b : Nat) : a ≤ natMaxB a b := by
  rw [natMaxB_eq]; exact Nat.le_max_left a b

private theorem natMaxB_ge_right (a b : Nat) : b ≤ natMaxB a b := by
  rw [natMaxB_eq]; exact Nat.le_max_right a b

private theorem linMapEval_insertAdd (env : List Nat) (v c : Nat) :
    ∀ p, linMapEval env (linInsertAdd v c p) = c * linEnvLookup env v + linMapEval env p
  | [] => by
    change linMapEval env (Bool.casesOn (Nat.beq c 0) [(v, c)] []) = _
    cases hc : Nat.beq c 0
    · simp [linMapEval]
    · simp [Nat.eq_of_beq_eq_true hc, linMapEval]
  | (v', c') :: rest => by
    change linMapEval env (Bool.casesOn (Nat.beq v v')
      (Bool.casesOn (Nat.ble v v')
        ((v', c') :: linInsertAdd v c rest)
        (Bool.casesOn (Nat.beq c 0) ((v, c) :: (v', c') :: rest) ((v', c') :: rest)))
      ((v', Nat.add c c') :: rest)) = _
    cases hv : Nat.beq v v'
    · cases Nat.ble v v'
      · simp only [linMapEval, linMapEval_insertAdd env v c rest]
        rw [← Nat.add_assoc, Nat.add_comm (c' * linEnvLookup env v') (c * linEnvLookup env v), Nat.add_assoc]
      · cases hc : Nat.beq c 0
        · simp [linMapEval]
        · simp [Nat.eq_of_beq_eq_true hc, linMapEval]
    · have hveq := Nat.eq_of_beq_eq_true hv; subst hveq
      show (c + c') * linEnvLookup env v + linMapEval env rest = _
      rw [Nat.add_mul, Nat.add_assoc]; rfl

private theorem linMapEval_add (env : List Nat) :
    ∀ p q, linMapEval env (linMapAdd p q) = linMapEval env p + linMapEval env q
  | [], q => by simp [linMapAdd, linMapEval]
  | (v, c) :: ps, q => by
    change linMapEval env (linInsertAdd v c (linMapAdd ps q)) = _
    simp only [linMapEval, linMapEval_insertAdd, linMapEval_add env ps q, Nat.add_assoc]

private theorem linMapEval_scale (env : List Nat) (k : Nat) :
    ∀ p, linMapEval env (linMapScale k p) = k * linMapEval env p := by
  intro p; unfold linMapScale
  cases hk : Nat.beq k 0
  · induction p with
    | nil => simp [linMapEval]
    | cons hd rest ih =>
      rcases hd with ⟨v, c⟩
      change (k * c) * linEnvLookup env v + linMapEval env (List.rec [] (fun hd _ ih => (hd.1, Nat.mul k hd.2) :: ih) rest) = _
      rw [ih]; simp only [linMapEval, Nat.mul_add, Nat.mul_assoc]
  · simp [Nat.eq_of_beq_eq_true hk, linMapEval]

private theorem linMapEval_extract (env : List Nat) (v : Nat) :
    ∀ q, linMapEval env q = (linMapExtract v q).1 * linEnvLookup env v + linMapEval env (linMapExtract v q).2
  | [] => by simp [linMapExtract, linMapEval]
  | (v', c') :: rest => by
    change linMapEval env ((v', c') :: rest) =
      (@Bool.casesOn (fun _ => Nat × List (Nat × Nat)) (Nat.beq v v')
        ((linMapExtract v rest).1, (v', c') :: (linMapExtract v rest).2) (c', rest)).1 * linEnvLookup env v +
      linMapEval env (@Bool.casesOn (fun _ => Nat × List (Nat × Nat)) (Nat.beq v v')
        ((linMapExtract v rest).1, (v', c') :: (linMapExtract v rest).2) (c', rest)).2
    cases hv : Nat.beq v v'
    · simp only [linMapEval]; rw [linMapEval_extract env v rest, ← Nat.add_assoc, Nat.add_comm (c' * linEnvLookup env v'), Nat.add_assoc]
    · have hveq := Nat.eq_of_beq_eq_true hv; subst hveq; rfl

private theorem linMapEval_max_left (env : List Nat) : ∀ p q, linMapEval env p ≤ linMapEval env (linMapMax p q)
  | [], _ => Nat.zero_le _
  | (v, c) :: ps, q => by
    change c * linEnvLookup env v + linMapEval env ps ≤
      linMapEval env (linInsertAdd v (natMaxB c (linMapExtract v q).1) (linMapMax ps (linMapExtract v q).2))
    rw [linMapEval_insertAdd]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (natMaxB_ge_left c _)) (linMapEval_max_left env ps _)

private theorem linMapEval_max_right (env : List Nat) : ∀ p q, linMapEval env q ≤ linMapEval env (linMapMax p q)
  | [], _ => Nat.le_refl _
  | (v, c) :: ps, q => by
    change linMapEval env q ≤
      linMapEval env (linInsertAdd v (natMaxB c (linMapExtract v q).1) (linMapMax ps (linMapExtract v q).2))
    rw [linMapEval_insertAdd, linMapEval_extract env v q]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (natMaxB_ge_right c _)) (linMapEval_max_right env ps _)

private theorem linMapEval_min_left (env : List Nat) : ∀ p q, linMapEval env (linMapMin p q) ≤ linMapEval env p
  | [], _ => Nat.le_refl 0
  | (v, c) :: ps, q => by
    change linMapEval env (linInsertAdd v (natMinB c (linMapExtract v q).1) (linMapMin ps (linMapExtract v q).2)) ≤
      c * linEnvLookup env v + linMapEval env ps
    rw [linMapEval_insertAdd]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (natMinB_le_left c _)) (linMapEval_min_left env ps _)

private theorem linMapEval_consumeNz (env : List Nat) (v c : Nat) :
    ∀ {q q'}, linConsumeNz v c q = some q' → c * linEnvLookup env v + linMapEval env q' = linMapEval env q
  | [], _, h => by cases h
  | (v', c') :: rest, q', h => by
    change Bool.casesOn (Nat.beq v v')
      (Bool.casesOn (Nat.ble v v')
        (Option.casesOn (linConsumeNz v c rest) none (fun rest' => some ((v', c') :: rest')))
        none)
      (Bool.casesOn (Nat.ble c c') none (some ((v', Nat.sub c' c) :: rest))) = some q' at h
    cases hv : Nat.beq v v'
    · rw [hv] at h
      cases hble : Nat.ble v v'
      · rw [hble] at h
        cases hrec : linConsumeNz v c rest with
        | none => rw [hrec] at h; cases h
        | some rest' =>
          rw [hrec] at h; cases h
          simp only [linMapEval]
          rw [← Nat.add_assoc, Nat.add_comm (c * linEnvLookup env v), Nat.add_assoc, linMapEval_consumeNz env v c hrec]
      · rw [hble] at h; cases h
    · rw [hv] at h
      have hveq := Nat.eq_of_beq_eq_true hv; subst hveq
      cases hle : Nat.ble c c'
      · rw [hle] at h; cases h
      · rw [hle] at h; cases h
        show c * linEnvLookup env v + ((c' - c) * linEnvLookup env v + linMapEval env rest) = c' * linEnvLookup env v + linMapEval env rest
        rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_ble_eq_true hle)]

private theorem linMapEval_consume (env : List Nat) (v c : Nat) :
    ∀ {q q'}, linConsume v c q = some q' → c * linEnvLookup env v + linMapEval env q' = linMapEval env q := by
  intro q q' h; unfold linConsume at h
  cases hc : Nat.beq c 0
  · rw [hc] at h; exact linMapEval_consumeNz env v c h
  · rw [hc] at h; cases h; simp [Nat.eq_of_beq_eq_true hc]

private theorem linMapEval_le_of_linMapLe (env : List Nat) :
    ∀ p q, linMapLe p q = true → linMapEval env p ≤ linMapEval env q
  | [], _, _ => Nat.zero_le _
  | (v, c) :: ps, q, h => by
    change Option.casesOn (linConsume v c q) false (fun q' => linMapLe ps q') = true at h
    cases hcon : linConsume v c q with
    | none => rw [hcon] at h; cases h
    | some q' =>
      rw [hcon] at h; simp only [linMapEval]; rw [← linMapEval_consume env v c hcon]
      exact Nat.add_le_add_left (linMapEval_le_of_linMapLe env ps q' h) _

private theorem linTerm_eval_le_upper (env : List Nat) :
    ∀ t : LinTerm, t.eval env ≤ t.toUpper.1 + linMapEval env t.toUpper.2
  | .const n => by change n ≤ n + 0; omega
  | .var i => by change linEnvLookup env i ≤ 0 + (1 * linEnvLookup env i + 0); omega
  | .add a b => by
    change a.eval env + b.eval env ≤ (a.toUpper.1 + b.toUpper.1) + linMapEval env (linMapAdd a.toUpper.2 b.toUpper.2)
    rw [linMapEval_add]
    have ha := linTerm_eval_le_upper env a; have hb := linTerm_eval_le_upper env b; omega
  | .scale k a => by
    change k * a.eval env ≤ k * a.toUpper.1 + linMapEval env (linMapScale k a.toUpper.2)
    rw [linMapEval_scale, ← Nat.mul_add]
    exact Nat.mul_le_mul_left k (linTerm_eval_le_upper env a)
  | .scaleR a k => by
    change a.eval env * k ≤ k * a.toUpper.1 + linMapEval env (linMapScale k a.toUpper.2)
    rw [Nat.mul_comm (a.eval env) k, linMapEval_scale, ← Nat.mul_add]
    exact Nat.mul_le_mul_left k (linTerm_eval_le_upper env a)
  | .max a b => by
    change max (a.eval env) (b.eval env) ≤ natMaxB a.toUpper.1 b.toUpper.1 + linMapEval env (linMapMax a.toUpper.2 b.toUpper.2)
    exact Nat.max_le.mpr ⟨
      Nat.le_trans (linTerm_eval_le_upper env a) (Nat.add_le_add (natMaxB_ge_left _ _) (linMapEval_max_left env _ _)),
      Nat.le_trans (linTerm_eval_le_upper env b) (Nat.add_le_add (natMaxB_ge_right _ _) (linMapEval_max_right env _ _))⟩

private theorem linTerm_lower_le_eval (env : List Nat) :
    ∀ t : LinTerm, t.toLower.1 + linMapEval env t.toLower.2 ≤ t.eval env
  | .const n => by change n + 0 ≤ n; omega
  | .var i => by change 0 + (1 * linEnvLookup env i + 0) ≤ linEnvLookup env i; omega
  | .add a b => by
    change (a.toLower.1 + b.toLower.1) + linMapEval env (linMapAdd a.toLower.2 b.toLower.2) ≤ a.eval env + b.eval env
    rw [linMapEval_add]
    have ha := linTerm_lower_le_eval env a; have hb := linTerm_lower_le_eval env b; omega
  | .scale k a => by
    change k * a.toLower.1 + linMapEval env (linMapScale k a.toLower.2) ≤ k * a.eval env
    rw [linMapEval_scale, ← Nat.mul_add]
    exact Nat.mul_le_mul_left k (linTerm_lower_le_eval env a)
  | .scaleR a k => by
    change k * a.toLower.1 + linMapEval env (linMapScale k a.toLower.2) ≤ a.eval env * k
    rw [Nat.mul_comm (a.eval env) k, linMapEval_scale, ← Nat.mul_add]
    exact Nat.mul_le_mul_left k (linTerm_lower_le_eval env a)
  | .max a b => by
    change natMinB a.toLower.1 b.toLower.1 + linMapEval env (linMapMin a.toLower.2 b.toLower.2) ≤ max (a.eval env) (b.eval env)
    exact Nat.le_trans (Nat.add_le_add (natMinB_le_left _ _) (linMapEval_min_left env _ _))
      (Nat.le_trans (linTerm_lower_le_eval env a) (Nat.le_max_left _ _))

theorem linTerm_le_of_check (env : List Nat) (lhs rhs : LinTerm)
    (h : linPairLe lhs.toUpper rhs.toLower = true) : Nat.le (lhs.eval env) (rhs.eval env) := by
  unfold linPairLe at h
  cases hc : Nat.ble lhs.toUpper.1 rhs.toLower.1
  · rw [hc] at h; cases h
  · rw [hc] at h
    exact Nat.le_trans (linTerm_eval_le_upper env lhs)
      (Nat.le_trans (Nat.add_le_add (Nat.le_of_ble_eq_true hc) (linMapEval_le_of_linMapLe env _ _ h))
        (linTerm_lower_le_eval env rhs))

theorem linTerm_le_of_check_with_le (env : List Nat) (lhs rhs lTerm rTerm : LinTerm)
    (hLR : Nat.le (lTerm.eval env) (rTerm.eval env))
    (h : linPairLe (Nat.add lhs.toUpper.1 rTerm.toUpper.1, linMapAdd lhs.toUpper.2 rTerm.toUpper.2)
      (Nat.add rhs.toLower.1 lTerm.toLower.1, linMapAdd rhs.toLower.2 lTerm.toLower.2) = true) :
    Nat.le (lhs.eval env) (rhs.eval env) := by
  unfold linPairLe at h
  cases hc : Nat.ble (Nat.add lhs.toUpper.1 rTerm.toUpper.1) (Nat.add rhs.toLower.1 lTerm.toLower.1)
  · rw [hc] at h; cases h
  · rw [hc] at h
    have h1 : lhs.toUpper.1 + rTerm.toUpper.1 ≤ rhs.toLower.1 + lTerm.toLower.1 :=
      Nat.le_of_ble_eq_true hc
    have h2 := linMapEval_le_of_linMapLe env _ _ h
    rw [linMapEval_add, linMapEval_add] at h2
    have hL := linTerm_eval_le_upper env lhs
    have hR := linTerm_eval_le_upper env rTerm
    have hr := linTerm_lower_le_eval env rhs
    have hl := linTerm_lower_le_eval env lTerm
    have hLR' : lTerm.eval env ≤ rTerm.eval env := hLR
    show lhs.eval env ≤ rhs.eval env
    omega

/-! ### Fused `bind (.ret e) k` & Zero-Overhead `sqWeightSpec` `Comp` Lemmas -/

theorem astCompM_bind_ret_nle {sp : AstCostSpec S O I} {Γ t u}
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) {nbr ne nk n}
    (hbr : Nat.le (Nat.add sp.cBind sp.cRet) nbr)
    (he : Nat.le (astExprM sp e) ne) (hk : Nat.le (astCompM sp k) nk)
    (hs : Nat.le (Nat.add (Nat.add nbr ne) nk) n) :
    Nat.le (astCompM sp (.bind (.ret e) k)) n := by
  dsimp only [astCompM]
  have h1 : sp.cBind + (sp.cRet + astExprM sp e) + astCompM sp k =
      (sp.cBind + sp.cRet) + astExprM sp e + astCompM sp k := by
    rw [Nat.add_assoc sp.cBind sp.cRet (astExprM sp e)]
  rw [h1]; exact nat_add2_le hbr he hk hs

theorem astCompW_bind_ret_nle {sp : AstCostSpec S O I} {Γ t u}
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) {nbr ne nk n}
    (hbr : Nat.le (Nat.add sp.cBind sp.cRet) nbr)
    (he : Nat.le (astExprW sp e) ne) (hk : Nat.le (astCompW sp k) nk)
    (hs : Nat.le (Nat.add (Nat.add nbr ne) nk) n) :
    Nat.le (astCompW sp (.bind (.ret e) k)) n := by
  dsimp only [astCompW]
  have h1 : sp.cBind + (sp.cRet + astExprW sp e) + astCompW sp k =
      (sp.cBind + sp.cRet) + astExprW sp e + astCompW sp k := by
    rw [Nat.add_assoc sp.cBind sp.cRet (astExprW sp e)]
  rw [h1]; exact nat_add2_le hbr he hk hs

theorem astCompQF_bind_ret_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ t u}
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) {nbr ne nk n}
    (hbr : Nat.le (Nat.add spM.cBind spM.cRet) nbr)
    (he : Nat.le (astExprQF qOp spT spM e) ne) (hk : Nat.le (astCompQF qOp spT spM k) nk)
    (hs : Nat.le (Nat.add (Nat.add nbr ne) nk) n) :
    Nat.le (astCompQF qOp spT spM (.bind (.ret e) k)) n := by
  dsimp only [astCompQF]
  have h1 : spM.cBind + (spM.cRet + astExprQF qOp spT spM e) + astCompQF qOp spT spM k =
      (spM.cBind + spM.cRet) + astExprQF qOp spT spM e + astCompQF qOp spT spM k := by
    rw [Nat.add_assoc spM.cBind spM.cRet (astExprQF qOp spT spM e)]
  rw [h1]; exact nat_add2_le hbr he hk hs

theorem astCompW_ret_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t}
    (e : Expr O Γ t) : Nat.le (astCompW (sqWeightSpec I sW qW) (.ret e)) 0 := by
  change Nat.le (0 + astExprW (sqWeightSpec I sW qW) e) 0
  rw [Nat.zero_add]; exact astExprW_sqWeightSpec_zero sW qW e

theorem astCompW_bind_ret_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t u}
    (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) {n}
    (hk : Nat.le (astCompW (sqWeightSpec I sW qW) k) n) :
    Nat.le (astCompW (sqWeightSpec I sW qW) (.bind (.ret e) k)) n := by
  change Nat.le (0 + (0 + astExprW (sqWeightSpec I sW qW) e) + astCompW (sqWeightSpec I sW qW) k) n
  have hz : astExprW (sqWeightSpec I sW qW) e = 0 := Nat.le_zero.mp (astExprW_sqWeightSpec_zero sW qW e)
  simp only [hz, Nat.add_zero, Nat.zero_add]; exact hk

theorem astCompW_bind_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t u}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {n1 n2 n}
    (h1 : Nat.le (astCompW (sqWeightSpec I sW qW) c) n1)
    (h2 : Nat.le (astCompW (sqWeightSpec I sW qW) k) n2)
    (hs : Nat.le (Nat.add n1 n2) n) :
    Nat.le (astCompW (sqWeightSpec I sW qW) (.bind c k)) n := by
  change Nat.le (0 + astCompW (sqWeightSpec I sW qW) c + astCompW (sqWeightSpec I sW qW) k) n
  rw [Nat.zero_add]; exact Nat.le_trans (Nat.add_le_add h1 h2) hs

theorem astCompW_bind_zl_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t u}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {n}
    (h1 : Nat.le (astCompW (sqWeightSpec I sW qW) c) 0)
    (h2 : Nat.le (astCompW (sqWeightSpec I sW qW) k) n) :
    Nat.le (astCompW (sqWeightSpec I sW qW) (.bind c k)) n := by
  change Nat.le (0 + astCompW (sqWeightSpec I sW qW) c + astCompW (sqWeightSpec I sW qW) k) n
  have hz : astCompW (sqWeightSpec I sW qW) c = 0 := Nat.le_zero.mp h1
  simp only [hz, Nat.zero_add]; exact h2

theorem astCompW_bind_zr_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t u}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {n}
    (h1 : Nat.le (astCompW (sqWeightSpec I sW qW) c) n)
    (h2 : Nat.le (astCompW (sqWeightSpec I sW qW) k) 0) :
    Nat.le (astCompW (sqWeightSpec I sW qW) (.bind c k)) n := by
  change Nat.le (0 + astCompW (sqWeightSpec I sW qW) c + astCompW (sqWeightSpec I sW qW) k) n
  have hz : astCompW (sqWeightSpec I sW qW) k = 0 := Nat.le_zero.mp h2
  simp only [hz, Nat.zero_add, Nat.add_zero]; exact h1

theorem astCompW_sample_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ}
    (s0 : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s0)) {n}
    (hc : Nat.le (sW s0) n) :
    Nat.le (astCompW (sqWeightSpec I sW qW) (.sample s0 e)) n := by
  change Nat.le (sW s0 + astExprW (sqWeightSpec I sW qW) e) n
  have hz : astExprW (sqWeightSpec I sW qW) e = 0 := Nat.le_zero.mp (astExprW_sqWeightSpec_zero sW qW e)
  rw [hz, Nat.add_zero]; exact hc

theorem astCompW_query_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ}
    (g : I.Tag) (e : Expr O Γ (I.dom g)) {n}
    (hc : Nat.le (qW g) n) :
    Nat.le (astCompW (sqWeightSpec I sW qW) (.query g e)) n := by
  change Nat.le (qW g + astExprW (sqWeightSpec I sW qW) e) n
  have hz : astExprW (sqWeightSpec I sW qW) e = 0 := Nat.le_zero.mp (astExprW_sqWeightSpec_zero sW qW e)
  rw [hz, Nat.add_zero]; exact hc

theorem astCompW_ite_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t}
    (e : Expr O Γ .bool) (c1 c2 : Comp O I Γ t) {n1 n2 nm}
    (h1 : Nat.le (astCompW (sqWeightSpec I sW qW) c1) n1)
    (h2 : Nat.le (astCompW (sqWeightSpec I sW qW) c2) n2)
    (hm1 : Nat.le n1 nm) (hm2 : Nat.le n2 nm) :
    Nat.le (astCompW (sqWeightSpec I sW qW) (.ite e c1 c2)) nm := by
  change Nat.le (0 + astExprW (sqWeightSpec I sW qW) e +
      max (astCompW (sqWeightSpec I sW qW) c1) (astCompW (sqWeightSpec I sW qW) c2)) nm
  have hz : astExprW (sqWeightSpec I sW qW) e = 0 := Nat.le_zero.mp (astExprW_sqWeightSpec_zero sW qW e)
  simp only [hz, Nat.zero_add]; exact Nat.max_le.mpr ⟨Nat.le_trans h1 hm1, Nat.le_trans h2 hm2⟩

theorem astCompW_caseOpt_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t u}
    (e : Expr O Γ (.opt t)) (c1 : Comp O I Γ u) (c2 : Comp O I (t :: Γ) u) {n1 n2 nm}
    (h1 : Nat.le (astCompW (sqWeightSpec I sW qW) c1) n1)
    (h2 : Nat.le (astCompW (sqWeightSpec I sW qW) c2) n2)
    (hm1 : Nat.le n1 nm) (hm2 : Nat.le n2 nm) :
    Nat.le (astCompW (sqWeightSpec I sW qW) (.caseOpt e c1 c2)) nm := by
  change Nat.le (0 + astExprW (sqWeightSpec I sW qW) e +
      max (astCompW (sqWeightSpec I sW qW) c1) (astCompW (sqWeightSpec I sW qW) c2)) nm
  have hz : astExprW (sqWeightSpec I sW qW) e = 0 := Nat.le_zero.mp (astExprW_sqWeightSpec_zero sW qW e)
  simp only [hz, Nat.zero_add]; exact Nat.max_le.mpr ⟨Nat.le_trans h1 hm1, Nat.le_trans h2 hm2⟩

theorem astCompW_caseSum_sqWeightSpec (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t₁ t₂ u}
    (e : Expr O Γ (.sum t₁ t₂)) (c1 : Comp O I (t₁ :: Γ) u) (c2 : Comp O I (t₂ :: Γ) u) {n1 n2 nm}
    (h1 : Nat.le (astCompW (sqWeightSpec I sW qW) c1) n1)
    (h2 : Nat.le (astCompW (sqWeightSpec I sW qW) c2) n2)
    (hm1 : Nat.le n1 nm) (hm2 : Nat.le n2 nm) :
    Nat.le (astCompW (sqWeightSpec I sW qW) (.caseSum e c1 c2)) nm := by
  change Nat.le (0 + astExprW (sqWeightSpec I sW qW) e +
      max (astCompW (sqWeightSpec I sW qW) c1) (astCompW (sqWeightSpec I sW qW) c2)) nm
  have hz : astExprW (sqWeightSpec I sW qW) e = 0 := Nat.le_zero.mp (astExprW_sqWeightSpec_zero sW qW e)
  simp only [hz, Nat.zero_add]; exact Nat.max_le.mpr ⟨Nat.le_trans h1 hm1, Nat.le_trans h2 hm2⟩

end MetricDefs

end Computational.Proofs.WordRAM.Compile.Auto.AstMetric
