/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.Size
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets -- proof-setup: allow-public-import (`Setup`, `QueryBudget`, `stepCostBudget` in exported budget bounds)
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import (`exprLitSize`, `compLitSize`, `pqOpLitSize`, `sampR64W`, `r64W`, `tlAuthPrim`, `tlPrfMk`, `tlPrfHmac` in exported signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost -- proof-setup: allow-public-import (`pqxdhOps`, `liftPrimComp`, `hkdfRoC`, `rootRoC`, `mkPrimW`, `chalPrimW`, `primW`, `primWS` in exported signatures)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK -- proof-setup: allow-public-import (`AuthKindFuels`, `emptyRoBothAvlE`, `aNoneAtomicE`, `avlHeightCap` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.AstMetric -- proof-setup: allow-public-import (`AstCostSpec`, `astExprM`, `astCompM`, `astExprW`, `astCompW`, `sqWeightSpec` in exported signatures)

/-!
# Shared `AstMetric` Specs and Budget Helpers for `KindSplit` Cost Modules

Factors the polymorphic `dslSizeSpec` / `dslCostSpec` / `litSpec` `AstCostSpec` instances,
exact bridges between `Expr`/`Comp` metrics (`cost`, `size`, `queries`, `exprLitSize`,
`compLitSize`) and `astExprM`/`astCompM`/`astExprW`/`astCompW`, `liftPrimComp` metric transfer
lemmas, and shared `AuthKindFuels.ofBudget` / `stepCostBudget` / `pqxdhOps` arithmetic helpers
used across the `KindSplit` `*Cost` and `*HCost` modules.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Ops Iface Expr Comp bits bits_mono pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget authChalIfacePrimQueryWeight)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface
  pqPrfMkIface pqPrfHmacIface ChallengerOracle PTag PSamp BOp UOp B chalIfacePrimQueryWeight)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy exprLitSize compLitSize pqOpLitSize sampR64W r64W
  tlAuthPrim tlPrfMk tlPrfHmac tlPrfMk_primW tlPrfHmac_primW)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v letV bindV caseOptV samplePrim queryPrim liftPrimComp
  primW primWS mkPrimW chalPrimW authStateTy hkdfRoC rootRoC
  cost_liftPrimComp queries_letC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  AuthKindFuels emptyRoBothAvlE aNoneAtomicE)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (
  AstCostSpec astExprM astCompM astExprW astCompW sqWeightSpec)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

/-! ## §1. Polymorphic `AstCostSpec` Instances & Exact Metric Bridges -/

/-- Polymorphic `AstCostSpec` matching `Expr.size` and `Comp.size` for any `ReductionDsl`
signature `S`, operator table `O`, and interface `I`. -/
@[expose] def dslSizeSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := bits; cNone := 1; cNil := 1
  cOp := fun o => O.opSize o + 1
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK := bits; cDivK := bits; cModK := bits
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1
  cTake := 1; cTget := 1; cLetE := 1
  cAppendL := fun k => bits k + 1; cFindB := fun k => bits k + 1
  cAnyB := fun k => bits k + 1; cMapB := fun k => bits k + 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 1; cFoldrB := fun k => bits k + 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := fun _ => 1; cQuery := fun _ => 1
  cIter := fun k => bits k + 1; cFindM := fun k => bits k + 1
  cAnyM := fun k => bits k + 1; cMapM := fun k => bits k + 1
  cConsumeFirstM := fun k => bits k + 1; cFoldM := fun k => bits k + 1

/-- Exact identity `e.size = astExprM (dslSizeSpec I) e` for any `Expr`. -/
theorem expr_size_eq_astM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    e.size = astExprM (dslSizeSpec I) e := by
  induction e <;> simp only [Expr.size, astExprM, *] <;> dsimp only [dslSizeSpec] <;> omega

/-- Exact identity `c.size = astCompM (dslSizeSpec I) c` for any `Comp`. -/
theorem comp_size_eq_astM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.size = astCompM (dslSizeSpec I) c := by
  induction c <;> simp only [Comp.size, astCompM, ← expr_size_eq_astM I, *] <;>
    dsimp only [dslSizeSpec] <;> omega

/-- Polymorphic `AstCostSpec` matching `Expr.cost` and `Comp.cost` for any `ReductionDsl`
signature `S`, operator table `O`, and interface `I`. -/
@[expose] def dslCostSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := bits; cNone := 1; cNil := 1
  cOp := O.cost
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK := bits; cDivK := bits; cModK := bits
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1
  cTake := 1; cTget := 64; cLetE := 1
  cAppendL := fun k => k + 1; cFindB := fun k => k + 1
  cAnyB := fun k => k + 1; cMapB := fun k => k + 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 128; cFoldrB := fun k => k + 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := I.smp.sCost; cQuery := I.qCost
  cIter := fun k => k + 1; cFindM := fun k => k + 1
  cAnyM := fun k => k + 1; cMapM := fun k => k + 1
  cConsumeFirstM := fun k => k + 1; cFoldM := fun k => k + 1

/-- Exact identity `e.cost = astExprW (dslCostSpec I) e` for any `Expr`. -/
theorem expr_cost_eq_astW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    e.cost = astExprW (dslCostSpec I) e := by
  induction e <;>
    simp only [Expr.cost, astExprW, *] <;>
    dsimp only [dslCostSpec] <;>
    (try rw [Nat.mul_add, Nat.mul_one]) <;> omega

/-- Exact identity `c.cost = astCompW (dslCostSpec I) c` for any `Comp`. -/
theorem comp_cost_eq_astW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.cost = astCompW (dslCostSpec I) c := by
  induction c <;>
    simp only [Comp.cost, astCompW, ← expr_cost_eq_astW I, *] <;>
    dsimp only [dslCostSpec] <;>
    (try rw [Nat.mul_add, Nat.mul_one]) <;> omega

/-- Pure expressions have zero weighted sample/query count under `sqWeightSpec`. -/
theorem expr_sqWeight_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    astExprW (sqWeightSpec I ws w) e = 0 := by
  induction e <;> simp only [astExprW, *] <;> dsimp only [sqWeightSpec] <;> omega

/-- Exact identity `c.queries w ws = astCompW (sqWeightSpec I ws w) c` for any `Comp`. -/
theorem comp_queries_eq_astW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.queries w ws = astCompW (sqWeightSpec I ws w) c := by
  induction c <;>
    simp only [Comp.queries, astCompW, expr_sqWeight_zero, *] <;>
    dsimp only [sqWeightSpec] <;> simp only [Nat.zero_add, Nat.add_zero]

/-- `AstCostSpec` matching `exprLitSize` (and upper-bounding `compLitSize`) on `pqxdhOps`. -/
@[expose] def litSpec {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 0; cUnit := 0; cBool := 0; cNat := fun _ => 0; cNone := 0; cNil := 0
  cOp := pqOpLitSize
  cNot := 0; cFst := 0; cSnd := 0; cInl := 0; cInr := 0; cSome := 0; cLen := 0; cTconst := 0
  cMulK := fun _ => 0; cDivK := fun _ => 0; cModK := fun _ => 0
  cAdd := 0; cSub := 0; cLt := 0; cEqN := 0; cAnd := 0; cPair := 0; cCons := 0
  cTake := 0; cTget := 0; cLetE := 0
  cAppendL := fun _ => 0; cFindB := fun _ => 0; cAnyB := fun _ => 0; cMapB := fun _ => 0
  cIte := 0; cCaseOpt := 0; cCaseSum := 0; cTset := 0; cFoldrB := fun _ => 0
  cRet := 0; cBind := 0; cCIte := 0; cCCaseOpt := 0; cCCaseSum := 0
  cSample := fun _ => 0; cQuery := fun _ => 0
  cIter := fun _ => 0; cFindM := fun _ => 0; cAnyM := fun _ => 0; cMapM := fun _ => 0
  cConsumeFirstM := fun _ => 0; cFoldM := fun _ => 0

/-- Exact identity `exprLitSize e = astExprM (litSpec I) e` for `pqxdhOps`. -/
theorem expr_lit_eq_astM {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T)
    {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    exprLitSize e = astExprM (litSpec I) e := by
  induction e <;> simp only [exprLitSize, astExprM, *] <;> dsimp only [litSpec] at * <;> omega

/-- Upper bound `compLitSize c ≤ astCompM (litSpec I) c` for `pqxdhOps`. -/
theorem comp_lit_le_astM {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    compLitSize c ≤ astCompM (litSpec I) c := by
  induction c <;> simp only [compLitSize, astCompM, ← expr_lit_eq_astM I, *] <;>
    dsimp only [litSpec] at * <;> omega

/-! ## §2. Conditional `checkAuth` Guard Bounds & `liftPrimComp` Bridges -/

/-- Upper-bounds an optional single-`let` `if checkAuth then .ite ... else id` wrapper under `astCompM`. -/
theorem astM_let1_guard_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (sp : AstCostSpec pqSig pqxdhOps I) {Γ : List PT} {a t : PT}
    (e : Expr pqxdhOps Γ a) (checkAuth : Bool)
    (c : Expr pqxdhOps (a :: Γ) .bool) (r : Expr pqxdhOps (a :: Γ) t)
    (body : Comp pqxdhOps I (a :: Γ) t) :
    astCompM sp (.bind (.ret e) ((if checkAuth then fun b => .ite c (.ret r) b else id) body)) ≤
      astCompM sp (.bind (.ret e) (.ite c (.ret r) body)) := by
  cases checkAuth <;> simp only [Bool.false_eq_true, ↓reduceIte, id, astCompM] <;> omega

/-- Upper-bounds an optional double-`let` `if checkAuth then .ite ... else id` wrapper under `astCompM`. -/
theorem astM_let2_guard_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (sp : AstCostSpec pqSig pqxdhOps I) {Γ : List PT} {a b t : PT}
    (e₁ : Expr pqxdhOps Γ a) (e₂ : Expr pqxdhOps (a :: Γ) b) (checkAuth : Bool)
    (c : Expr pqxdhOps (b :: a :: Γ) .bool) (r : Expr pqxdhOps (b :: a :: Γ) t)
    (body : Comp pqxdhOps I (b :: a :: Γ) t) :
    astCompM sp (.bind (.ret e₁) (.bind (.ret e₂)
      ((if checkAuth then fun k => .ite c (.ret r) k else id) body))) ≤
      astCompM sp (.bind (.ret e₁) (.bind (.ret e₂) (.ite c (.ret r) body))) := by
  cases checkAuth <;> simp only [Bool.false_eq_true, ↓reduceIte, id, astCompM] <;> omega

/-- Upper-bounds an optional single-`let` `if checkAuth then .ite ... else id` wrapper under `astCompW`. -/
theorem astW_let1_guard_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (sp : AstCostSpec pqSig pqxdhOps I) {Γ : List PT} {a t : PT}
    (e : Expr pqxdhOps Γ a) (checkAuth : Bool)
    (c : Expr pqxdhOps (a :: Γ) .bool) (r : Expr pqxdhOps (a :: Γ) t)
    (body : Comp pqxdhOps I (a :: Γ) t) :
    astCompW sp (.bind (.ret e) ((if checkAuth then fun b => .ite c (.ret r) b else id) body)) ≤
      astCompW sp (.bind (.ret e) (.ite c (.ret r) body)) := by
  cases checkAuth <;> simp only [Bool.false_eq_true, ↓reduceIte, id, astCompW] <;> omega

/-- Upper-bounds an optional double-`let` `if checkAuth then .ite ... else id` wrapper under `astCompW`. -/
theorem astW_let2_guard_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    (sp : AstCostSpec pqSig pqxdhOps I) {Γ : List PT} {a b t : PT}
    (e₁ : Expr pqxdhOps Γ a) (e₂ : Expr pqxdhOps (a :: Γ) b) (checkAuth : Bool)
    (c : Expr pqxdhOps (b :: a :: Γ) .bool) (r : Expr pqxdhOps (b :: a :: Γ) t)
    (body : Comp pqxdhOps I (b :: a :: Γ) t) :
    astCompW sp (.bind (.ret e₁) (.bind (.ret e₂)
      ((if checkAuth then fun k => .ite c (.ret r) k else id) body))) ≤
      astCompW sp (.bind (.ret e₁) (.bind (.ret e₂) (.ite c (.ret r) body))) := by
  cases checkAuth <;> simp only [Bool.false_eq_true, ↓reduceIte, id, astCompW] <;> omega

/-- `liftPrimComp` preserves `Comp.size`. -/
theorem liftPrimComp_size {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := C) c).size = c.size := by
  induction c <;> simp only [liftPrimComp, Comp.size, *]

/-- `liftPrimComp` preserves `compLitSize`. -/
theorem liftPrimComp_litSize {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (liftPrimComp (C := C) c) = compLitSize c := by
  induction c <;> simp only [liftPrimComp, compLitSize, *]

/-- `liftPrimComp` transports `Comp.queries` along `Sum.inl`. -/
theorem liftPrimComp_queries {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ)
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := C) c).queries w ws = c.queries (fun g => w (.inl g)) ws := by
  induction c <;> simp only [liftPrimComp, Comp.queries, *]

/-- `liftPrimComp` preserves `astCompW (dslCostSpec ...)`. -/
theorem astW_cost_liftPrimComp {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (dslCostSpec (pqChalIface C)) (liftPrimComp (C := C) c) =
      astCompW (dslCostSpec pqPrimIface) c := by
  rw [← comp_cost_eq_astW, ← comp_cost_eq_astW, cost_liftPrimComp]

/-- `liftPrimComp` preserves `astCompM (dslSizeSpec ...)`. -/
theorem astM_size_liftPrimComp {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompM (dslSizeSpec (pqChalIface C)) (liftPrimComp (C := C) c) =
      astCompM (dslSizeSpec pqPrimIface) c := by
  rw [← comp_size_eq_astM, ← comp_size_eq_astM, liftPrimComp_size]

/-- `liftPrimComp` preserves `astCompM (litSpec ...)`. -/
theorem astM_lit_liftPrimComp {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompM (litSpec (pqChalIface C)) (liftPrimComp (C := C) c) =
      astCompM (litSpec pqPrimIface) c := by
  have he : ∀ {Δ u} (e : Expr pqxdhOps Δ u),
      astExprM (litSpec (pqChalIface C)) e = astExprM (litSpec pqPrimIface) e := fun e =>
    (expr_lit_eq_astM (pqChalIface C) e).symm.trans (expr_lit_eq_astM pqPrimIface e)
  induction c with
  | ret a | sample _ a | query _ a => exact congrArg (0 + ·) (he a)
  | bind _ _ ih1 ih2 =>
    simp only [liftPrimComp, astCompM, ih1, ih2]
    rfl
  | ite e _ _ ih1 ih2 | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
    simp only [liftPrimComp, astCompM, ih1, ih2]
    rw [he e]
    rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp only [liftPrimComp, astCompM, ih]
    rw [he e]
    rfl
  | consumeFirstM _ e1 _ e2 ih | foldM _ e1 e2 _ ih =>
    simp only [liftPrimComp, astCompM, ih]
    rw [he e1, he e2]
    rfl

/-- Generic `liftPrimComp` transport for `astCompW (sqWeightSpec ...)`. -/
theorem astW_q_liftPrimComp {C : ChallengerOracle}
    (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (pqChalIface C) ws w) (liftPrimComp (C := C) c) =
      astCompW (sqWeightSpec pqPrimIface ws (fun g => w (.inl g))) c := by
  rw [← comp_queries_eq_astW, ← comp_queries_eq_astW]
  exact liftPrimComp_queries (C := C) w ws c

/-- `liftPrimComp` preserves `.random64` sample count under `sqWeightSpec`. -/
theorem astW_q_liftPrimComp_r64 {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (pqChalIface C) (sampR64W (I := pqChalIface C) rfl) (fun _ => 0))
      (liftPrimComp (C := C) c) =
    astCompW (sqWeightSpec pqPrimIface (sampR64W (I := pqPrimIface) rfl) (fun _ => 0)) c :=
  astW_q_liftPrimComp (C := C) (fun _ => 0) (sampR64W (I := pqChalIface C) rfl) c

/-- `liftPrimComp` transports `chalIfacePrimQueryWeight` to `primW` under `sqWeightSpec`. -/
theorem astW_q_liftPrimComp_chalPrim {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (pqChalIface C) (fun _ => 0) chalIfacePrimQueryWeight)
      (liftPrimComp (C := C) c) =
    astCompW (sqWeightSpec pqPrimIface primWS primW) c := by
  erw [← comp_queries_eq_astW, ← comp_queries_eq_astW]
  exact liftPrimComp_queries (C := C) _ _ c

/-- `liftPrimComp` transports `chalPrimW` to `primW` under `sqWeightSpec`. -/
theorem astW_q_liftPrimComp_chalPrimW {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompW (sqWeightSpec (pqChalIface C) (fun _ => 0) chalPrimW)
      (liftPrimComp (C := C) c) =
    astCompW (sqWeightSpec pqPrimIface primWS primW) c := by
  erw [← comp_queries_eq_astW, ← comp_queries_eq_astW]
  exact liftPrimComp_queries (C := C) _ _ c

/-! ## §3. Shared `pqxdhOps`, `sampR64W`, `hkdfRoC`/`rootRoC`, & Budget Helpers -/

/-- Variable reference `v x` has cost `1`. -/
theorem v_cost {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).cost = 1 := rfl

/-- Variable reference `v x` has size `1`. -/
theorem v_size {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    (v (Δ := Δ) x).size = 1 := rfl

/-- Variable reference `v x` has literal size `0`. -/
theorem v_litSize {Γ₁ Δ : List PT} {t : PT} (x : Var Γ₁ t) [Ext Γ₁ Δ] :
    exprLitSize (v (Δ := Δ) x) = 0 := rfl

/-- Bridges `if b = true then t else e` to `cond b t e` for `auto_ast`. -/
theorem bool_ite_eq_cond {α : Sort*} (b : Bool) (t e : α) :
    (if b = true then t else e) = cond b t e := by
  cases b <;> rfl

/-- Byte-level `pqxdhOps` operators (`.inl`) have `opSize = 0`. -/
theorem pqxdhOps_opSize_inl (o : BOp) :
    pqxdhOps.opSize (@Sum.inl BOp UOp o) = 0 := rfl

/-- Primitive/crypto `pqxdhOps` operators (`.inr`) have `opSize = 0`. -/
theorem pqxdhOps_opSize_inr (o : UOp) :
    pqxdhOps.opSize (@Sum.inr BOp UOp o) = 0 := rfl

/-- `.random64` weight of `samplePrim s`. -/
theorem samplePrim_r64_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries (fun _ => 0) (sampR64W rfl) = r64W s := rfl

/-- `.random64` weight of `queryPrim g e` is `0`. -/
theorem queryPrim_r64_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries (fun _ => 0) (sampR64W rfl) = 0 := rfl

/-- Primitive-query weight of `samplePrim s` is `0`. -/
theorem samplePrim_prim_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl

/-- Primitive-query weight of `queryPrim g e` is `1`. -/
theorem queryPrim_prim_eq {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).queries primW primWS = 1 := rfl

/-- `sampR64W tlAuthPrim.hsmp` coincides pointwise with `sampR64W rfl`. -/
theorem sampR64W_tlAuthPrim (s : PSamp) :
    sampR64W tlAuthPrim.hsmp s = sampR64W (I := pqPrimIface) rfl s := rfl

/-- `sampR64W tlPrfMk.hsmp` coincides pointwise with `sampR64W rfl`. -/
theorem sampR64W_tlPrfMk (s : PSamp) :
    sampR64W tlPrfMk.hsmp s = sampR64W (I := pqPrimIface) rfl s := rfl

/-- `sampR64W tlPrfHmac.hsmp` coincides pointwise with `sampR64W rfl`. -/
theorem sampR64W_tlPrfHmac (s : PSamp) :
    sampR64W tlPrfHmac.hsmp s = sampR64W (I := pqPrimIface) rfl s := rfl

/-- `tlPrfMk.mapQuery` primitive-query count is bounded by `mkPrimW`. -/
theorem tlPrfMk_mkPrimW {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (e : Expr pqAtomicOps Γ (embedTy (pqPrfMkIface.dom g))) :
    (tlPrfMk.mapQuery g e).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ mkPrimW g := by
  rcases g with g | g <;> exact tlPrfMk_primW _ e

/-- `tlPrfHmac.mapQuery` primitive-query count is bounded by `chalPrimW`. -/
theorem tlPrfHmac_chalPrimW {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfHmacIface.Tag) (e : Expr pqAtomicOps Γ (embedTy (pqPrfHmacIface.dom g))) :
    (tlPrfHmac.mapQuery g e).queries authChalIfacePrimQueryWeight (fun _ => 0) ≤ chalPrimW g := by
  rcases g with g | g <;> exact tlPrfHmac_primW _ e

/-- `hkdfRoC` consumes `0` `.random64` samples. -/
theorem hkdfRoC_r64_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq, r64W]

/-- `rootRoC` consumes `0` `.random64` samples. -/
theorem rootRoC_r64_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_r64_eq, r64W]

/-- `hkdfRoC` makes `0` primitive queries. -/
theorem hkdfRoC_prim_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries primW primWS = 0 := by
  simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq]

/-- `rootRoC` makes `0` primitive queries. -/
theorem rootRoC_prim_eq (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries primW primWS = 0 := by
  simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim_prim_eq]

/-- `emptyRoBothAvlE` has syntax-tree size `≤ 500`. -/
theorem emptyRoBothAvlE_size_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).size ≤ 500 := by
  have h : (emptyRoBothAvlE (Γ := Γ)).size = (emptyRoBothAvlE (Γ := [])).size := rfl
  rw [h]
  decide

/-- `emptyRoBothAvlE` has step cost `≤ 600`. -/
theorem emptyRoBothAvlE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (emptyRoBothAvlE (Γ := Γ)).cost ≤ 600 := by
  have h : (emptyRoBothAvlE (Γ := Γ)).cost = (emptyRoBothAvlE (Γ := [])).cost := rfl
  rw [h]
  decide

/-- `aNoneAtomicE` has step cost `≤ 20`. -/
theorem aNoneAtomicE_cost_le {Γ : List (Ty pqAtomicSig)} :
    (aNoneAtomicE (Γ := Γ)).cost ≤ 20 := by
  have h : (aNoneAtomicE (Γ := Γ)).cost = (aNoneAtomicE (Γ := [])).cost := rfl
  rw [h]
  decide

/-- `aNoneAtomicE` has syntax-tree size `≤ 20`. -/
theorem aNoneAtomicE_size_le {Γ : List (Ty pqAtomicSig)} :
    (aNoneAtomicE (Γ := Γ)).size ≤ 20 := by
  have h : (aNoneAtomicE (Γ := Γ)).size = (aNoneAtomicE (Γ := [])).size := rfl
  rw [h]
  decide

/-- `K_cap` fuel is bounded by `3 * b.q_total + 1`. -/
theorem ofBudget_K_cap_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
  dsimp [AuthKindFuels.ofBudget]
  have h1 : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have h2 : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
  omega

/-- `bits K_cap` is bounded by `bits b.q_total + 2`. -/
theorem ofBudget_bits_K_cap_le_bits (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ bits b.q_total + 2 := by
  have hcap := ofBudget_K_cap_le S b
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hk : (AuthKindFuels.ofBudget S b).K_cap ≤ 1 := by omega
    have hlog : Nat.log 2 (AuthKindFuels.ofBudget S b).K_cap ≤ Nat.log 2 1 :=
      Nat.log_mono_right hk
    unfold bits
    have : Nat.log 2 1 = 0 := by decide
    omega
  · have h4 : (AuthKindFuels.ofBudget S b).K_cap ≤ 4 * b.q_total := by omega
    have hlog1 : Nat.log 2 (AuthKindFuels.ofBudget S b).K_cap ≤ Nat.log 2 (4 * b.q_total) :=
      Nat.log_mono_right h4
    have hlog2 : Nat.log 2 (4 * b.q_total) = Nat.log 2 b.q_total + 2 := by
      have h4eq : 4 * b.q_total = b.q_total * 2 * 2 := by ring
      rw [h4eq, Nat.log_mul_base (b := 2) (by decide) (by omega),
        Nat.log_mul_base (b := 2) (by decide) (by omega)]
    unfold bits
    omega

/-- `bits K_cap` is bounded by `b.q_total + 3`. -/
theorem ofBudget_bits_K_cap_le (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ b.q_total + 3 := by
  have h := ofBudget_bits_K_cap_le_bits S b
  unfold bits at h ⊢
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · rw [h0] at h ⊢
    have : Nat.log 2 0 = 0 := rfl
    omega
  · have hself : Nat.log 2 b.q_total < b.q_total := Nat.log_lt_self 2 (by omega)
    omega

/-- `K_on` fuel is at most `b.q_total`. -/
theorem ofBudget_K_on_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total :=
  Nat.min_le_left _ _

/-- `K_on1` fuel is at most `b.q_total`. -/
theorem ofBudget_K_on1_le (S : Setup) (b : QueryBudget) :
    (AuthKindFuels.ofBudget S b).K_on1 ≤ b.q_total :=
  Nat.min_le_left _ _

/-- Any linear multiple `n ≤ 65536 * (b.q_total + 1)` has `bits n ≤ bits (stepCostBudget S b)`. -/
theorem bits_le_bits_stepCostBudget (S : Setup) (b : QueryBudget) {n : ℕ}
    (hn : n ≤ 65536 * (b.q_total + 1)) : bits n ≤ bits (stepCostBudget S b) := by
  apply bits_mono
  have h1 : 65536 * (b.q_total + 1) ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) :=
    Nat.le_mul_of_pos_right (2 ^ 16 * (b.q_total + 1)) (Nat.succ_pos b.q_total)
  have h2 : 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) ≤ stepCostBudget S b := by
    refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _)
    exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  omega

/-- Bundles all five `bits _ ≤ bits (stepCostBudget S b)` inequalities for `AuthKindFuels.ofBudget`. -/
theorem ofBudget_size_bits_m5 (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let B := bits (stepCostBudget S b)
    bits F.K_on ≤ B ∧ bits F.K_ro ≤ B ∧
      bits (min b.q_total S.N_send_tot) ≤ B ∧
      bits (min F.K_on S.N_dh) ≤ B ∧
      bits (avlHeightCap F.K_cap) ≤ B := by
  dsimp only
  have hq : bits b.q_total ≤ bits (stepCostBudget S b) :=
    bits_le_bits_stepCostBudget S b (by omega)
  have hkon : bits (AuthKindFuels.ofBudget S b).K_on ≤ bits (stepCostBudget S b) :=
    (bits_mono (AuthKindFuels.K_on_le_q_total S b)).trans hq
  have hkro : bits (AuthKindFuels.ofBudget S b).K_ro ≤ bits (stepCostBudget S b) :=
    (bits_mono (AuthKindFuels.K_ro_le_q_total S b)).trans hq
  have hsend : bits (min b.q_total S.N_send_tot) ≤ bits (stepCostBudget S b) :=
    (bits_mono (Nat.min_le_left _ _)).trans hq
  have hmdh : bits (min (AuthKindFuels.ofBudget S b).K_on S.N_dh) ≤ bits (stepCostBudget S b) :=
    (bits_mono (Nat.min_le_left _ _)).trans hkon
  have havl : bits (avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) ≤
      bits (stepCostBudget S b) := by
    have hbk := ofBudget_bits_K_cap_le S b
    exact bits_le_bits_stepCostBudget S b (by
      unfold avlHeightCap
      omega)
  exact ⟨hkon, hkro, hsend, hmdh, havl⟩

/-- Expanded polynomial lower bound on `stepCostBudget S b`. -/
theorem stepCostBudget_ge_lead (S : Setup) (b : QueryBudget) :
    498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2 ≤
      stepCostBudget S b := by
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  have hEq : 498016 * (b.q_total + 1) * (b.q_total + 1) +
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * min b.q_total S.N_dh ^ 2 +
        2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot =
      (498016 * b.q_total ^ 2 + 996032 * b.q_total + 498016 +
        32768 * (b.q_total * min b.q_total S.N_dh) + 32768 * min b.q_total S.N_dh +
        1024 * Nat.log 2 S.N_sess_tot + 2048 * (min b.q_total S.N_dh) ^ 2) +
      (32768 * (b.q_total * min b.q_total S.N_sess_tot) + 32768 * min b.q_total S.N_sess_tot +
        1024 * (b.q_total * Nat.log 2 S.N_dh) + 1024 * Nat.log 2 S.N_dh +
        1024 * (b.q_total * Nat.log 2 S.N_sess_tot) +
        256 * (min b.q_total S.N_dh * min b.q_total S.N_sess_tot)) := by ring
  rw [hEq]
  exact Nat.le_add_right _ _

/-- `bits (min b.q_total S.N_send_tot)` is bounded by `Nat.log 2 S.N_sess_tot + 2`. -/
theorem bits_min_send_le_log_sess (S : Setup) (b : QueryBudget) :
    bits (min b.q_total S.N_send_tot) ≤ Nat.log 2 S.N_sess_tot + 2 := by
  have h1 : min b.q_total S.N_send_tot ≤ S.N_sess_tot :=
    le_trans (Nat.min_le_right _ _) (by
      unfold _root_.SignalPqxdh.Setup.N_sess_tot
      omega)
  have h2 : bits (min b.q_total S.N_send_tot) ≤ bits S.N_sess_tot := bits_mono h1
  unfold bits at h2 ⊢
  omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
