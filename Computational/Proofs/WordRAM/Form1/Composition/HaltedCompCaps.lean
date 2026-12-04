/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.LiftModelCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.ReSampModelLink  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.LiftCompileJ  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound

/-!
# Pure `redsHalted` Op, Cap, and Query-Fit Infrastructure (`HaltedCompCaps`, D1-1)

Untrusted, proofs only. Proves non-HMAC op invariants on `redsHalted`, `CoinSwap` query-fit
invariance, `KeyInd` query-fit on `kindRedHalted`, and `fitBridgeR` non-firing on `ModelPrimArgs.run`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps

open scoped BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec natToBits AllGameQueriesFit OracleRAMTransducer RAMMacros
  TargetWireBridge unifBridge capQ capImpl capDec)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid handlerImpl runFuel atomicSig atomicE2EOps e2eKeyIndTargetIface
  e2eSessionTargetIface prefixCtxT smQenc)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes bhTargetGameSpec e2eTargetGameCodec
  bhE2ECostBudget isSmTargetQuery stageOneAsProbComp)
open _root_.CryptoVerification.E2E.Costed (e2eSig e2eOps e2ePureOps E2EPureOp)
open _root_.CryptoVerification.E2E.RAM (BhG MPrimG SessG ModelPrimArgs fitBridgeR kindWire
  kindWireN kindAdv modelCls modelDflt modelWireMin)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted redsHalted_familyBounded
  haltedDrStepOps prefixSubprogramsHalted makesAtMostQueries)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr renComp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl RestQ)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_iff)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR reSampR2 compOps_reSampC)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound (targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (ModelTblOK)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (CoinSwap inlCoins
  coinSwap_eval_reSampR coinSwap_eval2_reSampR2
  bounded_reSampR_kindRed_liftRest_modelCls_bounds
  bounded_reSampR2_prefixRed_liftRest_eval1_modelCls_bounds
  bounded_reSampR2_prefixRed_liftRest_eval2_modelCls_bounds
  support_stageOneAsProbComp_eval1_reSampR2 reSampR2_makesAtMostQueries_iff KindSimEqAt)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)

/-! ## 1. Non-HMAC op invariants on `redsHalted` (`RedOps` & `Red2Ops`) -/

section NonHmac

private theorem exprOps_renExpr {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    ExprOps P (renExpr f e) ↔ ExprOps P e := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih f
  | op _ _ ih => exact and_congr Iff.rfl (ih f)
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
      exact and_congr (ih1 f) (ih2 f)
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      exact and_congr (ih1 f) (ih2 _)
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 f))
  | caseOpt _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))
  | caseSum _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 _) (ih3 _))
  | foldrB _ _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))

private theorem compOps_renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {P : O.Op → Prop} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    CompOps P (renComp f c) ↔ CompOps P c := by
  induction c generalizing Γ₂ with
  | ret e | sample _ e | query _ e => exact exprOps_renExpr f e
  | bind _ _ ih1 ih2 => exact and_congr (ih1 f) (ih2 _)
  | ite b _ _ ih1 ih2 => exact and_congr (exprOps_renExpr f b) (and_congr (ih1 f) (ih2 f))
  | caseOpt b _ _ ih1 ih2 => exact and_congr (exprOps_renExpr f b) (and_congr (ih1 f) (ih2 _))
  | caseSum b _ _ ih1 ih2 => exact and_congr (exprOps_renExpr f b) (and_congr (ih1 _) (ih2 _))
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih => exact and_congr (exprOps_renExpr f e) (ih _)
  | consumeFirstM _ l _ mk ih => exact and_congr (exprOps_renExpr f l) (and_congr (ih _) (exprOps_renExpr _ mk))
  | foldM _ l z _ ih => exact and_congr (exprOps_renExpr f l) (and_congr (exprOps_renExpr f z) (ih _))

private theorem exprOps_castExpr_aux {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps P (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castExpr h e) ↔ ExprOps P e := by cases h; rfl

private theorem compOps_castComp_aux {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {P : O.Op → Prop} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O I Γ t₁) :
    CompOps P (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp h c) ↔ CompOps P c := by cases h; rfl

private theorem exprOps_castExprTy_start {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps P (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.castExprTy h e) ↔ ExprOps P e := by cases h; rfl

private theorem exprOps_castExprTy_lifter {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps P (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy h e) ↔ ExprOps P e := by cases h; rfl

private theorem isNonHmac_liftE2EOp_aux {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op) :
    isNonHmacE2EOp (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp (Pt := Pt) o) = true := by
  rcases o with o | cc | c; cases o <;> rfl; cases cc <;> rfl; cases c <;> rfl

private theorem isNonHmac_liftE2EOp_start {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op) :
    isNonHmacE2EOp (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EOp (Pt := Pt) o) = true := by
  rcases o with o | cc | c; cases o <;> rfl; cases cc <;> rfl; cases c <;> rfl

private theorem isNonHmac_liftE2EOp_lifter {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op) :
    isNonHmacE2EOp (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EOp (Pt := Pt) o) = true := by
  rcases o with o | cc | c; cases o <;> rfl; cases cc <;> rfl; cases c <;> rfl

private theorem exprOps_liftE2EExpr_aux {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    ExprOps (fun o => isNonHmacE2EOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact (exprOps_castExpr_aux _ _).2 ⟨isNonHmac_liftE2EOp_aux o, (exprOps_castExpr_aux _ _).2 ih⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2
  | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩

private theorem compOps_liftSessionComp_aux {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t) :
    CompOps (fun o => isNonHmacE2EOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) c) := by
  induction c with
  | ret e => exact exprOps_liftE2EExpr_aux e
  | bind _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 => exact ⟨exprOps_liftE2EExpr_aux b, ih1, ih2⟩
  | sample _ e | query _ e => exact (compOps_castComp_aux _ _).2 ((exprOps_castExpr_aux _ _).2 (exprOps_liftE2EExpr_aux e))
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih => exact ⟨exprOps_liftE2EExpr_aux e, ih⟩
  | consumeFirstM _ l _ mk ih => exact ⟨exprOps_liftE2EExpr_aux l, ih, exprOps_liftE2EExpr_aux mk⟩
  | foldM _ l z _ ih => exact ⟨exprOps_liftE2EExpr_aux l, exprOps_liftE2EExpr_aux z, ih⟩

private theorem exprOps_lift1Expr_iff {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) a))
    (body : Expr (e2eOps ℓ P C K decT encT) [a] b) :
    ExprOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Expr argE body) ↔
      ExprOps (fun o => isNonHmacE2EOp o = true) argE :=
  ⟨fun h => h.1, fun h => ⟨h, (exprOps_renExpr _ _).2 (exprOps_liftE2EExpr_aux body)⟩⟩

private theorem compOps_lift1Comp_iff {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) a))
    (body : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) [a] b) :
    CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp argE body) ↔
      ExprOps (fun o => isNonHmacE2EOp o = true) argE :=
  ⟨fun h => h.1, fun h => ⟨h, (compOps_renComp _ _).2 (compOps_liftSessionComp_aux body)⟩⟩

private theorem exprOps_liftE2EExpr_start {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    ExprOps (fun o => isNonHmacE2EOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact (exprOps_castExprTy_start _ _).2 ⟨isNonHmac_liftE2EOp_start o, (exprOps_castExprTy_start _ _).2 ih⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2
  | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩

private theorem exprOps_liftLet1E_iff {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {argTy retTy : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) argTy))
    (bodyE : Expr (e2eOps ℓ P C K decT encT) [argTy] retTy) :
    ExprOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E argE bodyE) ↔
      ExprOps (fun o => isNonHmacE2EOp o = true) argE :=
  ⟨fun h => h.1, fun h => ⟨h, (exprOps_renameM _ _).2 (exprOps_liftE2EExpr_start bodyE)⟩⟩

private theorem exprOps_liftE2EExpr_lifter {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    ExprOps (fun o => isNonHmacE2EOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact (exprOps_castExprTy_lifter _ _).2 ⟨isNonHmac_liftE2EOp_lifter o, (exprOps_castExprTy_lifter _ _).2 ih⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2
  | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩

private theorem compOps_liftE2ECoinComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) Γ t) :
    CompOps (fun o => isNonHmacE2EOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp (Pt := Pt) I hsmp c) := by
  induction c with
  | ret e => exact exprOps_liftE2EExpr_lifter e
  | bind _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 => exact ⟨exprOps_liftE2EExpr_lifter b, ih1, ih2⟩
  | query q _ => exact Empty.elim q
  | sample s e =>
      rcases I with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
      dsimp only at hsmp; subst hsmp; rcases s with _ | _ | (_ | _) <;> exact exprOps_liftE2EExpr_lifter e
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih => exact ⟨exprOps_liftE2EExpr_lifter e, ih⟩
  | consumeFirstM _ l _ mk ih => exact ⟨exprOps_liftE2EExpr_lifter l, ih, exprOps_liftE2EExpr_lifter mk⟩
  | foldM _ l z _ ih => exact ⟨exprOps_liftE2EExpr_lifter l, exprOps_liftE2EExpr_lifter z, ih⟩

private theorem exprOps_appLiftE_iff {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))} (f : Expr (e2eOps ℓ P C K decT encT) [a] b)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) a)) :
    ExprOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE f argE) ↔
      ExprOps (fun o => isNonHmacE2EOp o = true) argE :=
  ⟨fun h => h.1, fun h => ⟨h, (exprOps_renExpr _ _).2 (exprOps_liftE2EExpr_lifter f)⟩⟩

private theorem compOps_appLiftC_iff {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (e2eOps ℓ P C K decT encT) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) [a] b)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) a)) :
    CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftC I hsmp c argE) ↔
      ExprOps (fun o => isNonHmacE2EOp o = true) argE :=
  ⟨fun h => h.1, fun h => ⟨h, (compOps_renComp _ _).2 (compOps_liftE2ECoinComp I hsmp c)⟩⟩

private theorem exprOps_snocAtomicE {ℓ : ℕ} {Pt : Type} (qStart : ℕ) {O : Ops (atomicSig ℓ Pt)}
    {Pred : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    {xsE : Expr O Γ (.list τ)} {xE : Expr O Γ τ} (hxs : ExprOps Pred xsE) (hx : ExprOps Pred xE) :
    ExprOps Pred (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.snocAtomicE qStart xsE xE) :=
  ⟨hxs, hx, trivial⟩

private theorem exprOps_initKemTrack_start {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    (pqrKeyE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _) (hp : ExprOps (fun o => isNonHmacE2EOp o = true) pqrKeyE) :
    ExprOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKemFailSessionTrackE2EE pqrKeyE) := by
  simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKemFailSessionTrackE2EE,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKemTrackE2EE,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initV1BraidStE2EE, ExprOps, hp]; repeat' constructor

private theorem exprOps_initKemTrack_prefix {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (atomicSig ℓ Pt))}
    (pqrKeyE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _) (hp : ExprOps (fun o => isNonHmacE2EOp o = true) pqrKeyE) :
    ExprOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.initKemFailSessionTrackE2EE pqrKeyE) := by
  simp [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.initKemFailSessionTrackE2EE,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.initKemTrackE2EE,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.initV1BraidStE2EE, ExprOps, hp]; repeat' constructor

private theorem exprOps_kemFailTracker_e2e {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (∀ {Γ} (pqrKeyE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _), ExprOps (fun o => isNonHmacE2EOp o = true) pqrKeyE →
      ExprOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.initKemFailSessionTrackAtomicE (P := P) (C := C) (K := K) (decT := decT) (encT := encT) pqrKeyE)) ∧
    (∀ (q : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ}
      (trE qBE rqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNonHmacE2EOp o = true) trE → ExprOps (fun o => isNonHmacE2EOp o = true) qBE → ExprOps (fun o => isNonHmacE2EOp o = true) rqE →
      CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.stepKemFailSendAtomicC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) q (I := I) trE qBE rqE)) ∧
    (∀ (L : ℕ) {Γ} (hwE qBE wE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNonHmacE2EOp o = true) hwE → ExprOps (fun o => isNonHmacE2EOp o = true) qBE → ExprOps (fun o => isNonHmacE2EOp o = true) wE →
      ExprOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.findRevHonestWireIdxAtomicE (P := P) (C := C) (K := K) (decT := decT) (encT := encT) L hwE qBE wE)) ∧
    (∀ (L : ℕ) {Γ} (qBE jOptE rrOptE trE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNonHmacE2EOp o = true) qBE → ExprOps (fun o => isNonHmacE2EOp o = true) jOptE → ExprOps (fun o => isNonHmacE2EOp o = true) rrOptE → ExprOps (fun o => isNonHmacE2EOp o = true) trE →
      ExprOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemOnDeliverPostAtomicE (P := P) (C := C) (K := K) (decT := decT) (encT := encT) L qBE jOptE rrOptE trE)) := by
  let openKFT := @e2eEmbed
  have hFix : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ} (esE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNonHmacE2EOp o = true) esE →
      CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.issue1275FixEsC (e2eEmbed ℓ P C K decT encT) (I := I) esE) := by
    intro ι T I Γ esE hes
    simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.issue1275FixEsC,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.issue1275ScanStepE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.swapChunk64StepC,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.swapPairsStep64E,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.bytes2EqLitE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.boolOrE, Expr.v0, Expr.v1, Expr.v2, CompOps, ExprOps, hes]; repeat' constructor
  have hExch : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ} (sE rE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNonHmacE2EOp o = true) sE → ExprOps (fun o => isNonHmacE2EOp o = true) rE →
      CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.honestExchangeFailsC (e2eEmbed ℓ P C K decT encT) (I := I) sE rE) := by
    intro ι T I Γ sE rE hsE hrE
    dsimp only [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.honestExchangeFailsC, e2eEmbed,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.embedE2EShape, CompOps, ExprOps]
    refine ⟨⟨⟨rfl, hsE⟩, hrE⟩, ?_, trivial, ?_, trivial, hFix _ (by simp [Expr.v0, ExprOps]), ?_⟩
    all_goals simp [Expr.v0, Expr.v1, Expr.v2, Expr.v3, ExprOps]; repeat' constructor
  have hCand : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ'} (e1 e2 e3 : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNonHmacE2EOp o = true) e1 → ExprOps (fun o => isNonHmacE2EOp o = true) e2 → ExprOps (fun o => isNonHmacE2EOp o = true) e3 →
      CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.nextKemCandC (e2eEmbed ℓ P C K decT encT) (I := I) e1 e2 e3) := by
    intro ι T I Γ' e1 e2 e3 he1 he2 he3
    dsimp only [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.nextKemCandC, CompOps, ExprOps]
    refine ⟨⟨he1, he2, he3⟩, ?_, ⟨?_, ⟨?_, trivial, trivial, ⟨hExch _ _ trivial ?_, ?_⟩, trivial⟩, trivial⟩, trivial⟩
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_cand, Expr.v0, ExprOps]
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_st, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_e,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.boolEqE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.ekSideIsAE, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.isHeaderReceivedV1E,
        Expr.v0, ExprOps]; repeat' constructor
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_c, Expr.v0, ExprOps]
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.encRandBvE, Expr.v2, ExprOps]; repeat' constructor
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.encRandBvE, Expr.v0, Expr.v1, Expr.v3, ExprOps]; repeat' constructor
  have hPost : ∀ (q : ℕ) {Γ'} (e1 e2 e3 e4 : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNonHmacE2EOp o = true) e1 → ExprOps (fun o => isNonHmacE2EOp o = true) e2 →
      ExprOps (fun o => isNonHmacE2EOp o = true) e3 → ExprOps (fun o => isNonHmacE2EOp o = true) e4 →
      ExprOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepPostKemSendE (e2eEmbed ℓ P C K decT encT) q e1 e2 e3 e4) := by
    intro q Γ' e1 e2 e3 e4 he1 he2 he3 he4
    simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepPostKemSendE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trMk, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_e,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_c, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_st,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_sentB, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_sendCtr,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pSet,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.nextKemCoinsE, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.isKeysUnsampledV1E,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.isHeaderReceivedV1E, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.encRandBvE,
      Expr.v0, Expr.v1, Expr.v2, ExprOps, he1, he2, he3, he4]; repeat' constructor
  refine ⟨fun pqrKeyE hpqr => by
      simp [Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.initKemFailSessionTrackAtomicE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.initKemFailSessionTrackE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.initKemFailTrackE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.initV1BraidStE, Expr.v0, ExprOps, hpqr]; repeat' constructor,
    fun q ι T I Γ trE qBE rqE htr hqB hrq => by
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.stepKemFailSendAtomicC,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepKemFailSendC,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepKemFailSendPairC, CompOps, ExprOps]
      exact ⟨⟨⟨htr, hqB, hrq⟩, hCand _ _ _ trivial trivial trivial, hPost q _ _ _ _ trivial trivial trivial trivial⟩,
        by simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trCandIsSomeE, Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_cand, Expr.v0, ExprOps]⟩,
    fun L Γ hwE qBE wE hhw hqB hw => by
      simp [Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.findRevHonestWireIdxAtomicE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.findRevHonestWireIdxE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.boolEqE, Expr.v0, Expr.v1, Expr.v2, ExprOps, hhw, hqB, hw]; repeat' constructor,
    fun L Γ qBE jOptE rrOptE trE hqB hj hrr htr => by
      simp [Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemOnDeliverPostAtomicE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemOnDeliverPostE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepKemFailDeliverE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.listNthOptB,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.b64Take48ToB32E,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_sentB,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_st,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_e,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_c,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pSet,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, ExprOps, hqB, hj, hrr, htr]; repeat' constructor⟩

private theorem compOps_haltedStepLocalSmGenC (S : SignalPqxdh.Setup) {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt) (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.atomicSmQT ℓ Pt))
    (hσH : ExprOps (fun o => isNonHmacE2EOp o = true) σHE) (hidx : ExprOps (fun o => isNonHmacE2EOp o = true) idxE)
    (hsq : ExprOps (fun o => isNonHmacE2EOp o = true) sqE) :
    CompOps (fun o => isNonHmacE2EOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC (S := S) (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp b qStart qInst qep σHE idxE sqE) := by
  obtain ⟨hInitTr, hStepSend, hFindW, hPostDel⟩ := exprOps_kemFailTracker_e2e (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
  have hSendBody : ∀ (q : ℕ) {Δctx}, CompOps (fun o => isNonHmacE2EOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.finishHaltedSendBodyC (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I₀ q (Δctx := Δctx)) := fun q _ => by
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.finishHaltedSendBodyC, CompOps, ExprOps]
    refine ⟨trivial, ?_, hStepSend q _ _ _ trivial trivial trivial, trivial, ?_, ?_⟩
    all_goals simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.smRWireAtomicE,
      Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.prependHonestWireAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.prependHonestWireE, Expr.v0, Expr.v1, Expr.v2, ExprOps]
  have hTr : ∀ (q qep' : ℕ) {Γ'} (gE sE aE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNonHmacE2EOp o = true) gE → ExprOps (fun o => isNonHmacE2EOp o = true) sE → ExprOps (fun o => isNonHmacE2EOp o = true) aE →
      CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC I₀ hsmp q qep' gE sE aE) :=
    fun q _ _ _ _ _ hg hs ha => ⟨⟨hg, hs, ha⟩, (compOps_appLiftC_iff I₀ hsmp _ _).2 ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩, hSendBody q⟩
  have hCh : ∀ (q qep' : ℕ) {Γ'} (gE sE aE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNonHmacE2EOp o = true) gE → ExprOps (fun o => isNonHmacE2EOp o = true) sE → ExprOps (fun o => isNonHmacE2EOp o = true) aE →
      CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC I₀ hsmp q qep' gE sE aE) :=
    fun q _ _ _ _ _ hg hs ha => ⟨⟨hg, hs, ha⟩, (compOps_appLiftC_iff I₀ hsmp _ _).2 ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩, hSendBody q⟩
  have hRecv : ∀ (q qep' : ℕ) {Γ'} (gE sE tE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNonHmacE2EOp o = true) gE → ExprOps (fun o => isNonHmacE2EOp o = true) sE → ExprOps (fun o => isNonHmacE2EOp o = true) tE →
      CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrRecvTailC I₀ hsmp q qep' gE sE tE) := by
    intro q qep' Γ' gE sE tE hg hs ht
    have hCoinDl := compOps_liftE2ECoinComp I₀ hsmp (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dlCoreUnlifted ℓ (Pt := Pt) P C K decT encT q)
    have hCoinIj := compOps_liftE2ECoinComp I₀ hsmp (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.ijCoreUnlifted ℓ (Pt := Pt) P C K decT encT q qep')
    have hCoinCr := compOps_liftE2ECoinComp I₀ hsmp (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.crCoreUnlifted ℓ (Pt := Pt) P C K decT encT q)
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrRecvTailC,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrDlArmC, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrIjArmC,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrCrArmC, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedDlCore,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedIjCore, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedCrCore, CompOps, ExprOps]
    refine ⟨⟨⟨hg, hs⟩, ht⟩, trivial,
      ⟨⟨trivial, trivial, trivial⟩, hFindW q _ _ _ trivial trivial trivial, ⟨⟨trivial, trivial⟩, ?_, trivial, ?_, ?_, trivial, (compOps_renComp _ _).2 hCoinDl⟩,
        trivial, trivial, hPostDel q _ _ _ _ trivial trivial trivial trivial, trivial⟩, trivial,
      ⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ?_, trivial, ?_, ?_, ?_, trivial, (compOps_renComp _ _).2 hCoinIj⟩, trivial, trivial, trivial⟩,
      ⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ?_, trivial, ?_, ?_, ?_, trivial, (compOps_renComp _ _).2 hCoinCr⟩, trivial, trivial, trivial⟩⟩
    all_goals simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dummySmQE, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR1E,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR2E, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR3E, Expr.v0, ExprOps]
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC, haltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, CompOps, ExprOps]
  refine ⟨⟨hσH, hidx, hsq⟩, (exprOps_appLiftE_iff _ _).2 ⟨trivial, trivial⟩, trivial, ⟨trivial, trivial, trivial⟩,
    ⟨by simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.atomicListGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, ExprOps],
      hInitTr _ (by simp [ExprOps]; repeat' constructor), trivial⟩,
    ⟨trivial, hTr _ _ _ _ _ trivial trivial trivial, trivial, hCh _ _ _ _ _ trivial trivial trivial, hRecv _ _ _ _ _ trivial trivial trivial⟩,
    trivial, (exprOps_appLiftE_iff _ _).2 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
    by simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, ExprOps]⟩

theorem redsHalted_kindRed_nonHmac {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ) :
    RedOps (fun o => isNonHmacE2EOp o = true) (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed := by
  let b_on : SignalPqxdh.QueryBudget := { b with q_total := min b.q_on b.q_total }
  have hFinSpk : ∀ {Γ} (bmE σHE sidE kr1E kr2E acE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNonHmacE2EOp o = true) bmE → ExprOps (fun o => isNonHmacE2EOp o = true) σHE →
      ExprOps (fun o => isNonHmacE2EOp o = true) sidE → ExprOps (fun o => isNonHmacE2EOp o = true) kr1E →
      ExprOps (fun o => isNonHmacE2EOp o = true) kr2E → ExprOps (fun o => isNonHmacE2EOp o = true) acE →
      CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b_on qStart bmE σHE sidE kr1E kr2E acE) :=
    fun bmE σHE sidE kr1E kr2E acE hbm hσH hsid hkr1 hkr2 hac =>
      ⟨hσH, (exprOps_liftLet1E_iff _ _).2 ⟨(exprOps_renameM _ _).2 hbm, trivial, (exprOps_renameM _ _).2 hsid,
          (exprOps_renameM _ _).2 hkr1, (exprOps_renameM _ _).2 hkr2, (exprOps_renameM _ _).2 hac⟩,
        trivial, ⟨trivial, trivial, trivial⟩, trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial,
        ⟨trivial, exprOps_initKemTrack_start _ trivial, trivial⟩⟩
  refine ⟨by simp [redsHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted,
        Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC,
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.emptyDrvStateAtomicE, Expr.v0, CompOps, ExprOps],
    ?_,
    by simp [redsHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted,
        Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindClampedE,
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindE, exprOps_liftLet1E_iff, Expr.v0, Expr.v1, CompOps, ExprOps]⟩
  dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted,
    Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC,
    Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, CompOps, ExprOps]
  refine ⟨trivial, ⟨trivial, ⟨?_, ⟨trivial, trivial, ?_, trivial⟩, ⟨trivial, trivial⟩⟩,
      ⟨⟨⟨trivial, trivial⟩, ?_, ⟨trivial, trivial⟩, ?_, ?_, ⟨?_, trivial, hFinSpk _ _ _ _ _ _ ?_ trivial trivial trivial trivial trivial⟩, ⟨trivial, trivial⟩⟩, trivial, trivial⟩⟩,
    compOps_haltedStepLocalSmGenC S (e2eKeyIndTargetIface S ℓ Pt) rfl b_on qStart qInst qep _ _ _ trivial trivial trivial, trivial, trivial⟩
  · simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.kiQueryOkClampedE, Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.kiQueryOkE, exprOps_liftLet1E_iff, ExprOps]
  · simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.mirrorClampedE, exprOps_liftLet1E_iff, ExprOps]
  · simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.prepStartSpkClampedE, exprOps_liftLet1E_iff, ExprOps]
  · simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, ExprOps]
  · simp [Computational.Proofs.E2E.Dsl.KindRedHalted.krIsDrKeyRespAtomicE, Expr.v0, ExprOps]
  · simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE, ExprOps]
  · simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvBitE, ExprOps]

theorem redsHalted_prefixRed_nonHmac {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst k : ℕ) :
    Red2Ops (fun o => isNonHmacE2EOp o = true) ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k) := by
  let b_on : SignalPqxdh.QueryBudget := { b with q_total := min b.q_on b.q_total }
  have hLocStart : ∀ (bm : Bool) {Γ} (σHE sidE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNonHmacE2EOp o = true) σHE → ExprOps (fun o => isNonHmacE2EOp o = true) sidE →
      CompOps (fun o => isNonHmacE2EOp o = true) (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) b_on qStart bm σHE sidE) :=
    fun _ _ _ _ hσH hsid => ⟨⟨hσH, hsid⟩, (compOps_lift1Comp_iff _ _).2 ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial,
      exprOps_snocAtomicE _ trivial (exprOps_initKemTrack_prefix _ trivial)⟩
  refine ⟨by simp [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted, prefixSubprogramsHalted,
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.emptyDrvStateHaltedE, CompOps, ExprOps],
    ?_,
    by simp [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted, prefixSubprogramsHalted,
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.defaultPrefixCtxHaltedE, CompOps, ExprOps]; repeat' constructor,
    by simp [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted, prefixSubprogramsHalted,
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.drvSetBitHaltedE, exprOps_lift1Expr_iff, Expr.v0, Expr.v1, Expr.v2, CompOps, ExprOps],
    ?_,
    by simp [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted, prefixSubprogramsHalted,
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC, compOps_lift1Comp_iff, Expr.v0, Expr.v1, Expr.v2, ExprOps]⟩
  · dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted,
      Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC,
      prefixSubprogramsHalted, CompOps, ExprOps]
    exact ⟨trivial, ⟨trivial, ⟨⟨⟨trivial, trivial⟩, ⟨(compOps_lift1Comp_iff _ _).2 ⟨trivial, trivial⟩, trivial, trivial⟩, trivial, trivial, trivial⟩, trivial⟩,
        ⟨hLocStart true _ _ trivial trivial, by simp [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedC, compOps_lift1Comp_iff, Expr.v0, ExprOps],
          trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial⟩⟩,
      compOps_haltedStepLocalSmGenC S (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep _ _ _ trivial trivial trivial, trivial, trivial⟩
  · dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted,
      Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted, Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC,
      prefixSubprogramsHalted, CompOps, ExprOps]
    exact ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨(compOps_lift1Comp_iff _ _).2 ⟨trivial, trivial⟩, trivial, trivial⟩, trivial, trivial, trivial⟩,
        ⟨hLocStart false _ _ trivial trivial, trivial, trivial⟩⟩, ⟨trivial, trivial⟩,
      ⟨by simp [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.extSmStepHaltedC, compOps_lift1Comp_iff, Expr.v0, Expr.v1, ExprOps], trivial, trivial, trivial⟩,
      compOps_haltedStepLocalSmGenC S (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep _ _ _ trivial trivial trivial, trivial, trivial⟩

theorem redOps_reSampR {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    {Pred : O.Op → Prop} (f : SampFn I) (R : CostedReduction O I G Cd rIn aIn aOut out) (hR : RedOps Pred R) :
    RedOps Pred (reSampR f R) :=
  ⟨(compOps_reSampC f Pred R.init).2 hR.1, (compOps_reSampC f Pred R.handle).2 hR.2.1, (compOps_reSampC f Pred R.finish).2 hR.2.2⟩

theorem red2Ops_reSampR2 {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
    {Pred : O.Op → Prop} (f : SampFn I) (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (hR : Red2Ops Pred R) :
    Red2Ops Pred (reSampR2 f R) :=
  ⟨(compOps_reSampC f Pred R.init).2 hR.1, (compOps_reSampC f Pred R.handlePre).2 hR.2.1,
    (compOps_reSampC f Pred R.chDone).2 hR.2.2.1, (compOps_reSampC f Pred R.resume).2 hR.2.2.2.1,
    (compOps_reSampC f Pred R.handlePost).2 hR.2.2.2.2.1, (compOps_reSampC f Pred R.finish).2 hR.2.2.2.2.2⟩

theorem redsHalted_reSampR2_prefixRed_nonHmac {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst k : ℕ) (f : SampFn (e2eSessionTargetIface ℓ Pt)) :
    Red2Ops (fun o => isNonHmacE2EOp o = true)
      (reSampR2 f ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k)) :=
  red2Ops_reSampR2 f _ (redsHalted_prefixRed_nonHmac S ℓ P C K qep decT encT b qStart qDR qInst k)

end NonHmac

/-! ## 2. `CoinSwap` query-fit invariance, `KeyInd` query-fit, and `kindWireN` = `kindWire` -/

section KindQueryFit

@[expose] def AllBhKiQueriesFit {α : Type} (S : SignalPqxdh.Setup) (ℓ n_ki : ℕ)
    (oa : OracleComp (unifSpec + BhG S ℓ) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => (match t with | .inl (.inl kq) => (BitCodec.encode kq).length ≤ n_ki | _ => True) ∧ ∀ u, r u)
    oa

theorem allBhKiQueriesFit_of_allGameQueriesFit {S : SignalPqxdh.Setup} {ℓ n : ℕ} {α : Type}
    {oa : OracleComp (unifSpec + BhG S ℓ) α} (h : AllGameQueriesFit n oa) : AllBhKiQueriesFit S ℓ n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
    rcases q with u | ((kq | _) | _)
    · exact fun v => ih v (h v)
    · exact ⟨by have hlen : (false :: false :: BitCodec.encode kq).length ≤ n := h.1; simp only [List.length_cons] at hlen; omega, fun v => ih v (h.2 v)⟩
    · exact ⟨trivial, fun v => ih v (h.2 v)⟩
    · exact ⟨trivial, fun v => ih v (h.2 v)⟩

theorem allGameQueriesFit_inlCoins_bind_iff {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {α β : Type} (n : ℕ) (p : ProbComp β) (k : β → OracleComp (unifSpec + W) α) :
    AllGameQueriesFit n (simulateQ (inlCoins (W := W)) p >>= k) ↔ ∀ x ∈ support p, AllGameQueriesFit n (k x) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueriesFit]
  | query_bind m mx ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, inlCoins, bind_assoc, mem_support_bind_iff, mem_support_query, true_and]
    change (∀ u : Fin (m + 1), AllGameQueriesFit n (simulateQ (inlCoins (W := W)) (mx u) >>= k)) ↔
      ∀ x, (∃ u : Fin (m + 1), x ∈ support (mx u)) → AllGameQueriesFit n (k x)
    simp only [ih]; exact ⟨fun h x ⟨u, hx⟩ => h u x hx, fun h u x hx => h x ⟨u, hx⟩⟩

theorem coinSwap_allGameQueriesFit_iff {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {α : Type} {a b : OracleComp (unifSpec + W) α} (h : CoinSwap a b) (n : ℕ) :
    AllGameQueriesFit n a ↔ AllGameQueriesFit n b := by
  induction h with
  | pure _ => exact Iff.rfl
  | query_bind t _ ih =>
      rcases t with _ | _
      · exact forall_congr' ih
      · exact and_congr Iff.rfl (forall_congr' ih)
  | coin_bind _ _ hsupp _ ih =>
      rw [allGameQueriesFit_inlCoins_bind_iff, allGameQueriesFit_inlCoins_bind_iff, hsupp]
      exact forall_congr' fun x => imp_congr_right fun _ => ih x

theorem reSampR_allGameQueriesFit_iff {S₀ : Sig} {O : Ops S₀} {ιW κ : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] {I : Iface S₀ (unifSpec + W)}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    (f : SampFn I) (hfwd : (fun m => I.fwdU m) = inlCoins (W := W)) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (n : ℕ) :
    AllGameQueriesFit n ((reSampR f R).eval Adv x) ↔ AllGameQueriesFit n (R.eval Adv x) :=
  coinSwap_allGameQueriesFit_iff (coinSwap_eval_reSampR f hfwd hf R Adv x) n

private theorem allGameQueriesFit_bind_local {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {α β : Type} {oa : OracleComp (unifSpec + W) α} {k : α → OracleComp (unifSpec + W) β} {n : ℕ}
    (hoa : AllGameQueriesFit n oa) (hk : ∀ x, AllGameQueriesFit n (k x)) : AllGameQueriesFit n (oa >>= k) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simpa using hk x
  | query_bind q _ ih =>
      rw [bind_assoc]; rcases q with _ | _
      · exact fun v => ih v (hoa v)
      · exact ⟨hoa.1, fun v => ih v (hoa.2 v)⟩

private theorem allGameQueriesFit_of_isQueryBoundP_zero {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {α : Type} (n : ℕ) {oa : OracleComp (unifSpec + W) α}
    (h0 : oa.IsQueryBoundP (fun q => q.isRight = true) 0) : AllGameQueriesFit n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rw [isQueryBoundP_query_bind_iff] at h0; rcases q with _ | _
      · exact fun v => ih v (by simpa using h0.2 v)
      · exact False.elim (h0.1.elim (fun h => h rfl) (by omega))

private theorem comp_allGameQueriesFit_of_queries_zero {S₀ : Sig} {O : Ops S₀} {ιW : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] {I : Iface S₀ (unifSpec + W)}
    (hfwd : ∀ m, (I.fwdU m).IsQueryBoundP (fun q => q.isRight = true) 0)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (hc : c.queries (fun _ => 1) (fun _ => 0) = 0) (n : ℕ) (ρ : Env Γ) :
    AllGameQueriesFit n (c.eval ρ) :=
  allGameQueriesFit_of_isQueryBoundP_zero n
    ((Comp.queryBound_eval (fun q => q.isRight = true) (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hfwd c ρ).mono (by omega))

private theorem flatMap_pair_len : ∀ (bs : List Bool), (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, flatMap_pair_len bs]; omega

private theorem encode_nat_len (v : ℕ) : (BitCodec.encode v).length = 2 * (natToBits v).length + 2 := by
  change (((natToBits v).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_pair_len]; rfl

private theorem encode_nat_lt16_le_10 {v : ℕ} (hv : v < 16) : (BitCodec.encode v).length ≤ 10 := by
  rw [encode_nat_len]; have := (natToBits_length_le_iff v 4).2 (by omega); omega

private theorem encode_fin_le_66 {M : ℕ} (hM : M ≤ 2 ^ 32) (i : Fin M) : (BitCodec.encode i).length ≤ 66 := by
  have := (natToBits_length_le_iff i.val 32).2 (lt_of_lt_of_le i.isLt hM)
  change (BitCodec.encode i.val).length ≤ 66; rw [encode_nat_len]; omega

private theorem encode_sessionId_le {S : SignalPqxdh.Setup} (hS : SignalPqxdh.SetupFits32 S)
    (sid : SignalPqxdh.SessionId S) : (BitCodec.encode sid).length ≤ 208 := by
  rcases hS with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  cases sid with
  | sendOPK u i =>
      have := encode_fin_le_66 hId u; have := encode_fin_le_66 hSendOpk i; have := encode_nat_lt16_le_10 (v := 0) (by omega)
      change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i).length ≤ 208; simp only [List.length_append]; omega
  | sendNoOPK u i =>
      have := encode_fin_le_66 hId u; have := encode_fin_le_66 hSendNoOpk i; have := encode_nat_lt16_le_10 (v := 1) (by omega)
      change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i).length ≤ 208; simp only [List.length_append]; omega
  | recvOPK k j o =>
      have := encode_fin_le_66 hId k; have := encode_fin_le_66 hRecv j; have := encode_fin_le_66 hOpk o; have := encode_nat_lt16_le_10 (v := 2) (by omega)
      change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o).length ≤ 208; simp only [List.length_append]; omega
  | recvNoOPK k j l =>
      have := encode_fin_le_66 hId k; have := encode_fin_le_66 hRecv j; have := encode_fin_le_66 hNoOpk l; have := encode_nat_lt16_le_10 (v := 3) (by omega)
      change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode l).length ≤ 208; simp only [List.length_append]; omega

private theorem encode_testSession_le {S : SignalPqxdh.Setup} {n : ℕ}
    (hS : SignalPqxdh.SetupFits32 S) (hn : modelWireMin ≤ n) (sid : SignalPqxdh.SessionId S) :
    (BitCodec.encode (SignalPqxdh.KeyIndQuery.testSession sid)).length ≤ n := by
  have := encode_sessionId_le hS sid; have := encode_nat_lt16_le_10 (v := 8) (by omega); have : 218 ≤ modelWireMin := by decide
  change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode sid).length ≤ n; rw [List.length_append]; omega

private theorem encode_revealSpkSk_le {S : SignalPqxdh.Setup} {n : ℕ}
    (hS : SignalPqxdh.SetupFits32 S) (hn : modelWireMin ≤ n) (u : Fin S.N_id) (j : Fin S.N_recv) :
    (BitCodec.encode (SignalPqxdh.KeyIndQuery.revealSpkSk u j)).length ≤ n := by
  have := encode_fin_le_66 hS.1 u; have := encode_fin_le_66 hS.2.1 j; have := encode_nat_lt16_le_10 (v := 13) (by omega); have : 142 ≤ modelWireMin := by decide
  change (BitCodec.encode (13 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode j).length ≤ n; simp only [List.length_append]; omega

theorem kindRedHalted_allKeyIndQueriesFit_of_kiFit {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (subs : Computational.Proofs.E2E.Dsl.KindRedHalted.HaltedKindSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qep n : ℕ) (hS : SignalPqxdh.SetupFits32 S) (hn : modelWireMin ≤ n)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) (hKi : AllBhKiQueriesFit S ℓ n B_A) :
    AllGameQueriesFit n ((Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted subs b qStart qDR qep).eval (fun _ => B_A) ()) := by
  let R := Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted subs b qStart qDR qep
  have hfwd : ∀ m, ((e2eKeyIndTargetIface S ℓ Pt).fwdU m).IsQueryBoundP (fun q => q.isRight = true) 0 := fun _ => by simp
  have hInit0 : AllGameQueriesFit n (R.init.eval (.cons () .nil)) :=
    comp_allGameQueriesFit_of_queries_zero hfwd R.init (by dsimp only [R, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted]; simp [Comp.queries, subs.initKindC_queries]) n (.cons () .nil)
  dsimp only [CostedReduction.eval]
  refine allGameQueriesFit_bind_local hInit0 fun ⟨_, s0⟩ => ?_
  have hStep : ∀ (t : (BhG S ℓ).Domain), (∀ kq, t = .inl (.inl kq) → (BitCodec.encode kq).length ≤ n) →
      ∀ (s : (Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedTy subs).denote),
        AllGameQueriesFit n ((Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted subs b qStart qDR qep).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) := by
    intro t htKi s; rcases t with (kq | ctl) | ⟨i, sq⟩
    · rw [Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted_eval_ki]; dsimp only; split_ifs
      · refine allGameQueriesFit_bind_local ?_ fun _ => trivial
        change AllGameQueriesFit n ((_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := Pt)) <$>
          liftM (OracleSpec.query (spec := unifSpec + SignalPqxdh.keyIndSpec S) (.inr (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) (_root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)))))
        rw [Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc, map_eq_bind_pure_comp]; exact ⟨htKi kq rfl, fun _ => trivial⟩
      · simp [AllGameQueriesFit]
    · rcases ctl with ⟨sid⟩
      rw [Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted_eval_ctl]; dsimp only
      refine allGameQueriesFit_bind_local ?_ fun _ => trivial
      let Γ_ctl : List (Ty (atomicSig ℓ Pt)) := [_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S, Ty.sum (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S),
        Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q]
      let ρ_ctl : Env Γ_ctl := .cons (_root_.ReductionDsl.sidV sid) (.cons (Sum.inr (_root_.ReductionDsl.sidV sid)) (.cons s (.cons (Sum.inl (Sum.inr (_root_.ReductionDsl.sidV sid))) .nil)))
      let Γ1 := Ty.prod (Computational.Proofs.E2E.Dsl.KindRedHalted.drvKindHaltedTy subs) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ctl
      let ρ1 : Env Γ1 := .cons ((Expr.pair (O := atomicE2EOps ℓ P C K decT encT) .v2 .v0).eval ρ_ctl) ρ_ctl
      dsimp only [Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC, Comp.eval]; rw [pure_bind]
      change AllGameQueriesFit n (Comp.eval (O := atomicE2EOps ℓ P C K decT encT) (I := e2eKeyIndTargetIface S ℓ Pt)
        (.caseOpt (subs.prepStartSpkE b qStart (.fst (.fst .v0)) (.snd .v0)) (.ret (.pair .none (.fst .v0)))
          (.bind (.query _root_.ReductionDsl.E2EKeyIndTag.keyInd (Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE (.snd .v1)))
            (.ite (Computational.Proofs.E2E.Dsl.KindRedHalted.krIsDrKeyRespAtomicE .v0)
              (.bind (.query _root_.ReductionDsl.E2EKeyIndTag.keyInd (Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE .v1))
                (.bind (.sample (_root_.ReductionDsl.UniformSamplerTag.base _root_.ReductionDsl.AtomicBaseUnif.bv256) .unit)
                  (subs.finishStartSpkHaltedC b qStart (.some (subs.drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)))
              (.ret (.pair .none (.fst .v2)))))) ρ1)
      dsimp only [Comp.eval]
      cases (subs.prepStartSpkE b qStart (.fst (.fst .v0)) (.snd .v0)).eval ρ1 with
      | none => simp [AllGameQueriesFit]
      | some uj =>
          let Γ2 := Ty.prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: Γ1
          let ρ2 : Env Γ2 := .cons uj ρ1
          refine allGameQueriesFit_bind_local ?_ fun kr1V => ?_
          · change AllGameQueriesFit n ((_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := Pt)) <$> liftM (OracleSpec.query (spec := unifSpec + SignalPqxdh.keyIndSpec S)
              (.inr (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) ((Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE (O := atomicE2EOps ℓ P C K decT encT) (Γ := Γ2) (.snd .v1)).eval ρ2)))))
            rw [Computational.Proofs.E2E.Dsl.KindRedHalted.eval_mkAtomicTestSessionE, Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc, map_eq_bind_pure_comp]
            exact ⟨encode_testSession_le hS hn _, fun _ => trivial⟩
          · let Γ3 := _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ2; let ρ3 : Env Γ3 := .cons kr1V ρ2
            split_ifs
            · refine allGameQueriesFit_bind_local ?_ fun kr2V => ?_
              · change AllGameQueriesFit n ((_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := Pt)) <$> liftM (OracleSpec.query (spec := unifSpec + SignalPqxdh.keyIndSpec S)
                  (.inr (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) ((Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE (O := atomicE2EOps ℓ P C K decT encT) (Γ := Γ3) .v1).eval ρ3)))))
                rw [Computational.Proofs.E2E.Dsl.KindRedHalted.eval_mkAtomicRevealSpkSkE, Computational.Proofs.E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc, map_eq_bind_pure_comp]
                exact ⟨encode_revealSpkSk_le hS hn _ _, fun _ => trivial⟩
              · let Γ4 := _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ3; let ρ4 : Env Γ4 := .cons kr2V ρ3
                refine allGameQueriesFit_bind_local (comp_allGameQueriesFit_of_queries_zero (O := atomicE2EOps ℓ P C K decT encT) hfwd
                  (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) (Γ := Γ4) (_root_.ReductionDsl.UniformSamplerTag.base _root_.ReductionDsl.AtomicBaseUnif.bv256) .unit) rfl n ρ4) fun ac =>
                  comp_allGameQueriesFit_of_queries_zero hfwd _ (subs.finishStartSpkHaltedC_queries b qStart (Γ := _ :: Γ4)
                    (.some (subs.drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0 (fun _ => 1)) n (.cons ac ρ4)
            · simp [AllGameQueriesFit]
    · rw [Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted_eval_sm]; dsimp only
      exact allGameQueriesFit_bind_local (comp_allGameQueriesFit_of_queries_zero hfwd _ (subs.haltedStepLocalSmC_queries b qStart qDR qep _ _ _ (fun _ => 1)) n _) fun _ => trivial
  have hLoop : ∀ {α : Type} (oa : OracleComp (unifSpec + BhG S ℓ) α), AllBhKiQueriesFit S ℓ n oa → ∀ (s : R.σ.denote),
      AllGameQueriesFit n ((simulateQ R.impl oa).run s) := by
    intro α oa hoa s; induction oa using OracleComp.inductionOn generalizing s with
    | pure _ => simp [AllGameQueriesFit]
    | query_bind q mx ih =>
        rw [run_simulateQ_stateT_query_bind]; rcases q with u | t
        · dsimp only [CostedReduction.impl, handlerImpl]; rw [StateT.run_lift, bind_assoc]; simp only [pure_bind]
          exact allGameQueriesFit_bind_local (allGameQueriesFit_of_isQueryBoundP_zero n (hfwd u)) fun v => ih v (hoa v) s
        · change AllGameQueriesFit n (((Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted subs b qStart qDR qep).eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) >>=
            fun p => pure ((e2eTargetGameCodec S ℓ Pt).rdec t p.1, p.2)) >>= fun p => (simulateQ R.impl (mx p.1)).run p.2)
          rw [bind_assoc]
          exact allGameQueriesFit_bind_local (hStep t (fun kq h => by subst h; exact hoa.1) s) fun ⟨_, s'⟩ => by rw [pure_bind]; exact ih _ (hoa.2 _) s'
  exact allGameQueriesFit_bind_local (hLoop B_A hKi s0) fun ⟨bOut, sOut⟩ => comp_allGameQueriesFit_of_queries_zero hfwd R.finish rfl n (.cons sOut (.cons bOut .nil))

theorem redsHalted_kindRed_allKeyIndQueriesFit_of_kiFit {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst n : ℕ)
    (hS : SignalPqxdh.SetupFits32 S) (hn : modelWireMin ≤ n) (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) (hKi : AllBhKiQueriesFit S ℓ n B_A) :
    AllGameQueriesFit n ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed.eval (fun _ => B_A) ()) :=
  kindRedHalted_allKeyIndQueriesFit_of_kiFit _ _ qStart qInst qep n hS hn B_A hKi

theorem redsHalted_reSampR_kindRed_allKeyIndQueriesFit_of_kiFit {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst n : ℕ)
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt)) (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (hS : SignalPqxdh.SetupFits32 S) (hn : modelWireMin ≤ n) (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) (hKi : AllBhKiQueriesFit S ℓ n B_A) :
    AllGameQueriesFit n ((reSampR f (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed).eval (fun _ => B_A) ()) :=
  (reSampR_allGameQueriesFit_iff (W := SignalPqxdh.keyIndSpec S) f rfl hf
    (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed (fun _ => B_A) () n).2
    (redsHalted_kindRed_allKeyIndQueriesFit_of_kiFit S ℓ P C K qep decT encT b qStart qDR qInst n hS hn B_A hKi)

private theorem allGameQueriesFit_map_iff {κ α β : Type} {G : OracleSpec κ} [BitCodec G.Domain]
    (n : ℕ) (f : α → β) (oa : OracleComp (unifSpec + G) α) : AllGameQueriesFit n (f <$> oa) ↔ AllGameQueriesFit n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueriesFit]
  | query_bind q mx ih =>
      rw [show f <$> (liftM ((unifSpec + G).query q) >>= mx) = (liftM ((unifSpec + G).query q) >>= fun u => f <$> mx u) by simp only [map_eq_bind_pure_comp, bind_assoc]]
      rcases q with _ | _
      · exact forall_congr' ih
      · exact and_congr Iff.rfl (forall_congr' ih)

private theorem liftM_probComp_bind_eq_of_fit {κ γ β : Type} {W : OracleSpec κ} [BitCodec W.Domain]
    (n : ℕ) (mc : ProbComp γ) (g₁ g₂ : γ → OracleComp (unifSpec + W) β)
    (hg : ∀ u, AllGameQueriesFit n (g₂ u) → g₁ u = g₂ u) (hfit : AllGameQueriesFit n ((liftM mc : OracleComp (unifSpec + W) γ) >>= g₂)) :
    ((liftM mc : OracleComp (unifSpec + W) γ) >>= g₁) = ((liftM mc : OracleComp (unifSpec + W) γ) >>= g₂) := by
  change (simulateQ (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W))) mc >>= g₁) =
    (simulateQ (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W))) mc >>= g₂) at *
  induction mc using OracleComp.inductionOn with
  | pure u => simp only [simulateQ_pure, pure_bind] at hfit ⊢; exact hg u hfit
  | query_bind m cont ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, QueryImpl.ofLift_apply, bind_assoc] at hfit ⊢
      exact congrArg _ (funext fun v => ih v (hfit v))

private def modelRunAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    {ιW α : Type} (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW) (dW : (t : ιW) → W t) (b : Fin 2 → ℕ)
    (X : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α) : OracleComp (unifSpec + W) (α × (Fin 2 → ℕ)) :=
  simulateQ (MP.sim W) ((simulateQ (capImpl (modelCls ℓ Pt ιW) (modelDflt ℓ Pt W dW)) X).run b)

private theorem modelPrimArgs_run_eq_map_modelRunAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] {ιW α : Type} (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW) (dW : (t : ιW) → W t) (qW c : ℕ)
    (X : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α) : MP.run W dW qW c X = Prod.fst <$> modelRunAt MP W dW ![qW, c] X := by
  unfold ModelPrimArgs.run capQ modelRunAt; rw [StateT.run'_eq, simulateQ_map]

private theorem modelRunAt_query_bind {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] {ιW α : Type} (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW) (dW : (t : ιW) → W t) (b : Fin 2 → ℕ)
    (i : (unifSpec + (MPrimG ℓ Pt + W)).Domain) (X : (unifSpec + (MPrimG ℓ Pt + W)).Range i → OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α) :
    modelRunAt MP W dW b (liftM ((unifSpec + (MPrimG ℓ Pt + W)).query i) >>= X) =
      if ∃ j, modelCls ℓ Pt ιW j i = true ∧ b j = 0 then modelRunAt MP W dW b (X (modelDflt ℓ Pt W dW i))
      else (MP.sim W i >>= fun v => modelRunAt MP W dW (capDec (modelCls ℓ Pt ιW) i b) (X v)) := by
  unfold modelRunAt; rw [run_simulateQ_stateT_query_bind]
  change simulateQ (MP.sim W) ((if ∃ j, modelCls ℓ Pt ιW j i = true ∧ b j = 0 then pure (modelDflt ℓ Pt W dW i, b)
    else (fun u => (u, capDec (modelCls ℓ Pt ιW) i b)) <$> (liftM ((unifSpec + (MPrimG ℓ Pt + W)).query i) : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) _)) >>= _) = _
  split_ifs; · rw [pure_bind]
  · rw [bind_map_left, simulateQ_bind]; simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]

private theorem modelRunAt_fitBridgeR_eq_of_fit {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] {ιW α : Type} (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    (dW : (t : ιW) → W t) (n : ℕ) (b : Fin 2 → ℕ) (K : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α)
    (hfit : AllGameQueriesFit n (modelRunAt MP W dW b K)) :
    modelRunAt MP W dW b (simulateQ (fitBridgeR (MPrimG ℓ Pt) W n dW).toQueryImpl K) = modelRunAt MP W dW b K := by
  induction K using OracleComp.inductionOn generalizing b with
  | pure _ => simp [modelRunAt]
  | query_bind i mx ih =>
      rcases i with u | (p | p) | q
      · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, TargetWireBridge.toQueryImpl, fitBridgeR]
        change modelRunAt MP W dW b (liftM ((unifSpec + (MPrimG ℓ Pt + W)).query (.inl u)) >>= fun v => simulateQ (fitBridgeR (MPrimG ℓ Pt) W n dW).toQueryImpl (mx v)) = _
        have hno : ¬ ∃ j, modelCls ℓ Pt ιW j (.inl u) = true ∧ b j = 0 := by rintro ⟨j, hj, _⟩; simp [modelCls] at hj
        rw [modelRunAt_query_bind, modelRunAt_query_bind]; rw [modelRunAt_query_bind] at hfit
        simp only [hno, ↓reduceIte, ModelPrimArgs.sim] at hfit ⊢; exact congrArg _ (funext fun v => ih v _ (hfit v))
      · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, TargetWireBridge.toQueryImpl, fitBridgeR]
        change modelRunAt MP W dW b (liftM ((unifSpec + (MPrimG ℓ Pt + W)).query (.inr (.inl (.inl p)))) >>= fun v => simulateQ (fitBridgeR (MPrimG ℓ Pt) W n dW).toQueryImpl (mx v)) = _
        rw [modelRunAt_query_bind, modelRunAt_query_bind]; rw [modelRunAt_query_bind] at hfit
        split_ifs with hblk <;> simp only [hblk, ↓reduceIte, ModelPrimArgs.sim] at hfit ⊢
        · exact ih _ b hfit
        · exact liftM_probComp_bind_eq_of_fit n (SignalPqxdh.primImpl MP.P p) _ _ (fun v hv => ih v _ hv) hfit
      · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, TargetWireBridge.toQueryImpl, fitBridgeR]
        change modelRunAt MP W dW b (liftM ((unifSpec + (MPrimG ℓ Pt + W)).query (.inr (.inl (.inr p)))) >>= fun v => simulateQ (fitBridgeR (MPrimG ℓ Pt) W n dW).toQueryImpl (mx v)) = _
        rw [modelRunAt_query_bind, modelRunAt_query_bind]; rw [modelRunAt_query_bind] at hfit
        split_ifs with hblk <;> simp only [hblk, ↓reduceIte, ModelPrimArgs.sim] at hfit ⊢
        · exact ih _ b hfit
        · exact liftM_probComp_bind_eq_of_fit n (MP.sp.impl p) _ _ (fun v hv => ih v _ hv) hfit
      · by_cases hlen : (BitCodec.encode q).length ≤ n
        · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, TargetWireBridge.toQueryImpl, fitBridgeR, hlen, ↓reduceIte]
          change modelRunAt MP W dW b (liftM ((unifSpec + (MPrimG ℓ Pt + W)).query (.inr (.inr q))) >>= fun v => simulateQ (fitBridgeR (MPrimG ℓ Pt) W n dW).toQueryImpl (mx v)) = _
          rw [modelRunAt_query_bind, modelRunAt_query_bind]; rw [modelRunAt_query_bind] at hfit
          split_ifs with hblk <;> simp only [hblk, ↓reduceIte, ModelPrimArgs.sim] at hfit ⊢
          · exact ih _ b hfit
          · exact congrArg _ (funext fun v => ih v _ (hfit.2 v))
        · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, TargetWireBridge.toQueryImpl, fitBridgeR, hlen, ↓reduceIte]
          change modelRunAt MP W dW b (pure (dW q) >>= fun u => simulateQ (fitBridgeR (MPrimG ℓ Pt) W n dW).toQueryImpl (mx u)) = _
          rw [pure_bind, modelRunAt_query_bind]; rw [modelRunAt_query_bind] at hfit
          split_ifs with hblk <;> simp only [hblk, ↓reduceIte, ModelPrimArgs.sim] at hfit
          · exact ih (dW q) b hfit
          · exact False.elim (hlen hfit.1)

theorem modelPrimRun_fitBridgeR_eq_of_fit {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ιW α : Type} (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    (dW : (t : ιW) → W t) (qW c n : ℕ) (K : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α)
    (hfit : AllGameQueriesFit n (MP.run W dW qW c K)) :
    MP.run W dW qW c (simulateQ (fitBridgeR (MPrimG ℓ Pt) W n dW).toQueryImpl K) = MP.run W dW qW c K := by
  rw [modelPrimArgs_run_eq_map_modelRunAt] at hfit ⊢
  rw [modelPrimArgs_run_eq_map_modelRunAt]
  rw [allGameQueriesFit_map_iff] at hfit
  exact congrArg (Prod.fst <$> ·) (modelRunAt_fitBridgeR_eq_of_fit MP W dW n ![qW, c] K hfit)

end KindQueryFit

end Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps
