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
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit

/-!
# Pure `redsHalted` Op, Cap, and Query-Fit Infrastructure (`HaltedCompCaps`)

Untrusted, proofs only. Proves non-HMAC and non-HKDF op invariants on `redsHalted` via a unified
boolean AST checker, `CoinSwap` query-fit invariance, and `KeyInd` query-fit on `kindRedHalted`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps

open scoped BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec natToBits AllGameQueriesFit)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction handlerImpl atomicSig atomicE2EOps e2eKeyIndTargetIface
  e2eSessionTargetIface)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes e2eTargetGameCodec)
open _root_.CryptoVerification.E2E.Costed (e2eSig e2eOps)
open _root_.CryptoVerification.E2E.RAM (BhG modelWireMin)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted haltedDrStepOps
  prefixSubprogramsHalted)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr renComp wk1Expr
  wk1Comp liftTy)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_iff)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampR reSampR2 compOps_reSampC)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (CoinSwap inlCoins coinSwap_eval_reSampR)

/-! ## 1. Unified boolean op-checker & non-HMAC / non-HKDF invariants on `redsHalted` -/

section OpInvariants

@[expose] def isNoHkdfAtomicOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inr (.inr (.inr (.inr .hkdfDerive96))) => false
  | _ => true

private def isNoHmacNoHkdfOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inr (.inr (.inl (.hmacSha256Op _))) => false
  | .inr (.inr (.inr (.inr .hkdfDerive96))) => false
  | _ => true

private def isNoHkdfRaw {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → Bool
  | .inr (.inr .hkdfDerive96) => false
  | _ => true

private def exprOpsB {S₀ : Sig} {O : Ops S₀} (f : O.Op → Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o e => f o && exprOpsB f e
  | _, _, .mulK _ e | _, _, .divK _ e | _, _, .modK _ e | _, _, .not e
  | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .some e | _, _, .len e | _, _, .tconst e => exprOpsB f e
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprOpsB f a && exprOpsB f b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => exprOpsB f a && exprOpsB f b && exprOpsB f c

private def compOpsB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (f : O.Op → Bool) : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpsB f e
  | _, _, .bind a b => compOpsB f a && compOpsB f b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
      exprOpsB f a && compOpsB f b && compOpsB f c
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      exprOpsB f e && compOpsB f b
  | _, _, .consumeFirstM _ l p mk => exprOpsB f l && compOpsB f p && exprOpsB f mk
  | _, _, .foldM _ l z f' => exprOpsB f l && exprOpsB f z && compOpsB f f'

private theorem exprOps_of_exprOpsB {S₀ : Sig} {O : Ops S₀} (f : O.Op → Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : exprOpsB f e = true) :
    ExprOps (fun o => f o = true) e := by
  induction e <;> simp_all only [ExprOps, exprOpsB, Bool.and_eq_true, and_self]

private theorem compOps_of_compOpsB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : O.Op → Bool) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
    (h : compOpsB f c = true) : CompOps (fun o => f o = true) c := by
  induction c <;> simp_all only [CompOps, compOpsB, Bool.and_eq_true, exprOps_of_exprOpsB, and_self]

private theorem exprOpsB_renExpr {S₀ : Sig} {O : Ops S₀} (f : O.Op → Bool)
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (r : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    exprOpsB f (renExpr r e) = exprOpsB f e := by
  induction e generalizing Γ₂ <;> simp only [renExpr, exprOpsB, *]

private theorem compOpsB_renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : O.Op → Bool) {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (r : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    compOpsB f (renComp r c) = compOpsB f c := by
  induction c generalizing Γ₂ <;> simp only [renComp, compOpsB, exprOpsB_renExpr, *]

private theorem exprOpsB_renameM {S₀ : Sig} {O : Ops S₀} (f : O.Op → Bool)
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (r : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    exprOpsB f (e.renameM r) = exprOpsB f e := by
  induction e generalizing Γ₂ <;> simp only [Expr.renameM, exprOpsB, *]

private theorem exprOpsB_mono {S₀ : Sig} {O : Ops S₀} {f g : O.Op → Bool}
    (hfg : ∀ o, f o = true → g o = true) {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
    (he : exprOpsB f e = true) : exprOpsB g e = true := by
  induction e <;> simp_all only [exprOpsB, Bool.and_eq_true, and_self]

private theorem compOpsB_mono {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {f g : O.Op → Bool} (hfg : ∀ o, f o = true → g o = true)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (hc : compOpsB f c = true) :
    compOpsB g c = true := by
  induction c <;> simp_all only [compOpsB, Bool.and_eq_true, exprOpsB_mono hfg, and_self]

section BoolLifts
variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem exprOpsB_liftE2EExpr_aux {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    exprOpsB isNonHmacE2EOp (E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) = true := by
  have hc : ∀ {Γ' t₁ t₂} (h : t₁ = t₂) (x : Expr (atomicE2EOps ℓ P C K decT encT) Γ' t₁),
      exprOpsB isNonHmacE2EOp (E2E.Dsl.HaltedPrefixSubprogsAux.castExpr h x) = exprOpsB isNonHmacE2EOp x :=
    fun h _ => by cases h; rfl
  induction e with
  | op o _ ih =>
    simp only [E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, hc, exprOpsB, ih, Bool.and_true]
    rcases o with o | cc | c; cases o <;> rfl; cases cc <;> rfl; cases c <;> rfl
  | _ => simp_all only [E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, exprOpsB, Bool.and_self]

private theorem compOpsB_liftSessionComp_aux {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t) :
    compOpsB isNonHmacE2EOp (E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt) c) = true := by
  have hcE : ∀ {Γ' t₁ t₂} (h : t₁ = t₂) (x : Expr (atomicE2EOps ℓ P C K decT encT) Γ' t₁),
      exprOpsB isNonHmacE2EOp (E2E.Dsl.HaltedPrefixSubprogsAux.castExpr h x) = exprOpsB isNonHmacE2EOp x :=
    fun h _ => by cases h; rfl
  have hcC : ∀ {Γ' t₁ t₂} (h : t₁ = t₂) (x : Comp (atomicE2EOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ Pt) Γ' t₁),
      compOpsB isNonHmacE2EOp (E2E.Dsl.HaltedPrefixSubprogsAux.castComp h x) = compOpsB isNonHmacE2EOp x :=
    fun h _ => by cases h; rfl
  induction c <;> simp_all only [E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp, compOpsB,
    exprOpsB_liftE2EExpr_aux, Bool.and_self]

private theorem exprOpsB_liftE2EExpr_start {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    exprOpsB isNoHmacNoHkdfOp (E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e) =
      exprOpsB isNoHkdfRaw e := by
  have hc : ∀ {Γ' t₁ t₂} (h : t₁ = t₂) (x : Expr (atomicE2EOps ℓ P C K decT encT) Γ' t₁),
      exprOpsB isNoHmacNoHkdfOp (E2E.Dsl.HaltedStartSessionSim.castExprTy h x) = exprOpsB isNoHmacNoHkdfOp x :=
    fun h _ => by cases h; rfl
  induction e with
  | op o _ ih =>
    simp only [E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, hc, exprOpsB, ih]
    rcases o with o | cc | c; cases o <;> rfl; cases cc <;> rfl; cases c <;> rfl
  | _ => simp_all only [E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, exprOpsB]

private theorem exprOpsB_liftE2EExpr_lifter {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    exprOpsB isNoHmacNoHkdfOp (E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e) =
      exprOpsB isNoHkdfRaw e := by
  have hc : ∀ {Γ' t₁ t₂} (h : t₁ = t₂) (x : Expr (atomicE2EOps ℓ P C K decT encT) Γ' t₁),
      exprOpsB isNoHmacNoHkdfOp (E2E.Dsl.HaltedDrSessionLifter.castExprTy h x) = exprOpsB isNoHmacNoHkdfOp x :=
    fun h _ => by cases h; rfl
  induction e with
  | op o _ ih =>
    simp only [E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, hc, exprOpsB, ih]
    rcases o with o | cc | c; cases o <;> rfl; cases cc <;> rfl; cases c <;> rfl
  | _ => simp_all only [E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, exprOpsB]

private theorem compOpsB_liftE2ECoinComp {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
      (E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) Γ t) :
    compOpsB isNoHmacNoHkdfOp (E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp (Pt := Pt) I hsmp c) =
      compOpsB isNoHkdfRaw c := by
  induction c with
  | query q _ => exact Empty.elim q
  | sample s e =>
    rcases I with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
    dsimp only at hsmp; subst hsmp
    rcases s with _ | _ | (_ | _) <;> exact exprOpsB_liftE2EExpr_lifter e
  | _ => simp_all only [E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp, compOpsB, exprOpsB_liftE2EExpr_lifter]

private theorem b_optBytes32LitE {Γ : List (Ty (e2eSig ℓ))} (o : Option Bytes) :
    exprOpsB isNoHkdfRaw (E2E.Dsl.DrSessionSimHooks.optBytes32LitE
      (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := Γ) o) = true := by
  cases o <;> rfl

private theorem b_drSend {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} (argE : Expr (e2eOps ℓ P C K decT encT) Γ _) :
    compOpsB isNoHkdfRaw (E2E.Dsl.DrSessionSimSend.drSendC (E2E.Dsl.SpqrSim.spqrDslHooks ℓ P C K decT encT) I argE) =
      exprOpsB isNoHkdfRaw argE := by
  have hS : ∀ {Γ'} (e : Expr (e2eOps ℓ P C K decT encT) Γ' _),
      compOpsB isNoHkdfRaw (E2E.Dsl.SpqrSimSend.spqrSendComp I e) = exprOpsB isNoHkdfRaw e := fun e => by
    unfold E2E.Dsl.SpqrSimSend.spqrSendComp; simp only [compOpsB]; cases exprOpsB isNoHkdfRaw e <;> rfl
  unfold E2E.Dsl.DrSessionSimSend.drSendC E2E.Dsl.SpqrSim.spqrDslHooks E2E.Dsl.DrSessionSimSend.drSendPostE E2E.Dsl.DrSessionSimHooks.sendAddrsE
  simp only [compOpsB, exprOpsB, E2E.Dsl.TablesHonest.e2eCryptoOp, isNoHkdfRaw, hS, b_optBytes32LitE,
    Bool.true_and, Bool.and_true]
  cases exprOpsB isNoHkdfRaw argE <;> rfl

private theorem b_drRecv {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} (argE : Expr (e2eOps ℓ P C K decT encT) Γ _) :
    compOpsB isNoHkdfRaw (E2E.Dsl.DrSessionSimRecv.drReceiveC (E2E.Dsl.SpqrSim.spqrDslHooks ℓ P C K decT encT) I argE) =
      exprOpsB isNoHkdfRaw argE := by
  have hR : ∀ {Γ'} (e : Expr (e2eOps ℓ P C K decT encT) Γ' _),
      compOpsB isNoHkdfRaw (E2E.Dsl.SpqrSimRecv.spqrRecvComp I e) = exprOpsB isNoHkdfRaw e := fun e => by
    unfold E2E.Dsl.SpqrSimRecv.spqrRecvComp; simp only [compOpsB]; cases exprOpsB isNoHkdfRaw e <;> rfl
  unfold E2E.Dsl.DrSessionSimRecv.drReceiveC E2E.Dsl.SpqrSim.spqrDslHooks E2E.Dsl.DrSessionSimRecv.drRecvFinishE E2E.Dsl.DrSessionSimHooks.expectedAddrsE
  simp only [compOpsB, exprOpsB, E2E.Dsl.TablesHonest.e2eCryptoOp, isNoHkdfRaw, hR, b_optBytes32LitE,
    Bool.true_and, Bool.and_true]
  cases exprOpsB isNoHkdfRaw argE <;> rfl

private theorem b_haltedStepLocalSmGenC (S : SignalPqxdh.Setup) {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface (atomicSig ℓ Pt) T) (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (E2E.Dsl.HaltedDrSessionSim.atomicSmQT ℓ Pt)) :
    compOpsB isNoHmacNoHkdfOp (E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC
      (S := S) (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp b qStart qInst qep σHE idxE sqE) =
      (exprOpsB isNoHmacNoHkdfOp σHE && (exprOpsB isNoHmacNoHkdfOp idxE && exprOpsB isNoHmacNoHkdfOp sqE)) := by
  have hCall : compOpsB isNoHkdfRaw (E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC (ℓ := ℓ) (Pt := Pt) P C K decT encT) = true := by
    unfold E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC
    simp only [compOpsB, exprOpsB, compOpsB_renComp, E2E.Dsl.HaltedDrSessionSimStepsAux.drSendInOracleCtx, b_drSend]; rfl
  have hTrC : ∀ q Δ qep', compOpsB isNoHkdfRaw (E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC (ℓ := ℓ) (Pt := Pt) P C K decT encT q Δ qep') = true := fun _ _ _ => by
    unfold E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC; simp only [compOpsB, wk1Comp, compOpsB_renComp, hCall, Bool.true_and]; rfl
  have hChC : ∀ q Δ qep', compOpsB isNoHkdfRaw (E2E.Dsl.HaltedDrSessionSimStepsAux.drChSendStageC (ℓ := ℓ) (Pt := Pt) P C K decT encT q Δ qep') = true := fun _ _ _ => by
    unfold E2E.Dsl.HaltedDrSessionSimStepsAux.drChSendStageC; simp only [compOpsB, wk1Comp, compOpsB_renComp, hCall, Bool.true_and]; rfl
  have hDlC : ∀ q, compOpsB isNoHkdfRaw (E2E.Dsl.HaltedDrSessionSimRecvSteps.dlCoreUnlifted ℓ (Pt := Pt) P C K decT encT q) = true := fun _ => by
    unfold E2E.Dsl.HaltedDrSessionSimRecvSteps.dlCoreUnlifted E2E.Dsl.DrSessionSim.drDlArmC; simp only [compOpsB, b_drRecv]; rfl
  have hIjC : ∀ q qep', compOpsB isNoHkdfRaw (E2E.Dsl.HaltedDrSessionSimRecvSteps.ijCoreUnlifted ℓ (Pt := Pt) P C K decT encT q qep') = true := fun _ _ => by
    unfold E2E.Dsl.HaltedDrSessionSimRecvSteps.ijCoreUnlifted E2E.Dsl.DrSessionSim.drIjArmC; simp only [compOpsB, b_drRecv]; rfl
  have hCrC : ∀ q, compOpsB isNoHkdfRaw (E2E.Dsl.HaltedDrSessionSimRecvSteps.crCoreUnlifted ℓ (Pt := Pt) P C K decT encT q) = true := fun _ => by
    unfold E2E.Dsl.HaltedDrSessionSimRecvSteps.crCoreUnlifted E2E.Dsl.DrSessionSim.drCrArmC; simp only [compOpsB]; rfl
  have hPrepE : ∀ nI nC nP, exprOpsB isNoHkdfRaw (E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) nI nC nP) = true := fun _ _ _ => rfl
  have hFinE : ∀ nI, exprOpsB isNoHkdfRaw (E2E.Dsl.HaltedDrSessionSimDispatch.finishLocalSmE2EE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) nI) = true := fun _ => rfl
  unfold E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC haltedDrStepOps E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps
    E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrArmC
    E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChArmC
    E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrRecvTailC E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrDlArmC
    E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrIjArmC E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrCrArmC
    E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedDlCore E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedIjCore
    E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedCrCore
  dsimp only
  unfold E2E.Dsl.HaltedDrSessionSimAux.appLiftE E2E.Dsl.HaltedDrSessionSimAux.appLiftC
  simp only [compOpsB, exprOpsB, wk1Expr, wk1Comp, exprOpsB_renExpr, compOpsB_renComp,
    exprOpsB_liftE2EExpr_lifter, compOpsB_liftE2ECoinComp, hTrC, hChC, hDlC, hIjC, hCrC,
    hPrepE, hFinE, Bool.and_true]
  have hSend : ∀ q {Δ}, compOpsB isNoHmacNoHkdfOp (E2E.Dsl.HaltedDrSessionSimSteps.finishHaltedSendBodyC
      (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I₀ q (Δctx := Δ)) = true := fun _ => rfl
  simp only [hSend, Bool.and_true]
  cases exprOpsB isNoHmacNoHkdfOp σHE <;> cases exprOpsB isNoHmacNoHkdfOp idxE <;>
    cases exprOpsB isNoHmacNoHkdfOp sqE <;> rfl

private theorem redsHalted_kindRed_noHmacNoHkdf (S : SignalPqxdh.Setup) (qep : ℕ)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ) :
    RedOps (fun o => isNoHmacNoHkdfOp o = true)
      (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed := by
  refine ⟨compOps_of_compOpsB _ _ rfl, compOps_of_compOpsB _ _ ?_, compOps_of_compOpsB _ _ ?_⟩
  · unfold redsHalted E2E.Dsl.KindRedHalted.kindRedHalted E2E.Dsl.KindRedHalted.kindHandleHalted
      E2E.Dsl.KindRedHalted.kindStartStepHaltedC E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped
      E2E.Dsl.HaltedStartSessionSim.kiQueryOkClampedE E2E.Dsl.HaltedStartSessionSim.kiQueryOkE
      E2E.Dsl.HaltedStartSessionSim.mirrorClampedE E2E.Dsl.HaltedStartSessionSim.prepStartSpkClampedE
      E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedC E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedE
      E2E.Dsl.HaltedStartSessionSim.wk1E E2E.Dsl.HaltedStartSessionSim.liftLet1E
    simp only [compOpsB, exprOpsB, exprOpsB_renameM, exprOpsB_liftE2EExpr_start,
      b_haltedStepLocalSmGenC, Bool.true_and, Bool.and_true]; rfl
  · unfold redsHalted E2E.Dsl.KindRedHalted.kindRedHalted E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped
      E2E.Dsl.HaltedStartSessionSim.finishKindClampedE E2E.Dsl.HaltedStartSessionSim.finishKindE E2E.Dsl.HaltedStartSessionSim.liftLet1E
    simp only [compOpsB, exprOpsB, exprOpsB_renameM, exprOpsB_liftE2EExpr_start]; rfl

end BoolLifts

theorem redsHalted_kindRed_nonHmac {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ) :
    RedOps (fun o => isNonHmacE2EOp o = true)
      (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed := by
  have hm : ∀ o, isNoHmacNoHkdfOp (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) o = true →
      isNonHmacE2EOp o = true := fun o h => by
    rcases o with _ | _ | c | _ | _ <;> first | rfl | (cases c <;> first | rfl | cases h)
  obtain ⟨h1, h2, h3⟩ := redsHalted_kindRed_noHmacNoHkdf (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) S qep b qStart qDR qInst
  exact ⟨CompOps.mono hm _ h1, CompOps.mono hm _ h2, CompOps.mono hm _ h3⟩

theorem redsHalted_kindRed_noHkdf {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ) :
    RedOps (fun o => isNoHkdfAtomicOp o = true)
      (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed := by
  have hm : ∀ o, isNoHmacNoHkdfOp (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) o = true →
      isNoHkdfAtomicOp o = true := fun o h => by
    rcases o with _ | _ | _ | _ | c <;> first | rfl | (cases c <;> first | rfl | cases h)
  obtain ⟨h1, h2, h3⟩ := redsHalted_kindRed_noHmacNoHkdf (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) S qep b qStart qDR qInst
  exact ⟨CompOps.mono hm _ h1, CompOps.mono hm _ h2, CompOps.mono hm _ h3⟩

theorem redsHalted_prefixRed_nonHmac {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst k : ℕ) :
    Red2Ops (fun o => isNonHmacE2EOp o = true)
      ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k) := by
  have hm : ∀ o, isNoHmacNoHkdfOp (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) o = true →
      isNonHmacE2EOp o = true := fun o h => by
    rcases o with _ | _ | c | _ | _ <;> first | rfl | (cases c <;> first | rfl | cases h)
  have hSmVar : ∀ (b_on : SignalPqxdh.QueryBudget), compOpsB isNonHmacE2EOp
      (E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC (S := S) (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
        (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep
        (Γ := [Ty.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
          .prod (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))
            (.list (E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt)), (e2eTargetGameCodec S ℓ Pt).Q])
        .v1 (.fst .v0) (.snd .v0)) = true := fun b_on =>
    compOpsB_mono hm _ (by rw [b_haltedStepLocalSmGenC]; rfl)
  have hL1E : ∀ {a c : Ty (e2eSig ℓ)} {Γ} (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) a))
      (body : Expr (e2eOps ℓ P C K decT encT) [a] c),
      exprOpsB isNonHmacE2EOp (E2E.Dsl.HaltedPrefixSubprogsAux.lift1Expr argE body) = exprOpsB isNonHmacE2EOp argE := fun _ _ => by
    simp only [E2E.Dsl.HaltedPrefixSubprogsAux.lift1Expr, wk1Expr, exprOpsB, exprOpsB_renExpr, exprOpsB_liftE2EExpr_aux, Bool.and_true]
  have hL1C : ∀ {a c : Ty (e2eSig ℓ)} {Γ} (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) a))
      (body : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) [a] c),
      compOpsB isNonHmacE2EOp (E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp argE body) = exprOpsB isNonHmacE2EOp argE := fun _ _ => by
    simp only [E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, wk1Comp, compOpsB, compOpsB_renComp, compOpsB_liftSessionComp_aux, Bool.and_true]
  refine ⟨compOps_of_compOpsB _ _ rfl, compOps_of_compOpsB _ _ ?_, compOps_of_compOpsB _ _ rfl,
    compOps_of_compOpsB _ _ ?_, compOps_of_compOpsB _ _ ?_, compOps_of_compOpsB _ _ ?_⟩
  · unfold redsHalted E2E.Dsl.PrefixRedHalted.prefixRedHalted E2E.Dsl.PrefixRedHalted.prefixHandlePreHalted
      E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC prefixSubprogramsHalted E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC
      E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedC E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedC
    simp only [compOpsB, exprOpsB, hL1C, hSmVar, Bool.true_and, Bool.and_true]; rfl
  · unfold redsHalted E2E.Dsl.PrefixRedHalted.prefixRedHalted prefixSubprogramsHalted E2E.Dsl.HaltedPrefixSubprogs.drvSetBitHaltedE
    simp only [compOpsB, exprOpsB, hL1E]; rfl
  · unfold redsHalted E2E.Dsl.PrefixRedHalted.prefixRedHalted E2E.Dsl.PrefixRedHalted.prefixHandlePostHalted
      E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC prefixSubprogramsHalted E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC
      E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedC E2E.Dsl.HaltedPrefixSubprogs.extSmStepHaltedC
    simp only [compOpsB, exprOpsB, hL1C, hSmVar, Bool.true_and, Bool.and_true]; rfl
  · unfold redsHalted E2E.Dsl.PrefixRedHalted.prefixRedHalted prefixSubprogramsHalted E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC
    simp only [exprOpsB, hL1C]; rfl

theorem redOps_reSampR {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    {Pred : O.Op → Prop} (f : SampFn I) (R : CostedReduction O I G Cd rIn aIn aOut out) (hR : RedOps Pred R) :
    RedOps Pred (reSampR f R) :=
  ⟨(compOps_reSampC f Pred R.init).2 hR.1, (compOps_reSampC f Pred R.handle).2 hR.2.1,
    (compOps_reSampC f Pred R.finish).2 hR.2.2⟩

theorem redsHalted_reSampR2_prefixRed_nonHmac {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst k : ℕ) (f : SampFn (e2eSessionTargetIface ℓ Pt)) :
    Red2Ops (fun o => isNonHmacE2EOp o = true)
      (reSampR2 f ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k)) := by
  have h := redsHalted_prefixRed_nonHmac (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst k
  exact ⟨(compOps_reSampC f _ _).2 h.1, (compOps_reSampC f _ _).2 h.2.1,
    (compOps_reSampC f _ _).2 h.2.2.1, (compOps_reSampC f _ _).2 h.2.2.2.1,
    (compOps_reSampC f _ _).2 h.2.2.2.2.1, (compOps_reSampC f _ _).2 h.2.2.2.2.2⟩

end OpInvariants

/-! ## 2. `CoinSwap` query-fit invariance and `KeyInd` query-fit on `kindRedHalted` -/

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
    · exact ⟨by have hl : (false :: false :: BitCodec.encode kq).length ≤ n := h.1; simp only [List.length_cons] at hl; omega,
        fun v => ih v (h.2 v)⟩
    · exact ⟨trivial, fun v => ih v (h.2 v)⟩
    · exact ⟨trivial, fun v => ih v (h.2 v)⟩

private theorem allGameQueriesFit_inlCoins_bind_iff {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {α β : Type} (n : ℕ) (p : ProbComp β) (k : β → OracleComp (unifSpec + W) α) :
    AllGameQueriesFit n (simulateQ (inlCoins (W := W)) p >>= k) ↔ ∀ x ∈ support p, AllGameQueriesFit n (k x) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp only [simulateQ_pure, pure_bind, mem_support_pure_iff, forall_eq]
  | query_bind m mx ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, inlCoins, bind_assoc, mem_support_bind_iff, mem_support_query, true_and]
    change (∀ u : Fin (m + 1), AllGameQueriesFit n (simulateQ (inlCoins (W := W)) (mx u) >>= k)) ↔
      ∀ x, (∃ u : Fin (m + 1), x ∈ support (mx u)) → AllGameQueriesFit n (k x)
    simp only [ih]; exact ⟨fun h x ⟨u, hx⟩ => h u x hx, fun h u x hx => h x ⟨u, hx⟩⟩

private theorem coinSwap_allGameQueriesFit_iff {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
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

private theorem allGameQueriesFit_bind {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {α β : Type} {oa : OracleComp (unifSpec + W) α} {k : α → OracleComp (unifSpec + W) β} {n : ℕ}
    (hoa : AllGameQueriesFit n oa) (hk : ∀ x, AllGameQueriesFit n (k x)) : AllGameQueriesFit n (oa >>= k) := by
  induction oa using OracleComp.inductionOn with
  | pure x => rw [pure_bind]; exact hk x
  | query_bind q _ ih =>
      rw [bind_assoc]; rcases q with _ | _
      · exact fun v => ih v (hoa v)
      · exact ⟨hoa.1, fun v => ih v (hoa.2 v)⟩

private theorem allGameQueriesFit_of_qb0 {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {α : Type} (n : ℕ) {oa : OracleComp (unifSpec + W) α}
    (h0 : oa.IsQueryBoundP (fun q => q.isRight = true) 0) : AllGameQueriesFit n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rw [isQueryBoundP_query_bind_iff] at h0; rcases q with _ | _
      · exact fun v => ih v (by simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at h0; exact h0.2 v)
      · exact False.elim (h0.1.elim (fun h => h rfl) (by omega))

private theorem comp_allGameQueriesFit_of_q0 {S₀ : Sig} {O : Ops S₀} {ιW : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] {I : Iface S₀ (unifSpec + W)}
    (hfwd : ∀ m, (I.fwdU m).IsQueryBoundP (fun q => q.isRight = true) 0)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (hc : c.queries (fun _ => 1) (fun _ => 0) = 0) (n : ℕ) (ρ : Env Γ) :
    AllGameQueriesFit n (c.eval ρ) :=
  allGameQueriesFit_of_qb0 n
    ((Comp.queryBound_eval (fun q => q.isRight = true) (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hfwd c ρ).mono (by omega))

private theorem encode_nat_len (v : ℕ) : (BitCodec.encode v).length = 2 * (natToBits v).length + 2 := by
  have hf : ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  change (((natToBits v).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, hf]; rfl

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

private theorem kindRedHalted_allKeyIndQueriesFit_of_kiFit {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (subs : E2E.Dsl.KindRedHalted.HaltedKindSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qep n : ℕ) (hS : SignalPqxdh.SetupFits32 S) (hn : modelWireMin ≤ n)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) (hKi : AllBhKiQueriesFit S ℓ n B_A) :
    AllGameQueriesFit n ((E2E.Dsl.KindRedHalted.kindRedHalted subs b qStart qDR qep).eval (fun _ => B_A) ()) := by
  let R := E2E.Dsl.KindRedHalted.kindRedHalted subs b qStart qDR qep
  have hfwd : ∀ m, ((e2eKeyIndTargetIface S ℓ Pt).fwdU m).IsQueryBoundP (fun q => q.isRight = true) 0 := fun m => by
    dsimp only [e2eKeyIndTargetIface]
    exact (isQueryBoundP_query_iff (spec := unifSpec + SignalPqxdh.keyIndSpec S)
      (p := fun q => q.isRight = true) (.inl m) 0).2 (fun h => absurd h Bool.false_ne_true)
  have hInit0 : AllGameQueriesFit n (R.init.eval (.cons () .nil)) :=
    comp_allGameQueriesFit_of_q0 hfwd R.init (by dsimp only [R, E2E.Dsl.KindRedHalted.kindRedHalted, Comp.queries]; exact subs.initKindC_queries _) n (.cons () .nil)
  dsimp only [CostedReduction.eval]
  refine allGameQueriesFit_bind hInit0 fun ⟨_, s0⟩ => ?_
  have hStep : ∀ (t : (BhG S ℓ).Domain), (∀ kq, t = .inl (.inl kq) → (BitCodec.encode kq).length ≤ n) →
      ∀ (s : (E2E.Dsl.KindRedHalted.drvKindHaltedTy subs).denote),
        AllGameQueriesFit n ((E2E.Dsl.KindRedHalted.kindHandleHalted subs b qStart qDR qep).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) := by
    intro t htKi s; rcases t with (kq | ctl) | ⟨i, sq⟩
    · rw [E2E.Dsl.KindRedHalted.kindHandleHalted_eval_ki]; dsimp only; split_ifs
      · refine allGameQueriesFit_bind ?_ fun _ => trivial
        change AllGameQueriesFit n ((_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := Pt)) <$>
          liftM (OracleSpec.query (spec := unifSpec + SignalPqxdh.keyIndSpec S) (.inr (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) (_root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)))))
        rw [E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc, map_eq_bind_pure_comp]
        exact ⟨htKi kq rfl, fun _ => trivial⟩
      · exact trivial
    · rcases ctl with ⟨sid⟩
      rw [E2E.Dsl.KindRedHalted.kindHandleHalted_eval_ctl]; dsimp only
      refine allGameQueriesFit_bind ?_ fun _ => trivial
      let Γ_ctl : List (Ty (atomicSig ℓ Pt)) := [_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S,
        .sum (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S),
        E2E.Dsl.KindRedHalted.drvKindHaltedTy subs, (e2eTargetGameCodec S ℓ Pt).Q]
      let ρ_ctl : Env Γ_ctl := .cons (_root_.ReductionDsl.sidV sid) (.cons (.inr (_root_.ReductionDsl.sidV sid)) (.cons s (.cons (.inl (.inr (_root_.ReductionDsl.sidV sid))) .nil)))
      let Γ1 := Ty.prod (E2E.Dsl.KindRedHalted.drvKindHaltedTy subs) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ctl
      let ρ1 : Env Γ1 := .cons ((Expr.pair (O := atomicE2EOps ℓ P C K decT encT) .v2 .v0).eval ρ_ctl) ρ_ctl
      dsimp only [E2E.Dsl.KindRedHalted.kindStartStepHaltedC, Comp.eval]; rw [pure_bind]
      change AllGameQueriesFit n (Comp.eval (O := atomicE2EOps ℓ P C K decT encT) (I := e2eKeyIndTargetIface S ℓ Pt)
        (.caseOpt (subs.prepStartSpkE b qStart (.fst (.fst .v0)) (.snd .v0)) (.ret (.pair .none (.fst .v0)))
          (.bind (.query _root_.ReductionDsl.E2EKeyIndTag.keyInd (E2E.Dsl.KindRedHalted.mkAtomicTestSessionE (.snd .v1)))
            (.ite (E2E.Dsl.KindRedHalted.krIsDrKeyRespAtomicE .v0)
              (.bind (.query _root_.ReductionDsl.E2EKeyIndTag.keyInd (E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE .v1))
                (.bind (.sample (_root_.ReductionDsl.UniformSamplerTag.base _root_.ReductionDsl.AtomicBaseUnif.bv256) .unit)
                  (subs.finishStartSpkHaltedC b qStart (.some (subs.drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)))
              (.ret (.pair .none (.fst .v2)))))) ρ1)
      dsimp only [Comp.eval]
      cases (subs.prepStartSpkE b qStart (.fst (.fst .v0)) (.snd .v0)).eval ρ1 with
      | none => exact trivial
      | some uj =>
          let Γ2 := Ty.prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: Γ1
          let ρ2 : Env Γ2 := .cons uj ρ1
          refine allGameQueriesFit_bind ?_ fun kr1V => ?_
          · change AllGameQueriesFit n ((_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := Pt)) <$> liftM (OracleSpec.query (spec := unifSpec + SignalPqxdh.keyIndSpec S)
              (.inr (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) ((E2E.Dsl.KindRedHalted.mkAtomicTestSessionE (O := atomicE2EOps ℓ P C K decT encT) (Γ := Γ2) (.snd .v1)).eval ρ2)))))
            rw [E2E.Dsl.KindRedHalted.eval_mkAtomicTestSessionE, E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc, map_eq_bind_pure_comp]
            have hTest : ∀ (sid' : SignalPqxdh.SessionId S),
                (BitCodec.encode (SignalPqxdh.KeyIndQuery.testSession sid')).length ≤ n := fun sid' => by
              have := encode_sessionId_le hS sid'; have := encode_nat_lt16_le_10 (v := 8) (by omega)
              have : 218 ≤ modelWireMin := by decide
              change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode sid').length ≤ n; rw [List.length_append]; omega
            exact ⟨hTest _, fun _ => trivial⟩
          · let Γ3 := _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ2; let ρ3 : Env Γ3 := .cons kr1V ρ2
            split_ifs
            · refine allGameQueriesFit_bind ?_ fun kr2V => ?_
              · change AllGameQueriesFit n ((_root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := Pt)) <$> liftM (OracleSpec.query (spec := unifSpec + SignalPqxdh.keyIndSpec S)
                  (.inr (_root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) ((E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE (O := atomicE2EOps ℓ P C K decT encT) (Γ := Γ3) .v1).eval ρ3)))))
                rw [E2E.Dsl.KindRedHalted.eval_mkAtomicRevealSpkSkE, E2E.Dsl.KindRedHalted.keyIndQdec_keyIndQenc, map_eq_bind_pure_comp]
                have hRev : ∀ (u' : Fin S.N_id) (j' : Fin S.N_recv),
                    (BitCodec.encode (SignalPqxdh.KeyIndQuery.revealSpkSk u' j')).length ≤ n := fun u' j' => by
                  have := encode_fin_le_66 hS.1 u'; have := encode_fin_le_66 hS.2.1 j'
                  have := encode_nat_lt16_le_10 (v := 13) (by omega); have : 142 ≤ modelWireMin := by decide
                  change (BitCodec.encode (13 : ℕ) ++ BitCodec.encode u' ++ BitCodec.encode j').length ≤ n
                  simp only [List.length_append]; omega
                exact ⟨hRev _ _, fun _ => trivial⟩
              · let Γ4 := _root_.ReductionDsl.keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ3; let ρ4 : Env Γ4 := .cons kr2V ρ3
                refine allGameQueriesFit_bind (comp_allGameQueriesFit_of_q0 (O := atomicE2EOps ℓ P C K decT encT) hfwd
                  (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) (Γ := Γ4) (_root_.ReductionDsl.UniformSamplerTag.base _root_.ReductionDsl.AtomicBaseUnif.bv256) .unit) rfl n ρ4) fun ac =>
                  comp_allGameQueriesFit_of_q0 hfwd _ (subs.finishStartSpkHaltedC_queries b qStart (Γ := _ :: Γ4)
                    (.some (subs.drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0 (fun _ => 1)) n (.cons ac ρ4)
            · exact trivial
    · rw [E2E.Dsl.KindRedHalted.kindHandleHalted_eval_sm]; dsimp only
      exact allGameQueriesFit_bind (comp_allGameQueriesFit_of_q0 hfwd _ (subs.haltedStepLocalSmC_queries b qStart qDR qep _ _ _ (fun _ => 1)) n _) fun _ => trivial
  have hLoop : ∀ {α : Type} (oa : OracleComp (unifSpec + BhG S ℓ) α), AllBhKiQueriesFit S ℓ n oa → ∀ (s : R.σ.denote),
      AllGameQueriesFit n ((simulateQ R.impl oa).run s) := by
    intro α oa hoa s; induction oa using OracleComp.inductionOn generalizing s with
    | pure _ => exact trivial
    | query_bind q mx ih =>
        rw [run_simulateQ_stateT_query_bind]; rcases q with u | t
        · dsimp only [CostedReduction.impl, handlerImpl]; rw [StateT.run_lift, bind_assoc]; simp only [pure_bind]
          exact allGameQueriesFit_bind (allGameQueriesFit_of_qb0 n (hfwd u)) fun v => ih v (hoa v) s
        · change AllGameQueriesFit n (((E2E.Dsl.KindRedHalted.kindHandleHalted subs b qStart qDR qep).eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) >>=
            fun p => pure ((e2eTargetGameCodec S ℓ Pt).rdec t p.1, p.2)) >>= fun p => (simulateQ R.impl (mx p.1)).run p.2)
          rw [bind_assoc]
          exact allGameQueriesFit_bind (hStep t (fun kq h => by subst h; exact hoa.1) s) fun ⟨_, s'⟩ => by rw [pure_bind]; exact ih _ (hoa.2 _) s'
  exact allGameQueriesFit_bind (hLoop B_A hKi s0) fun ⟨bOut, sOut⟩ => comp_allGameQueriesFit_of_q0 hfwd R.finish rfl n (.cons sOut (.cons bOut .nil))

theorem redsHalted_reSampR_kindRed_allKeyIndQueriesFit_of_kiFit {Pt : Type}
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst n : ℕ)
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt)) (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (hS : SignalPqxdh.SetupFits32 S) (hn : modelWireMin ≤ n) (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) (hKi : AllBhKiQueriesFit S ℓ n B_A) :
    AllGameQueriesFit n ((reSampR f (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed).eval (fun _ => B_A) ()) :=
  (coinSwap_allGameQueriesFit_iff
    (coinSwap_eval_reSampR (W := SignalPqxdh.keyIndSpec S) f rfl hf
      (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed (fun _ => B_A) ()) n).2
    (kindRedHalted_allKeyIndQueriesFit_of_kiFit _ _ qStart qInst qep n hS hn B_A hKi)

end KindQueryFit

end Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps
