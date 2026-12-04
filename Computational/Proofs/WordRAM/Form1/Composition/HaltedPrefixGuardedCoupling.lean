/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Guarded 2-Stage Prefix Reduction Syntactic & Semantic Coupling (`HaltedPrefixGuardedCoupling`, #67)

Untrusted, proofs only (`Computational/Proofs/`). Commutes the 32-byte bundle guard across
`liftPureRed2`, `withCodec2Sat`, and `reSampR2` and discharges it via `DrvBaseKeysInv`, split
verbatim from `HaltedPrefixGuardedSim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling

section DrvPart

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Ty Var atomicE2EOps atomicSig bundleV
  e2eSessionTargetIface keyIndQT keyIndQenc sidT smQT)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhBaseMirrorE bhE2EMirrorE drvBase drvConsumedOpks
  drvCorrPrins drvRevSpks e2eDrvStateTy kqAsAcceptOPK? kqAsCorruptIK? kqAsGenOPK? kqAsGenSPK?
  kqAsInitPrin? kqAsRevealSpkSk? kqInitSend? krAsAcceptFreshResp? krAsBundleResp? krAsCorrResp?
  krAsDrKeyResp? krAsHdrResp? krAsInitPrinResp? krAsPkResp? krAsSpkSkResp? mbBundles mbOpks
  mbPrins mbSends optZipE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps atomicSmQT
  haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (finishLocalSmE2EE finishLocalSmInTy
  prepLocalSmE2EE prepLocalSmInTy prepLocalSmOutTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvSetBitHaltedE drvTy extSmStepHaltedC
  kiStepBodyClampedC kiStepHaltedClampedC localStartBodyClampedC localStartHaltedClampedC
  promoteSlotKHaltedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp_eval lift1Expr_eval)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE drvSetStE)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG pqxdhRevealSpkStepC pqxdhRevealSpkStepG pqxdhTestStepC pqxdhTestStepG)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (initiateNoOpkBFuel initiateOpkBFuel)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV caseOptV e2eKeyIndStateTy eCaseOpt eLet
  env_get_succ env_get_zero eval_v_cons eval_v_refl ext_refl_wk ext_step_wk letV rNoneE rsE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedTy
  prefixHandlePostHalted prefixHandlePostHalted_eval_ctl prefixHandlePostHalted_eval_ki
  prefixHandlePostHalted_eval_sm prefixHandlePreHalted prefixHandlePreHalted_eval_ctl
  prefixHandlePreHalted_eval_ki prefixHandlePreHalted_eval_sm prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (extSmStepC finishStartSpkC promoteSlotKC
  promoteSlotKE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvInsts drvSetInstMetaE drvSetInstsAndMetaE
  drvSetInstsAndPausedE drvSt finishStartSpkGenE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVal)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval Iface.addRest)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi (BaseKeysInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi.Internal (initiateCFuel_eval_bad
  liftVal_unliftVal pqxdh1KeyRealStepClampedC_pres_baseKeys revealSpkBFuel_pres_baseKeys
  testBFuel_pres_baseKeys unliftVal unliftVal_liftVal unliftVal_prod_fst unliftVal_prod_snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal (of_caseOpt_eval_eq
  of_ite_eq of_ite_eval_eq of_mem_support_bind_eval of_mem_support_caseOpt_eval of_mem_support_ite
  of_mem_support_ite_eval of_mem_support_ret_bind_eval of_mem_support_ret_eval)

section GuardedQueryBoundsAndSim

private theorem unliftVal_drvSt_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    (d : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote) :
    (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1 =
      unliftVal (Pt := Pt) (t := e2eKeyIndStateTy ℓ S) d.2.2.2.2.2.1 := by
  rw [unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd,
    unliftVal_prod_snd, unliftVal_prod_fst]

private theorem bhE2EMirrorE_drvSt_eq {S : Setup} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env Γ) :
    ((bhE2EMirrorE σE kqE krE).eval ρ).2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 := by
  unfold bhE2EMirrorE eLet v
  rfl

private theorem drvSetStE_drvSt_eq {S : Setup} {ℓ : ℕ} {O : Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} (σE : Expr O Γ (e2eDrvStateTy S ℓ))
    (stE : Expr O Γ (e2eKeyIndStateTy ℓ S)) (ρ : Env Γ) :
    ((drvSetStE σE stE).eval ρ).2.2.2.2.2.1 = stE.eval ρ := by
  unfold drvSetStE
  rfl

private theorem optZipE_eval_none_right {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {α β : Ty (e2eSig ℓ)} (a : Expr O Γ (.opt α)) (b : Expr O Γ (.opt β)) (ρ : Env Γ)
    (hb : b.eval ρ = none) :
    (Computational.Proofs.E2E.Dsl.E2EStateRepr.optZipE a b).eval ρ = none := by
  rw [Computational.Proofs.E2E.Dsl.E2EStateRepr.eval_optZipE, hb]
  cases a.eval ρ <;> rfl

set_option linter.unusedSimpArgs false in
private theorem bhE2EMirrorE_rNone_drvSetSt_self {S : Setup} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env Γ)
    (hst : stE.eval ρ = (σE.eval ρ).2.2.2.2.2.1)
    (hkr : krE.eval ρ = .inl ()) :
    (bhE2EMirrorE (drvSetStE σE stE) kqE krE).eval ρ = σE.eval ρ := by
  have hSetSelf : (drvSetStE σE stE).eval ρ = σE.eval ρ := by
    dsimp only [drvSetStE, Expr.eval, Env.get]
    rw [hst]
    rcases σE.eval ρ with ⟨mb, cp, rs, insts, imeta, kist, bbit, pbit⟩
    rfl
  let Δ := (e2eDrvStateTy S ℓ).prod ((CryptoVerification.E2E.Costed.keyIndQT S).prod
    CryptoVerification.E2E.Costed.keyIndRT) :: Γ
  let ρ1 : Env Δ := .cons (σE.eval ρ, (kqE.eval ρ, Sum.inl ())) ρ
  let Δb := (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy S ℓ).prod
    ((CryptoVerification.E2E.Costed.keyIndQT S).prod CryptoVerification.E2E.Costed.keyIndRT) :: Δ
  let ρb : Env Δb := .cons ((σE.eval ρ).1, (kqE.eval ρ, Sum.inl ())) ρ1
  let zΔ : Expr (e2eOps ℓ P C K decT encT) Δ _ := v (.zero : Var Δ _)
  let zΔb : Expr (e2eOps ℓ P C K decT encT) Δb _ := v (.zero : Var Δb _)
  have h1 : (optZipE (kqAsInitPrin? (Pt := Pt) (.fst (.snd zΔb)))
      (krAsInitPrinResp? (Pt := Pt) (.snd (.snd zΔb)))).eval ρb = none :=
    optZipE_eval_none_right _ _ ρb rfl
  have h2 : (optZipE (kqAsGenSPK? (Pt := Pt) (.fst (.snd zΔb)))
      (krAsBundleResp? (Pt := Pt) (.snd (.snd zΔb)))).eval ρb = none :=
    optZipE_eval_none_right _ _ ρb rfl
  have h3 : (optZipE (kqAsGenOPK? (Pt := Pt) (.fst (.snd zΔb)))
      (krAsPkResp? (Pt := Pt) (.snd (.snd zΔb)))).eval ρb = none :=
    optZipE_eval_none_right _ _ ρb rfl
  have h4 : (optZipE (kqInitSend? (Pt := Pt) (.fst (.snd zΔb)))
      (krAsHdrResp? (Pt := Pt) (.snd (.snd zΔb)))).eval ρb = none :=
    optZipE_eval_none_right _ _ ρb rfl
  have h5 : (optZipE (kqAsCorruptIK? (Pt := Pt) (.fst (.snd zΔ)))
      (krAsCorrResp? (Pt := Pt) (.snd (.snd zΔ)))).eval ρ1 = none :=
    optZipE_eval_none_right _ _ ρ1 rfl
  have h6 : (optZipE (kqAsRevealSpkSk? (Pt := Pt) (.fst (.snd zΔ)))
      (krAsSpkSkResp? (Pt := Pt) (.snd (.snd zΔ)))).eval ρ1 = none :=
    optZipE_eval_none_right _ _ ρ1 rfl
  dsimp only [bhE2EMirrorE, bhBaseMirrorE, eLet, Expr.eval]
  rw [hSetSelf, hkr]
  have hBaseEq : ((drvBase zΔ.fst).eval ρ1,
      (zΔ.eval ρ1).2.1, (zΔ.eval ρ1).2.2) =
      ((σE.eval ρ).1, (kqE.eval ρ, Sum.inl ())) := rfl
  dsimp only [eCaseOpt, Expr.eval]
  rw [show Env.cons ((drvBase zΔ.fst).eval ρ1,
        (zΔ.eval ρ1).2.1, (zΔ.eval ρ1).2.2) ρ1 = ρb from
      congrArg (fun z => Env.cons z ρ1) hBaseEq,
    h1, h2, h3, h4, h5, h6]
  cases (kqAsAcceptOPK? (Pt := Pt) (.fst (.snd zΔ))).eval ρ1 with
  | none =>
    simp only [mbPrins, mbBundles, mbOpks, mbSends, drvCorrPrins, drvRevSpks, drvConsumedOpks, v,
      ext_refl_wk, ext_step_wk, Expr.eval, Env.get, env_get_zero, env_get_succ, ρb, ρ1]
  | some ujoh =>
    simp only [mbPrins, mbBundles, mbOpks, mbSends, drvCorrPrins, drvRevSpks, drvConsumedOpks,
      krAsAcceptFreshResp?, krAsDrKeyResp?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR1,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR2,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR3,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR4,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR5,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR6,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR7,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.krR8,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.sumRight?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumLeft?,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.optSumRight?,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
      eCaseOpt, v, ext_refl_wk, ext_step_wk, Expr.eval, Env.get, env_get_zero, env_get_succ,
      Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      ρb, ρ1]

set_option linter.unusedSimpArgs false in
private theorem finishStartSpkGenE_drvSt_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nInst nPrins nBundles nOpks nSends : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (bModeE : Expr (e2eOps ℓ P C K decT encT) Γ (.opt .bool))
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod (CryptoVerification.E2E.Costed.sidT S)
        (.prod CryptoVerification.E2E.Costed.keyIndRT
          (.prod CryptoVerification.E2E.Costed.keyIndRT CryptoVerification.E2E.Costed.BV256))))
    (ρ : Env Γ) :
    ((finishStartSpkGenE nInst nPrins nBundles nOpks nSends bModeE σE argsE).eval ρ).2.2.2.2.2.2.1 =
      (σE.eval ρ).2.2.2.2.2.1 := by
  unfold finishStartSpkGenE eLet eCaseOpt v
  simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero, env_get_succ]
  split
  · rfl
  · split
    · rfl
    · unfold drvSetInstsAndMetaE eLet v
      simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get]

private theorem drvSetInstsAndPausedE_drvSt_eq {S : Setup} {ℓ : ℕ}
    {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr O Γ (e2eDrvStateTy S ℓ))
    (instsE : Expr O Γ (.list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ)))
    (pE : Expr O Γ .bool) (ρ : Env Γ) :
    ((drvSetInstsAndPausedE σE instsE pE).eval ρ).2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 := by
  unfold drvSetInstsAndPausedE eLet v
  rfl

set_option linter.unusedSimpArgs false in
private theorem promoteSlotKE_drvSt_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nInst : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kE : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (idxOptE : Expr (e2eOps ℓ P C K decT encT) Γ (.opt .nat))
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (ρ : Env Γ) :
    Sum.elim (fun p => p.2.2.2.2.2.2.1) (fun p => p.2.2.2.2.2.2.2.1)
      ((promoteSlotKE nInst kE idxOptE σE).eval ρ) = (σE.eval ρ).2.2.2.2.2.1 := by
  unfold promoteSlotKE eLet eCaseOpt v
  simp only [ext_refl_wk, ext_step_wk, drvInsts, Expr.eval, Env.get, env_get_zero, env_get_succ]
  split_ifs with hlt
  · split <;>
      simp only [Sum.elim, drvSetInstsAndPausedE_drvSt_eq, Expr.eval, Env.get, env_get_zero,
        env_get_succ]
  · rfl

set_option linter.unusedSimpArgs false in
private theorem extSmStepC_drvSt_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart nCorr nPrins : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (kE : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (sqE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.smQT)
    (ρ : Env Γ) {vOut : _}
    (hv : vOut ∈ support ((extSmStepC qStart nCorr nPrins kE σE sqE).eval ρ)) :
    vOut.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 := by
  unfold extSmStepC letV caseOptV bindV at hv
  refine of_mem_support_ret_bind_eval hv fun hv => ?_
  refine of_mem_support_ite_eval hv
    (fun h => of_mem_support_ret_eval h fun h => by
      simp only [Expr.eval, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ] at h
      rw [h])
    (fun hv => ?_)
  refine of_mem_support_caseOpt_eval hv
    (fun h => of_mem_support_ret_eval h fun h => by
      simp only [Expr.eval, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ] at h
      rw [h])
    (fun _ hv => ?_)
  refine of_mem_support_caseOpt_eval hv
    (fun h => of_mem_support_ret_eval h fun h => by
      simp only [Expr.eval, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ] at h
      rw [h])
    (fun _ hv => ?_)
  refine of_mem_support_ite_eval hv
    (fun h => of_mem_support_ret_eval h fun h => by
      simp only [Expr.eval, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ] at h
      rw [h]; unfold drvSetInstMetaE eLet v
      simp only [Expr.eval, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ])
    (fun hv => ?_)
  refine of_mem_support_caseOpt_eval hv
    (fun h => of_mem_support_ret_eval h fun h => by
      simp only [Expr.eval, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ] at h
      rw [h])
    (fun _ hv => ?_)
  refine of_mem_support_bind_eval hv fun _ _ hv => ?_
  refine of_mem_support_ret_eval hv fun hv => ?_
  simp only [Expr.eval, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ] at hv
  rw [hv]
  unfold drvSetInstMetaE eLet v
  simp only [Expr.eval, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ]

set_option linter.unusedSimpArgs false in
private theorem prepLocalSmE2EE_inl_drvSt_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart nCorr nPrins : ℕ) (x : (prepLocalSmInTy S ℓ).denote)
    {r0 : (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT).denote}
    {s' : (e2eDrvStateTy S ℓ).denote}
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl (r0, s')) :
    s'.2.2.2.2.2.1 = x.1.2.2.2.2.2.1 := by
  unfold prepLocalSmE2EE at h
  dsimp only at h
  refine of_ite_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v0, Env.get, env_get_zero] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun h => ?_)
  refine of_caseOpt_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v0, Env.get, env_get_zero] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun _ h => ?_)
  refine of_caseOpt_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, env_get_zero, env_get_succ] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun _ h => ?_)
  change (if _ then _ else _) = _ at h
  refine of_ite_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v2, Expr.v3, Env.get, env_get_zero, env_get_succ] at h
      injection h with h'; injection h' with _ hs
      rw [← hs])
    (fun h => ?_)
  refine of_caseOpt_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v2, Expr.v3, Env.get, env_get_zero, env_get_succ] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun _ h => ?_)
  exact of_caseOpt_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v2, Expr.v3, Expr.v4, Env.get, env_get_zero, env_get_succ] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun _ h => by dsimp only [Expr.eval] at h; cases h)

namespace Internal

set_option linter.unusedSimpArgs false in
theorem prepLocalSmE2EE_inl_insts_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart nCorr nPrins : ℕ) (x : (prepLocalSmInTy S ℓ).denote)
    {r0 : (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT).denote}
    {s' : (e2eDrvStateTy S ℓ).denote}
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl (r0, s')) :
    s'.2.2.2.1 = x.1.2.2.2.1 := by
  unfold prepLocalSmE2EE at h
  dsimp only at h
  refine of_ite_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v0, Env.get, env_get_zero] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun h => ?_)
  refine of_caseOpt_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v0, Env.get, env_get_zero] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun _ h => ?_)
  refine of_caseOpt_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, env_get_zero, env_get_succ] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun _ h => ?_)
  change (if _ then _ else _) = _ at h
  refine of_ite_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v2, Expr.v3, Env.get, env_get_zero, env_get_succ] at h
      injection h with h'; injection h' with _ hs
      rw [← hs])
    (fun h => ?_)
  refine of_caseOpt_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v2, Expr.v3, Env.get, env_get_zero, env_get_succ] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun _ h => ?_)
  exact of_caseOpt_eval_eq h
    (fun h => by
      simp only [Expr.eval, Expr.v2, Expr.v3, Expr.v4, Env.get, env_get_zero, env_get_succ] at h
      injection h with h'; injection h' with _ hs; rw [← hs])
    (fun _ h => by dsimp only [Expr.eval] at h; cases h)

set_option linter.unusedSimpArgs false in
theorem haltedStepLocalSmGenC_drvSt_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : QueryBudget) (qSt qI qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (atomicSmQT ℓ Pt))
    (ρ : Env Γ) {vOut : _}
    (hv : vOut ∈ support ((haltedStepLocalSmGenC ops I₀ hsmp b qSt qI qep σHE idxE sqE).eval ρ)) :
    (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vOut.2.1).2.2.2.2.2.1 =
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1).2.2.2.2.2.1 := by
  let nInst := min qSt (min b.q_total S.N_send_tot)
  unfold haltedStepLocalSmGenC at hv
  refine of_mem_support_ret_bind_eval hv fun hv => ?_
  refine of_mem_support_ret_bind_eval hv fun hv => ?_
  let sH := σHE.eval ρ
  let i := idxE.eval ρ
  let sq := sqE.eval ρ
  let topT : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt))
  let ρIn : Env (topT :: Γ) := .cons (t := topT) (sH, (i, sq)) ρ
  let xIn := unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (sH.1, (i, sq))
  have harg : (sH.1, (i, sq)) = liftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) xIn :=
    (liftVal_unliftVal (t := prepLocalSmInTy S ℓ) _).symm
  have hxSt : xIn.1.2.2.2.2.2.1 =
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) sH.1).2.2.2.2.2.1 := by
    dsimp only [xIn, prepLocalSmInTy]
    rw [unliftVal_prod_fst]
  let prepAppE : Expr (atomicE2EOps ℓ P C K decT encT) (topT :: Γ)
      (liftTy (Pt := Pt) (prepLocalSmOutTy S ℓ)) :=
    ops.appLiftE (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0))
  have happ : prepAppE.eval ρIn =
      liftVal (Pt := Pt)
        ((prepLocalSmE2EE (S := S) nInst b.q_total b.q_total).eval (.cons xIn .nil)) :=
    ops.appLiftE_eval (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0)) ρIn xIn harg
  change vOut ∈ support ((Comp.caseSum .v0 _ _).eval (.cons (prepAppE.eval ρIn) ρIn)) at hv
  rcases hprep : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst b.q_total b.q_total).eval (.cons xIn .nil) with
      ⟨r0, d'⟩ | act
  · rw [hprep] at happ
    rw [happ, show liftVal (Pt := Pt) (t := prepLocalSmOutTy S ℓ) (Sum.inl (r0, d')) =
        Sum.inl (liftVal (Pt := Pt) r0, liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d') from rfl] at hv
    simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, env_get_zero] at hv
    rw [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ, ρIn]
    rw [unliftVal_liftVal, prepLocalSmE2EE_inl_drvSt_eq nInst b.q_total b.q_total xIn hprep]
    exact hxSt
  · rw [hprep] at happ
    rw [happ, show liftVal (Pt := Pt) (t := prepLocalSmOutTy S ℓ) (Sum.inr act) =
        Sum.inr (liftVal (Pt := Pt) act) from rfl] at hv
    simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, env_get_zero, pure_bind, mem_support_bind_iff] at hv
    obtain ⟨stepOut, -, hv⟩ := hv
    rw [support_pure, Set.mem_singleton_iff] at hv; subst hv
    simp only [Expr.eval, Expr.v0, Expr.v2, Expr.v4, Env.get, env_get_zero, env_get_succ, ρIn]
    rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) nInst) _ _
        (unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ) _)
        (liftVal_unliftVal (t := finishLocalSmInTy S ℓ) _).symm,
      unliftVal_liftVal]
    have hFinSt : ∀ y : (finishLocalSmInTy S ℓ).denote,
        ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
          (encT := encT) nInst).eval (.cons y .nil)).2.2.2.2.2.1 = y.1.2.2.2.2.2.1 := by
      intro y; unfold finishLocalSmE2EE; rfl
    rw [hFinSt, unliftVal_prod_fst]
    exact hxSt

/-- Lifted `BaseKeysInv` on `(drvTy S ℓ Pt).denote`. -/
@[expose] def DrvBaseKeysInv {S : Setup} {ℓ : ℕ} {Pt : Type} (P : Primitives)
    (d : (drvTy S ℓ Pt).denote) : Prop :=
  BaseKeysInv P (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1

theorem liftVal_prod_fst {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (x : (Ty.prod a b).denote) :
    (liftVal (Pt := Pt) (t := .prod a b) x).1 = liftVal (Pt := Pt) (t := a) x.1 := rfl

theorem liftVal_prod_snd {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (x : (Ty.prod a b).denote) :
    (liftVal (Pt := Pt) (t := .prod a b) x).2 = liftVal (Pt := Pt) (t := b) x.2 := rfl

theorem liftVal_list_length {ℓ : ℕ} {Pt : Type} {a : Ty (e2eSig ℓ)}
    (xs : (Ty.list a).denote) :
    (liftVal (Pt := Pt) (t := .list a) xs).length = xs.length :=
  List.length_map _

end Internal

open Internal

private theorem liftVal_drvSt_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    (d : (e2eDrvStateTy S ℓ).denote) :
    (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1 =
      liftVal (Pt := Pt) (t := e2eKeyIndStateTy ℓ S) d.2.2.2.2.2.1 := rfl

namespace Internal

theorem drvBaseKeysInv_liftVal {S : Setup} {ℓ : ℕ} {Pt : Type} (P : Primitives)
    (d : (e2eDrvStateTy S ℓ).denote) :
    DrvBaseKeysInv (Pt := Pt) P (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d) ↔
      BaseKeysInv P d.2.2.2.2.2.1 := by
  unfold DrvBaseKeysInv
  rw [unliftVal_drvSt_eq, liftVal_drvSt_eq, unliftVal_liftVal]

set_option linter.unusedSimpArgs false in
theorem kiStepHaltedClampedC_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hP : CryptoWellFormedPrimitivesδ P) (qStart : ℕ) (b₀ : QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT S))
    (ρ : Env Γ) {vOut : _}
    (hOld : DrvBaseKeysInv P (σE.eval ρ))
    (hv : vOut ∈ support ((kiStepHaltedClampedC qStart b₀ σE kqE).eval ρ)) :
    DrvBaseKeysInv P vOut.2 := by
  unfold kiStepHaltedClampedC at hv
  dsimp only [Comp.eval] at hv
  rw [mem_support_bind_iff] at hv
  obtain ⟨r0, hr0, hv⟩ := hv
  rw [support_pure, Set.mem_singleton_iff] at hv; subst hv
  let argTy : Ty (e2eSig ℓ) :=
    .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)
  let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, kqE.eval ρ)
  have hxArg : (Expr.pair σE kqE).eval ρ = liftVal (Pt := Pt) (t := argTy) xArg :=
    (liftVal_unliftVal (t := argTy) _).symm
  rw [lift1Comp_eval (a := argTy) (.pair σE kqE) (kiStepBodyClampedC (Pt := Pt) qStart b₀) ρ xArg
      hxArg, support_map] at hr0
  obtain ⟨⟨kr, d'⟩, hd', hr0Eq⟩ := hr0
  have hv2 : r0.2 = liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d' := by
    rw [← hr0Eq, liftVal_prod_snd]
  change DrvBaseKeysInv P r0.2
  rw [hv2, drvBaseKeysInv_liftVal]
  have hx1 : xArg.1.2.2.2.2.2.1 =
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)).2.2.2.2.2.1 := by
    dsimp only [xArg, argTy]; rw [unliftVal_prod_fst]
  unfold kiStepBodyClampedC at hd'
  refine of_mem_support_ite_eval hd'
    (fun hd' => by
      refine of_mem_support_bind_eval hd' fun outKi houtKi hd' => ?_
      refine of_mem_support_ret_eval hd' fun hd' => ?_
      simp only [Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get, env_get_zero, env_get_succ] at hd'
      injection hd' with _ hdEq
      rw [hdEq, bhE2EMirrorE_drvSt_eq, drvSetStE_drvSt_eq]
      exact pqxdh1KeyRealStepClampedC_pres_baseKeys hP b₀.q_total _ _ _
        (by simp only [drvSt, Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get,
              env_get_zero]; rw [hx1]; exact hOld)
        houtKi)
    (fun hd' => by
      refine of_mem_support_ret_eval hd' fun hd' => ?_
      simp only [Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get, env_get_zero, env_get_succ] at hd'
      injection hd' with _ hdEq
      rw [hdEq, hx1]
      exact hOld)

set_option linter.unusedSimpArgs false in
theorem kiStepHaltedClampedC_eval_bad_qenc {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hP : CryptoWellFormedPrimitivesδ P) (qStart : ℕ) (b₀ : QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (kq : KeyIndQuery S)
    (hkq : kqE.eval ρ = keyIndQenc kq)
    (hOld : DrvBaseKeysInv P (σE.eval ρ))
    (hBad : ¬ Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq))) :
    (kiStepHaltedClampedC qStart b₀ σE kqE).eval ρ =
      pure (.inl (.inl (.inl ())), σE.eval ρ) := by
  unfold kiStepHaltedClampedC
  dsimp only [Comp.eval]
  let argTy : Ty (e2eSig ℓ) :=
    .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)
  let d0 := unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)
  let kq0 : (CryptoVerification.E2E.Costed.keyIndQT (ℓ := ℓ) S).denote :=
    CryptoVerification.E2E.Costed.keyIndQenc kq
  have hkqLift : liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndQT S) kq0 =
      keyIndQenc (ℓ := ℓ) (Pt := Pt) kq := by
    cases kq with
    | initiateOPK u i bnd => rcases bnd with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl
    | initiateNoOPK u i bnd => rcases bnd with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> rfl
    | acceptOPK k j o hdr => rcases hdr with ⟨_, _, _, _ | _, _, _⟩ <;> rfl
    | acceptNoOPK k j l hdr => rcases hdr with ⟨_, _, _, _ | _, _, _⟩ <;> rfl
    | testSession sid => cases sid <;> rfl
    | revealSessionKey sid => cases sid <;> rfl
    | _ => rfl
  have hxArg : (Expr.pair σE kqE).eval ρ = liftVal (Pt := Pt) (t := argTy) (d0, kq0) := by
    dsimp only [Expr.eval]
    rw [hkq, ← hkqLift]
    exact congrArg (·, _) (liftVal_unliftVal (t := e2eDrvStateTy S ℓ) (σE.eval ρ)).symm
  rw [lift1Comp_eval (a := argTy) (.pair σE kqE) (kiStepBodyClampedC (Pt := Pt) qStart b₀) ρ
    (d0, kq0) hxArg]
  have hBody : (kiStepBodyClampedC (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) qStart b₀).eval (.cons (d0, kq0) .nil) =
      pure (.inl (), d0) := by
    unfold kiStepBodyClampedC
    dsimp only [Comp.eval]
    split_ifs
    · have hStep : (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) b₀.q_total
          (drvSt (.fst .v0)) (.snd .v0)).eval (.cons (d0, kq0) .nil) =
          pure (.inl (), d0.2.2.2.2.2.1) := by
        cases kq with
        | initiateOPK u i bnd =>
            dsimp only [Bundle32OkProp] at hBad
            unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG
            simp only [Comp.eval, Expr.eval, Expr.v0, Ext.wk, Ext.refl, Ext.step, Env.get,
              env_get_zero, pure_bind]
            dsimp only [pqxdh1KeyRealBodyClampedG, initiateOpkBFuel, kq0,
              CryptoVerification.E2E.Costed.keyIndQenc, Comp.eval, Expr.eval]
            simp only [Expr.v0, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero,
              env_get_succ]
            split_ifs
            · simp only [rsE, rNoneE, v, Ext.wk, Ext.refl, Ext.step, eval_v_refl, eval_v_cons,
                Expr.eval, Env.get, env_get_zero, drvSt]
            · exact initiateCFuel_eval_bad hP b₀.q_total _ _ _ _ _
                (by simp only [Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ,
                      drvSt, Expr.eval]; exact hOld)
                (by simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero,
                      env_get_succ, CryptoVerification.E2E.Costed.bundleV]; exact hBad)
        | initiateNoOPK u i bnd =>
            dsimp only [Bundle32OkProp] at hBad
            unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG
            simp only [Comp.eval, Expr.eval, Expr.v0, Ext.wk, Ext.refl, Ext.step, Env.get,
              env_get_zero, pure_bind]
            dsimp only [pqxdh1KeyRealBodyClampedG, initiateNoOpkBFuel, kq0,
              CryptoVerification.E2E.Costed.keyIndQenc, Comp.eval, Expr.eval]
            simp only [Expr.v0, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero,
              env_get_succ]
            split_ifs
            · simp only [rsE, rNoneE, v, Ext.wk, Ext.refl, Ext.step, eval_v_refl, eval_v_cons,
                Expr.eval, Env.get, env_get_zero, drvSt]
            · exact initiateCFuel_eval_bad hP b₀.q_total _ _ _ _ _
                (by simp only [Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero, env_get_succ,
                      drvSt, Expr.eval]; exact hOld)
                (by simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero,
                      env_get_succ, CryptoVerification.E2E.Costed.bundleV]; exact hBad)
        | _ => exact absurd trivial hBad
      change ((pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT
          (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) b₀.q_total
          (drvSt (.fst .v0)) (.snd .v0)).eval (.cons (d0, kq0) .nil) >>= _) = _
      rw [hStep, pure_bind]
      exact congrArg (fun x => pure (Sum.inl (), x))
        (bhE2EMirrorE_rNone_drvSetSt_self (Pt := Pt) (.fst (.var (.succ .zero)))
          (.snd (.var .zero)) (.snd (.var (.succ .zero))) (.fst (.var .zero))
          (.cons (Sum.inl (), d0.2.2.2.2.2.1) (.cons (d0, kq0) .nil)) rfl rfl)
    · rfl
  rw [hBody, map_pure, pure_bind]
  dsimp only [Expr.eval, Expr.v0, Env.get]
  exact congrArg (fun x => pure (Sum.inl (Sum.inl (Sum.inl ())), x))
    (liftVal_unliftVal (t := e2eDrvStateTy S ℓ) (σE.eval ρ))

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem localStartHaltedClampedC_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (b₀ : QueryBudget) (qStart : ℕ) (bm : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.sidT S))
    (ρ : Env Γ) (hOld : DrvBaseKeysInv P (σHE.eval ρ).1)
    {vOut : _} (hv : vOut ∈ support ((localStartHaltedClampedC b₀ qStart bm σHE sidE).eval ρ)) :
    DrvBaseKeysInv P vOut.2.1 := by
  dsimp only [DrvBaseKeysInv] at hOld
  unfold localStartHaltedClampedC at hv
  dsimp only [Comp.eval, Expr.eval] at hv
  rw [pure_bind, mem_support_bind_iff] at hv
  obtain ⟨rBody, hrBody, hv⟩ := hv
  let τ1 : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt)))
      (_root_.ReductionDsl.sidT S)
  let ρ1 : Env (τ1 :: Γ) := .cons (t := τ1) (σHE.eval ρ, sidE.eval ρ) ρ
  let argTy : Ty (e2eSig ℓ) :=
    .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)
  let xArg := unliftVal (Pt := Pt) (t := argTy) ((σHE.eval ρ).1, sidE.eval ρ)
  have hxArg :
      (Expr.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)) :
        Expr (atomicE2EOps ℓ P C K decT encT) _ (liftTy (Pt := Pt) argTy)).eval ρ1 =
      liftVal (Pt := Pt) (t := argTy) xArg := (liftVal_unliftVal (t := argTy) _).symm
  rw [lift1Comp_eval (a := argTy) _ (localStartBodyClampedC (Pt := Pt) b₀ qStart bm) ρ1 xArg hxArg,
    support_map] at hrBody
  obtain ⟨⟨⟨idx?, d'⟩, pqr?⟩, hd', rfl⟩ := hrBody
  have hx1 : xArg.1.2.2.2.2.2.1 =
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1).2.2.2.2.2.1 := by
    dsimp only [xArg, argTy]; rw [unliftVal_prod_fst]
  have hdInv : BaseKeysInv P d'.2.2.2.2.2.1 := by
    unfold localStartBodyClampedC at hd'
    refine of_mem_support_caseOpt_eval hd'
      (fun hd' => by
        refine of_mem_support_ret_eval hd' fun hd' => ?_
        simp only [Expr.eval, env_get_zero] at hd'
        injection hd' with hp1 _; injection hp1 with _ hdEq
        rw [hdEq, hx1]; exact hOld)
      (fun _ hd' => by
        refine of_mem_support_bind_eval hd' fun outTest hTest hd' => ?_
        unfold pqxdhTestStepC pqxdhTestStepG at hTest
        simp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, pure_bind] at hTest
        have hInvTest := testBFuel_pres_baseKeys b₀.q_total _ _ _
          (by simp only [drvSt, Expr.eval, env_get_zero, env_get_succ]; rw [hx1]; exact hOld)
          hTest
        refine of_mem_support_ite_eval hd'
          (fun hd' => by
            refine of_mem_support_bind_eval hd' fun outRev hRev hd' => ?_
            refine of_mem_support_bind_eval hd' fun _ _ hd' => ?_
            refine of_mem_support_bind_eval hd' fun resSpk hSpk hd' => ?_
            refine of_mem_support_ret_eval hd' fun hd' => ?_
            unfold finishStartSpkC at hSpk
            refine of_mem_support_ret_eval hSpk fun hSpk => ?_
            injection hd' with hp1 _
            have hdEq : d' = resSpk.2 := congrArg Prod.snd hp1
            rw [hdEq, hSpk, finishStartSpkGenE_drvSt_eq, drvSetStE_drvSt_eq]
            unfold pqxdhRevealSpkStepC pqxdhRevealSpkStepG at hRev
            simp only [Comp.eval, Expr.eval, env_get_zero, env_get_succ, pure_bind] at hRev
            exact revealSpkBFuel_pres_baseKeys b₀.q_total _ _ _ _
              (by simp only [eval_v_refl, eval_v_cons, env_get_zero, env_get_succ]; exact hInvTest)
              hRev)
          (fun hd' => by
            refine of_mem_support_ret_eval hd' fun hd' => ?_
            simp only [Expr.eval, env_get_zero, env_get_succ] at hd'
            injection hd' with hp1 _; injection hp1 with _ hdEq
            rw [hdEq, drvSetStE_drvSt_eq]
            exact hInvTest))
  cases idx? with
  | none =>
      rw [support_pure, Set.mem_singleton_iff] at hv; subst hv
      dsimp only [DrvBaseKeysInv]
      change BaseKeysInv P (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ)
        (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d')).2.2.2.2.2.1
      rw [unliftVal_liftVal]; exact hdInv
  | some _ =>
      cases pqr? <;>
        (rw [support_pure, Set.mem_singleton_iff] at hv; subst hv
         dsimp only [DrvBaseKeysInv]
         change BaseKeysInv P (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ)
           (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d')).2.2.2.2.2.1
         rw [unliftVal_liftVal]; exact hdInv)

theorem promoteSlotKHaltedC_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (idxOptE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.opt .nat))
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (ρ : Env Γ) (hOld : DrvBaseKeysInv P (σE.eval ρ))
    {vOut : _} (hv : vOut ∈ support ((promoteSlotKHaltedC nInst kE idxOptE σE).eval ρ)) :
    Sum.elim (fun p => DrvBaseKeysInv P p.2) (fun p => DrvBaseKeysInv P p.2.2) vOut := by
  dsimp only [DrvBaseKeysInv] at hOld
  unfold promoteSlotKHaltedC at hv
  let argTy : Ty (e2eSig ℓ) := .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
  let xArg := unliftVal (Pt := Pt) (t := argTy) (kE.eval ρ, (idxOptE.eval ρ, σE.eval ρ))
  have hxArg :
      (Expr.pair kE (.pair idxOptE σE)).eval ρ = liftVal (Pt := Pt) (t := argTy) xArg :=
    (liftVal_unliftVal (t := argTy) _).symm
  rw [lift1Comp_eval (a := argTy) (.pair kE (.pair idxOptE σE)) _ ρ xArg hxArg,
    support_map] at hv
  obtain ⟨res, hres, rfl⟩ := hv
  unfold promoteSlotKC at hres
  dsimp only [Comp.eval] at hres
  rw [support_pure, Set.mem_singleton_iff] at hres
  have hxσ : xArg.2.2.2.2.2.2.2.1 =
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)).2.2.2.2.2.1 := by
    dsimp only [xArg, argTy]; rw [unliftVal_prod_snd, unliftVal_prod_snd]
  have hProm := promoteSlotKE_drvSt_eq (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
    (.cons xArg .nil)
  rw [← hres] at hProm
  rcases res with ⟨_, d'⟩ | ⟨_, _, d'⟩ <;>
    (dsimp only [Sum.elim, DrvBaseKeysInv] at hProm ⊢
     change BaseKeysInv P (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ)
       (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d')).2.2.2.2.2.1
     rw [unliftVal_liftVal, hProm]
     dsimp only [Expr.eval, Expr.v0, Env.get, env_get_zero]
     rw [hxσ]; exact hOld)

theorem drvSetBitHaltedE_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool) (ρ : Env Γ)
    (hOld : DrvBaseKeysInv P (σE.eval ρ)) :
    DrvBaseKeysInv P ((drvSetBitHaltedE (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) σE bE).eval ρ) := by
  unfold drvSetBitHaltedE
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) .bool
  let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, bE.eval ρ)
  have hxArg : (Expr.pair σE bE).eval ρ = liftVal (Pt := Pt) (t := argTy) xArg :=
    (liftVal_unliftVal (t := argTy) _).symm
  dsimp only [DrvBaseKeysInv]
  rw [lift1Expr_eval (a := argTy) (.pair σE bE) _ ρ xArg hxArg, unliftVal_liftVal]
  unfold drvSetBitE
  dsimp only [Expr.eval, env_get_zero, xArg, argTy]
  rw [unliftVal_prod_fst]
  exact hOld

theorem extSmStepHaltedC_pres_baseKeys {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (b₀ : QueryBudget) (nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _root_.ReductionDsl.smQT)
    (ρ : Env Γ) (hOld : DrvBaseKeysInv P (σE.eval ρ))
    {vOut : _} (hv : vOut ∈ support ((extSmStepHaltedC b₀ nInst kE σE sqE).eval ρ)) :
    DrvBaseKeysInv P vOut.2 := by
  unfold extSmStepHaltedC at hv
  let argTy : Ty (e2eSig ℓ) :=
    .prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)
  let xArg := unliftVal (Pt := Pt) (t := argTy) (kE.eval ρ, (σE.eval ρ, sqE.eval ρ))
  have hxArg :
      (Expr.pair kE (.pair σE sqE)).eval ρ = liftVal (Pt := Pt) (t := argTy) xArg :=
    (liftVal_unliftVal (t := argTy) _).symm
  rw [lift1Comp_eval (a := argTy) (.pair kE (.pair σE sqE)) _ ρ xArg hxArg,
    support_map] at hv
  obtain ⟨⟨sr, d'⟩, hd', rfl⟩ := hv
  have hext := extSmStepC_drvSt_eq nInst b₀.q_total b₀.q_total (.fst .v0) (.fst (.snd .v0))
    (.snd (.snd .v0)) (.cons xArg .nil) hd'
  dsimp only [Expr.eval, Expr.v0, env_get_zero] at hext
  dsimp only [DrvBaseKeysInv]
  change BaseKeysInv P (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ)
    (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d')).2.2.2.2.2.1
  rw [unliftVal_liftVal, hext]
  dsimp only [xArg, argTy]
  rw [unliftVal_prod_snd, unliftVal_prod_fst]
  exact hOld

/-- Generic invariant-preservation across `prefixRedHalted subs`, keeping `subs` opaque. -/
theorem prefixRedHalted_pres_inv {S : Setup} {Pt : Type} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b_on : QueryBudget) (qStart qInst qep k0 : ℕ)
    (Inv : subs.drvTy.denote → Prop)
    (hEmpty : ∀ {Γ} (bE : Expr _ Γ .bool) ρ, Inv ((subs.emptyDrvStateE bE).eval ρ))
    (hSetBit : ∀ {Γ} (σE : Expr _ Γ subs.drvTy) bE ρ,
      Inv (σE.eval ρ) → Inv ((subs.drvSetBitE σE bE).eval ρ))
    (hKi : ∀ {Γ} (σE : Expr _ Γ subs.drvTy) kqE ρ vOut,
      Inv (σE.eval ρ) →
      vOut ∈ support ((subs.kiStepC b_on σE kqE).eval ρ) → Inv vOut.2)
    (hStart : ∀ bm {Γ} (σHE : Expr _ Γ (drvHaltedTy subs)) sidE ρ vOut,
      Inv (σHE.eval ρ).1 →
      vOut ∈ support ((subs.localStartHaltedC b_on qStart bm σHE sidE).eval ρ) →
      Inv vOut.2.1)
    (hProm : ∀ {Γ} kE idxOptE (σE : Expr _ Γ subs.drvTy) ρ vOut,
      Inv (σE.eval ρ) →
      vOut ∈ support ((subs.promoteSlotKC qStart kE idxOptE σE).eval ρ) →
      Sum.elim (fun p => Inv p.2) (fun p => Inv p.2.2) vOut)
    (hExt : ∀ {Γ} kE (σE : Expr _ Γ subs.drvTy) sqE ρ vOut,
      Inv (σE.eval ρ) →
      vOut ∈ support ((subs.extSmStepC b_on qStart kE σE sqE).eval ρ) →
      Inv vOut.2)
    (hSm : ∀ {Γ} (σHE : Expr _ Γ (drvHaltedTy subs)) idxE sqE ρ vOut,
      Inv (σHE.eval ρ).1 →
      vOut ∈ support ((subs.haltedStepLocalSmC b_on qStart qInst qep σHE idxE sqE).eval ρ) →
      Inv vOut.2.1) :
    (∀ p ∈ support ((prefixRedHalted subs b_on qStart qInst qep k0).init.eval
        (Env.cons (t := .unit) () .nil)),
      Inv p.2.1) ∧
    (∀ (s : (drvHaltedTy subs).denote) t res, Inv s.1 →
      res ∈ support ((prefixHandlePreHalted subs b_on qStart qInst qep k0).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with
      | .inl (_, s') => Inv s'.1
      | .inr (_, _, s') => Inv s'.1) ∧
    (∀ (s : (drvHaltedTy subs).denote) p y q, Inv s.1 →
      q ∈ support ((prefixRedHalted subs b_on qStart qInst qep k0).resume.eval
        (.cons s (.cons p (.cons y .nil)))) →
      Inv q.2.1) ∧
    (∀ (s : (drvHaltedTy subs).denote) t p, Inv s.1 →
      p ∈ support ((prefixHandlePostHalted subs b_on qStart qInst qep k0).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      Inv p.2.1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [prefixRedHalted, Comp.eval, Expr.eval] at hp
    rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact hEmpty (.bool false) (Env.cons (t := .unit) () .nil)
  · intro s t res hs hres
    rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
    · rw [prefixHandlePreHalted_eval_ki subs] at hres
      dsimp only at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨v0, hv0, hres⟩ := hres
      rw [support_pure, Set.mem_singleton_iff] at hres; subst hres
      unfold prefixKiStepHaltedC at hv0
      dsimp only [Comp.eval] at hv0
      rw [pure_bind, mem_support_bind_iff] at hv0
      obtain ⟨rKi, hrKi, hv0⟩ := hv0
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hv0
      rw [support_pure, Set.mem_singleton_iff] at hv0; subst hv0
      exact hKi _ _ _ rKi (by dsimp only [Expr.eval, Expr.v2, Env.get]; exact hs) hrKi
    · rw [prefixHandlePreHalted_eval_ctl subs] at hres
      dsimp only at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨x, hx, hres⟩ := hres
      have hxInv := hStart true _ _ _ x
        (by dsimp only [Expr.eval, Expr.v2, Env.get]; exact hs) hx
      rw [mem_support_bind_iff] at hres
      obtain ⟨v0, hv0, hres⟩ := hres
      have hvInv := hProm _ _ _ _ v0
        (by dsimp only [Expr.eval, Expr.v0, Env.get]; exact hxInv) hv0
      rcases v0 with ⟨_, y⟩ | ⟨_, _, y⟩ <;>
        (dsimp only [Comp.eval, Expr.eval, Expr.v0, Env.get] at hres
         rw [support_pure, Set.mem_singleton_iff] at hres
         subst hres; exact hvInv)
    · rw [prefixHandlePreHalted_eval_sm subs] at hres
      dsimp only at hres
      rw [mem_support_bind_iff] at hres
      obtain ⟨rSm, hrSm, hres⟩ := hres
      rw [support_pure, Set.mem_singleton_iff] at hres; subst hres
      exact hSm _ _ _ _ _
        (by dsimp only [Expr.eval, Expr.v1, Env.get]; exact hs) hrSm
  · intro s p y q hs hq
    dsimp only [prefixRedHalted, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get] at hq
    rw [support_pure, Set.mem_singleton_iff] at hq; subst hq
    exact hSetBit _ _ _ (by dsimp only [Expr.eval, Expr.v0, Env.get]; exact hs)
  · intro s t p hs hp
    rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
    · rw [prefixHandlePostHalted_eval_ki subs] at hp
      unfold prefixKiStepHaltedC at hp
      dsimp only [Comp.eval] at hp
      rw [pure_bind, mem_support_bind_iff] at hp
      obtain ⟨rKi, hrKi, hp⟩ := hp
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get] at hp
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      exact hKi _ _ _ rKi (by dsimp only [Expr.eval, Expr.v2, Env.get]; exact hs) hrKi
    · rw [prefixHandlePostHalted_eval_ctl subs] at hp
      dsimp only at hp
      rw [mem_support_bind_iff] at hp
      obtain ⟨v0, hv0, hp⟩ := hp
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      exact hStart false _ _ _ v0
        (by dsimp only [Expr.eval, Expr.v2, Env.get]; exact hs) hv0
    · rw [prefixHandlePostHalted_eval_sm subs] at hp
      dsimp only at hp
      refine of_mem_support_ite hp
        (fun hp => by
          rw [mem_support_bind_iff] at hp
          obtain ⟨rExt, hrExt, hp⟩ := hp
          rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
          exact hExt _ _ _ _ rExt (by dsimp only [Expr.eval, Expr.v1, Env.get]; exact hs) hrExt)
        (fun hp => by
          rw [mem_support_bind_iff] at hp
          obtain ⟨rSm, hrSm, hp⟩ := hp
          rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
          exact hSm _ _ _ _ _ (by dsimp only [Expr.eval, Expr.v1, Env.get]; exact hs) hrSm)

end Internal

end GuardedQueryBoundsAndSim

end DrvPart

section CouplingPart

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty anyML atomicE2EOps atomicPureOps atomicSig bundleT
  e2eSessionTargetIface findML foldML iterM keyIndQT mapML prefixCtxT runFuel sidT smQT smQenc)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted
  redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhE2EMirrorE e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (atomicSmQT atomicSmRT haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (finishLocalSmE2EE finishLocalSmInTy
  prepLocalSmE2EE prepLocalSmInTy prepLocalSmOutTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvSetBitHaltedE drvTy emptyDrvStateHaltedE
  emptyDrvStateHaltedE_eval extSmStepHaltedC kiStepBodyClampedC kiStepHaltedClampedC
  liftVal_e2eDrvStateEnc_eq localStartBodyClampedC localStartHaltedClampedC promoteSlotKHaltedC
  sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp_eval lift1Expr_eval)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE drvSetStE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV caseOptV eCaseOpt eLet env_get_succ
  env_get_zero eval_v_cons eval_v_refl ext_refl_wk ext_step_wk letV v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (drvHaltedTy prefixHandlePostHalted
  prefixHandlePostHalted_eval_ki prefixHandlePreHalted prefixHandlePreHalted_eval_ki
  prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (extSmStepC finishStartSpkC promoteSlotKC
  promoteSlotKE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvInsts drvSetInstMetaE drvSetInstsAndMetaE
  drvSetInstsAndPausedE finishStartSpkGenE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVal)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval Iface.addRest liftC)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (InstsLenLe e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr
  e2eTargetGameCodecSat_qenc_inr_eq_of_le withCodec2Sat withCodec2Sat_eval1_and_eval2_eq_of_inv)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl_eval)
open Internal (DrvBaseKeysInv
  drvBaseKeysInv_liftVal drvSetBitHaltedE_pres_baseKeys extSmStepHaltedC_pres_baseKeys
  haltedStepLocalSmGenC_drvSt_eq kiStepHaltedClampedC_eval_bad_qenc
  kiStepHaltedClampedC_pres_baseKeys liftVal_list_length liftVal_prod_fst liftVal_prod_snd
  localStartHaltedClampedC_pres_baseKeys prefixRedHalted_pres_inv prepLocalSmE2EE_inl_insts_eq
  promoteSlotKHaltedC_pres_baseKeys)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi.Internal (baseKeysInv_empty
  liftVal_unliftVal unliftVal unliftVal_liftVal unliftVal_prod_fst unliftVal_prod_snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  guardPurePrefixRed2 qEncBundle32OkPureE qEncBundle32OkPureE_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal (haltedClampedSubs
  of_mem_support_bind_eval of_mem_support_caseOpt_eval of_mem_support_ite_eval
  of_mem_support_ret_bind_eval of_mem_support_ret_eval)

section GuardedQueryBoundsAndSim

/-- `atomicE2EOps` version of `qEncBundle32OkPureE` for pre-`liftPureRed2` syntactic commutation. -/
private def bundle32OkE2EE {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) :
    Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool :=
  let op32 : (atomicE2EOps ℓ P C K decT encT).Op := Sum.inl (Sum.inl (AtomicPureOp.pbytesLen 32))
  .letE bE
    (.and
      (.and
        (.eqN (.op op32 (.fst (.var .zero))) (.nat 32))
        (.eqN (.op op32 (.fst (.snd (.snd (.var .zero))))) (.nat 32)))
      (.caseOpt (.fst (.snd (.snd (.snd (.snd (.var .zero))))))
        (.bool true)
        (.eqN (.op op32 (.snd (.var .zero))) (.nat 32))))

namespace Internal

def qEncBundle32OkE2EE {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    Expr (atomicE2EOps ℓ P C K decT encT) [σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool :=
  .caseSum (.var (.succ .zero))
    (.caseSum (.var .zero)
      (.caseSum (.var .zero)
        (.bool true)
        (.caseSum (.var .zero)
          (.bool true)
          (.caseSum (.var .zero)
            (.bool true)
            (.caseSum (.var .zero)
              (.bool true)
              (.caseSum (.var .zero)
                (bundle32OkE2EE (.snd (.snd (.var .zero))))
                (.caseSum (.var .zero)
                  (bundle32OkE2EE (.snd (.snd (.var .zero))))
                  (.bool true)))))))
      (.bool true))
    (.bool true)

@[expose] def guardOrigPrefixRed2 {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    {Cd : GameCodec (atomicSig ℓ Pt) (BhG S ℓ)}
    (hQ : Cd.Q = (e2eTargetGameCodec S ℓ Pt).Q)
    (hR : Cd.R = (e2eTargetGameCodec S ℓ Pt).R)
    (R : TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I (BhG S ℓ)
      Cd .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    TwoStageCostedReduction (atomicE2EOps ℓ P C K decT encT) I (BhG S ℓ)
      Cd .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool where
  σ := R.σ
  π := R.π
  init := R.init
  handlePre := hQ ▸ hR ▸ .ite (qEncBundle32OkE2EE S ℓ) (hQ ▸ hR ▸ R.handlePre)
    (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
  chDone := R.chDone
  resume := R.resume
  handlePost := hQ ▸ hR ▸ .ite (qEncBundle32OkE2EE S ℓ) (hQ ▸ hR ▸ R.handlePost)
    (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero)))
  finish := R.finish

end Internal

open Internal

private theorem qEncBundle32OkE2EE_eval_eq_pure {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (ρ : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    (qEncBundle32OkE2EE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      S ℓ (σ := σ)).eval ρ =
      (qEncBundle32OkPureE S ℓ Pt (σ := σ)).eval ρ := by
  match ρ with
  | .cons s (.cons q .nil) =>
    rcases q with (kq | _) | _
    · rcases kq with _ | (_ | (_ | (_ | (⟨u, i, bnd⟩ | (⟨u, i, bnd⟩ | _)))))
      · rfl
      · rfl
      · rfl
      · rfl
      · rcases bnd with ⟨_, _, _, _, _ | _, _, _, _⟩ <;> rfl
      · rcases bnd with ⟨_, _, _, _, _ | _, _, _, _⟩ <;> rfl
      · rfl
    · rfl
    · rfl

private theorem simulateQ_twoStage_eval1_eval2_of_eval_eq {S₀ : Sig} {O₁ O₂ : Ops S₀}
    {ι₁ ι₂ κ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S₀ T₁} {I₂ : Iface S₀ T₂}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out σ π : Ty S₀}
    (impl : QueryImpl T₁ (OracleComp T₂))
    (hU : ∀ n, simulateQ impl (I₁.fwdU n) = I₂.fwdU n)
    (i1 : Comp O₁ I₁ [rIn] (.prod aIn σ))
    (pre1 : Comp O₁ I₁ [σ, Cd.Q] (.sum (.prod Cd.R σ) (.prod ch (.prod π σ))))
    (cd1 : Comp O₁ I₁ [σ, aOut] ch)
    (res1 : Comp O₁ I₁ [σ, π, rIn2] (.prod Cd.R σ))
    (post1 : Comp O₁ I₁ [σ, Cd.Q] (.prod Cd.R σ))
    (fin1 : Comp O₁ I₁ [σ, aOut, rIn2] out)
    (i2 : Comp O₂ I₂ [rIn] (.prod aIn σ))
    (pre2 : Comp O₂ I₂ [σ, Cd.Q] (.sum (.prod Cd.R σ) (.prod ch (.prod π σ))))
    (cd2 : Comp O₂ I₂ [σ, aOut] ch)
    (res2 : Comp O₂ I₂ [σ, π, rIn2] (.prod Cd.R σ))
    (post2 : Comp O₂ I₂ [σ, Cd.Q] (.prod Cd.R σ))
    (fin2 : Comp O₂ I₂ [σ, aOut, rIn2] out)
    (hInit : ∀ ρ, simulateQ impl (i1.eval ρ) = i2.eval ρ)
    (hPre : ∀ ρ, simulateQ impl (pre1.eval ρ) = pre2.eval ρ)
    (hCd : ∀ ρ, simulateQ impl (cd1.eval ρ) = cd2.eval ρ)
    (hRes : ∀ ρ, simulateQ impl (res1.eval ρ) = res2.eval ρ)
    (hPost : ∀ ρ, simulateQ impl (post1.eval ρ) = post2.eval ρ)
    (hFin : ∀ ρ, simulateQ impl (fin1.eval ρ) = fin2.eval ρ) :
    let R1 : TwoStageCostedReduction O₁ I₁ G Cd rIn aIn aOut ch rIn2 out :=
      ⟨σ, π, i1, pre1, cd1, res1, post1, fin1⟩
    let R2 : TwoStageCostedReduction O₂ I₂ G Cd rIn aIn aOut ch rIn2 out :=
      ⟨σ, π, i2, pre2, cd2, res2, post2, fin2⟩
    (∀ Adv x fuel dflt, simulateQ impl (R1.eval1 Adv x fuel dflt) = R2.eval1 Adv x fuel dflt) ∧
    (∀ m y fuel dflt, simulateQ impl (R1.eval2 m y fuel dflt) = R2.eval2 m y fuel dflt) := by
  intro R1 R2
  have hRun1 : ∀ {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) fuel s,
      simulateQ impl (R1.run1 dflt oa fuel s) = R2.run1 dflt oa fuel s := by
    intro α dflt oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp [TwoStageCostedReduction.run1]
    | query_bind q mx ih =>
      intro fuel s; rcases q with u | t
      · simp only [TwoStageCostedReduction.run1, construct_query_bind, simulateQ_bind]
        rw [hU u]
        exact bind_congr fun v => ih v fuel s
      · cases fuel with
        | zero => simp [TwoStageCostedReduction.run1]
        | succ f =>
          simp only [TwoStageCostedReduction.run1, construct_query_bind, simulateQ_bind]
          change (simulateQ impl (pre1.eval _) >>= _) = (pre2.eval _ >>= _)
          rw [hPre]
          refine bind_congr fun res => ?_
          rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
          · exact ih (Cd.rdec t v) f s'
          · simp
  have hRunFuel : ∀ {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) fuel s,
      simulateQ impl (runFuel (C := Cd) post1 dflt oa fuel s) =
        runFuel (C := Cd) post2 dflt oa fuel s := by
    intro α dflt oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; simp [runFuel]
    | query_bind q mx ih =>
      intro fuel s; rcases q with u | t
      · simp only [runFuel, construct_query_bind, simulateQ_bind]
        rw [hU u]
        exact bind_congr fun v => ih v fuel s
      · cases fuel with
        | zero => simp [runFuel]
        | succ f =>
          simp only [runFuel, construct_query_bind, simulateQ_bind]
          rw [hPost]
          exact bind_congr fun p => ih (Cd.rdec t p.1) f p.2
  refine ⟨fun Adv x fuel dflt => ?_, fun m y fuel dflt => ?_⟩
  · unfold TwoStageCostedReduction.eval1
    dsimp only [R1, R2]
    rw [simulateQ_bind, hInit]
    refine bind_congr fun ⟨a, s0⟩ => ?_
    rw [simulateQ_bind]
    change (simulateQ impl (R1.run1 dflt (Adv a) fuel s0) >>= _) =
      (R2.run1 dflt (Adv a) fuel s0 >>= _)
    rw [hRun1]
    refine bind_congr fun m => ?_
    rcases m with ⟨b_out, s'⟩ | ⟨_, _, _, _, _⟩
    · dsimp only
      rw [simulateQ_bind, hCd]
      exact bind_congr fun _ => simulateQ_pure _ _
    · exact simulateQ_pure _ _
  · cases m with
    | done b_out s_out =>
      dsimp only [TwoStageCostedReduction.eval2, R1, R2]
      rw [pure_bind, pure_bind, hFin]
    | paused t c p_idx s_p cont =>
      dsimp only [TwoStageCostedReduction.eval2, R1, R2]
      rw [simulateQ_bind, hRes]
      refine bind_congr fun rs => ?_
      rw [simulateQ_bind, hRunFuel]
      exact bind_congr fun pOut => hFin _

private theorem simulateQ_liftPureRed2_phases {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    let Rp := liftPureRed2 MP R
    (∀ ρ : Env [rIn], simulateQ (MP.sim W) (Rp.init.eval ρ) = R.init.eval ρ) ∧
    (∀ ρ : Env [R.σ, Cd.Q], simulateQ (MP.sim W) (Rp.handlePre.eval ρ) = R.handlePre.eval ρ) ∧
    (∀ ρ : Env [R.σ, aOut], simulateQ (MP.sim W) (Rp.chDone.eval ρ) = R.chDone.eval ρ) ∧
    (∀ ρ : Env [R.σ, R.π, rIn2], simulateQ (MP.sim W) (Rp.resume.eval ρ) = R.resume.eval ρ) ∧
    (∀ ρ : Env [R.σ, Cd.Q], simulateQ (MP.sim W) (Rp.handlePost.eval ρ) = R.handlePost.eval ρ) ∧
    (∀ ρ : Env [R.σ, aOut, rIn2], simulateQ (MP.sim W) (Rp.finish.eval ρ) = R.finish.eval ρ) := by
  have hA := Computational.Proofs.ReductionDsl.OpQueryE2EBij.sim_ansOK_raw W MP I
  have hL : ∀ {Γ t} (c : Comp _ I Γ t) (ρ : Env Γ),
      simulateQ (MP.sim W)
        ((Comp.inlR _ (e2eRest ℓ Pt W)
          (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c)).eval ρ) = c.eval ρ :=
    fun c ρ => (congrArg (simulateQ (MP.sim W)) (Comp.inlR_eval (Rt := e2eRest ℓ Pt W) _ ρ)).trans
      (Computational.Proofs.ReductionDsl.OpQuery.simulateQ_liftC_eval hA c ρ)
  exact ⟨fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.init ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.handlePre ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.chDone ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.resume ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.handlePost ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.finish ρ)⟩

private theorem guardPure_liftPureRed2_eval1_and_eval2_eq_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot : ℕ)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ))
    (R_i : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let R0_sat := withCodec2Sat w R_i
    let Rg_sat := withCodec2Sat w (guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R_i)
    let R1 := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) (I := I) MP R0_sat)
    simulateQ (MP.sim (SessG ℓ)) (R1.eval1 Adv () qTot dflt) =
      Rg_sat.eval1 Adv () qTot dflt ∧
    ∀ (m : Mid (BhG S ℓ) Bool R_i.π.denote R_i.σ.denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
      (flip : Bool),
      simulateQ (MP.sim (SessG ℓ)) (R1.eval2 m flip qTot dflt) =
        Rg_sat.eval2 m flip qTot dflt := by
  intro R0_sat Rg_sat R1
  obtain ⟨hi, hpre, hcd, hres, hpost, hfin⟩ :=
    simulateQ_liftPureRed2_phases (W := SessG ℓ) (I := I) MP R0_sat
  have hU := (Computational.Proofs.ReductionDsl.OpQueryE2EBij.sim_ansOK_raw (SessG ℓ) MP I).fwdU
  have hPreG : ∀ ρ : Env [R_i.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q],
      simulateQ (MP.sim (SessG ℓ)) (R1.handlePre.eval ρ) = Rg_sat.handlePre.eval ρ := by
    intro ρ
    let ρ0 : Env [R_i.σ, (e2eTargetGameCodec S ℓ Pt).Q] := ρ
    have hb := qEncBundle32OkE2EE_eval_eq_pure (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) S ℓ ρ0
    change simulateQ (MP.sim (SessG ℓ))
        (if (qEncBundle32OkPureE S ℓ Pt (σ := R_i.σ)).eval ρ0 = true
         then (liftPureRed2 (W := SessG ℓ) (I := I) MP R0_sat).handlePre.eval ρ
         else pure (.inl (((.inl (.inl (.inl ()))) : (e2eTargetGameCodec S ℓ Pt).R.denote),
           Env.get ρ0 .zero))) =
      (if (qEncBundle32OkE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) S ℓ).eval ρ0 = true
       then R_i.handlePre.eval ρ0
       else pure (.inl (((.inl (.inl (.inl ()))) : (e2eTargetGameCodec S ℓ Pt).R.denote),
         Env.get ρ0 .zero)))
    rw [hb]
    split_ifs
    · exact hpre ρ
    · exact simulateQ_pure _ _
  have hPostG : ∀ ρ : Env [R_i.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q],
      simulateQ (MP.sim (SessG ℓ)) (R1.handlePost.eval ρ) = Rg_sat.handlePost.eval ρ := by
    intro ρ
    let ρ0 : Env [R_i.σ, (e2eTargetGameCodec S ℓ Pt).Q] := ρ
    have hb := qEncBundle32OkE2EE_eval_eq_pure (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) S ℓ ρ0
    change simulateQ (MP.sim (SessG ℓ))
        (if (qEncBundle32OkPureE S ℓ Pt (σ := R_i.σ)).eval ρ0 = true
         then (liftPureRed2 (W := SessG ℓ) (I := I) MP R0_sat).handlePost.eval ρ
         else pure (((.inl (.inl (.inl ()))) : (e2eTargetGameCodec S ℓ Pt).R.denote),
           Env.get ρ0 .zero)) =
      (if (qEncBundle32OkE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) S ℓ).eval ρ0 = true
       then R_i.handlePost.eval ρ0
       else pure (((.inl (.inl (.inl ()))) : (e2eTargetGameCodec S ℓ Pt).R.denote),
         Env.get ρ0 .zero))
    rw [hb]
    split_ifs
    · exact hpost ρ
    · exact simulateQ_pure _ _
  have hInitG : ∀ ρ : Env [Ty.unit],
      simulateQ (MP.sim (SessG ℓ)) (R1.init.eval ρ) = Rg_sat.init.eval ρ := hi
  have hCdG : ∀ ρ : Env [R_i.σ, Ty.bool],
      simulateQ (MP.sim (SessG ℓ)) (R1.chDone.eval ρ) = Rg_sat.chDone.eval ρ := hcd
  have hResG : ∀ ρ : Env [R_i.σ, R_i.π, Ty.bool],
      simulateQ (MP.sim (SessG ℓ)) (R1.resume.eval ρ) = Rg_sat.resume.eval ρ := hres
  have hFinG : ∀ ρ : Env [R_i.σ, Ty.bool, Ty.bool],
      simulateQ (MP.sim (SessG ℓ)) (R1.finish.eval ρ) = Rg_sat.finish.eval ρ := hfin
  have hBoth := @simulateQ_twoStage_eval1_eval2_of_eval_eq
    (atomicSig ℓ Pt) (atomicPureOps ℓ Pt)
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    _ _ _ _ _
    (e2eIface ℓ Pt (SessG ℓ) MP I) I
    (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
    .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool R_i.σ R_i.π
    (MP.sim (SessG ℓ)) hU
    R1.init R1.handlePre R1.chDone R1.resume R1.handlePost R1.finish
    Rg_sat.init Rg_sat.handlePre Rg_sat.chDone Rg_sat.resume Rg_sat.handlePost Rg_sat.finish
    hInitG hPreG hCdG hResG hPostG hFinG
  exact ⟨hBoth.1 Adv () qTot dflt, fun m flip => hBoth.2 m flip qTot dflt⟩

namespace Internal

theorem guardPure_liftPureRed2_eval1_and_eval2_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot : ℕ) (hw0 : 0 < w)
    (R0 : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let f := e2eSessionReSampFn ℓ Pt w hw0
    let Rg : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
      guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R0
    let I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ) := reSampI (e2eSessionTargetIface ℓ Pt) f
    let R0_sat : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
      withCodec2Sat w (reSampR2 f R0)
    let Rg_sat : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
      withCodec2Sat w (reSampR2 f Rg)
    let R1 := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) (I := I) MP R0_sat)
    simulateQ (MP.sim (SessG ℓ)) (R1.eval1 Adv () qTot dflt) =
      Rg_sat.eval1 Adv () qTot dflt ∧
    ∀ (m : Mid (BhG S ℓ) Bool R0.π.denote R0.σ.denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
      (flip : Bool),
      simulateQ (MP.sim (SessG ℓ))
        (R1.eval2
          (m : Mid (BhG S ℓ) Bool R1.π.denote R1.σ.denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
          flip qTot dflt) =
        Rg_sat.eval2
          (m : Mid (BhG S ℓ) Bool Rg_sat.π.denote Rg_sat.σ.denote
            (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
          flip qTot dflt :=
  guardPure_liftPureRed2_eval1_and_eval2_eq_gen S ℓ MP w qTot
    (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
    (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R0) Adv dflt

end Internal

open Internal

set_option linter.unusedSimpArgs false in
private theorem prefixRedHalted_baseKeys_inv {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : CryptoWellFormedPrimitivesδ P)
    (b_on : QueryBudget) (qStart qInst k : ℕ) :
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subsP := haltedClampedSubs nInst
      (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart)
    let R_base := prefixRedHalted subsP b_on qStart qInst qep (min k nInst)
    (∀ p ∈ support (R_base.init.eval (.cons () .nil)), DrvBaseKeysInv P p.2.1) ∧
    (∀ (s : (drvHaltedTy subsP).denote) t res, DrvBaseKeysInv P s.1 →
      res ∈ support ((prefixHandlePreHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with
      | .inl (_, s') => DrvBaseKeysInv P s'.1
      | .inr (_, _, s') => DrvBaseKeysInv P s'.1) ∧
    (∀ (s : (drvHaltedTy subsP).denote) p y q, DrvBaseKeysInv P s.1 →
      q ∈ support (R_base.resume.eval (.cons s (.cons p (.cons y .nil)))) →
      DrvBaseKeysInv P q.2.1) ∧
    (∀ (s : (drvHaltedTy subsP).denote) t p, DrvBaseKeysInv P s.1 →
      p ∈ support ((prefixHandlePostHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      DrvBaseKeysInv P p.2.1) := by
  intro nInst subsP R_base
  obtain ⟨h1, h2, h3, h4⟩ := prefixRedHalted_pres_inv subsP b_on qStart qInst qep (min k nInst)
    (DrvBaseKeysInv P)
    (fun bE ρ => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted]
      rw [emptyDrvStateHaltedE_eval, ← liftVal_e2eDrvStateEnc_eq, drvBaseKeysInv_liftVal]
      exact baseKeysInv_empty P)
    (fun σE bE ρ hs => drvSetBitHaltedE_pres_baseKeys σE bE ρ hs)
    (fun σE kqE ρ vOut hs hv => kiStepHaltedClampedC_pres_baseKeys hP qStart b_on σE kqE ρ hs hv)
    (fun bm _ σHE sidE ρ vOut hs hv =>
      localStartHaltedClampedC_pres_baseKeys b_on qStart bm σHE sidE ρ hs hv)
    (fun kE idxOptE σE ρ vOut hs hv => by
      dsimp only [subsP, haltedClampedSubs] at hv
      refine of_mem_support_ret_bind_eval hv fun hv => ?_
      exact of_mem_support_ite_eval hv
        (fun hv => promoteSlotKHaltedC_pres_baseKeys nInst _ _ _ _
          (by simp only [Expr.eval, Expr.v0, Env.get, env_get_zero]; exact hs) hv)
        (fun hv => of_mem_support_ret_eval hv fun hv => by
          rw [hv]
          simp only [Sum.elim, Expr.eval, Expr.v0, Env.get, env_get_zero]
          exact hs))
    (fun kE σE sqE ρ vOut hs hv => extSmStepHaltedC_pres_baseKeys b_on nInst kE σE sqE ρ hs hv)
    (fun σHE idxE sqE ρ vOut hs hv => by
      have hEq := haltedStepLocalSmGenC_drvSt_eq
        (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) (e2eSessionTargetIface ℓ Pt) rfl
        b_on qStart qInst qep σHE idxE sqE ρ hv
      dsimp only [DrvBaseKeysInv] at hs ⊢
      rwa [hEq])
  exact ⟨h1, fun s t res hs hres => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact h2 s t _ hs hres,
    h3, h4⟩

set_option linter.unusedSimpArgs false in
private theorem guardOrig_prefixRedHalted_eval1_and_eval2_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : CryptoWellFormedPrimitivesδ P)
    (b_on : QueryBudget) (qStart qInst k qTot : ℕ)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subsP := haltedClampedSubs nInst
      (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart)
    let R_base := prefixRedHalted subsP b_on qStart qInst qep (min k nInst)
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R_base
    Rg.eval1 Adv () qTot dflt = R_base.eval1 Adv () qTot dflt ∧
    ∀ o ∈ support (R_base.eval1 Adv () qTot dflt), ∀ flip : Bool,
      Rg.eval2 o.2 flip qTot dflt = R_base.eval2 o.2 flip qTot dflt := by
  intro nInst subsP R_base Rg
  have hBase := prefixRedHalted_baseKeys_inv (Pt := Pt) S ℓ P C K qep decT encT hP b_on qStart qInst k
  have hInit : ∀ p ∈ support (R_base.init.eval (.cons () .nil)), DrvBaseKeysInv P p.2.1 := hBase.1
  have hPresPre : ∀ (s : (drvHaltedTy subsP).denote) t res, DrvBaseKeysInv P s.1 →
      res ∈ support ((prefixHandlePreHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with
      | .inl (_, s') => DrvBaseKeysInv P s'.1
      | .inr (_, _, s') => DrvBaseKeysInv P s'.1 := hBase.2.1
  have hPresRes : ∀ (s : (drvHaltedTy subsP).denote) p y q, DrvBaseKeysInv P s.1 →
      q ∈ support (R_base.resume.eval (.cons s (.cons p (.cons y .nil)))) →
      DrvBaseKeysInv P q.2.1 := hBase.2.2.1
  have hPresPost : ∀ (s : (drvHaltedTy subsP).denote) t p, DrvBaseKeysInv P s.1 →
      p ∈ support ((prefixHandlePostHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      DrvBaseKeysInv P p.2.1 := hBase.2.2.2
  clear hBase
  have hPreEq : ∀ (s : R_base.σ.denote) (t : (BhG S ℓ).Domain),
      DrvBaseKeysInv P s.1 →
      Rg.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
        R_base.handlePre.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) := by
    intro s t hs
    change (if (qEncBundle32OkE2EE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
            S ℓ (σ := R_base.σ)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then
        R_base.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))
      else pure (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())), s))) =
      R_base.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))
    rw [qEncBundle32OkE2EE_eval_eq_pure]
    by_cases hp : Bundle32OkProp t
    · have hcond : (qEncBundle32OkPureE S ℓ Pt (σ := R_base.σ)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true := by
        rcases t with (kq | _) | _
        · have hEval := qEncBundle32OkPureE_eval (Pt := Pt) S ℓ 64 (σ := R_base.σ) s
            (.inl (.inl kq))
          rw [e2eTargetGameCodecSat_qenc_inl] at hEval
          rw [hEval]; exact decide_eq_true hp
        · rfl
        · rfl
      rw [hcond]; rfl
    · have hcond : (qEncBundle32OkPureE S ℓ Pt (σ := R_base.σ)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = false := by
        rcases t with (kq | _) | _
        · have hEval := qEncBundle32OkPureE_eval (Pt := Pt) S ℓ 64 (σ := R_base.σ) s
            (.inl (.inl kq))
          rw [e2eTargetGameCodecSat_qenc_inl] at hEval
          rw [hEval]; exact decide_eq_false hp
        · exact absurd trivial hp
        · exact absurd trivial hp
      rw [hcond]; dsimp only [Bool.false_eq_true, ↓reduceIte]
      rcases t with (kq | _) | _
      · let sP : (drvHaltedTy subsP).denote := s
        change pure (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())), sP)) =
          (prefixHandlePreHalted subsP b_on qStart qInst qep (min k nInst)).eval
            (.cons sP (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil))
        rw [prefixHandlePreHalted_eval_ki subsP]
        unfold prefixKiStepHaltedC
        dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted, Comp.eval]
        rw [pure_bind, kiStepHaltedClampedC_eval_bad_qenc hP qStart b_on
            (.fst (.fst .v0)) (.snd .v0) _ kq
          (by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ])
          (by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ]; exact hs)
          hp, pure_bind]
        simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, env_get_zero, env_get_succ]
        exact congrArg (fun p => pure (Sum.inl (Sum.inl (Sum.inl (Sum.inl ())), p))) (Prod.eta sP)
      · exact absurd trivial hp
      · exact absurd trivial hp
  have hPostEq : ∀ (s : R_base.σ.denote) (t : (BhG S ℓ).Domain),
      DrvBaseKeysInv P s.1 →
      Rg.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
        R_base.handlePost.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) := by
    intro s t hs
    change (if (qEncBundle32OkE2EE (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
            S ℓ (σ := R_base.σ)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true then
        R_base.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))
      else pure (Sum.inl (Sum.inl (Sum.inl ())), s)) = _
    rw [qEncBundle32OkE2EE_eval_eq_pure]
    by_cases hp : Bundle32OkProp t
    · have hcond : (qEncBundle32OkPureE S ℓ Pt (σ := R_base.σ)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true := by
        rcases t with (kq | _) | _
        · have hEval := qEncBundle32OkPureE_eval (Pt := Pt) S ℓ 64 (σ := R_base.σ) s
            (.inl (.inl kq))
          rw [e2eTargetGameCodecSat_qenc_inl] at hEval
          rw [hEval]; exact decide_eq_true hp
        · rfl
        · rfl
      rw [hcond]; rfl
    · have hcond : (qEncBundle32OkPureE S ℓ Pt (σ := R_base.σ)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = false := by
        rcases t with (kq | _) | _
        · have hEval := qEncBundle32OkPureE_eval (Pt := Pt) S ℓ 64 (σ := R_base.σ) s
            (.inl (.inl kq))
          rw [e2eTargetGameCodecSat_qenc_inl] at hEval
          rw [hEval]; exact decide_eq_false hp
        · exact absurd trivial hp
        · exact absurd trivial hp
      rw [hcond]; dsimp only [Bool.false_eq_true, ↓reduceIte]
      rcases t with (kq | _) | _
      · let sP : (drvHaltedTy subsP).denote := s
        change pure (Sum.inl (Sum.inl (Sum.inl ())), sP) =
          (prefixHandlePostHalted subsP b_on qStart qInst qep (min k nInst)).eval
            (.cons sP (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl kq))) .nil))
        rw [prefixHandlePostHalted_eval_ki subsP]
        unfold prefixKiStepHaltedC
        dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted, Comp.eval]
        rw [pure_bind, kiStepHaltedClampedC_eval_bad_qenc hP qStart b_on
            (.fst (.fst .v0)) (.snd .v0) _ kq
          (by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ])
          (by simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ]; exact hs)
          hp, pure_bind]
        simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, env_get_zero, env_get_succ]
        exact congrArg (fun p => pure (Sum.inl (Sum.inl (Sum.inl ())), p)) (Prod.eta sP)
      · exact absurd trivial hp
      · exact absurd trivial hp
  have hRun1 : ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (fuel : ℕ)
      (s : R_base.σ.denote),
      DrvBaseKeysInv P s.1 →
      Rg.run1 dflt oa fuel s = R_base.run1 dflt oa fuel s ∧
      ∀ m ∈ support (R_base.run1 dflt oa fuel s),
        match m with
        | .done _ s' => DrvBaseKeysInv P s'.1
        | .paused _ _ _ s' _ => DrvBaseKeysInv P s'.1 := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
        intro fuel s hs
        refine ⟨rfl, fun m hm => ?_⟩
        simp only [TwoStageCostedReduction.run1, construct_pure, support_pure, Set.mem_singleton_iff] at hm
        subst hm; exact hs
    | query_bind q mx ih =>
        intro fuel s hs
        rcases q with u | t
        · simp only [TwoStageCostedReduction.run1, construct_query_bind, Rg, guardOrigPrefixRed2]
          refine ⟨bind_congr fun v => (ih v fuel s hs).1, fun m hm => ?_⟩
          rw [mem_support_bind_iff] at hm
          obtain ⟨v, -, hm'⟩ := hm
          exact (ih v fuel s hs).2 m hm'
        · cases fuel with
          | zero =>
              simp only [TwoStageCostedReduction.run1, construct_query_bind, support_pure,
                Set.mem_singleton_iff]
              exact ⟨rfl, fun m hm => by subst hm; exact hs⟩
          | succ f =>
              simp only [TwoStageCostedReduction.run1, construct_query_bind]
              refine ⟨(congrArg (· >>= _) (hPreEq s t hs)).trans
                (OracleComp.bind_congr_of_forall_mem_support _ fun res hres => ?_), fun m hm => ?_⟩
              · rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
                · exact (ih ((e2eTargetGameCodec S ℓ Pt).rdec t v) f s'
                    (hPresPre s t (.inl (v, s')) hs hres)).1
                · rfl
              · rw [mem_support_bind_iff] at hm
                obtain ⟨res, hres, hm'⟩ := hm
                rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
                · exact (ih ((e2eTargetGameCodec S ℓ Pt).rdec t v) f s'
                    (hPresPre s t (.inl (v, s')) hs hres)).2 m hm'
                · rw [support_pure, Set.mem_singleton_iff] at hm'
                  subst hm'; exact hPresPre s t (.inr (c, p, s')) hs hres
  have hRunFuel : ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (fuel : ℕ)
      (s : R_base.σ.denote),
      DrvBaseKeysInv P s.1 →
      runFuel (C := e2eTargetGameCodec S ℓ Pt) Rg.handlePost dflt oa fuel s =
        runFuel (C := e2eTargetGameCodec S ℓ Pt) R_base.handlePost dflt oa fuel s := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; rfl
    | query_bind q mx ih =>
        intro fuel s hs
        rcases q with u | t
        · simp only [runFuel, construct_query_bind]
          exact bind_congr fun v => ih v fuel s hs
        · cases fuel with
          | zero => rfl
          | succ f =>
              simp only [runFuel, construct_query_bind]
              exact (congrArg (· >>= _) (hPostEq s t hs)).trans
                (OracleComp.bind_congr_of_forall_mem_support _ fun p hp =>
                  ih ((e2eTargetGameCodec S ℓ Pt).rdec t p.1) f p.2 (hPresPost s t p hs hp))
  refine ⟨?_, ?_⟩
  · unfold TwoStageCostedReduction.eval1
    refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨a, s0⟩ hp0 => ?_
    change (Rg.run1 dflt (Adv a) qTot s0 >>= _) = (R_base.run1 dflt (Adv a) qTot s0 >>= _)
    rw [(hRun1 (Adv a) qTot s0 (hInit (a, s0) hp0)).1]
    exact bind_congr fun m => by cases m <;> rfl
  · intro o ho flip
    unfold TwoStageCostedReduction.eval1 at ho
    rw [mem_support_bind_iff] at ho
    obtain ⟨⟨a, s0⟩, hp0, ho⟩ := ho
    rw [mem_support_bind_iff] at ho
    obtain ⟨m, hm, ho⟩ := ho
    have hmInv := (hRun1 (Adv a) qTot s0 (hInit (a, s0) hp0)).2 m hm
    rcases m with ⟨b_out, s'⟩ | ⟨t, c, p_idx, s', cont⟩
    · rw [mem_support_bind_iff] at ho
      obtain ⟨_, -, ho⟩ := ho
      rw [support_pure, Set.mem_singleton_iff] at ho; subst ho; rfl
    · rw [support_pure, Set.mem_singleton_iff] at ho; subst ho
      dsimp only [TwoStageCostedReduction.eval2, Rg, guardOrigPrefixRed2]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun q hq => ?_
      exact congrArg (· >>= _)
        (hRunFuel (cont ((e2eTargetGameCodec S ℓ Pt).rdec t q.1)) qTot q.2
          (hPresRes s' p_idx flip q hmInv hq))

namespace Internal

theorem guardOrigPrefixRed2_eval1_and_eval2_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl (Re.prefixRed k)
    Rg.eval1 Adv () qTot dflt = (Re.prefixRed k).eval1 Adv () qTot dflt ∧
    ∀ o ∈ support ((Re.prefixRed k).eval1 Adv () qTot dflt), ∀ flip : Bool,
      Rg.eval2 o.2 flip qTot dflt = (Re.prefixRed k).eval2 o.2 flip qTot dflt :=
  guardOrig_prefixRedHalted_eval1_and_eval2_eq S ℓ P C K qep decT encT hP
    { b with q_total := min b.q_on b.q_total } qStart qInst k qTot Adv dflt

end Internal

open Internal

private theorem liftVal_drvInsts_len {S : Setup} {ℓ : ℕ} {Pt : Type}
    (d : (e2eDrvStateTy S ℓ).denote) :
    (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.1.length = d.2.2.2.1.length := by
  rw [liftVal_prod_snd, liftVal_prod_snd, liftVal_prod_snd, liftVal_prod_fst, liftVal_list_length]

private theorem unliftVal_drvInsts_len {S : Setup} {ℓ : ℕ} {Pt : Type}
    (y : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote) :
    (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) y).2.2.2.1.length = y.2.2.2.1.length := by
  rw [unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_fst]
  have h := congrArg List.length
    (liftVal_unliftVal (Pt := Pt)
      (t := .list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ)) y.2.2.2.1)
  rwa [liftVal_list_length] at h

private theorem foldr_snoc_idx_len {α β : Type} (step : α → ℕ × List β → β) (ys : List α) :
    (ys.foldr (fun x (acc : ℕ × List β) => (acc.1 + 1, step x acc :: acc.2))
      (0, [])).2.length = ys.length := by
  induction ys with
  | nil => rfl
  | cons _ ys ih => simp only [List.foldr, List.length_cons, ih]

set_option linter.unusedSimpArgs false in
private theorem kiStepHaltedClampedC_pres_instsLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE' : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.keyIndQT S))
    (ρ : Env Γ)
    (vOut' : (Ty.prod (e2eTargetGameCodec S ℓ Pt).R (drvTy S ℓ Pt)).denote)
    (hs : (σE'.eval ρ).2.2.2.1.length ≤ min qStart (min b_on.q_total S.N_send_tot) + 1)
    (hv' : vOut' ∈ support ((kiStepHaltedClampedC qStart b_on σE' kqE).eval ρ)) :
    vOut'.2.2.2.2.1.length ≤ min qStart (min b_on.q_total S.N_send_tot) + 1 := by
  unfold kiStepHaltedClampedC at hv'; dsimp only [Comp.eval] at hv'
  rw [mem_support_bind_iff] at hv'; obtain ⟨r0, hr0, hv'⟩ := hv'
  rw [support_pure, Set.mem_singleton_iff] at hv'
  rw [hv']
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)
  let xArg := unliftVal (Pt := Pt) (t := argTy) (σE'.eval ρ, kqE.eval ρ)
  rw [lift1Comp_eval (a := argTy) (.pair σE' kqE) (kiStepBodyClampedC (Pt := Pt) qStart b_on) ρ xArg
    (liftVal_unliftVal (t := argTy) _).symm, support_map] at hr0
  obtain ⟨⟨kr, d'⟩, hd', hr0Eq⟩ := hr0
  have hr0_2 : r0.2 = liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d' := by
    rw [← hr0Eq, liftVal_prod_snd]
  have hx1 : xArg.1.2.2.2.1.length = (σE'.eval ρ).2.2.2.1.length := by
    dsimp only [xArg, argTy]; rw [unliftVal_prod_fst, unliftVal_drvInsts_len]
  unfold kiStepBodyClampedC at hd'
  change r0.2.2.2.2.1.length ≤ _
  rw [hr0_2, liftVal_drvInsts_len]
  refine of_mem_support_ite_eval hd'
    (fun hd' => by
      refine of_mem_support_bind_eval hd' fun _ _ hd' => ?_
      refine of_mem_support_ret_eval hd' fun hd' => ?_
      simp only [Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get, env_get_zero, env_get_succ] at hd'
      injection hd' with _ hdEq
      rw [hdEq]
      unfold bhE2EMirrorE eLet
      simp only [Expr.eval, eval_v_refl, eval_v_cons, drvSetStE, Env.get, env_get_zero]
      rw [hx1]; exact hs)
    (fun hd' => by
      refine of_mem_support_ret_eval hd' fun hd' => ?_
      simp only [Expr.eval, Expr.v0, eval_v_refl, eval_v_cons, Env.get, env_get_zero, env_get_succ] at hd'
      injection hd' with _ hdEq
      rw [hdEq, hx1]; exact hs)

set_option linter.unusedSimpArgs false in
private theorem localStartHaltedClampedC_pres_instsLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (qStart : ℕ) (bm : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE' : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (_root_.ReductionDsl.sidT S))
    (ρ : Env Γ)
    (vOut' : (Ty.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote)
    (hs : (σHE'.eval ρ).1.2.2.2.1.length ≤ min qStart (min b_on.q_total S.N_send_tot) + 1)
    (hv' : vOut' ∈ support ((localStartHaltedClampedC b_on qStart bm σHE' sidE).eval ρ)) :
    vOut'.2.1.2.2.2.1.length ≤ min qStart (min b_on.q_total S.N_send_tot) + 1 := by
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  unfold localStartHaltedClampedC at hv'; dsimp only [Comp.eval, Expr.eval] at hv'
  rw [pure_bind, mem_support_bind_iff] at hv'; obtain ⟨rBody, hrBody, hv'⟩ := hv'
  let τ1 : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt)))
      (_root_.ReductionDsl.sidT S)
  let ρ1 : Env (τ1 :: _) := .cons (t := τ1) (σHE'.eval ρ, sidE.eval ρ) ρ
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)
  let xArg := unliftVal (Pt := Pt) (t := argTy) ((σHE'.eval ρ).1, sidE.eval ρ)
  rw [lift1Comp_eval (a := argTy) _ (localStartBodyClampedC (Pt := Pt) b_on qStart bm) ρ1 xArg
    (liftVal_unliftVal (t := argTy) _).symm, support_map] at hrBody
  obtain ⟨⟨⟨idx?, d'⟩, pqr?⟩, hd', hrBodyEq⟩ := hrBody
  have hrB12 : rBody.1.2 = liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d' := by
    rw [← hrBodyEq, liftVal_prod_fst, liftVal_prod_snd]
  have hx1 : xArg.1.2.2.2.1.length = (σHE'.eval ρ).1.2.2.2.1.length := by
    dsimp only [xArg, argTy]; rw [unliftVal_prod_fst, unliftVal_drvInsts_len]
  have hdLen : d'.2.2.2.1.length ≤ nInst + 1 := by
    unfold localStartBodyClampedC at hd'
    refine of_mem_support_caseOpt_eval hd'
      (fun hd' => by
        refine of_mem_support_ret_eval hd' fun hd' => ?_
        simp only [Expr.eval, eval_v_refl, eval_v_cons, Env.get, env_get_zero] at hd'
        injection hd' with hp1 _; injection hp1 with _ hdEq
        rw [hdEq, hx1]; exact hs)
      (fun _ hd' => by
        refine of_mem_support_bind_eval hd' fun _ _ hd' => ?_
        refine of_mem_support_ite_eval hd'
          (fun hd' => by
            refine of_mem_support_bind_eval hd' fun _ _ hd' => ?_
            refine of_mem_support_bind_eval hd' fun _ _ hd' => ?_
            refine of_mem_support_bind_eval hd' fun resSpk hSpk hd' => ?_
            refine of_mem_support_ret_eval hd' fun hd' => ?_
            unfold finishStartSpkC at hSpk
            refine of_mem_support_ret_eval hSpk fun hSpk => ?_
            injection hd' with hp1 _
            dsimp only [Expr.eval, Env.get] at hp1
            have hdEq : d' = resSpk.2 := congrArg Prod.snd hp1
            rw [hdEq, hSpk]
            unfold finishStartSpkGenE eLet eCaseOpt v
            simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero, env_get_succ]
            split
            · simp only [drvSetStE, Expr.eval, Env.get, env_get_zero, hx1]; exact hs
            · split
              · simp only [drvSetStE, Expr.eval, Env.get, env_get_zero, hx1]; exact hs
              · unfold drvSetInstsAndMetaE Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSnocE
                  eLet drvInsts v
                simp only [Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, env_get_zero, env_get_succ,
                  List.length_append, List.length_singleton, List.length_take]
                omega)
          (fun hd' => by
            refine of_mem_support_ret_eval hd' fun hd' => ?_
            simp only [Expr.eval, eval_v_refl, eval_v_cons, Env.get, env_get_zero,
              env_get_succ] at hd'
            injection hd' with hp1 _; injection hp1 with _ hdEq
            rw [hdEq]; simp only [drvSetStE, Expr.eval, Env.get, env_get_zero, hx1]; exact hs))
  rw [support_pure, Set.mem_singleton_iff] at hv'
  have hv21 : vOut'.2.1 = rBody.1.2 := by rw [hv']; rfl
  rw [hv21, hrB12, liftVal_drvInsts_len]
  exact hdLen

set_option linter.unusedSimpArgs false in
private theorem extSmStepHaltedC_pres_instsLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (σE' : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (smQT (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ)
    (vOut' : (Ty.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (drvTy S ℓ Pt)).denote)
    (hs : (σE'.eval ρ).2.2.2.1.length ≤ nInst + 1)
    (hv' : vOut' ∈ support ((extSmStepHaltedC b_on nInst kE σE' sqE).eval ρ)) :
    vOut'.2.2.2.2.1.length ≤ nInst + 1 := by
  unfold extSmStepHaltedC at hv'
  let argTy : Ty (e2eSig ℓ) := .prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)
  let xArg := unliftVal (Pt := Pt) (t := argTy) (kE.eval ρ, (σE'.eval ρ, sqE.eval ρ))
  rw [lift1Comp_eval (a := argTy) (.pair kE (.pair σE' sqE)) _ ρ xArg
    (liftVal_unliftVal (t := argTy) _).symm, support_map] at hv'
  obtain ⟨⟨sr, d'⟩, hd', hvEq⟩ := hv'
  have hext : d'.2.2.2.1 = xArg.2.1.2.2.2.1 := by
    unfold extSmStepC letV caseOptV bindV at hd'
    refine of_mem_support_ret_bind_eval hd' fun hd' => ?_
    refine of_mem_support_ite_eval hd'
      (fun h => of_mem_support_ret_eval h fun h => by
        simp only [Expr.eval, Expr.v0, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero,
          env_get_succ] at h
        injection h with _ he; rw [he])
      fun hd' => of_mem_support_caseOpt_eval hd'
        (fun h => of_mem_support_ret_eval h fun h => by
          simp only [Expr.eval, Expr.v0, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero,
            env_get_succ] at h
          injection h with _ he; rw [he])
        fun _ hd' => of_mem_support_caseOpt_eval hd'
          (fun h => of_mem_support_ret_eval h fun h => by
            simp only [Expr.eval, Expr.v0, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero,
              env_get_succ] at h
            injection h with _ he; rw [he])
          fun _ hd' => of_mem_support_ite_eval hd'
            (fun h => of_mem_support_ret_eval h fun h => by
              simp only [Expr.eval, Expr.v0, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero,
                env_get_succ] at h
              injection h with _ he; rw [he]; unfold drvSetInstMetaE eLet v drvInsts
              simp only [Expr.eval, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero,
                env_get_succ])
            fun hd' => of_mem_support_caseOpt_eval hd'
              (fun h => of_mem_support_ret_eval h fun h => by
                simp only [Expr.eval, Expr.v0, v, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero,
                  env_get_succ] at h
                injection h with _ he; rw [he])
              fun _ hd' => of_mem_support_bind_eval hd' fun _ _ hd' =>
                of_mem_support_ret_eval hd' fun hd' => by
                  simp only [Expr.eval, Expr.v0, v, Ext.wk, Ext.refl, Ext.step, Env.get,
                    env_get_zero, env_get_succ] at hd'
                  injection hd' with _ he; rw [he]; unfold drvSetInstMetaE eLet v drvInsts
                  simp only [Expr.eval, Ext.wk, Ext.refl, Ext.step, Env.get, env_get_zero,
                    env_get_succ]
  rw [← hvEq]
  change (liftVal (Pt := Pt) (t := .prod _ (e2eDrvStateTy S ℓ)) (sr, d')).2.2.2.2.1.length ≤ _
  rw [liftVal_prod_snd, liftVal_drvInsts_len, hext]
  dsimp only [xArg, argTy]; rw [unliftVal_prod_snd, unliftVal_prod_fst, unliftVal_drvInsts_len]; exact hs

set_option linter.unusedSimpArgs false in
private theorem haltedStepLocalSmGenC_pres_instsLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (qStart qInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE' : Expr (atomicE2EOps ℓ P C K decT encT) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (atomicSmQT ℓ Pt))
    (ρ : Env Γ)
    (vOut' : (Ty.prod (atomicSmRT ℓ Pt) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote)
    (hs : (σHE'.eval ρ).1.2.2.2.1.length ≤ min qStart (min b_on.q_total S.N_send_tot) + 1)
    (hv' : vOut' ∈ support
      ((haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
        (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep σHE' idxE sqE).eval ρ)) :
    vOut'.2.1.2.2.2.1.length ≤ min qStart (min b_on.q_total S.N_send_tot) + 1 := by
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let ops := haltedDrStepOps (Pt := Pt) ℓ P C K decT encT
  unfold haltedStepLocalSmGenC at hv'
  refine of_mem_support_ret_bind_eval hv' fun hv' => ?_
  refine of_mem_support_ret_bind_eval hv' fun hv' => ?_
  let topT : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt))
  let ρIn : Env (topT :: Γ) := .cons (t := topT) (σHE'.eval ρ, (idxE.eval ρ, sqE.eval ρ)) ρ
  let xIn := unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ)
    ((σHE'.eval ρ).1, (idxE.eval ρ, sqE.eval ρ))
  let prepArgE : Expr (atomicE2EOps ℓ P C K decT encT) (topT :: Γ)
      (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) :=
    .pair (.fst (.fst .v0)) (.snd .v0)
  let prepAppE : Expr (atomicE2EOps ℓ P C K decT encT) (topT :: Γ)
      (liftTy (Pt := Pt) (prepLocalSmOutTy S ℓ)) :=
    ops.appLiftE (prepLocalSmE2EE (S := S) nInst b_on.q_total b_on.q_total) prepArgE
  have harg : prepArgE.eval ρIn =
      liftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) xIn := by
    simp only [prepArgE, Expr.eval, Expr.v0, Env.get, env_get_zero, ρIn]
    exact (liftVal_unliftVal (t := prepLocalSmInTy S ℓ) _).symm
  have happ := ops.appLiftE_eval (prepLocalSmE2EE (S := S) nInst b_on.q_total b_on.q_total)
    prepArgE ρIn xIn harg
  change vOut' ∈ support ((Comp.caseSum .v0 _ _).eval (.cons (prepAppE.eval ρIn) ρIn)) at hv'
  rcases hprep : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst b_on.q_total b_on.q_total).eval (.cons xIn .nil) with
      ⟨r0, d'⟩ | act
  · rw [hprep] at happ
    rw [happ, show liftVal (Pt := Pt) (t := prepLocalSmOutTy S ℓ) (Sum.inl (r0, d')) =
        Sum.inl (liftVal (Pt := Pt) r0, liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d') from rfl] at hv'
    simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, env_get_zero, support_pure,
      Set.mem_singleton_iff] at hv'
    rw [hv']
    simp only [Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ, ρIn]
    rw [liftVal_drvInsts_len, prepLocalSmE2EE_inl_insts_eq nInst b_on.q_total b_on.q_total xIn hprep]
    dsimp only [xIn, prepLocalSmInTy]; rw [unliftVal_prod_fst, unliftVal_drvInsts_len]; exact hs
  · rw [hprep] at happ
    rw [happ, show liftVal (Pt := Pt) (t := prepLocalSmOutTy S ℓ) (Sum.inr act) =
        Sum.inr (liftVal (Pt := Pt) act) from rfl] at hv'
    simp only [Comp.eval, Expr.eval, Expr.v0, Env.get, env_get_zero, pure_bind, mem_support_bind_iff] at hv'
    obtain ⟨_, -, hv'⟩ := hv'
    rw [support_pure, Set.mem_singleton_iff] at hv'
    rw [hv']
    simp only [Expr.eval, Expr.v0, Expr.v2, Expr.v4, Env.get, env_get_zero, env_get_succ, ρIn]
    rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) nInst) _ _
        (unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ) _)
        (liftVal_unliftVal (t := finishLocalSmInTy S ℓ) _).symm, liftVal_drvInsts_len]
    unfold finishLocalSmE2EE Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listSetE
    simp only [Expr.eval, Expr.v0, Expr.v1, Env.get, env_get_zero, env_get_succ]
    rw [foldr_snoc_idx_len, List.length_take]; omega

set_option linter.unusedSimpArgs false in
private theorem prefixRedHalted_instsLen_inv {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (qStart qInst k : ℕ) :
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subsP := haltedClampedSubs nInst
      (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart)
    let R_base := prefixRedHalted subsP b_on qStart qInst qep (min k nInst)
    (∀ p ∈ support (R_base.init.eval (.cons () .nil)),
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst p.2) ∧
    (∀ (s : (drvHaltedTy subsP).denote) t res, InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      res ∈ support ((prefixHandlePreHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with
      | .inl (_, s') => InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s'
      | .inr (_, _, s') => InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s') ∧
    (∀ (s : (drvHaltedTy subsP).denote) p y q, InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      q ∈ support (R_base.resume.eval (.cons s (.cons p (.cons y .nil)))) →
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst q.2) ∧
    (∀ (s : (drvHaltedTy subsP).denote) t p, InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      p ∈ support ((prefixHandlePostHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst p.2) := by
  intro nInst subsP R_base
  obtain ⟨h1, h2, h3, h4⟩ := prefixRedHalted_pres_inv subsP b_on qStart qInst qep (min k nInst)
    (fun (d : (drvTy S ℓ Pt).denote) => d.2.2.2.1.length ≤ nInst + 1)
    (fun bE ρ => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted, emptyDrvStateHaltedE, Expr.eval]
      exact Nat.zero_le _)
    (fun σE bE ρ hs => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted]
      unfold drvSetBitHaltedE
      let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) .bool
      let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, bE.eval ρ)
      rw [lift1Expr_eval (a := argTy) (.pair σE bE) _ ρ xArg
        (liftVal_unliftVal (t := argTy) _).symm, liftVal_drvInsts_len]
      unfold drvSetBitE; simp only [Expr.eval, Env.get, env_get_zero, xArg, argTy]
      rw [unliftVal_prod_fst, unliftVal_drvInsts_len]; exact hs)
    (fun σE kqE ρ vOut hs hv =>
      kiStepHaltedClampedC_pres_instsLen S ℓ P C K decT encT b_on qStart σE kqE ρ vOut hs hv)
    (fun bm _ σHE sidE ρ vOut hs hv =>
      localStartHaltedClampedC_pres_instsLen S ℓ P C K decT encT b_on qStart bm σHE sidE ρ vOut hs hv)
    (fun kE idxOptE σE ρ vOut hs hv => by
      dsimp only [subsP, haltedClampedSubs, prefixSubprogramsHalted] at hv
      let σE' : Expr (atomicE2EOps ℓ P C K decT encT) _ (drvTy S ℓ Pt) := σE
      refine of_mem_support_ret_bind_eval hv fun hv => ?_
      refine of_mem_support_ite_eval hv (fun hv => ?_) (fun hv => ?_)
      · unfold promoteSlotKHaltedC at hv
        let argTy : Ty (e2eSig ℓ) := .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
        let xArg := unliftVal (Pt := Pt) (t := argTy) (kE.eval ρ, (idxOptE.eval ρ, σE'.eval ρ))
        have hxPair :
            (Expr.pair (Expr.fst .v0) (Expr.pair (Expr.fst (.snd .v0)) (Expr.snd (.snd .v0))) :
              Expr (atomicE2EOps ℓ P C K decT encT) _ _).eval
              (.cons ((Expr.pair kE (.pair idxOptE σE')).eval ρ) ρ) =
            liftVal (Pt := Pt) (t := argTy) xArg := by
          simp only [Expr.eval, Expr.v0, Env.get, env_get_zero]
          exact (liftVal_unliftVal (t := argTy) _).symm
        erw [lift1Comp_eval (a := argTy) _ _ _ xArg hxPair, support_map] at hv
        obtain ⟨res, hres, hvEq⟩ := hv
        unfold promoteSlotKC at hres; dsimp only [Comp.eval] at hres
        rw [support_pure, Set.mem_singleton_iff] at hres
        have hxσ : xArg.2.2.2.2.2.1.length = (σE'.eval ρ).2.2.2.1.length := by
          dsimp only [xArg, argTy]
          rw [unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_drvInsts_len]
        have hProm : Sum.elim (fun p => p.2.2.2.2.1.length) (fun p => p.2.2.2.2.2.1.length) res ≤
            nInst + 1 := by
          rw [hres]; unfold promoteSlotKE eLet eCaseOpt v
          simp only [ext_refl_wk, ext_step_wk, drvInsts, Expr.v0, Expr.eval, Env.get, env_get_zero,
            env_get_succ]
          split_ifs with hlt
          · split
            · simp only [Sum.elim, drvSetInstsAndPausedE, eLet, v, ext_refl_wk, ext_step_wk,
                drvInsts, Expr.eval, Env.get, env_get_zero, env_get_succ, hxσ]
              exact hs
            · simp only [Sum.elim, drvSetInstsAndPausedE,
                Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE, eLet, v, ext_refl_wk,
                ext_step_wk, drvInsts, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get, env_get_zero,
                env_get_succ]
              rw [foldr_snoc_idx_len, List.length_take]; omega
          · simp only [Sum.elim]
            rw [hxσ]
            exact hs
        rw [← hvEq]
        rcases res with ⟨idx1, d'⟩ | ⟨ctx1, idx2, d'⟩
        · change (liftVal (Pt := Pt) (t := .prod (.opt .nat) (e2eDrvStateTy S ℓ)) (idx1, d')).2.2.2.2.1.length ≤ _
          rw [liftVal_prod_snd, liftVal_drvInsts_len]; exact hProm
        · change (liftVal (Pt := Pt) (t := .prod _ (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))
            (ctx1, (idx2, d'))).2.2.2.2.2.1.length ≤ _
          rw [liftVal_prod_snd, liftVal_prod_snd, liftVal_drvInsts_len]; exact hProm
      · refine of_mem_support_ret_eval hv fun hv => ?_
        rw [hv]
        simp only [Sum.elim, Expr.eval, Expr.v0, Env.get, env_get_zero]
        exact hs)
    (fun kE σE sqE ρ vOut hs hv =>
      extSmStepHaltedC_pres_instsLen S ℓ P C K decT encT b_on nInst kE σE sqE ρ vOut hs hv)
    (fun σHE idxE sqE ρ vOut hs hv =>
      haltedStepLocalSmGenC_pres_instsLen S ℓ P C K qep decT encT b_on qStart qInst σHE idxE sqE ρ vOut hs hv)
  exact ⟨h1, fun s t res hs hres => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact h2 s t _ hs hres,
    h3, h4⟩

set_option linter.unusedSimpArgs false in
private theorem guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2_aux {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b_on : QueryBudget) (qStart qInst k w qTot : ℕ) (hw0 : 0 < w)
    (hwInst : min qStart (min b_on.q_total S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let subsP := haltedClampedSubs nInst
      (prefixSubprogramsHalted (Pt := Pt) S ℓ P C K decT encT qStart)
    let R_base := prefixRedHalted subsP b_on qStart qInst qep (min k nInst)
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R_base
    let f := e2eSessionReSampFn ℓ Pt w hw0
    (withCodec2Sat w (reSampR2 f Rg)).eval1 Adv () qTot dflt =
      (reSampR2 f Rg).eval1 Adv () qTot dflt ∧
    ∀ o ∈ support ((reSampR2 f Rg).eval1 Adv () qTot dflt), ∀ flip : Bool,
      (withCodec2Sat w (reSampR2 f Rg)).eval2 o.2 flip qTot dflt =
        (reSampR2 f Rg).eval2 o.2 flip qTot dflt := by
  intro nInst subsP R_base Rg f
  have hcSupp : ∀ n (u : unifSpec.Range n), u ∈ support ((e2eSessionTargetIface ℓ Pt).fwdU n) :=
    fun n u => mem_support_query (spec := unifSpec + SessG ℓ) (Sum.inl n) u
  have hfSupp : ∀ s x,
      support (f s x) ⊆ support ((e2eSessionTargetIface ℓ Pt).smp.samp s x) := by
    intro s x v hv
    change v ∈ support (Computational.Proofs.WordRAM.Form1.ReSampModelLink.atomicSampFn ℓ Pt w hw0 s x) at hv
    rwa [support_eq_of_evalDistEq
      (Computational.Proofs.WordRAM.Form1.ReSampModelLink.atomicSampFn_deq ℓ Pt w hw0 s x)] at hv
  have hSuppSub : ∀ {Γ t}
      (c : Comp (atomicE2EOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ Pt) Γ t) (ρ : Env Γ),
      support ((reSampC f c).eval ρ) ⊆ support (c.eval ρ) := by
    intro Γ t c
    induction c with
    | ret _ => intro _; exact Set.Subset.rfl
    | sample s e =>
        intro ρ v hv
        dsimp only [reSampC, Comp.eval, reSampI, Iface.liftP] at hv ⊢
        have hSim : ∀ {α} (p : ProbComp α),
            support (simulateQ (e2eSessionTargetIface ℓ Pt).fwdU p) = support p := by
          intro α p
          induction p using OracleComp.inductionOn with
          | pure _ => simp
          | query_bind n mx ih =>
              ext x; simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
              exact ⟨fun ⟨u, _, hx⟩ => ⟨u, mem_support_query n u, ih u ▸ hx⟩,
                fun ⟨u, _, hx⟩ => ⟨u, hcSupp n u, (ih u).symm ▸ hx⟩⟩
        rw [hSim] at hv ⊢
        exact hfSupp s (e.eval ρ) hv
    | query _ _ => intro _; exact Set.Subset.rfl
    | bind c1 c2 ih1 ih2 =>
        intro ρ v hv; dsimp only [reSampC, Comp.eval] at hv ⊢
        rw [mem_support_bind_iff] at hv ⊢
        obtain ⟨x, hx, hv⟩ := hv
        exact ⟨x, ih1 ρ hx, ih2 (.cons x ρ) hv⟩
    | ite _ c1 c2 ih1 ih2 =>
        intro ρ; dsimp only [reSampC, Comp.eval]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
    | caseOpt e c1 c2 ih1 ih2 =>
        intro ρ; dsimp only [reSampC, Comp.eval]
        cases e.eval ρ with | none => exact ih1 ρ | some x => exact ih2 (.cons x ρ)
    | caseSum e c1 c2 ih1 ih2 =>
        intro ρ; dsimp only [reSampC, Comp.eval]
        cases e.eval ρ with | inl x => exact ih1 (.cons x ρ) | inr y => exact ih2 (.cons y ρ)
    | iter n e body ih =>
        intro ρ; dsimp only [reSampC, Comp.eval]
        suffices ∀ m acc, support (iterM (fun a => (reSampC f body).eval (.cons a ρ)) m acc) ⊆
            support (iterM (fun a => body.eval (.cons a ρ)) m acc) from this n (e.eval ρ)
        intro m; induction m with
        | zero => intro _; exact Set.Subset.rfl
        | succ _ ihm =>
            intro acc v hv; dsimp only [iterM] at hv ⊢
            rw [mem_support_bind_iff] at hv ⊢
            obtain ⟨a', ha', hv⟩ := hv
            exact ⟨a', ih (.cons acc ρ) ha', ihm a' hv⟩
    | findM K l p ih =>
        intro ρ; dsimp only [reSampC, Comp.eval]
        suffices ∀ xs, support (findML (fun x => (reSampC f p).eval (.cons x ρ)) xs) ⊆
            support (findML (fun x => p.eval (.cons x ρ)) xs) from this ((l.eval ρ).take K)
        intro xs; induction xs with
        | nil => exact Set.Subset.rfl
        | cons x _ ihxs =>
            intro v hv; dsimp only [findML] at hv ⊢; rw [mem_support_bind_iff] at hv ⊢
            obtain ⟨b0, hb0, hv⟩ := hv
            refine ⟨b0, ih (.cons x ρ) hb0, ?_⟩
            cases b0 <;> [exact ihxs hv; exact hv]
    | anyM K l p ih =>
        intro ρ; dsimp only [reSampC, Comp.eval]
        suffices ∀ xs, support (anyML (fun x => (reSampC f p).eval (.cons x ρ)) xs) ⊆
            support (anyML (fun x => p.eval (.cons x ρ)) xs) from this ((l.eval ρ).take K)
        intro xs; induction xs with
        | nil => exact Set.Subset.rfl
        | cons x _ ihxs =>
            intro v hv; dsimp only [anyML] at hv ⊢; rw [mem_support_bind_iff] at hv ⊢
            obtain ⟨b0, hb0, hv⟩ := hv
            refine ⟨b0, ih (.cons x ρ) hb0, ?_⟩
            cases b0 <;> [exact ihxs hv; exact hv]
    | mapM K l g ih =>
        intro ρ; dsimp only [reSampC, Comp.eval]
        suffices ∀ xs, support (mapML (fun x => (reSampC f g).eval (.cons x ρ)) xs) ⊆
            support (mapML (fun x => g.eval (.cons x ρ)) xs) from this ((l.eval ρ).take K)
        intro xs; induction xs with
        | nil => exact Set.Subset.rfl
        | cons x _ ihxs =>
            intro v hv; dsimp only [mapML] at hv ⊢; rw [mem_support_bind_iff] at hv ⊢
            obtain ⟨y, hy, hv⟩ := hv; rw [mem_support_bind_iff] at hv
            obtain ⟨ys, hys, hv⟩ := hv
            refine ⟨y, ih (.cons x ρ) hy, ?_⟩
            rw [mem_support_bind_iff]; exact ⟨ys, ihxs hys, hv⟩
    | consumeFirstM K l p mk ih =>
        intro ρ; dsimp only [reSampC, Comp.eval]
        suffices ∀ xs, support (_root_.ReductionDsl.consumeFirstML
            (fun x => (reSampC f p).eval (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs) ⊆
            support (_root_.ReductionDsl.consumeFirstML
              (fun x => p.eval (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs) from
          this ((l.eval ρ).take K)
        intro xs; induction xs with
        | nil => exact Set.Subset.rfl
        | cons x _ ihxs =>
            intro v hv; dsimp only [_root_.ReductionDsl.consumeFirstML] at hv ⊢
            rw [mem_support_bind_iff] at hv ⊢
            obtain ⟨b0, hb0, hv⟩ := hv
            refine ⟨b0, ih (.cons x ρ) hb0, ?_⟩
            cases b0
            · simp only [Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hv ⊢
              obtain ⟨q', hq', hv⟩ := hv; exact ⟨q', ihxs hq', hv⟩
            · exact hv
    | foldM K l z g ih =>
        intro ρ; dsimp only [reSampC, Comp.eval]
        suffices ∀ xs acc, support (foldML (fun x a => (reSampC f g).eval (.cons x (.cons a ρ))) acc xs) ⊆
            support (foldML (fun x a => g.eval (.cons x (.cons a ρ))) acc xs) from
          this ((l.eval ρ).take K) (z.eval ρ)
        intro xs; induction xs with
        | nil => intro _; exact Set.Subset.rfl
        | cons x _ ihxs =>
            intro acc v hv; dsimp only [foldML] at hv ⊢; rw [mem_support_bind_iff] at hv ⊢
            obtain ⟨acc', hacc', hv⟩ := hv
            exact ⟨acc', ih (.cons x (.cons acc ρ)) hacc', ihxs acc' hv⟩
  have hLenPres := prefixRedHalted_instsLen_inv S ℓ P C K qep decT encT b_on qStart qInst k
  have hGetNone : ∀ (L idx : ℕ), L ≤ idx →
      ∀ (ys : List (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ).denote),
        (ys.foldr (fun x (acc : ℕ × Option _) =>
          (acc.1 + 1, if decide (acc.1 + 1 + idx = L) = true then some x else acc.2)) (0, none)).2 =
        none := by
    intro L idx hle ys; induction ys with
    | nil => rfl
    | cons _ ys ih =>
        dsimp only [List.foldr]; rw [decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
  have hStepFromBase : ∀ (s : (drvHaltedTy subsP).denote) (i : ℕ) (sq : (SessG ℓ).Domain),
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      (reSampR2 f R_base).handlePre.eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr (i, sq))) .nil)) =
        (reSampR2 f R_base).handlePre.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil)) ∧
      (reSampR2 f R_base).handlePost.eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr (i, sq))) .nil)) =
        (reSampR2 f R_base).handlePost.eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil)) := by
    intro s i sq hs
    by_cases hi : i ≤ 2 ^ (w - 2)
    · rw [e2eTargetGameCodecSat_qenc_inr_eq_of_le S ℓ Pt w hi sq]
      exact ⟨rfl, rfl⟩
    · let s' : (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))).denote := s
      have hs' : s'.1.2.2.2.1.length ≤ nInst + 1 := hs
      have hi1 : s'.1.2.2.2.1.length ≤ min i (2 ^ (w - 2)) := by
        rw [Nat.min_eq_right (by omega)]; exact hs'.trans hwInst
      have hi2 : s'.1.2.2.2.1.length ≤ i := hi1.trans (Nat.min_le_left _ _)
      have hne1 : decide (min i (2 ^ (w - 2)) = min k nInst) = false := by
        rw [Nat.min_eq_right (by omega)]
        have : min k nInst ≤ nInst := Nat.min_le_right _ _
        exact decide_eq_false (by omega)
      have hne2 : decide (i = min k nInst) = false := by
        have : min k nInst ≤ nInst := Nat.min_le_right _ _
        exact decide_eq_false (by omega)
      have hSmGe : ∀ idx : ℕ, s'.1.2.2.2.1.length ≤ idx →
          (reSampC f (subsP.haltedStepLocalSmC b_on qStart qInst qep
            (Γ := [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subsP,
              (e2eTargetGameCodec S ℓ Pt).Q]) .v1 (.fst .v0) (.snd .v0))).eval
            (.cons (idx, smQenc sq) (.cons s (.cons (Sum.inr (idx, smQenc sq)) .nil))) =
          pure ((none, (none, none)), s) := by
        intro idx hidx
        let ops := haltedDrStepOps (Pt := Pt) ℓ P C K decT encT
        change (reSampC f (haltedStepLocalSmGenC ops (e2eSessionTargetIface ℓ Pt) rfl
          b_on qStart qInst qep
          (Γ := [Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
            Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)),
            (e2eTargetGameCodec S ℓ Pt).Q]) .v1 (.fst .v0) (.snd .v0))).eval
          (.cons (idx, smQenc sq) (.cons s' (.cons (Sum.inr (idx, smQenc sq)) .nil))) =
          pure ((none, (none, none)), s')
        unfold haltedStepLocalSmGenC
        simp only [reSampC, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Ext.wk, Ext.refl, Ext.step,
          Env.get, env_get_zero, env_get_succ, pure_bind]
        let xIn := unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (s'.1, (idx, smQenc sq))
        let ρTop : Env [Ty.prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt)),
            Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
            Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)),
            (e2eTargetGameCodec S ℓ Pt).Q] :=
          .cons (s', (idx, smQenc sq))
            (.cons (idx, smQenc sq)
              (.cons s' (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) (Sum.inr (idx, smQenc sq)) .nil)))
        have hArgIn : (Expr.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)) :
            Expr (atomicE2EOps ℓ P C K decT encT) _ _).eval ρTop =
            liftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) xIn := by
          simp only [Expr.eval, Env.get, env_get_zero, ρTop]
          exact (liftVal_unliftVal (t := prepLocalSmInTy S ℓ) _).symm
        have happ := ops.appLiftE_eval (prepLocalSmE2EE (S := S) nInst b_on.q_total b_on.q_total)
          (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero))) ρTop xIn hArgIn
        have hxLen : xIn.1.2.2.2.1.length ≤ idx := by
          dsimp only [xIn, prepLocalSmInTy]
          rw [unliftVal_prod_fst, unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd,
            unliftVal_prod_fst]
          have h := congrArg List.length
            (liftVal_unliftVal (Pt := Pt)
              (t := .list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ)) s'.1.2.2.2.1)
          rw [liftVal_list_length] at h
          exact h.le.trans hidx
        have hx2 : xIn.2.1 = idx := by
          dsimp only [xIn, prepLocalSmInTy]
          rw [unliftVal_prod_snd, unliftVal_prod_fst]
          exact unliftVal_liftVal (Pt := Pt) (t := .nat) idx
        have hPrep : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
            (decT := decT) (encT := encT) nInst b_on.q_total b_on.q_total).eval (.cons xIn .nil) =
            .inl ((none, (none, none)), xIn.1) := by
          unfold prepLocalSmE2EE
          simp only [Expr.eval, Expr.v0, Env.get, env_get_zero, env_get_succ]
          split_ifs
          · rfl
          · have hNone : (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
                (O := e2eOps ℓ P C K decT encT) nInst (.fst (.snd (.snd (.snd (.fst (.var .zero))))))
                (.fst (.snd (.var .zero)))).eval (.cons xIn .nil) = none := by
              unfold Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
              simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get, env_get_zero,
                env_get_succ]
              rw [hx2]
              exact hGetNone xIn.1.2.2.2.1.length idx hxLen (xIn.1.2.2.2.1.take nInst)
            rw [hNone]; rfl
        rw [hPrep] at happ
        rw [happ]
        simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ]
        have hx1 : liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1 = s'.1 := by
          dsimp only [xIn, prepLocalSmInTy]
          rw [unliftVal_prod_fst, liftVal_unliftVal]
        change pure ((none, (none, none)), (liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1, s'.2)) = _
        rw [hx1, Prod.eta s']
      rw [e2eTargetGameCodecSat_qenc_inr]
      refine ⟨?_, ?_⟩
      · change ((reSampC f (subsP.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))).eval
            (.cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s (.cons _ .nil))) >>= _) =
          ((reSampC f (subsP.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))).eval
            (.cons (i, smQenc sq) (.cons s (.cons _ .nil))) >>= _)
        rw [hSmGe _ hi1, hSmGe _ hi2, pure_bind, pure_bind]
        rfl
      · change (if decide (min i (2 ^ (w - 2)) = min k nInst) = true then _
            else (reSampC f (subsP.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))).eval
              (.cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s (.cons _ .nil))) >>= _) =
          (if decide (i = min k nInst) = true then _
            else (reSampC f (subsP.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))).eval
              (.cons (i, smQenc sq) (.cons s (.cons _ .nil))) >>= _)
        rw [hne1, hne2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hSmGe _ hi1, hSmGe _ hi2, pure_bind, pure_bind]
        rfl
  have hLenInit : ∀ p ∈ support (R_base.init.eval (.cons () .nil)),
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst p.2 := hLenPres.1
  have hLenPre : ∀ (s : (drvHaltedTy subsP).denote) t res, InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      res ∈ support ((prefixHandlePreHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      match res with
      | .inl (_, s') => InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s'
      | .inr (_, _, s') => InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s' := hLenPres.2.1
  have hLenRes : ∀ (s : (drvHaltedTy subsP).denote) p y q, InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      q ∈ support (R_base.resume.eval (.cons s (.cons p (.cons y .nil)))) →
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst q.2 := hLenPres.2.2.1
  have hLenPost : ∀ (s : (drvHaltedTy subsP).denote) t p, InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst s →
      p ∈ support ((prefixHandlePostHalted subsP b_on qStart qInst qep (min k nInst)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) →
      InstsLenLe (S := S) (ℓ := ℓ) (Pt := Pt) nInst p.2 := hLenPres.2.2.2
  clear hLenPres
  refine withCodec2Sat_eval1_and_eval2_eq_of_inv w (reSampR2 f Rg) (InstsLenLe nInst)
    () qTot qTot dflt ?_ ?_ ?_ ?_ ?_ ?_ Adv
  · intro p hp
    exact hLenInit p (hSuppSub R_base.init (.cons () .nil) hp)
  · intro s t hs
    rcases t with (kq | cq) | ⟨i, sq⟩
    · rfl
    · rfl
    · exact (hStepFromBase s i sq hs).1
  · intro s t res hs hres
    have hres' : res ∈ support ((Comp.ite (qEncBundle32OkE2EE S ℓ) (reSampC f R_base.handlePre)
        (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero))))).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) := hres
    refine of_mem_support_ite_eval hres'
      (fun h1 => by
        have h0 := hLenPre s t res hs (hSuppSub R_base.handlePre _ h1)
        rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact h0)
      (fun h2 => of_mem_support_ret_eval h2 fun hEq => by
        rw [hEq]; simp only [Expr.eval, Env.get, env_get_zero]; exact hs)
  · intro s p y q hs hq
    exact hLenRes s p y q hs (hSuppSub R_base.resume _ hq)
  · intro s t hs
    rcases t with (kq | cq) | ⟨i, sq⟩
    · rfl
    · rfl
    · exact (hStepFromBase s i sq hs).2
  · intro s t p hs hp
    have hp' : p ∈ support ((Comp.ite (qEncBundle32OkE2EE S ℓ) (reSampC f R_base.handlePost)
        (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero)))).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))) := hp
    refine of_mem_support_ite_eval hp'
      (fun h1 => hLenPost s t p hs (hSuppSub R_base.handlePost _ h1))
      (fun h2 => of_mem_support_ret_eval h2 fun hEq => by
        rw [hEq]; simp only [Expr.eval, Env.get, env_get_zero]; exact hs)

namespace Internal

theorem guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k w qTot : ℕ) (hw0 : 0 < w)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (dflt : Bool) :
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl (Re.prefixRed k)
    let f := e2eSessionReSampFn ℓ Pt w hw0
    (withCodec2Sat w (reSampR2 f Rg)).eval1 Adv () qTot dflt =
      (reSampR2 f Rg).eval1 Adv () qTot dflt ∧
    ∀ o ∈ support ((reSampR2 f Rg).eval1 Adv () qTot dflt), ∀ flip : Bool,
      (withCodec2Sat w (reSampR2 f Rg)).eval2 o.2 flip qTot dflt =
        (reSampR2 f Rg).eval2 o.2 flip qTot dflt :=
  guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2_aux S ℓ P C K qep decT encT
    { b with q_total := min b.q_on b.q_total } qStart qInst k w qTot hw0 hwInst Adv dflt

end Internal

end GuardedQueryBoundsAndSim

end CouplingPart

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling
