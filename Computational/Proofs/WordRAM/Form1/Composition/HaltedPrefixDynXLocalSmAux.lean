/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBDl
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl

/-!
# Auxiliary `dynX` Transport, State Scrubbing, & Handle Cost Lower Bound (`HaltedPrefixDynXLocalSmAux`, `#67`)

Untrusted, proofs only (`Computational/Proofs/`, `0` `sorry`, `std3` axioms only, `0` option raises).
Supplies the three structural/cost helper layers for `HaltedPrefixDynXLocalSm`:

1. **Tightened Joint Dr-Prep + Dl-Arm Static Cost Lower Bound (§1):**
   * Tightens `spqrKeyAdvanceComp` (`≥ 1,400,000`) and `spqrPrevGcExpr` (`≥ 2,300,000`) along the
     summed bind path of `haltedStepLocalSmGenC`, proving
     `Cprep + (346 * qInst + 4,675,000) ≤ min handlePre.cost handlePost.cost` on `(redsHalted ...).prefixRed k`.
2. **`SameOpComp` `dynX` Domination (`lowerPrefixOpC ≤ lowerKindC`, §2):**
   * Proves `tightPureOpW ≤ rkPureOpW`, `prefixLiftQueryCode.XQ = compKindQueryCode17.XQ` on all
     tabled `MPrimG` ops, `GsuppFiniteAll` on `kindOpIface`, and `dynX` monotonicity across
     `SameOpComp`, connecting `CSpec` on `e2eSessionTargetIface` to `dynX` on `lowerKindC`.
3. **Environment-Depth Congruence & `scrubDrvForKind` / `min idx (2 ^ 34)` `dynX` Reduction (§3):**
   * Replaces `mbSends` with `[]`, `drvSt` with empty key-ind state, and `idx` with `min idx (2 ^ 34)`
     while bounding `dynX` on `haltedStepCtx S ℓ Pt []` under `SetupFits32 S` and `PrefixStateSem`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXLocalSmAux

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (E2ECryptoOp E2EPureOp BV256 GhostStT U32 e2eOps e2eSig smQT
  smQenc spqrPrevEntryT)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG)
open _root_.ReductionDsl (AtomicPureOp B Comp Env Expr Iface Ops PlainT Sig Ty Var
  atomicBaseSamplers atomicE2EOps atomicPureOps atomicSig bits e2eKeyIndTargetIface
  e2eSessionTargetIface foldML iterM liftRen recvResultT smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps redsHalted)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (cost_bytesEqE cost_recvResultAccE
  cost_smRRecvE e2eAcceptE e2eChallContainsE e2eDeleteE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs
  e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin
  e2eInTransitE e2eRecCt e2eRecPos recvResultAccE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC drRecvConsumeC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp_cost liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC mkHaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftE_cost gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT finishLocalSmE2EE
  prepLocalSmE2EE prepLocalSmInTy prepLocalSmOutTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (dlCoreUnlifted haltedDrDlArmC
  haltedDrRecvTailC runLiftedDlCore smRecvTailTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStep (corrTblOfListE drvInstCleanDrvStateE
  instIkACorrListE instIkACorrTblE)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (emptySmRespE filterLocalSmQueryE
  isBobRecvSmQueryE listGetOptE listSetE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eCaseSum eLet e2eKeyIndStateTy v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (cost_spqrChainNextKeyC)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrChainRecvKeyComp spqrDirKeyComp spqrDirKeyFwdComp
  spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr spqrPrevGcExpr
  spqrPrevGcFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp spqrRecvV1BodyComp spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (cost_e2eCryptoOp cost_e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy renComp_cost renExpr
  wk1Ren)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed boolEqE
  findRevHonestWireIdxE honestWireEntryT kemOnDeliverPostE kemTrackT listNthOptB stepKemFailDeliverE)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls exprWork_mono_calls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl SampQTbl TEmbed
  guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono exprOpsB
  exprOps_of_exprOpsB)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX loopX_mono)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (OpFreeExpr
  dynX_compUnInl dynX_inlR exprCalls_true_all exprWork_eq_zero_of_opFree)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  prefixLiftQueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst
  compKindAnsPred_active_finite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp isPure_liftE2E
  lowerKindC_renameM renComp_eq_renameM renExpr_eq_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK (haltedStepCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (compFullEMFInst_opX_le_rkPureOpW
  lowerKindC pureifyComp rkPureOpW rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCode17
  xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO activeT armCtx finRetE
  nInstOf outT prepOutAT stOps stepOutT topT trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (CSpec siteDInlR
  siteDPureE2E tightLiftSiteD0 tightPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (liftE_eq_ret_of_qFree
  lowerPrefixOpC prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixStateSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn SameKeySessNoQ
  SameOpComp gsupp_sameOpComp_subset kindOpIface lowerKindOpC mprimGuardOn_prefixLiftAnsPred
  sameKeySessNoQ_haltedStepLocalSmGenC sameOpComp_lower_of_sameKeySessNoQ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eKeyIndTargetIfaceR hwPos
  isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (dynX_renameM exprWork_renameM)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl mem_gsupp_bind_iff)

/-! ## §1. Tightened Joint Dr-Prep + Dl-Arm Cost Lower Bound (`4,675,000`) on `handlePre` & `handlePost` -/

section CostLB

open _root_.CryptoGames.SM (boolEq leN maxAccGet maxAccSet maxN pGet pSet posEpoch posEq posIdx
  posSender posTy)

private theorem lb_keyAdv_tight {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ctr0 : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (next0 : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.B 32))
    (entries0 : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    1720000 ≤ (spqrKeyAdvanceComp I ctr0 next0 entries0 atIdx maxOoo).cost := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb32 : bits 32 = 6 := by decide
  have hb2000 : bits 2000 = 11 := by decide
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  simp only [spqrKeyAdvanceComp, spqrKeyAdvanceFuelComp, spqrKeyAdvanceStep, spqrListRevExpr,
    Comp.cost, cost_spqrChainNextKeyC, Expr.cost, cost_e2ePureOp, E2EPureOp.cost, hp32, Expr.v0,
    Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb0, hb1, hb32, hb2000]
  omega

private theorem lb_gc_tight {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (entries : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (curKey maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    2150000 ≤ (spqrPrevGcExpr entries curKey maxOoo trimSize).cost := by
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  have hb4201 : bits 4201 = 13 := by decide
  simp only [spqrPrevGcExpr, spqrPrevGcFuelExpr, Expr.cost, cost_e2ePureOp, E2EPureOp.cost, Expr.v0,
    Expr.v1, Expr.v2, Expr.v3, Expr.v4, hb0, hb1, hb4201]
  omega

private theorem lb_fwd_tight {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ctr0 : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (next0 : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.B 32))
    (entriesInit : Expr (e2eOps ℓ P C K decT encT) Γ (.list spqrPrevEntryT))
    (atIdx maxOoo : Expr (e2eOps ℓ P C K decT encT) Γ U32)
    (trimSize : Expr (e2eOps ℓ P C K decT encT) Γ .nat) :
    3870000 ≤ (spqrDirKeyFwdComp I ctr0 next0 entriesInit atIdx maxOoo trimSize).cost := by
  let argsT : Ty (e2eSig ℓ) :=
    .prod (.prod U32 (CryptoVerification.E2E.Costed.B 32))
      (.prod (.list spqrPrevEntryT) (.prod U32 (.prod U32 .nat)))
  let advT : Ty (e2eSig ℓ) :=
    .prod U32 (.prod (CryptoVerification.E2E.Costed.B 32) (.list spqrPrevEntryT))
  let Γ0 : List (Ty (e2eSig ℓ)) := argsT :: Γ
  let Γ2 : List (Ty (e2eSig ℓ)) := advT :: .opt advT :: Γ0
  have hcAdv := lb_keyAdv_tight (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Γ0) I
    (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0))))
  have hcGc := lb_gc_tight (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Γ2)
    (.snd (.snd .v0)) (.fst .v0) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2))))
  have hp35 : ((35 : ℕ+) : ℕ) = 35 := rfl
  dsimp only [Γ0, Γ2, argsT, advT] at hcAdv hcGc
  simp only [Expr.v0, Expr.v2] at hcAdv hcGc
  simp only [spqrDirKeyFwdComp, Comp.cost, cost_spqrChainNextKeyC, Expr.cost, cost_e2ePureOp,
    E2EPureOp.cost, hp35, List.length_nil, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem le_bind_left {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (c : Comp O₀ I₀ Γ t) (k : Comp O₀ I₀ (t :: Γ) u) : c.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega

private theorem le_bind_right {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (c : Comp O₀ I₀ Γ t) (k : Comp O₀ I₀ (t :: Γ) u) : k.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega

private theorem le_bind_sum {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (c : Comp O₀ I₀ Γ t) (k : Comp O₀ I₀ (t :: Γ) u) : c.cost + k.cost ≤ (Comp.bind c k).cost := by
  simp only [Comp.cost]; omega

private theorem le_ite_right {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (b : Expr O₀ Γ .bool) (c d : Comp O₀ I₀ Γ t) : d.cost ≤ (Comp.ite b c d).cost := by
  simp only [Comp.cost]; omega

private theorem le_caseOpt_some {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (e : Expr O₀ Γ (.opt t)) (n : Comp O₀ I₀ Γ u) (s : Comp O₀ I₀ (t :: Γ) u) :
    s.cost ≤ (Comp.caseOpt e n s).cost := by
  simp only [Comp.cost]; omega

private theorem le_caseOpt_sum {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (e : Expr O₀ Γ (.opt t)) (n : Comp O₀ I₀ Γ u) (s : Comp O₀ I₀ (t :: Γ) u) :
    e.cost + s.cost ≤ (Comp.caseOpt e n s).cost := by
  simp only [Comp.cost]; omega

private theorem le_caseSum_left {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t u v : Ty S₀}
    (e : Expr O₀ Γ (.sum t u)) (l : Comp O₀ I₀ (t :: Γ) v) (r : Comp O₀ I₀ (u :: Γ) v) :
    l.cost ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega

private theorem le_caseSum_right {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t u v : Ty S₀}
    (e : Expr O₀ Γ (.sum t u)) (l : Comp O₀ I₀ (t :: Γ) v) (r : Comp O₀ I₀ (u :: Γ) v) :
    r.cost ≤ (Comp.caseSum e l r).cost := by
  simp only [Comp.cost]; omega

private theorem le_ret {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι}
    {I₀ : Iface S₀ T₀} {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O₀ Γ t) :
    e.cost ≤ (Comp.ret (I := I₀) e).cost := by
  simp only [Comp.cost]; omega

private theorem lb_spqrRecv_tight {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) (CryptoVerification.E2E.Costed.B 32))) :
    3870000 ≤ (spqrRecvComp I e).cost := by
  unfold spqrRecvComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  unfold spqrRecvV1BodyComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_left _ _)
  unfold spqrRunRecvChainComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  unfold spqrChainRecvKeyComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_left _ _)
  unfold spqrDirKeyComp
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  refine le_trans ?_ (le_ite_right _ _ _)
  exact lb_fwd_tight _ _ _ _ _ _ _

private theorem lb_adv_975k {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (ckInit : Expr (e2eOps ℓ P C K decT encT) Γ (.prod BV256 U32))
    (mksInit : Expr (e2eOps ℓ P C K decT encT) Γ (.list (.prod BV256 U32)))
    (targetCtr : Expr (e2eOps ℓ P C K decT encT) Γ U32) :
    1000000 ≤ (advanceSingleChainC (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I ckInit mksInit targetCtr).cost := by
  simp only [advanceSingleChainC, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    cost_e2ePureOp, cost_e2eCryptoOp, E2EPureOp.cost, E2ECryptoOp.cost]
  have hb : bits 2000 = 11 := by decide
  rw [hb]
  omega

private theorem lb_drReceive_tight {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (e2eSig ℓ) T) {Γ : List (Ty (e2eSig ℓ))}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod GhostStT (.prod (CryptoVerification.E2E.Costed.B 32) BV256))) :
    4870000 ≤ (drReceiveC (spqrDslHooks ℓ P C K decT encT) I e).cost := by
  unfold drReceiveC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_caseOpt_some _ _ _)
  refine le_trans ?_ (le_bind_sum _ _)
  show 1000000 + 3870000 ≤ _
  refine Nat.add_le_add ?_ ?_
  · unfold drRecvConsumeC
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_ite_right _ _ _)
    refine le_trans ?_ (le_ite_right _ _ _)
    refine le_trans ?_ (le_bind_left _ _)
    exact lb_adv_975k _ _ _ _
  · refine le_trans ?_ (le_caseOpt_some _ _ _)
    refine le_trans ?_ (le_bind_left _ _)
    exact lb_spqrRecv_tight _ _

private theorem lb_inTransit_82 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} (q : ℕ)
    (s : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (qParty : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (c : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.B 32)) :
    82 * q ≤ (e2eInTransitE q s qParty c).cost := by
  have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
  simp only [e2eInTransitE, e2eGsTrans, e2eRecPos, e2eRecCt, posSender, boolEq, cost_bytesEqE,
    Expr.cost, Expr.v0, Expr.v1, hm34]
  omega

private theorem lb_accRet_152 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} (q : ℕ)
    (t' i' : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (m' : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.PlainT)
    (gs4 : Expr (e2eOps ℓ P C K decT encT) Γ (e2eGsTy ℓ))
    (p4 : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (st' : Expr (e2eOps ℓ P C K decT encT) Γ GhostStT)
    (rPos : Expr (e2eOps ℓ P C K decT encT) Γ posTy) :
    152 * q ≤ (Comp.ret (I := I)
      (.pair (smRRecvE (stT := GhostStT)
          (.some (recvResultAccE t' i' (.ite (e2eChallContainsE q gs4 rPos) .none (.some m')))))
        (e2eAcceptE q gs4 p4 st' rPos))).cost := by
  have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
  have hm31 : max (1 + 1 + 1) 1 = 3 := rfl
  have h1 : 34 * q ≤ (e2eChallContainsE q gs4 rPos).cost := by
    simp only [e2eChallContainsE, e2eGsChall, posEq, posSender, posEpoch, posIdx, boolEq, Expr.cost,
      Expr.v0, Expr.v1, hm34]
    omega
  have h2 : 118 * q ≤ (e2eAcceptE q gs4 p4 st' rPos).cost := by
    simp only [e2eAcceptE, e2eDeleteE, e2eGsMk, e2eRecPos, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
      e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      posEq, posSender, posEpoch, posIdx, boolEq, pSet, pGet, maxAccSet, maxAccGet, maxN, leN,
      Expr.cost, Expr.v0, Expr.v1, Expr.v2, hm34, hm31]
    omega
  simp only [Comp.cost, Expr.cost, cost_smRRecvE, cost_recvResultAccE]
  omega

private theorem lb_findRevG_loc {ℓ : ℕ} {Pt : Type} {C : Crypto} {K : MlKem}
    {O : Ops (atomicSig ℓ Pt)} (emb : KemTrackOpEmbed ℓ Pt C K O) (L : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (hwE : Expr O Γ (.list (honestWireEntryT ℓ Pt)))
    (qBE : Expr O Γ .bool) (wE : Expr O Γ (_root_.ReductionDsl.B 32)) :
    92 * L ≤ (findRevHonestWireIdxE emb L hwE qBE wE).cost := by
  simp [findRevHonestWireIdxE, boolEqE, emb.cost_pureE, AtomicPureOp.cost, Expr.cost, Expr.v0,
    Expr.v1, Expr.v2]
  omega

private theorem lb_postG_loc {ℓ : ℕ} {Pt : Type} {C : Crypto} {K : MlKem}
    {O : Ops (atomicSig ℓ Pt)} (emb : KemTrackOpEmbed ℓ Pt C K O) (L : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qBE : Expr O Γ .bool) (jOptE : Expr O Γ (.opt .nat))
    (rrOptE : Expr O Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr O Γ (kemTrackT ℓ Pt)) :
    20 * L ≤ (kemOnDeliverPostE emb L qBE jOptE rrOptE trE).cost := by
  have hLetB : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
      (e : Expr O Γ' t) (b : Expr O (t :: Γ') u), b.cost ≤ (Expr.letE e b).cost := by
    intros; simp only [Expr.cost]; omega
  have hOptS : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
      (e : Expr O Γ' (.opt t)) (n : Expr O Γ' u) (s : Expr O (t :: Γ') u),
      s.cost ≤ (Expr.caseOpt e n s).cost := by
    intros; simp only [Expr.cost]; omega
  have hOptScr : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
      (e : Expr O Γ' (.opt t)) (n : Expr O Γ' u) (s : Expr O (t :: Γ') u),
      e.cost ≤ (Expr.caseOpt e n s).cost := by
    intros; simp only [Expr.cost]; omega
  have hSumR : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t u v : Ty (atomicSig ℓ Pt)}
      (e : Expr O Γ' (.sum t u)) (l : Expr O (t :: Γ') v) (r : Expr O (u :: Γ') v),
      r.cost ≤ (Expr.caseSum e l r).cost := by
    intros; simp only [Expr.cost]; omega
  unfold kemOnDeliverPostE
  refine le_trans ?_ (hLetB _ _)
  refine le_trans ?_ (hOptS _ _ _)
  refine le_trans ?_ (hSumR _ _ _)
  refine le_trans ?_ (hOptS _ _ _)
  unfold stepKemFailDeliverE
  refine le_trans ?_ (hLetB _ _)
  refine le_trans ?_ (hOptScr _ _ _)
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  simp [listNthOptB, Expr.cost, Expr.v0, Expr.v1, Expr.v2, hb0, hb1]
  omega

private theorem lb_haltedDl_tight {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (gsE shE dlArgE) :
    346 * q + 4870000 ≤ (haltedDrDlArmC (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      I hsmp q (Γ := Γ) gsE shE dlArgE).cost := by
  unfold haltedDrDlArmC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_sum _ _)
  refine le_trans
    (le_of_eq (by omega : 346 * q + 4870000 = 92 * q + (234 * q + 4870000 + 20 * q))) ?_
  refine Nat.add_le_add ?_ ?_
  · refine le_trans ?_ (le_ret _)
    exact lb_findRevG_loc _ _ _ _ _
  refine le_trans ?_ (le_bind_sum _ _)
  refine Nat.add_le_add ?_ ?_
  · unfold runLiftedDlCore
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_right _ _)
    rw [renComp_cost, liftE2ECoinComp_cost]
    unfold dlCoreUnlifted drDlArmC
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_ite_right _ _ _)
    refine le_trans ?_ (le_caseOpt_sum _ _ _)
    refine le_trans (le_of_eq (by omega : 234 * q + 4870000 = 82 * q + (4870000 + 152 * q))) ?_
    refine Nat.add_le_add (lb_inTransit_82 _ _ _ _) ?_
    refine le_trans ?_ (le_bind_right _ _)
    refine le_trans ?_ (le_bind_sum _ _)
    refine Nat.add_le_add (lb_drReceive_tight _ _) ?_
    refine le_trans ?_ (le_caseOpt_some _ _ _)
    exact lb_accRet_152 _ _ _ _ _ _ _ _
  · refine le_trans ?_ (le_ret _)
    have hPR : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
        (a : Expr (atomicE2EOps ℓ P C K decT encT) Γ' t)
        (b : Expr (atomicE2EOps ℓ P C K decT encT) Γ' u), b.cost ≤ (Expr.pair a b).cost := by
      intros; simp only [Expr.cost]; omega
    have hPL : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
        (a : Expr (atomicE2EOps ℓ P C K decT encT) Γ' t)
        (b : Expr (atomicE2EOps ℓ P C K decT encT) Γ' u), a.cost ≤ (Expr.pair a b).cost := by
      intros; simp only [Expr.cost]; omega
    refine le_trans ?_ (hPR _ _)
    refine le_trans ?_ (hPR _ _)
    refine le_trans ?_ (hPL _ _)
    exact lb_postG_loc _ _ _ _ _ _

private theorem lb_stepGenDl_prep_tight {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt)
    (b : QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (σHE idxE sqE) :
    (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total).cost +
      (346 * qInst + 4870000) ≤
      (haltedStepLocalSmGenC (S := S)
        (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT) I₀ hsmp b qStart
        qInst qep (Γ := Γ) σHE idxE sqE).cost := by
  unfold haltedStepLocalSmGenC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_sum _ _)
  refine Nat.add_le_add ?_ ?_
  · refine le_trans ?_ (le_ret _)
    simp only [haltedDrStepOps, mkHaltedDrStepOps, appLiftE_cost]
    omega
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_bind_left _ _)
  refine le_trans ?_ (le_caseSum_right _ _ _)
  refine le_trans ?_ (le_caseSum_right _ _ _)
  unfold haltedDrStepOps mkHaltedDrStepOps
  dsimp only
  unfold haltedDrRecvTailC
  refine le_trans ?_ (le_bind_right _ _)
  refine le_trans ?_ (le_caseSum_left _ _ _)
  exact lb_haltedDl_tight _ _ _ _ _ _

/-- **Joint Dr-prep + Dl-arm static cost lower bound (`346 * qInst + 4,870,000`)** on both
`handlePre.cost` and `handlePost.cost` of `(redsHalted ...).prefixRed k`. -/
theorem redsHalted_prefixRed_min_handle_cost_ge_dl_prep {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget)
    (qStart qDR qInst k : ℕ) :
    (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT)
        (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
        (onlineClampedBudget b).q_total
        (onlineClampedBudget b).q_total).cost +
      (346 * qInst + 4870000) ≤
      min ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePre.cost
          ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).handlePost.cost := by
  refine le_min ?_ ?_
  · change _ ≤ (prefixHandlePreHalted _ (onlineClampedBudget b) qStart qInst qep _).cost
    unfold prefixHandlePreHalted
    refine le_trans ?_ (le_caseSum_right _ _ _)
    refine le_trans ?_ (le_bind_left _ _)
    exact lb_stepGenDl_prep_tight _ _ _ _ _ _ _ _ _
  · change _ ≤ (prefixHandlePostHalted _ (onlineClampedBudget b) qStart qInst qep _).cost
    unfold prefixHandlePostHalted
    refine le_trans ?_ (le_caseSum_right _ _ _)
    refine le_trans ?_ (le_ite_right _ _ _)
    refine le_trans ?_ (le_bind_left _ _)
    exact lb_stepGenDl_prep_tight _ _ _ _ _ _ _ _ _

end CostLB

/-! ## §2. `SameOpComp` `dynX` Domination (`lowerPrefixOpC ≤ lowerKindC`) -/

section SameOpDynX

theorem tightPureOpW_le_rkPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) (o : AtomicPureOp) (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    tightPureOpW ℓ Pt w o x ≤ rkPureOpW ℓ Pt w o x := by
  cases o with
  | bytesEq m₁ m₂ => rcases x with ⟨_, _⟩; exact le_rfl
  | pbytesEq m₁ m₂ => rcases x with ⟨_, _⟩; exact le_rfl
  | parsePreKeyWire =>
      change (compFullEMFInst ℓ Pt w hWin).opX .parsePreKeyWire x ≤ _
      exact compFullEMFInst_opX_le_rkPureOpW ℓ Pt w hWin .parsePreKeyWire x
  | partneredInnerBytes =>
      rcases x with ⟨a, b, c, d⟩
      change (compFullEMFInst ℓ Pt w hWin).opX .partneredInnerBytes (a, b, c, d) ≤ _
      exact compFullEMFInst_opX_le_rkPureOpW ℓ Pt w hWin .partneredInnerBytes (a, b, c, d)
  | checkShortCiphertext =>
      change (compFullEMFInst ℓ Pt w hWin).opX .checkShortCiphertext x ≤ _
      exact compFullEMFInst_opX_le_rkPureOpW ℓ Pt w hWin .checkShortCiphertext x
  | _ => exact le_rfl

/-- `kindOpIface` counterpart of `tightLiftSiteD0`, charging `rkPureOpW`, sampler `6`, and `qc17.XQ + 6`. -/
@[expose] noncomputable def kindLiftSiteD0 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    SiteD (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) :=
  siteDInlR (kindOpIface S ℓ Pt MP w hw0) (e2eRest ℓ Pt (keyIndSpec S))
    (siteDPureE2E (rkSiteD S ℓ Pt MP w hw0 (compKindQueryCode17 S ℓ Pt MP w hw0 hw4)))

private theorem exprWork_tightLift_le_kindLift {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (KO ℓ MP) Γ t) (ρ : Env Γ) :
    exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f e ρ ≤
      exprWork (kindLiftSiteD0 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).f e ρ := by
  refine exprWork_mono_calls e ρ
    (Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp (fun o x _ => ?_) e ρ
      (exprCalls_true_all e ρ))
  rcases o with (opPure | _) | _
  · exact tightPureOpW_le_rkPureOpW ℓ Pt w hWin opPure x
  · exact le_rfl
  · exact le_rfl

theorem prefixLiftQueryCode_XQ_op_eq_xq17 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (capM capS : ℕ) (o : (KO ℓ MP).Op)
    (hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
    (x : ((KO ℓ MP).dom o).denote) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl ⟨o, hoP⟩)) x =
      (compKindQueryCode17 S ℓ Pt MP w hw0 hw4).XQ (.inl (.inl ⟨o, hoK⟩)) x := by
  rw [xq17_op_eq S ℓ w (2 ^ 17) Pt MP hw0 hw4 ⟨o, hoK⟩ x]
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact nomatch hoK
  · rfl
  · rfl
  · rfl
  · rfl
  · cases os <;> rfl
  · cases osp <;> rfl
  · cases op <;> rfl

theorem gsuppFiniteAll_kindOpIface {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) :
    GsuppFiniteAll (kindOpIface S ℓ Pt MP w hw0)
      (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 cap)) := by
  refine gsupp_finite_of_ansFinite _ fun g x => ?_
  rcases g with ⟨o, ho⟩ | (s | ⟨⟩)
  · by_cases hnh : isNonHmacE2EOp o = true
    · exact compKindAnsPred_active_finite (S := S) (cap := cap) hLaw MP hw0
        (.inl (.inl ⟨o, ho⟩)) hnh x
    · rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
      · exact nomatch ho
      · exact absurd rfl hnh
      · exact absurd rfl hnh
      · exact absurd rfl hnh
      · exact absurd rfl hnh
      · cases os with
        | hmacSha256Op _ =>
            change Set.Finite (_ : Set (BitVec 256))
            exact Set.toFinite _
        | _ => exact absurd rfl hnh
      · cases osp <;> exact absurd rfl hnh
      · cases op <;> exact absurd rfl hnh
  · nomatch s
  · exact compKindAnsPred_active_finite (S := S) (cap := cap) hLaw MP hw0
      (.inl (.inr (.inr .keyInd))) trivial x

private theorem bdd_iter_loc {α : Type} (n : Nat) (U : Nat → Set α) (g : α → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < n, ∃ a ∈ U k, v = g a} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ => (hU k).image g) |>.mono ?_
  rintro v ⟨k, hk, a, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩

private theorem bdd_fold_loc {α β : Type} (K : Nat) (L : List α) (U : Nat → Set β)
    (g : α → β → Nat) (hU : ∀ k, (U k).Finite) :
    BddAbove {v | ∃ k < K, ∃ x ∈ L, ∃ acc ∈ U k, v = g x acc} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
    (List.finite_toSet L).biUnion fun x _ => (hU k).image (g x)) |>.mono ?_
  rintro v ⟨k, hk, x, hx, acc, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)

private theorem dynX_castComp {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (A₀ : AnsPred I₀) (W₀ : SiteD O₀ I₀) {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) (ρ : Env Γ) :
    dynX A₀ W₀ (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp h c) ρ =
      dynX A₀ W₀ c ρ := by
  cases h; rfl

theorem dynX_sameOpComp_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w (hwPos hWin)) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w (hwPos hWin)) Γ t}
    (h : SameOpComp cK cP) (ρ : Env Γ) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    dynX (AnsPred.inl qcs.A) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs) cP ρ ≤
      dynX (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
        (kindLiftSiteD0 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) cK ρ := by
  intro qcs
  have hGuard : MPrimGuardOn qcs.A :=
    mprimGuardOn_prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
  have hFin : GsuppFiniteAll (kindOpIface S ℓ Pt MP w (hwPos hWin))
      (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))) :=
    gsuppFiniteAll_kindOpIface (S := S) (cap := 2 ^ 17) hLaw MP (hwPos hWin)
  induction h with
  | ret e =>
      exact exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs e ρ
  | sample s e =>
      exact Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs e ρ) le_rfl
  | query_op o hoK hoP hK hP e =>
      have hcP :
          dynX (AnsPred.inl qcs.A) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
            (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp hP
              (.query (I := prefixOpIface ℓ Pt MP w (hwPos hWin)) (.inl ⟨o, hoP⟩) e)) ρ =
          dynX (AnsPred.inl qcs.A) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
            (.query (I := prefixOpIface ℓ Pt MP w (hwPos hWin)) (.inl ⟨o, hoP⟩) e) ρ :=
        dynX_castComp _ _ hP _ ρ
      have hcK :
          dynX (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
            (kindLiftSiteD0 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
            (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp hK
              (.query (I := kindOpIface S ℓ Pt MP w (hwPos hWin)) (.inl ⟨o, hoK⟩) e)) ρ =
          dynX (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
            (kindLiftSiteD0 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
            (.query (I := kindOpIface S ℓ Pt MP w (hwPos hWin)) (.inl ⟨o, hoK⟩) e) ρ :=
        dynX_castComp _ _ hK _ ρ
      refine (le_of_eq hcP).trans (le_trans ?_ (le_of_eq hcK.symm))
      dsimp only [dynX]
      refine Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs e ρ) ?_
      change qcs.qc.XQ (.inl (.inl ⟨o, hoP⟩)) (e.eval ρ) + 6 ≤
        (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
          (.inl (.inl ⟨o, hoK⟩)) (e.eval ρ) + 6
      have hXQ := prefixLiftQueryCode_XQ_op_eq_xq17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
        (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n) o hoK hoP (e.eval ρ)
      dsimp only [qcs, prefixLiftQueryCodecSpecInst]
      rw [hXQ]
  | bind hc hk ih1 ih2 =>
      rename_i a b cK' cP' kK' kP'
      dsimp only [dynX]
      refine Nat.add_le_add (ih1 ρ) (csSup_le' ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hxK := gsupp_sameOpComp_subset (2 ^ 17) hGuard hc ρ hx
      exact (ih2 (.cons x ρ)).trans
        (le_csSup ((hFin (wireEval cK' ρ)).image _).bddAbove ⟨x, hxK, rfl⟩)
  | ite b _ _ ih1 ih2 =>
      dsimp only [dynX]
      refine Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs b ρ) ?_
      cases b.eval ρ
      · exact ih2 ρ
      · exact ih1 ρ
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [dynX]
      refine Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs e ρ) ?_
      cases e.eval ρ with
      | none => exact ih1 ρ
      | some x => exact ih2 (.cons x ρ)
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [dynX]
      refine Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs e ρ) ?_
      cases e.eval ρ with
      | inl x => exact ih1 (.cons x ρ)
      | inr x => exact ih2 (.cons x ρ)
  | iter m e hb ih =>
      rename_i bK bP
      dsimp only [dynX]
      refine Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs e ρ)
        (Nat.mul_le_mul_left m (csSup_le' ?_))
      have hloop : ∀ k z,
          gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl qcs.A)
            (iterM (fun x => wireEval bP (.cons x ρ)) k z) ⊆
          gsupp (kindOpIface S ℓ Pt MP w (hwPos hWin))
            (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
            (iterM (fun x => wireEval bK (.cons x ρ)) k z) := by
        intro k
        induction k with
        | zero => intro z v hv; simpa [iterM, gsupp] using hv
        | succ k' ihk =>
            intro z v hv
            rw [Computational.Proofs.WordRAM.Compile.CompIter.iterM_succ', mem_gsupp_bind_iff] at hv ⊢
            obtain ⟨x, hx, hv'⟩ := hv
            exact ⟨x, ihk z hx, gsupp_sameOpComp_subset (2 ^ 17) hGuard hb (.cons x ρ) hv'⟩
      have hBdd := bdd_iter_loc m
        (fun k => gsupp (kindOpIface S ℓ Pt MP w (hwPos hWin))
          (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
          (iterM (fun a => wireEval bK (.cons a ρ)) k (e.eval ρ)))
        (fun a => dynX (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
          (kindLiftSiteD0 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) bK (.cons a ρ))
        (fun k => hFin _)
      rintro _ ⟨k, hk, a, ha, rfl⟩
      exact (ih (.cons a ρ)).trans (le_csSup hBdd ⟨k, hk, a, hloop k (e.eval ρ) ha, rfl⟩)
  | findM K l _ ih =>
      dsimp only [dynX]
      exact Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs l ρ)
        (loopX_mono K (l.eval ρ) _ _ fun x _ => ih (.cons x ρ))
  | anyM K l _ ih =>
      dsimp only [dynX]
      exact Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs l ρ)
        (loopX_mono K (l.eval ρ) _ _ fun x _ => ih (.cons x ρ))
  | mapM K l _ ih =>
      dsimp only [dynX]
      exact Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs l ρ)
        (loopX_mono K (l.eval ρ) _ _ fun x _ => ih (.cons x ρ))
  | consumeFirstM K l mk _ ih =>
      dsimp only [dynX]
      exact Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs l ρ)
        (loopX_mono K (l.eval ρ) _ _ fun x _ =>
          Nat.add_le_add (ih (.cons x ρ))
            (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs mk (.cons x ρ)))
  | foldM K l z hf ih =>
      rename_i fK fP
      dsimp only [dynX]
      refine Nat.add_le_add
        (Nat.add_le_add (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs l ρ)
          (exprWork_tightLift_le_kindLift S ℓ w MP hWin qcs z ρ))
        (Nat.mul_le_mul_left K (csSup_le' ?_))
      have hfold : ∀ (xs : List _) z0,
          gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl qcs.A)
            (foldML (fun x acc => wireEval fP (.cons x (.cons acc ρ))) z0 xs) ⊆
          gsupp (kindOpIface S ℓ Pt MP w (hwPos hWin))
            (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
            (foldML (fun x acc => wireEval fK (.cons x (.cons acc ρ))) z0 xs) := by
        intro xs
        induction xs with
        | nil => intro z0 v hv; simpa [foldML, gsupp] using hv
        | cons x xs ihxs =>
            intro z0 v hv
            dsimp only [foldML] at hv ⊢
            rw [mem_gsupp_bind_iff] at hv ⊢
            obtain ⟨acc, hacc, hv'⟩ := hv
            exact ⟨acc,
              gsupp_sameOpComp_subset (2 ^ 17) hGuard hf (.cons x (.cons z0 ρ)) hacc,
              ihxs acc hv'⟩
      have hBdd := bdd_fold_loc K ((l.eval ρ).take K)
        (fun k => gsupp (kindOpIface S ℓ Pt MP w (hwPos hWin))
          (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
          (foldML (fun x acc => wireEval fK (.cons x (.cons acc ρ))) (z.eval ρ)
            ((l.eval ρ).take k)))
        (fun x acc => dynX (AnsPred.inl (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)))
          (kindLiftSiteD0 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) fK (.cons x (.cons acc ρ)))
        (fun k => hFin _)
      rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
      exact (ih (.cons x (.cons acc ρ))).trans
        (le_csSup hBdd ⟨k, hk, x, hx, acc, hfold ((l.eval ρ).take k) (z.eval ρ) hacc, rfl⟩)

theorem dynX_lowerKindOpC_eq_lowerKindC {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t) (ρ : Env Γ) :
    dynX (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 (2 ^ 17)))
      (kindLiftSiteD0 S ℓ Pt MP w hw0 hw4) (lowerKindOpC S ℓ Pt MP w hw0 c) ρ =
    dynX (compKindAnsPred S ℓ Pt MP w hw0 (2 ^ 17))
      (rkSiteD S ℓ Pt MP w hw0 (compKindQueryCode17 S ℓ Pt MP w hw0 hw4))
      (lowerKindC S ℓ MP w hw0 c) ρ := by
  dsimp only [lowerKindC, pureifyComp, kindLiftSiteD0, siteDPureE2E]
  rw [dynX_compUnInl, dynX_compUnInl, dynX_inlR]
  rfl

end SameOpDynX

/-! ## §3. Environment-Depth Congruence & `scrubDrvForKind` / `min idx (2 ^ 34)` `dynX` Reduction -/

section ScrubInvariance

abbrev exprNoOps {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀} : Expr O Γ t → Bool :=
  OpFreeExpr

theorem exprWork_eq_zero_of_exprNoOps {S₀ : Sig} {O : Ops S₀}
    (w : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) (h : exprNoOps e = true) : exprWork w e ρ = 0 :=
  exprWork_eq_zero_of_opFree w e ρ h

/-- Computable check that `v` has De Bruijn index `< k`. -/
@[expose] def varLt {S₀ : Sig} : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, ℕ → Var Γ t → Bool
  | _, _, 0, _ => false
  | _, _, _ + 1, .zero => true
  | _, _, k + 1, .succ v => varLt k v

/-- Computable check that `e` only references variables at De Bruijn depth `< k`. -/
@[expose] def exprDepthLt {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, ℕ → Expr O Γ t → Bool
  | _, _, k, .var v => varLt k v
  | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .nat _ | _, _, _, .none | _, _, _, .nil => true
  | _, _, k, .op _ a | _, _, k, .mulK _ a | _, _, k, .divK _ a | _, _, k, .modK _ a
  | _, _, k, .not a | _, _, k, .fst a | _, _, k, .snd a | _, _, k, .inl a | _, _, k, .inr a
  | _, _, k, .some a | _, _, k, .len a | _, _, k, .tconst a => exprDepthLt k a
  | _, _, k, .add a b | _, _, k, .sub a b | _, _, k, .lt a b | _, _, k, .eqN a b
  | _, _, k, .and a b | _, _, k, .pair a b | _, _, k, .cons a b | _, _, k, .take a b
  | _, _, k, .appendL _ a b | _, _, k, .tget a b => exprDepthLt k a && exprDepthLt k b
  | _, _, k, .letE a b | _, _, k, .findB _ a b | _, _, k, .anyB _ a b | _, _, k, .mapB _ a b =>
      exprDepthLt k a && exprDepthLt (k + 1) b
  | _, _, k, .ite a b c | _, _, k, .tset a b c =>
      exprDepthLt k a && exprDepthLt k b && exprDepthLt k c
  | _, _, k, .caseOpt a b c => exprDepthLt k a && exprDepthLt k b && exprDepthLt (k + 1) c
  | _, _, k, .caseSum a b c => exprDepthLt k a && exprDepthLt (k + 1) b && exprDepthLt (k + 1) c
  | _, _, k, .foldrB _ a b c => exprDepthLt k a && exprDepthLt k b && exprDepthLt (k + 2) c

/-- Computable check that `c` only references variables at De Bruijn depth `< k`. -/
@[expose] def compDepthLt {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, ℕ → Comp O I Γ t → Bool
  | _, _, k, .ret e | _, _, k, .sample _ e | _, _, k, .query _ e => exprDepthLt k e
  | _, _, k, .bind c m => compDepthLt k c && compDepthLt (k + 1) m
  | _, _, k, .ite b c d => exprDepthLt k b && compDepthLt k c && compDepthLt k d
  | _, _, k, .caseOpt e n s => exprDepthLt k e && compDepthLt k n && compDepthLt (k + 1) s
  | _, _, k, .caseSum e l r => exprDepthLt k e && compDepthLt (k + 1) l && compDepthLt (k + 1) r
  | _, _, k, .iter _ e b | _, _, k, .findM _ e b | _, _, k, .anyM _ e b | _, _, k, .mapM _ e b =>
      exprDepthLt k e && compDepthLt (k + 1) b
  | _, _, k, .consumeFirstM _ l p mk =>
      exprDepthLt k l && compDepthLt (k + 1) p && exprDepthLt (k + 1) mk
  | _, _, k, .foldM _ l z f => exprDepthLt k l && exprDepthLt k z && compDepthLt (k + 2) f

/-- Two environments in `Env Γ` agree on their top `k` entries. -/
@[expose] def EnvAgree {S₀ : Sig} : ∀ {Γ : List (Ty S₀)}, ℕ → Env Γ → Env Γ → Prop
  | _, 0, _, _ => True
  | [], _ + 1, _, _ => True
  | _ :: _, k + 1, .cons x₁ ρ₁, .cons x₂ ρ₂ => x₁ = x₂ ∧ EnvAgree k ρ₁ ρ₂

private theorem envAgree_zero {S₀ : Sig} {Γ : List (Ty S₀)} (ρ₁ ρ₂ : Env Γ) :
    EnvAgree 0 ρ₁ ρ₂ := trivial

private theorem envAgree_cons {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ}
    {x₁ x₂ : t.denote} {ρ₁ ρ₂ : Env Γ} (hx : x₁ = x₂) (hρ : EnvAgree k ρ₁ ρ₂) :
    EnvAgree (k + 1) (.cons x₁ ρ₁) (.cons x₂ ρ₂) := ⟨hx, hρ⟩

private theorem envAgree_get {S₀ : Sig} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (v : Var Γ t) {ρ₁ ρ₂ : Env Γ},
      EnvAgree k ρ₁ ρ₂ → varLt k v = true → ρ₁.get v = ρ₂.get v
  | _, _, 0, _, _, _, _, hv => nomatch hv
  | _ :: _, _, _ + 1, .zero, .cons _ _, .cons _ _, h, _ => h.1
  | _ :: _, _, _ + 1, .succ v, .cons _ _, .cons _ _, h, hv => envAgree_get v h.2 hv

theorem expr_congr_of_depthLt {S₀ : Sig} {O : Ops S₀}
    (w : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (e : Expr O Γ t) {ρ₁ ρ₂ : Env Γ},
      EnvAgree k ρ₁ ρ₂ → exprDepthLt k e = true →
      e.eval ρ₁ = e.eval ρ₂ ∧ exprWork w e ρ₁ = exprWork w e ρ₂
  | _, _, _, .var v, _, _, hρ, he => ⟨envAgree_get v hρ he, rfl⟩
  | _, _, _, .unit, _, _, _, _ | _, _, _, .bool _, _, _, _, _ | _, _, _, .nat _, _, _, _, _
  | _, _, _, .none, _, _, _, _ | _, _, _, .nil, _, _, _, _ => ⟨rfl, rfl⟩
  | _, _, _, .op _ a, _, _, hρ, he => by
      obtain ⟨heval, hwk⟩ := expr_congr_of_depthLt w a hρ he
      dsimp only [Expr.eval, exprWork]; rw [heval, hwk]; exact ⟨rfl, rfl⟩
  | _, _, _, .mulK _ a, _, _, hρ, he | _, _, _, .divK _ a, _, _, hρ, he
  | _, _, _, .modK _ a, _, _, hρ, he | _, _, _, .not a, _, _, hρ, he
  | _, _, _, .fst a, _, _, hρ, he | _, _, _, .snd a, _, _, hρ, he
  | _, _, _, .inl a, _, _, hρ, he | _, _, _, .inr a, _, _, hρ, he
  | _, _, _, .some a, _, _, hρ, he | _, _, _, .len a, _, _, hρ, he
  | _, _, _, .tconst a, _, _, hρ, he => by
      obtain ⟨heval, hwk⟩ := expr_congr_of_depthLt w a hρ he
      dsimp only [Expr.eval, exprWork]; rw [heval, hwk]; exact ⟨rfl, rfl⟩
  | _, _, _, .add a b, _, _, hρ, he | _, _, _, .sub a b, _, _, hρ, he
  | _, _, _, .lt a b, _, _, hρ, he | _, _, _, .eqN a b, _, _, hρ, he
  | _, _, _, .and a b, _, _, hρ, he | _, _, _, .pair a b, _, _, hρ, he
  | _, _, _, .cons a b, _, _, hρ, he | _, _, _, .take a b, _, _, hρ, he
  | _, _, _, .appendL _ a b, _, _, hρ, he | _, _, _, .tget a b, _, _, hρ, he => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 he
      obtain ⟨ea, wa⟩ := expr_congr_of_depthLt w a hρ ha
      obtain ⟨eb, wb⟩ := expr_congr_of_depthLt w b hρ hb
      dsimp only [Expr.eval, exprWork]; rw [ea, eb, wa, wb]; exact ⟨rfl, rfl⟩
  | _, _, k, .letE a b, ρ₁, ρ₂, hρ, he => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 he
      obtain ⟨ea, wa⟩ := expr_congr_of_depthLt w a hρ ha
      obtain ⟨eb, wb⟩ := expr_congr_of_depthLt (k := k + 1) w b
        (ρ₁ := .cons (a.eval ρ₁) ρ₁) (ρ₂ := .cons (a.eval ρ₂) ρ₂) (And.intro ea hρ) hb
      dsimp only [Expr.eval, exprWork]; rw [wa, wb]; exact ⟨eb, rfl⟩
  | _, _, _, .ite c a b, _, _, hρ, he => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := (Bool.and_eq_true_iff.1 he).imp_left Bool.and_eq_true_iff.1
      obtain ⟨ec, wc⟩ := expr_congr_of_depthLt w c hρ hc
      obtain ⟨ea, wa⟩ := expr_congr_of_depthLt w a hρ ha
      obtain ⟨eb, wb⟩ := expr_congr_of_depthLt w b hρ hb
      dsimp only [Expr.eval, exprWork]; rw [ec, ea, eb, wc, wa, wb]; exact ⟨rfl, rfl⟩
  | _, _, _, .tset c a b, _, _, hρ, he => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := (Bool.and_eq_true_iff.1 he).imp_left Bool.and_eq_true_iff.1
      obtain ⟨ec, wc⟩ := expr_congr_of_depthLt w c hρ hc
      obtain ⟨ea, wa⟩ := expr_congr_of_depthLt w a hρ ha
      obtain ⟨eb, wb⟩ := expr_congr_of_depthLt w b hρ hb
      dsimp only [Expr.eval, exprWork]; rw [ec, ea, eb, wc, wa, wb]; exact ⟨rfl, rfl⟩
  | _, _, k, .caseOpt e n s, ρ₁, ρ₂, hρ, he => by
      obtain ⟨⟨he0, hn⟩, hs⟩ := (Bool.and_eq_true_iff.1 he).imp_left Bool.and_eq_true_iff.1
      obtain ⟨ee, we⟩ := expr_congr_of_depthLt w e hρ he0
      dsimp only [Expr.eval, exprWork]; rw [ee, we]
      cases e.eval ρ₂ with
      | none =>
          obtain ⟨en, wn⟩ := expr_congr_of_depthLt w n hρ hn
          exact ⟨en, congrArg (_ + ·) wn⟩
      | some v =>
          obtain ⟨es, ws⟩ := expr_congr_of_depthLt (k := k + 1) w s
            (ρ₁ := .cons v ρ₁) (ρ₂ := .cons v ρ₂) (And.intro rfl hρ) hs
          exact ⟨es, congrArg (_ + ·) ws⟩
  | _, _, k, .caseSum e l r, ρ₁, ρ₂, hρ, he => by
      obtain ⟨⟨he0, hl⟩, hr⟩ := (Bool.and_eq_true_iff.1 he).imp_left Bool.and_eq_true_iff.1
      obtain ⟨ee, we⟩ := expr_congr_of_depthLt w e hρ he0
      dsimp only [Expr.eval, exprWork]; rw [ee, we]
      cases e.eval ρ₂ with
      | inl a =>
          obtain ⟨el, wl⟩ := expr_congr_of_depthLt (k := k + 1) w l
            (ρ₁ := .cons a ρ₁) (ρ₂ := .cons a ρ₂) (And.intro rfl hρ) hl
          exact ⟨el, congrArg (_ + ·) wl⟩
      | inr b =>
          obtain ⟨er, wr⟩ := expr_congr_of_depthLt (k := k + 1) w r
            (ρ₁ := .cons b ρ₁) (ρ₂ := .cons b ρ₂) (And.intro rfl hρ) hr
          exact ⟨er, congrArg (_ + ·) wr⟩
  | _, _, k, .findB _ l p, ρ₁, ρ₂, hρ, he => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 he
      obtain ⟨el, wl⟩ := expr_congr_of_depthLt w l hρ hl
      have hpe : (fun x => p.eval (.cons x ρ₁)) = fun x => p.eval (.cons x ρ₂) :=
        funext fun x => (expr_congr_of_depthLt (k := k + 1) w p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).1
      have hpw : (fun x => exprWork w p (.cons x ρ₁)) = fun x => exprWork w p (.cons x ρ₂) :=
        funext fun x => (expr_congr_of_depthLt (k := k + 1) w p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).2
      dsimp only [Expr.eval, exprWork]; rw [el, wl, hpe, hpw]; exact ⟨rfl, rfl⟩
  | _, _, k, .anyB _ l p, ρ₁, ρ₂, hρ, he => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 he
      obtain ⟨el, wl⟩ := expr_congr_of_depthLt w l hρ hl
      have hpe : (fun x => p.eval (.cons x ρ₁)) = fun x => p.eval (.cons x ρ₂) :=
        funext fun x => (expr_congr_of_depthLt (k := k + 1) w p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).1
      have hpw : (fun x => exprWork w p (.cons x ρ₁)) = fun x => exprWork w p (.cons x ρ₂) :=
        funext fun x => (expr_congr_of_depthLt (k := k + 1) w p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).2
      dsimp only [Expr.eval, exprWork]; rw [el, wl, hpe, hpw]; exact ⟨rfl, rfl⟩
  | _, _, k, .mapB _ l p, ρ₁, ρ₂, hρ, he => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 he
      obtain ⟨el, wl⟩ := expr_congr_of_depthLt w l hρ hl
      have hpe : (fun x => p.eval (.cons x ρ₁)) = fun x => p.eval (.cons x ρ₂) :=
        funext fun x => (expr_congr_of_depthLt (k := k + 1) w p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).1
      have hpw : (fun x => exprWork w p (.cons x ρ₁)) = fun x => exprWork w p (.cons x ρ₂) :=
        funext fun x => (expr_congr_of_depthLt (k := k + 1) w p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).2
      dsimp only [Expr.eval, exprWork]; rw [el, wl, hpe, hpw]; exact ⟨rfl, rfl⟩
  | _, _, k, .foldrB _ l z f, ρ₁, ρ₂, hρ, he => by
      obtain ⟨⟨hl, hz⟩, hf⟩ := (Bool.and_eq_true_iff.1 he).imp_left Bool.and_eq_true_iff.1
      obtain ⟨el, wl⟩ := expr_congr_of_depthLt w l hρ hl
      obtain ⟨ez, wz⟩ := expr_congr_of_depthLt w z hρ hz
      have hfe : (fun x acc => f.eval (.cons x (.cons acc ρ₁))) =
          fun x acc => f.eval (.cons x (.cons acc ρ₂)) :=
        funext fun x => funext fun acc =>
          (expr_congr_of_depthLt (k := k + 2) w f
            (ρ₁ := .cons x (.cons acc ρ₁)) (ρ₂ := .cons x (.cons acc ρ₂))
            (And.intro rfl (And.intro rfl hρ)) hf).1
      have hfw : (fun x acc => exprWork w f (.cons x (.cons acc ρ₁))) =
          fun x acc => exprWork w f (.cons x (.cons acc ρ₂)) :=
        funext fun x => funext fun acc =>
          (expr_congr_of_depthLt (k := k + 2) w f
            (ρ₁ := .cons x (.cons acc ρ₁)) (ρ₂ := .cons x (.cons acc ρ₂))
            (And.intro rfl (And.intro rfl hρ)) hf).2
      dsimp only [Expr.eval, exprWork]; rw [el, ez, wl, wz, hfe, hfw]; exact ⟨rfl, rfl⟩

private theorem exprDepthLt_liftRen {S₀ : Sig} {Γ Δ : List (Ty S₀)} {a : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {k₁ k₂ : ℕ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), varLt k₁ v = true → varLt k₂ (ξ v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), varLt (k₁ + 1) v = true → varLt (k₂ + 1) (liftRen ξ v) = true
  | _, .zero, _ => rfl
  | _, .succ v, hv => hξ v hv

private theorem exprDepthLt_renameM {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} {k₁ k₂ : ℕ} (e : Expr O Γ t)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), varLt k₁ v = true → varLt k₂ (ξ v) = true) →
      exprDepthLt k₁ e = true → exprDepthLt k₂ (e.renameM ξ) = true
  | _, _, _, _, _, .var v, ξ, hξ, he => hξ v he
  | _, _, _, _, _, .unit, _, _, _ | _, _, _, _, _, .bool _, _, _, _ | _, _, _, _, _, .nat _, _, _, _
  | _, _, _, _, _, .none, _, _, _ | _, _, _, _, _, .nil, _, _, _ => rfl
  | _, _, _, _, _, .op _ a, ξ, hξ, he | _, _, _, _, _, .mulK _ a, ξ, hξ, he
  | _, _, _, _, _, .divK _ a, ξ, hξ, he | _, _, _, _, _, .modK _ a, ξ, hξ, he
  | _, _, _, _, _, .not a, ξ, hξ, he | _, _, _, _, _, .fst a, ξ, hξ, he
  | _, _, _, _, _, .snd a, ξ, hξ, he | _, _, _, _, _, .inl a, ξ, hξ, he
  | _, _, _, _, _, .inr a, ξ, hξ, he | _, _, _, _, _, .some a, ξ, hξ, he
  | _, _, _, _, _, .len a, ξ, hξ, he | _, _, _, _, _, .tconst a, ξ, hξ, he =>
      exprDepthLt_renameM a ξ hξ he
  | _, _, _, _, _, .add a b, ξ, hξ, he | _, _, _, _, _, .sub a b, ξ, hξ, he
  | _, _, _, _, _, .lt a b, ξ, hξ, he | _, _, _, _, _, .eqN a b, ξ, hξ, he
  | _, _, _, _, _, .and a b, ξ, hξ, he | _, _, _, _, _, .pair a b, ξ, hξ, he
  | _, _, _, _, _, .cons a b, ξ, hξ, he | _, _, _, _, _, .take a b, ξ, hξ, he
  | _, _, _, _, _, .appendL _ a b, ξ, hξ, he | _, _, _, _, _, .tget a b, ξ, hξ, he => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 he
      exact Bool.and_eq_true_iff.2 ⟨exprDepthLt_renameM a ξ hξ ha, exprDepthLt_renameM b ξ hξ hb⟩
  | _, _, _, _, _, .letE a b, ξ, hξ, he | _, _, _, _, _, .findB _ a b, ξ, hξ, he
  | _, _, _, _, _, .anyB _ a b, ξ, hξ, he | _, _, _, _, _, .mapB _ a b, ξ, hξ, he => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 he
      exact Bool.and_eq_true_iff.2
        ⟨exprDepthLt_renameM a ξ hξ ha, exprDepthLt_renameM b (liftRen ξ) (exprDepthLt_liftRen hξ) hb⟩
  | _, _, _, _, _, .ite a b c, ξ, hξ, he | _, _, _, _, _, .tset a b c, ξ, hξ, he => by
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.1 he).imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_renameM a ξ hξ ha, exprDepthLt_renameM b ξ hξ hb⟩,
         exprDepthLt_renameM c ξ hξ hc⟩
  | _, _, _, _, _, .caseOpt a b c, ξ, hξ, he => by
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.1 he).imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_renameM a ξ hξ ha, exprDepthLt_renameM b ξ hξ hb⟩,
         exprDepthLt_renameM c (liftRen ξ) (exprDepthLt_liftRen hξ) hc⟩
  | _, _, _, _, _, .caseSum a b c, ξ, hξ, he => by
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.1 he).imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2
          ⟨exprDepthLt_renameM a ξ hξ ha,
           exprDepthLt_renameM b (liftRen ξ) (exprDepthLt_liftRen hξ) hb⟩,
         exprDepthLt_renameM c (liftRen ξ) (exprDepthLt_liftRen hξ) hc⟩
  | _, _, _, _, _, .foldrB _ a b c, ξ, hξ, he => by
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.1 he).imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_renameM a ξ hξ ha, exprDepthLt_renameM b ξ hξ hb⟩,
         exprDepthLt_renameM c (liftRen (liftRen ξ))
           (exprDepthLt_liftRen (exprDepthLt_liftRen hξ)) hc⟩

private theorem compDepthLt_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} {k₁ k₂ : ℕ} (c : Comp O I Γ t)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), varLt k₁ v = true → varLt k₂ (ξ v) = true) →
      compDepthLt k₁ c = true → compDepthLt k₂ (c.renameM ξ) = true
  | _, _, _, _, _, .ret e, ξ, hξ, hc => exprDepthLt_renameM e ξ hξ hc
  | _, _, _, _, _, .sample _ e, ξ, hξ, hc => exprDepthLt_renameM e ξ hξ hc
  | _, _, _, _, _, .query _ e, ξ, hξ, hc => exprDepthLt_renameM e ξ hξ hc
  | _, _, _, _, _, .bind c m, ξ, hξ, hc => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
      exact Bool.and_eq_true_iff.2
        ⟨compDepthLt_renameM c ξ hξ h1, compDepthLt_renameM m (liftRen ξ) (exprDepthLt_liftRen hξ) h2⟩
  | _, _, _, _, _, .ite b c d, ξ, hξ, hc => by
      obtain ⟨⟨hb, h1⟩, h2⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_renameM b ξ hξ hb, compDepthLt_renameM c ξ hξ h1⟩,
         compDepthLt_renameM d ξ hξ h2⟩
  | _, _, _, _, _, .caseOpt e n s, ξ, hξ, hc => by
      obtain ⟨⟨he, h1⟩, h2⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_renameM e ξ hξ he, compDepthLt_renameM n ξ hξ h1⟩,
         compDepthLt_renameM s (liftRen ξ) (exprDepthLt_liftRen hξ) h2⟩
  | _, _, _, _, _, .caseSum e l r, ξ, hξ, hc => by
      obtain ⟨⟨he, h1⟩, h2⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2
          ⟨exprDepthLt_renameM e ξ hξ he,
           compDepthLt_renameM l (liftRen ξ) (exprDepthLt_liftRen hξ) h1⟩,
         compDepthLt_renameM r (liftRen ξ) (exprDepthLt_liftRen hξ) h2⟩
  | _, _, _, _, _, .iter _ e b, ξ, hξ, hc | _, _, _, _, _, .findM _ e b, ξ, hξ, hc
  | _, _, _, _, _, .anyM _ e b, ξ, hξ, hc | _, _, _, _, _, .mapM _ e b, ξ, hξ, hc => by
      obtain ⟨he, hb⟩ := Bool.and_eq_true_iff.1 hc
      exact Bool.and_eq_true_iff.2
        ⟨exprDepthLt_renameM e ξ hξ he, compDepthLt_renameM b (liftRen ξ) (exprDepthLt_liftRen hξ) hb⟩
  | _, _, _, _, _, .consumeFirstM _ l p mk, ξ, hξ, hc => by
      obtain ⟨⟨hl, hp⟩, hmk⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2
          ⟨exprDepthLt_renameM l ξ hξ hl,
           compDepthLt_renameM p (liftRen ξ) (exprDepthLt_liftRen hξ) hp⟩,
         exprDepthLt_renameM mk (liftRen ξ) (exprDepthLt_liftRen hξ) hmk⟩
  | _, _, _, _, _, .foldM _ l z f, ξ, hξ, hc => by
      obtain ⟨⟨hl, hz⟩, hf⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      exact Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_renameM l ξ hξ hl, exprDepthLt_renameM z ξ hξ hz⟩,
         compDepthLt_renameM f (liftRen (liftRen ξ))
           (exprDepthLt_liftRen (exprDepthLt_liftRen hξ)) hf⟩

private theorem compDepthLt_liftE {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (e : Expr O Γ t),
      exprDepthLt k e = true → compDepthLt k (liftE I E tbl stbl e) = true := by
  have hguard : ∀ {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (e0 : Expr O Γ t)
      (c0 : Comp O (withOpQ I E tbl stbl) Γ t),
      exprDepthLt k e0 = true → compDepthLt k c0 = true →
      compDepthLt k (guardQ tbl e0 c0) = true := by
    intro _ _ _ e0 c0 he0 hc0
    unfold guardQ; split_ifs <;> [exact he0; exact hc0]
  have hwk1 : ∀ {Γ : List (Ty S₀)} {a : Ty S₀} {k : ℕ} ⦃u⦄ (v : Var Γ u),
      varLt k v = true → varLt (k + 1) (v.succ : Var (a :: Γ) u) = true := by
    intro _ _ _ _ _ h; exact h
  have hall : ∀ {Δ : List (Ty S₀)} {u : Ty S₀} (q : Expr O Δ u),
      (∀ ⦃w⦄ (v : Var Δ w), varLt Δ.length v = true) → exprDepthLt Δ.length q = true := by
    intro Δ u q
    induction q with
    | var v => intro hv; exact hv v
    | unit | bool _ | nat _ | none | nil => intro _; rfl
    | op _ a iha | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha
    | snd a iha | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
        intro hv; exact iha hv
    | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
    | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
    | appendL _ a b iha ihb | tget a b iha ihb =>
        intro hv; exact Bool.and_eq_true_iff.2 ⟨iha hv, ihb hv⟩
    | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
        intro hv; exact Bool.and_eq_true_iff.2 ⟨iha hv, ihb fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
    | ite a b c iha ihb ihc | tset a b c iha ihb ihc =>
        intro hv; exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨iha hv, ihb hv⟩, ihc hv⟩
    | caseOpt a b c iha ihb ihc =>
        intro hv; exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨iha hv, ihb hv⟩,
          ihc fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
    | caseSum a b c iha ihb ihc =>
        intro hv; exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
          ⟨iha hv, ihb fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩,
          ihc fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
    | foldrB _ a b c iha ihb ihc =>
        intro hv; exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨iha hv, ihb hv⟩,
          ihc fun _ v => by cases v with | zero => rfl | succ w => cases w with | zero => rfl | succ z => exact hv z⟩
  intro Γ t k e
  induction e generalizing k with
  | var v => intro h; exact h
  | unit | bool _ | nat _ | none | nil => intro _; rfl
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      intro h; exact hguard _ _ h (Bool.and_eq_true_iff.2 ⟨iha h, rfl⟩)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
      intro h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      refine hguard _ _ h (Bool.and_eq_true_iff.2 ⟨iha ha, Bool.and_eq_true_iff.2
        ⟨compDepthLt_renameM _ _ hwk1 (ihb hb), rfl⟩⟩)
  | ite c a b ihc iha ihb =>
      intro h
      obtain ⟨⟨hc, ha⟩, hb⟩ := (Bool.and_eq_true_iff.1 h).imp_left Bool.and_eq_true_iff.1
      refine hguard _ _ h (Bool.and_eq_true_iff.2 ⟨ihc hc, Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨rfl, compDepthLt_renameM _ _ hwk1 (iha ha)⟩,
         compDepthLt_renameM _ _ hwk1 (ihb hb)⟩⟩)
  | caseOpt a b c iha ihb ihc =>
      intro h
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.1 h).imp_left Bool.and_eq_true_iff.1
      refine hguard _ _ h (Bool.and_eq_true_iff.2 ⟨iha ha, Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨rfl, compDepthLt_renameM _ _ hwk1 (ihb hb)⟩,
         compDepthLt_renameM _ _ (exprDepthLt_liftRen hwk1) (ihc hc)⟩⟩)
  | caseSum a b c iha ihb ihc =>
      intro h
      obtain ⟨⟨ha, hb⟩, hc⟩ := (Bool.and_eq_true_iff.1 h).imp_left Bool.and_eq_true_iff.1
      refine hguard _ _ h (Bool.and_eq_true_iff.2 ⟨iha ha, Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨rfl, compDepthLt_renameM _ _ (exprDepthLt_liftRen hwk1) (ihb hb)⟩,
         compDepthLt_renameM _ _ (exprDepthLt_liftRen hwk1) (ihc hc)⟩⟩)
  | letE a b iha ihb =>
      intro h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact hguard _ _ h (Bool.and_eq_true_iff.2 ⟨iha ha, ihb hb⟩)
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      intro h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact hguard _ _ h (Bool.and_eq_true_iff.2 ⟨iha ha, Bool.and_eq_true_iff.2
        ⟨rfl, compDepthLt_renameM _ _ (exprDepthLt_liftRen hwk1) (ihb hb)⟩⟩)
  | foldrB _ l z f ihl ihz ihf =>
      intro h
      obtain ⟨⟨hl, hz⟩, hf⟩ := (Bool.and_eq_true_iff.1 h).imp_left Bool.and_eq_true_iff.1
      refine hguard _ _ h (Bool.and_eq_true_iff.2 ⟨ihl hl, Bool.and_eq_true_iff.2
        ⟨rfl,
         Bool.and_eq_true_iff.2 ⟨compDepthLt_renameM _ _ (fun _ v hv => hwk1 _ (hwk1 v hv)) (ihz hz),
           Bool.and_eq_true_iff.2 ⟨rfl,
             compDepthLt_renameM _ _
               (exprDepthLt_liftRen (exprDepthLt_liftRen fun _ v hv => hwk1 _ (hwk1 v hv))) (ihf hf)⟩⟩⟩⟩)
  | tset m i a ihm ihi iha =>
      intro h
      obtain ⟨⟨hm, hi⟩, ha⟩ := (Bool.and_eq_true_iff.1 h).imp_left Bool.and_eq_true_iff.1
      refine hguard _ _ h (Bool.and_eq_true_iff.2 ⟨ihm hm, Bool.and_eq_true_iff.2
        ⟨compDepthLt_renameM _ _ hwk1 (ihi hi), Bool.and_eq_true_iff.2
          ⟨compDepthLt_renameM _ _ (fun _ v hv => hwk1 _ (hwk1 v hv)) (iha ha), rfl⟩⟩⟩)
  | op o a iha =>
      intro h
      dsimp only [liftE]
      split_ifs with ho
      · refine Bool.and_eq_true_iff.2 ⟨iha h, Bool.and_eq_true_iff.2 ⟨rfl, ?_⟩⟩
        exact exprDepthLt_renameM _ _
          (fun _ v _ => by rcases v with _ | ⟨_ | v⟩ <;> [rfl; rfl; exact nomatch v])
          (hall _ fun _ v => by rcases v with _ | ⟨_ | v⟩ <;> [rfl; rfl; exact nomatch v])
      · exact hguard _ _ h (Bool.and_eq_true_iff.2 ⟨iha h, rfl⟩)

private theorem compDepthLt_reSampC {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (c : Comp O I Γ t),
      compDepthLt k c = true → compDepthLt k (reSampC f c) = true := by
  intro _ _ k c hc
  induction c generalizing k <;>
    simp_all [reSampC, Computational.Proofs.WordRAM.Compile.ReSamp.reSampI, compDepthLt]

private theorem compDepthLt_liftC_noStbl {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (c : Comp O I Γ t),
      compDepthLt k c = true → compDepthLt k (liftC I E tbl (noStbl I) c) = true := by
  have hwk1 : ∀ {Γ : List (Ty S₀)} {a : Ty S₀} {k : ℕ} ⦃u⦄ (v : Var Γ u),
      varLt k v = true → varLt (k + 1) (v.succ : Var (a :: Γ) u) = true := by
    intro _ _ _ _ _ h; exact h
  intro Γ t k c
  induction c generalizing k with
  | ret e => intro hc; exact compDepthLt_liftE I E tbl (noStbl I) e hc
  | sample s e =>
      intro hc
      dsimp only [liftC, noStbl]
      have hno : (Option.none : Option (Computational.Proofs.ReductionDsl.OpQuery.SampQ I T' s)).isSome = false := rfl
      simp only [hno, Bool.false_eq_true, ↓reduceDIte]
      cases qFree tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨compDepthLt_liftE I E tbl (noStbl I) e hc, rfl⟩
      · simp only [↓reduceIte]; exact hc
  | query g e =>
      intro hc
      dsimp only [liftC]
      cases qFree tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨compDepthLt_liftE I E tbl (noStbl I) e hc, rfl⟩
      · simp only [↓reduceIte]; exact hc
  | bind c m ihc ihm =>
      intro hc
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
      exact Bool.and_eq_true_iff.2 ⟨ihc h1, ihm h2⟩
  | ite b c d ihc ihd =>
      intro hc
      obtain ⟨⟨hb, h1⟩, h2⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      dsimp only [liftC]
      cases qFree tbl b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨compDepthLt_liftE I E tbl (noStbl I) b hb,
          Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, compDepthLt_renameM _ _ hwk1 (ihc h1)⟩,
            compDepthLt_renameM _ _ hwk1 (ihd h2)⟩⟩
      · simp only [↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨hb, ihc h1⟩, ihd h2⟩
  | caseOpt e n s ihn ihs =>
      intro hc
      obtain ⟨⟨he, h1⟩, h2⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      dsimp only [liftC]
      cases qFree tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨compDepthLt_liftE I E tbl (noStbl I) e he,
          Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, compDepthLt_renameM _ _ hwk1 (ihn h1)⟩,
            compDepthLt_renameM _ _ (exprDepthLt_liftRen hwk1) (ihs h2)⟩⟩
      · simp only [↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨he, ihn h1⟩, ihs h2⟩
  | caseSum e l r ihl ihr =>
      intro hc
      obtain ⟨⟨he, h1⟩, h2⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      dsimp only [liftC]
      cases qFree tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨compDepthLt_liftE I E tbl (noStbl I) e he,
          Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, compDepthLt_renameM _ _ (exprDepthLt_liftRen hwk1) (ihl h1)⟩,
            compDepthLt_renameM _ _ (exprDepthLt_liftRen hwk1) (ihr h2)⟩⟩
      · simp only [↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨he, ihl h1⟩, ihr h2⟩
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
      intro hc
      obtain ⟨he, hb⟩ := Bool.and_eq_true_iff.1 hc
      dsimp only [liftC]
      cases qFree tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨compDepthLt_liftE I E tbl (noStbl I) e he,
          Bool.and_eq_true_iff.2 ⟨rfl, compDepthLt_renameM _ _ (exprDepthLt_liftRen hwk1) (ihb hb)⟩⟩
      · simp only [↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨he, ihb hb⟩
  | consumeFirstM _ l p mk ihp =>
      intro hc
      obtain ⟨⟨hl, hp⟩, hmk⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      dsimp only [liftC]
      cases (qFree tbl l && qFree tbl mk)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨compDepthLt_liftE I E tbl (noStbl I) l hl,
          Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2
            ⟨compDepthLt_renameM _ _ (exprDepthLt_liftRen hwk1) (compDepthLt_liftE I E tbl (noStbl I) mk hmk),
             rfl⟩⟩,
          Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2
            ⟨rfl, Bool.and_eq_true_iff.2 ⟨rfl,
              compDepthLt_renameM _ _ (exprDepthLt_liftRen fun _ v hv => hwk1 _ (hwk1 v hv)) (ihp hp)⟩⟩,
            rfl⟩,
          rfl⟩⟩⟩
      · simp only [↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨hl, ihp hp⟩, hmk⟩
  | foldM _ l z f ihf =>
      intro hc
      obtain ⟨⟨hl, hz⟩, hf⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      dsimp only [liftC]
      cases (qFree tbl l && qFree tbl z)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨compDepthLt_liftE I E tbl (noStbl I) l hl,
          Bool.and_eq_true_iff.2 ⟨compDepthLt_renameM _ _ hwk1 (compDepthLt_liftE I E tbl (noStbl I) z hz),
            Bool.and_eq_true_iff.2 ⟨rfl,
              compDepthLt_renameM _ _
                (exprDepthLt_liftRen (exprDepthLt_liftRen fun _ v hv => hwk1 _ (hwk1 v hv))) (ihf hf)⟩⟩⟩
      · simp only [↓reduceIte]
        exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨hl, hz⟩, ihf hf⟩

private theorem compDepthLt_lowerKindOpC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {k : ℕ}
    (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (hc : compDepthLt k c = true) :
    compDepthLt k (lowerKindOpC S ℓ Pt MP w hw0 c) = true :=
  compDepthLt_liftC_noStbl _ _ _ (reSampC _ c) (compDepthLt_reSampC _ c hc)

theorem comp_congr_of_depthLt {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (cm : Comp O I Γ t) {ρ₁ ρ₂ : Env Γ},
      EnvAgree k ρ₁ ρ₂ → compDepthLt k cm = true →
      wireEval cm ρ₁ = wireEval cm ρ₂ ∧ dynX A W cm ρ₁ = dynX A W cm ρ₂
  | _, _, _, .ret e, _, _, hρ, hc => by
      obtain ⟨ee, we⟩ := expr_congr_of_depthLt W.f e hρ hc
      dsimp only [wireEval, dynX]; rw [ee, we]; exact ⟨rfl, rfl⟩
  | _, _, _, .sample _ e, _, _, hρ, hc => by
      obtain ⟨ee, we⟩ := expr_congr_of_depthLt W.f e hρ hc
      dsimp only [wireEval, dynX]; rw [ee, we]; exact ⟨rfl, rfl⟩
  | _, _, _, .query _ e, _, _, hρ, hc => by
      obtain ⟨ee, we⟩ := expr_congr_of_depthLt W.f e hρ hc
      dsimp only [wireEval, dynX]; rw [ee, we]; exact ⟨rfl, rfl⟩
  | _, _, k, .bind c m, ρ₁, ρ₂, hρ, hc => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
      obtain ⟨wc, dc⟩ := comp_congr_of_depthLt A W c hρ h1
      have hmw : (fun x => wireEval m (.cons x ρ₁)) = fun x => wireEval m (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W m
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) h2).1
      have hmd : (fun x => dynX A W m (.cons x ρ₁)) = fun x => dynX A W m (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W m
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) h2).2
      dsimp only [wireEval, dynX]; rw [wc, dc, hmw, hmd]; exact ⟨rfl, rfl⟩
  | _, _, _, .ite b c d, _, _, hρ, hc => by
      obtain ⟨⟨hb, h1⟩, h2⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      obtain ⟨eb, wb⟩ := expr_congr_of_depthLt W.f b hρ hb
      obtain ⟨wc, dc⟩ := comp_congr_of_depthLt A W c hρ h1
      obtain ⟨wd, dd⟩ := comp_congr_of_depthLt A W d hρ h2
      dsimp only [wireEval, dynX]; rw [eb, wb, wc, dc, wd, dd]; exact ⟨rfl, rfl⟩
  | _, _, k, .caseOpt e n s, ρ₁, ρ₂, hρ, hc => by
      obtain ⟨⟨he, h1⟩, h2⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      obtain ⟨ee, we⟩ := expr_congr_of_depthLt W.f e hρ he
      dsimp only [wireEval, dynX]; rw [ee, we]
      cases e.eval ρ₂ with
      | none =>
          obtain ⟨wn, dn⟩ := comp_congr_of_depthLt A W n hρ h1
          exact ⟨wn, congrArg (_ + ·) dn⟩
      | some v =>
          obtain ⟨ws, ds⟩ := comp_congr_of_depthLt (k := k + 1) A W s
            (ρ₁ := .cons v ρ₁) (ρ₂ := .cons v ρ₂) (And.intro rfl hρ) h2
          exact ⟨ws, congrArg (_ + ·) ds⟩
  | _, _, k, .caseSum e l r, ρ₁, ρ₂, hρ, hc => by
      obtain ⟨⟨he, h1⟩, h2⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      obtain ⟨ee, we⟩ := expr_congr_of_depthLt W.f e hρ he
      dsimp only [wireEval, dynX]; rw [ee, we]
      cases e.eval ρ₂ with
      | inl a =>
          obtain ⟨wl, dl⟩ := comp_congr_of_depthLt (k := k + 1) A W l
            (ρ₁ := .cons a ρ₁) (ρ₂ := .cons a ρ₂) (And.intro rfl hρ) h1
          exact ⟨wl, congrArg (_ + ·) dl⟩
      | inr b =>
          obtain ⟨wr, dr⟩ := comp_congr_of_depthLt (k := k + 1) A W r
            (ρ₁ := .cons b ρ₁) (ρ₂ := .cons b ρ₂) (And.intro rfl hρ) h2
          exact ⟨wr, congrArg (_ + ·) dr⟩
  | _, _, k, .iter _ e b, ρ₁, ρ₂, hρ, hc => by
      obtain ⟨he, hb⟩ := Bool.and_eq_true_iff.1 hc
      obtain ⟨ee, we⟩ := expr_congr_of_depthLt W.f e hρ he
      have hbw : (fun x => wireEval b (.cons x ρ₁)) = fun x => wireEval b (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W b
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hb).1
      have hbd : (fun x => dynX A W b (.cons x ρ₁)) = fun x => dynX A W b (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W b
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hb).2
      dsimp only [wireEval, dynX]; rw [ee, we, hbw]
      refine ⟨rfl, congrArg (_ + ·) (congrArg (_ * ·) (congrArg sSup ?_))⟩
      ext v; simp only [Set.mem_ofPred_eq, congrFun hbd]
  | _, _, k, .findM _ l p, ρ₁, ρ₂, hρ, hc => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 hc
      obtain ⟨el, wl⟩ := expr_congr_of_depthLt W.f l hρ hl
      have hpw : (fun x => wireEval p (.cons x ρ₁)) = fun x => wireEval p (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).1
      have hpd : (fun x => dynX A W p (.cons x ρ₁)) = fun x => dynX A W p (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).2
      dsimp only [wireEval, dynX]; rw [el, wl, hpw, hpd]; exact ⟨rfl, rfl⟩
  | _, _, k, .anyM _ l p, ρ₁, ρ₂, hρ, hc => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 hc
      obtain ⟨el, wl⟩ := expr_congr_of_depthLt W.f l hρ hl
      have hpw : (fun x => wireEval p (.cons x ρ₁)) = fun x => wireEval p (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).1
      have hpd : (fun x => dynX A W p (.cons x ρ₁)) = fun x => dynX A W p (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).2
      dsimp only [wireEval, dynX]; rw [el, wl, hpw, hpd]; exact ⟨rfl, rfl⟩
  | _, _, k, .mapM _ l p, ρ₁, ρ₂, hρ, hc => by
      obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 hc
      obtain ⟨el, wl⟩ := expr_congr_of_depthLt W.f l hρ hl
      have hpw : (fun x => wireEval p (.cons x ρ₁)) = fun x => wireEval p (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).1
      have hpd : (fun x => dynX A W p (.cons x ρ₁)) = fun x => dynX A W p (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).2
      dsimp only [wireEval, dynX]; rw [el, wl, hpw, hpd]; exact ⟨rfl, rfl⟩
  | _, _, k, .consumeFirstM _ l p mk, ρ₁, ρ₂, hρ, hc => by
      obtain ⟨⟨hl, hp⟩, hmk⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      obtain ⟨el, wl⟩ := expr_congr_of_depthLt W.f l hρ hl
      have hpw : (fun x => wireEval p (.cons x ρ₁)) = fun x => wireEval p (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).1
      have hpd : (fun x => dynX A W p (.cons x ρ₁)) = fun x => dynX A W p (.cons x ρ₂) :=
        funext fun x => (comp_congr_of_depthLt (k := k + 1) A W p
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hp).2
      have hmke : (fun x => mk.eval (.cons x ρ₁)) = fun x => mk.eval (.cons x ρ₂) :=
        funext fun x => (expr_congr_of_depthLt (k := k + 1) W.f mk
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hmk).1
      have hmkw : (fun x => exprWork W.f mk (.cons x ρ₁)) = fun x => exprWork W.f mk (.cons x ρ₂) :=
        funext fun x => (expr_congr_of_depthLt (k := k + 1) W.f mk
          (ρ₁ := .cons x ρ₁) (ρ₂ := .cons x ρ₂) (And.intro rfl hρ) hmk).2
      dsimp only [wireEval, dynX]; rw [el, wl, hpw, hmke]
      refine ⟨rfl, congrArg (_ + ·) ?_⟩
      unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX
      congr 1; apply List.map_congr_left
      intro x _; rw [congrFun hpd x, congrFun hmkw x]
  | _, _, k, .foldM _ l z f, ρ₁, ρ₂, hρ, hc => by
      obtain ⟨⟨hl, hz⟩, hf⟩ := (Bool.and_eq_true_iff.1 hc).imp_left Bool.and_eq_true_iff.1
      obtain ⟨el, wl⟩ := expr_congr_of_depthLt W.f l hρ hl
      obtain ⟨ez, wz⟩ := expr_congr_of_depthLt W.f z hρ hz
      have hfw : (fun x acc => wireEval f (.cons x (.cons acc ρ₁))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ₂)) :=
        funext fun x => funext fun acc =>
          (comp_congr_of_depthLt (k := k + 2) A W f
            (ρ₁ := .cons x (.cons acc ρ₁)) (ρ₂ := .cons x (.cons acc ρ₂))
            (And.intro rfl (And.intro rfl hρ)) hf).1
      have hfd : (fun x acc => dynX A W f (.cons x (.cons acc ρ₁))) =
          fun x acc => dynX A W f (.cons x (.cons acc ρ₂)) :=
        funext fun x => funext fun acc =>
          (comp_congr_of_depthLt (k := k + 2) A W f
            (ρ₁ := .cons x (.cons acc ρ₁)) (ρ₂ := .cons x (.cons acc ρ₂))
            (And.intro rfl (And.intro rfl hρ)) hf).2
      dsimp only [wireEval, dynX]; rw [el, ez, wl, wz, hfw]
      refine ⟨rfl, congrArg (_ + ·) (congrArg (_ * ·) (congrArg sSup ?_))⟩
      ext v; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k', hk', x, hx, acc, hacc, rfl⟩
        exact ⟨k', hk', x, hx, acc, hacc, congrFun (congrFun hfd x) acc⟩
      · rintro ⟨k', hk', x, hx, acc, hacc, rfl⟩
        exact ⟨k', hk', x, hx, acc, hacc, (congrFun (congrFun hfd x) acc).symm⟩

/-- Scrubs `mbSends` (`s.1.1.2.2.2 := []`) and `drvSt` (`s.1.2.2.2.2.2.1 := emptySt`) so `s`
satisfies `KindReach` while leaving `prins`, `cp`, `adv`, `insts`, `metas`, and `sessH` untouched. -/
@[expose] def scrubDrvForKind (S : Setup) (ℓ : ℕ) (Pt : Type)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) :
    (PrefixExecSigmaTy S ℓ Pt).denote :=
  let emptySt : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote :=
    (false, ([], ([], ([], ([], ([], ([], ([], ([], ([], []))))))))))
  (((s.1.1.1, (s.1.1.2.1, (s.1.1.2.2.1, []))),
    (s.1.2.1, (s.1.2.2.1, (s.1.2.2.2.1, (s.1.2.2.2.2.1, (emptySt, s.1.2.2.2.2.2.2)))))),
   s.2)

private theorem csSup_eq_zero_of_forall_zero {S : Set ℕ} (h : ∀ x ∈ S, x = 0) : sSup S = 0 :=
  Nat.eq_zero_of_le_zero (csSup_le' fun x hx => le_of_eq (h x hx))

private theorem add_sSup_image_congr {α : Type} (n : ℕ) (S : Set α) {f g : α → ℕ}
    (h : ∀ x, f x = g x) : n + sSup (f '' S) = n + sSup (g '' S) := by
  rw [funext h]

private theorem qFree_of_isPure_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ιW : Type} (W : OracleSpec ιW) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      ExprOps IsPureE2EOp e → qFree (modelRawTbl ℓ Pt W MP) e = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
      intro h
      rcases o with (opPure | _) | _
      · dsimp only [qFree, modelRawTbl, Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRawTbl]
        exact iha h.2
      all_goals exact nomatch h.1
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2]; rfl
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2.1, ihc h.2.2]; rfl

private def inlBLoc {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → Bool
  | .inl _ => true
  | .inr _ => false

private theorem isInl_of_inlB_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (h : exprOpsB (inlBLoc (Pt := Pt)) e = true) : ExprOps IsInlE2EOp e :=
  ExprOps.mono (fun o ho => by rcases o with o | o <;> [trivial; exact nomatch ho]) e
    (exprOps_of_exprOpsB _ e h)

private theorem qFree_renameM_loc {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      qFree tbl (e.renameM ξ) = qFree tbl e
  | _, _, _, .var _, _ | _, _, _, .unit, _ | _, _, _, .bool _, _ | _, _, _, .nat _, _
  | _, _, _, .none, _ | _, _, _, .nil, _ => rfl
  | _, _, _, .op _ a, ξ => by dsimp only [Expr.renameM, qFree]; rw [qFree_renameM_loc tbl a ξ]
  | _, _, _, .mulK _ a, ξ | _, _, _, .divK _ a, ξ | _, _, _, .modK _ a, ξ | _, _, _, .not a, ξ
  | _, _, _, .fst a, ξ | _, _, _, .snd a, ξ | _, _, _, .inl a, ξ | _, _, _, .inr a, ξ
  | _, _, _, .some a, ξ | _, _, _, .len a, ξ | _, _, _, .tconst a, ξ => qFree_renameM_loc tbl a ξ
  | _, _, _, .add a b, ξ | _, _, _, .sub a b, ξ | _, _, _, .lt a b, ξ | _, _, _, .eqN a b, ξ
  | _, _, _, .and a b, ξ | _, _, _, .pair a b, ξ | _, _, _, .cons a b, ξ | _, _, _, .take a b, ξ
  | _, _, _, .appendL _ a b, ξ | _, _, _, .findB _ a b, ξ | _, _, _, .anyB _ a b, ξ
  | _, _, _, .mapB _ a b, ξ | _, _, _, .tget a b, ξ | _, _, _, .letE a b, ξ => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM_loc tbl a ξ, qFree_renameM_loc tbl b _]
  | _, _, _, .ite a b c, ξ | _, _, _, .caseOpt a b c, ξ | _, _, _, .caseSum a b c, ξ
  | _, _, _, .foldrB _ a b c, ξ | _, _, _, .tset a b c, ξ => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM_loc tbl a ξ, qFree_renameM_loc tbl b _, qFree_renameM_loc tbl c _]

private theorem qFree_prepLocalSm {S : Setup} {ℓ : ℕ} {Pt : Type} {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) (qSt nC nP : ℕ) :
    qFree (modelRawTbl ℓ Pt W MP)
      (liftE2EExpr (Pt := Pt) (prepLocalSmE2EE (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        qSt nC nP)) = true :=
  qFree_of_isPure_loc W _ (isPure_liftE2E _ (isInl_of_inlB_loc (MP := MP) _ (by rfl)))

private theorem foldGetOpt_oob {α : Type} (L ix : ℕ) (hL : L < ix) :
    ∀ (xs : List α),
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + ix = L) = true then some x else acc.2))
        (0, none)).1 = xs.length ∧
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + ix = L) = true then some x else acc.2))
        (0, none)).2 = none
  | [] => ⟨rfl, rfl⟩
  | _ :: xs => by
      obtain ⟨ih1, ih2⟩ := foldGetOpt_oob L ix hL xs
      simp only [List.foldr_cons, ih1, ih2]
      have hne : ¬ (xs.length + 1 + ix = L) := by omega
      simp [hne]

private theorem listGetOptE_lift_oob {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (K : ℕ)
    (lE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list t))
    (iE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (hlNo : exprNoOps (liftE2EExpr (Pt := Pt) lE) = true)
    (hiNo : exprNoOps (liftE2EExpr (Pt := Pt) iE) = true)
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (ρ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (hOob : ((liftE2EExpr (Pt := Pt) lE).eval ρ).length < (liftE2EExpr (Pt := Pt) iE).eval ρ) :
    (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE)).eval ρ = none ∧
      exprWork w (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE)) ρ = 0 := by
  have hNo : exprNoOps (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE)) = true := by
    dsimp only [listGetOptE, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, exprNoOps, OpFreeExpr]
    simp [hlNo, hiNo]
  refine ⟨?_, exprWork_eq_zero_of_exprNoOps w _ ρ hNo⟩
  dsimp only [listGetOptE, liftE2EExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Env.get]
  exact (foldGetOpt_oob _ _ hOob _).2

private theorem caseOpt_eval_work {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (w : (o : O.Op) → (O.dom o).denote → ℕ)
    (e : Expr O Γ (.opt a)) (n : Expr O Γ b) (s : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (Expr.caseOpt e n s).eval ρ =
      Option.elim (e.eval ρ) (n.eval ρ) (fun v => s.eval (.cons v ρ)) ∧
    exprWork w (Expr.caseOpt e n s) ρ =
      exprWork w e ρ + Option.elim (e.eval ρ) (exprWork w n ρ) (fun v => exprWork w s (.cons v ρ)) := by
  dsimp only [Expr.eval, exprWork]
  cases e.eval ρ <;> exact ⟨rfl, rfl⟩

private theorem ite_eval_work {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {b : Ty S₀}
    (w : (o : O.Op) → (O.dom o).denote → ℕ)
    (c : Expr O Γ .bool) (t e : Expr O Γ b) (ρ : Env Γ) :
    (Expr.ite c t e).eval ρ = (if c.eval ρ then t.eval ρ else e.eval ρ) ∧
    exprWork w (Expr.ite c t e) ρ = exprWork w c ρ + max (exprWork w t ρ) (exprWork w e ρ) :=
  ⟨rfl, rfl⟩

private theorem letE_eval_work {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (w : (o : O.Op) → (O.dom o).denote → ℕ)
    (x : Expr O Γ a) (body : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (Expr.letE x body).eval ρ = body.eval (.cons (x.eval ρ) ρ) ∧
    exprWork w (Expr.letE x body) ρ = exprWork w x ρ + exprWork w body (.cons (x.eval ρ) ρ) :=
  ⟨rfl, rfl⟩

private theorem pair_eval_work {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (w : (o : O.Op) → (O.dom o).denote → ℕ)
    (x : Expr O Γ a) (y : Expr O Γ b) (ρ : Env Γ) :
    (Expr.pair x y).eval ρ = (x.eval ρ, y.eval ρ) ∧
    exprWork w (Expr.pair x y) ρ = exprWork w x ρ + exprWork w y ρ :=
  ⟨rfl, rfl⟩

private theorem not_eval_work {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)}
    (w : (o : O.Op) → (O.dom o).denote → ℕ)
    (x : Expr O Γ .bool) (ρ : Env Γ) :
    (Expr.not x).eval ρ = !(x.eval ρ) ∧
    exprWork w (Expr.not x) ρ = exprWork w x ρ :=
  ⟨rfl, rfl⟩

private theorem liftE2EExpr_letE {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (x : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (body : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b) :
    liftE2EExpr (Pt := Pt) (.letE x body) =
      .letE (liftE2EExpr (Pt := Pt) x) (liftE2EExpr (Pt := Pt) body) := rfl

private theorem liftE2EExpr_eLet {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (x : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (body : Var (a :: Γ) a → Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b) :
    liftE2EExpr (Pt := Pt) (eLet x body) =
      .letE (liftE2EExpr (Pt := Pt) x) (liftE2EExpr (Pt := Pt) (body .zero)) := rfl

private theorem liftE2EExpr_ite {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {b : Ty (e2eSig ℓ)}
    (c : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (t e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b) :
    liftE2EExpr (Pt := Pt) (.ite c t e) =
      .ite (liftE2EExpr (Pt := Pt) c) (liftE2EExpr (Pt := Pt) t) (liftE2EExpr (Pt := Pt) e) := rfl

private theorem liftE2EExpr_caseOpt {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (n : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b)
    (s : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b) :
    liftE2EExpr (Pt := Pt) (.caseOpt e n s) =
      .caseOpt (liftE2EExpr (Pt := Pt) e) (liftE2EExpr (Pt := Pt) n) (liftE2EExpr (Pt := Pt) s) :=
  rfl

private theorem liftE2EExpr_pair {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (x : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (y : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b) :
    liftE2EExpr (Pt := Pt) (.pair x y) =
      .pair (liftE2EExpr (Pt := Pt) x) (liftE2EExpr (Pt := Pt) y) := rfl

private theorem liftE2EExpr_not {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (x : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool) :
    liftE2EExpr (Pt := Pt) (.not x) = .not (liftE2EExpr (Pt := Pt) x) := rfl

private theorem liftE2EExpr_caseSum {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b c : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b))
    (l : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) c)
    (r : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (b :: Γ) c) :
    liftE2EExpr (Pt := Pt) (.caseSum e l r) =
      .caseSum (liftE2EExpr (Pt := Pt) e) (liftE2EExpr (Pt := Pt) l) (liftE2EExpr (Pt := Pt) r) :=
  rfl

private theorem caseSum_eval_eq {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b c : Ty S₀}
    (e : Expr O Γ (.sum a b)) (l : Expr O (a :: Γ) c) (r : Expr O (b :: Γ) c) (ρ : Env Γ) :
    (Expr.caseSum e l r).eval ρ =
      Sum.elim (fun x => l.eval (.cons x ρ)) (fun y => r.eval (.cons y ρ)) (e.eval ρ) := by
  dsimp only [Expr.eval]; cases e.eval ρ <;> rfl

private theorem isBobRecvSmQueryE_lift_eval_eq {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (qE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ smQT)
    {ρ₁ ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ)}
    (hq : (liftE2EExpr (Pt := Pt) qE).eval ρ₁ = (liftE2EExpr (Pt := Pt) qE).eval ρ₂) :
    (liftE2EExpr (Pt := Pt) (isBobRecvSmQueryE qE)).eval ρ₁ =
      (liftE2EExpr (Pt := Pt) (isBobRecvSmQueryE qE)).eval ρ₂ := by
  unfold isBobRecvSmQueryE Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum
  rw [liftE2EExpr_caseSum (MP := MP),
      caseSum_eval_eq _ _ _ ρ₁, caseSum_eval_eq _ _ _ ρ₂, hq]
  cases (liftE2EExpr (Pt := Pt) qE).eval ρ₂ with
  | inl _ => rfl
  | inr _ =>
      dsimp only [Sum.elim]
      exact (expr_congr_of_depthLt (fun _ _ => 0) _
        (envAgree_cons rfl (envAgree_zero ρ₁ ρ₂)) rfl).1

private theorem varLt_liftVar {ℓ : ℕ} {Pt : Type} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (k : ℕ) (v : Var Γ t),
      varLt k (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar (Pt := Pt) v) =
        varLt k v
  | _, _, 0, _ => rfl
  | _, _, _ + 1, .zero => rfl
  | _, _, k + 1, .succ v => varLt_liftVar k v

private theorem exprDepthLt_castExprTy {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (h : t = u) (k : ℕ) (e : Expr O Γ t) :
    exprDepthLt k (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy h e) =
      exprDepthLt k e := by
  cases h; rfl

private theorem exprDepthLt_liftE2EExpr {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (k : ℕ)
      (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      exprDepthLt k (liftE2EExpr (Pt := Pt) e) = exprDepthLt k e
  | _, _, k, .var v => varLt_liftVar k v
  | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .nat _ | _, _, _, .none | _, _, _, .nil => rfl
  | _, _, k, .op _ a => by
      dsimp only [liftE2EExpr]
      rw [exprDepthLt_castExprTy]
      dsimp only [exprDepthLt]
      rw [exprDepthLt_castExprTy, exprDepthLt_liftE2EExpr k a]
  | _, _, k, .mulK _ a | _, _, k, .divK _ a | _, _, k, .modK _ a | _, _, k, .not a
  | _, _, k, .fst a | _, _, k, .snd a | _, _, k, .inl a | _, _, k, .inr a
  | _, _, k, .some a | _, _, k, .len a | _, _, k, .tconst a => exprDepthLt_liftE2EExpr k a
  | _, _, k, .add a b | _, _, k, .sub a b | _, _, k, .lt a b | _, _, k, .eqN a b
  | _, _, k, .and a b | _, _, k, .pair a b | _, _, k, .cons a b | _, _, k, .take a b
  | _, _, k, .appendL _ a b | _, _, k, .tget a b => by
      dsimp only [liftE2EExpr, exprDepthLt]
      rw [exprDepthLt_liftE2EExpr k a, exprDepthLt_liftE2EExpr k b]
  | _, _, k, .letE a b | _, _, k, .findB _ a b | _, _, k, .anyB _ a b | _, _, k, .mapB _ a b => by
      dsimp only [liftE2EExpr, exprDepthLt]
      rw [exprDepthLt_liftE2EExpr k a, exprDepthLt_liftE2EExpr (k + 1) b]
  | _, _, k, .ite a b c | _, _, k, .tset a b c => by
      dsimp only [liftE2EExpr, exprDepthLt]
      rw [exprDepthLt_liftE2EExpr k a, exprDepthLt_liftE2EExpr k b, exprDepthLt_liftE2EExpr k c]
  | _, _, k, .caseOpt a b c => by
      dsimp only [liftE2EExpr, exprDepthLt]
      rw [exprDepthLt_liftE2EExpr k a, exprDepthLt_liftE2EExpr k b,
        exprDepthLt_liftE2EExpr (k + 1) c]
  | _, _, k, .caseSum a b c => by
      dsimp only [liftE2EExpr, exprDepthLt]
      rw [exprDepthLt_liftE2EExpr k a, exprDepthLt_liftE2EExpr (k + 1) b,
        exprDepthLt_liftE2EExpr (k + 1) c]
  | _, _, k, .foldrB _ a b c => by
      dsimp only [liftE2EExpr, exprDepthLt]
      rw [exprDepthLt_liftE2EExpr k a, exprDepthLt_liftE2EExpr k b,
        exprDepthLt_liftE2EExpr (k + 2) c]

private theorem letE_lift_eval_work_eq {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (xE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (bodyE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b)
    (ρ₁ ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (hxEv : (liftE2EExpr (Pt := Pt) xE).eval ρ₁ = (liftE2EExpr (Pt := Pt) xE).eval ρ₂)
    (hxNo : exprNoOps (liftE2EExpr (Pt := Pt) xE) = true)
    (hbDepth : exprDepthLt 1 bodyE = true) :
    (liftE2EExpr (Pt := Pt) (.letE xE bodyE)).eval ρ₁ =
      (liftE2EExpr (Pt := Pt) (.letE xE bodyE)).eval ρ₂ ∧
    exprWork w (liftE2EExpr (Pt := Pt) (.letE xE bodyE)) ρ₁ =
      exprWork w (liftE2EExpr (Pt := Pt) (.letE xE bodyE)) ρ₂ := by
  have hbD : exprDepthLt 1 (liftE2EExpr (Pt := Pt) bodyE) = true :=
    (exprDepthLt_liftE2EExpr (MP := MP) 1 bodyE).trans hbDepth
  rw [liftE2EExpr_letE (MP := MP),
      (letE_eval_work w _ _ ρ₁).1, (letE_eval_work w _ _ ρ₂).1,
      (letE_eval_work w _ _ ρ₁).2, (letE_eval_work w _ _ ρ₂).2,
      exprWork_eq_zero_of_exprNoOps w _ ρ₁ hxNo,
      exprWork_eq_zero_of_exprNoOps w _ ρ₂ hxNo,
      Nat.zero_add, Nat.zero_add]
  exact expr_congr_of_depthLt w _ (envAgree_cons hxEv (envAgree_zero ρ₁ ρ₂)) hbD

private theorem filterLocalSmQueryE_lift_eval_work_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} {Γ : List (Ty (e2eSig ℓ))}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (bobAccE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S))
    (hdrE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT)
    (qE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ smQT)
    {ρ₁ ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ)}
    (hba : (liftE2EExpr (Pt := Pt) bobAccE).eval ρ₁ = (liftE2EExpr (Pt := Pt) bobAccE).eval ρ₂)
    (hsid : (liftE2EExpr (Pt := Pt) sidE).eval ρ₁ = (liftE2EExpr (Pt := Pt) sidE).eval ρ₂)
    (hhdr : (liftE2EExpr (Pt := Pt) hdrE).eval ρ₁ = (liftE2EExpr (Pt := Pt) hdrE).eval ρ₂)
    (hq : (liftE2EExpr (Pt := Pt) qE).eval ρ₁ = (liftE2EExpr (Pt := Pt) qE).eval ρ₂)
    (hbaNo : exprNoOps (liftE2EExpr (Pt := Pt) bobAccE) = true)
    (hsidNo : exprNoOps (liftE2EExpr (Pt := Pt) sidE) = true)
    (hhdrNo : exprNoOps (liftE2EExpr (Pt := Pt) hdrE) = true)
    (hqNo : exprNoOps (liftE2EExpr (Pt := Pt) qE) = true) :
    (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE)).eval ρ₁ =
      (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE)).eval ρ₂ ∧
    exprWork w (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE)) ρ₁ =
      exprWork w (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE)) ρ₂ := by
  unfold filterLocalSmQueryE eLet
  refine letE_lift_eval_work_eq w _ _ ρ₁ ρ₂ ?_ ?_ rfl
  · dsimp only [liftE2EExpr, Expr.eval]
    rw [hba, hsid, hhdr, hq]
  · dsimp only [liftE2EExpr, exprNoOps, OpFreeExpr]
    simp only [hbaNo, hsidNo, hhdrNo, hqNo, Bool.and_self]

private theorem ite_lift_scrub_step_of_cond {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (cE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (tE eE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (prepLocalSmOutTy S ℓ))
    (ρ₁ ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (hc : (liftE2EExpr (Pt := Pt) cE).eval ρ₁ = (liftE2EExpr (Pt := Pt) cE).eval ρ₂ ∧
      exprWork w (liftE2EExpr (Pt := Pt) cE) ρ₁ = exprWork w (liftE2EExpr (Pt := Pt) cE) ρ₂)
    (htNo : exprNoOps (liftE2EExpr (Pt := Pt) tE) = true)
    (ht : (∃ a₁ a₂, (liftE2EExpr (Pt := Pt) tE).eval ρ₁ = .inl a₁ ∧
        (liftE2EExpr (Pt := Pt) tE).eval ρ₂ = .inl a₂) ∨
      (∃ act, (liftE2EExpr (Pt := Pt) tE).eval ρ₁ = .inr act ∧
        (liftE2EExpr (Pt := Pt) tE).eval ρ₂ = .inr act))
    (he : exprWork w (liftE2EExpr (Pt := Pt) eE) ρ₁ = exprWork w (liftE2EExpr (Pt := Pt) eE) ρ₂ ∧
      ((∃ a₁ a₂, (liftE2EExpr (Pt := Pt) eE).eval ρ₁ = .inl a₁ ∧
          (liftE2EExpr (Pt := Pt) eE).eval ρ₂ = .inl a₂) ∨
       (∃ act, (liftE2EExpr (Pt := Pt) eE).eval ρ₁ = .inr act ∧
          (liftE2EExpr (Pt := Pt) eE).eval ρ₂ = .inr act))) :
    exprWork w (liftE2EExpr (Pt := Pt) (.ite cE tE eE)) ρ₁ =
      exprWork w (liftE2EExpr (Pt := Pt) (.ite cE tE eE)) ρ₂ ∧
    ((∃ a₁ a₂, (liftE2EExpr (Pt := Pt) (.ite cE tE eE)).eval ρ₁ = .inl a₁ ∧
        (liftE2EExpr (Pt := Pt) (.ite cE tE eE)).eval ρ₂ = .inl a₂) ∨
     (∃ act, (liftE2EExpr (Pt := Pt) (.ite cE tE eE)).eval ρ₁ = .inr act ∧
        (liftE2EExpr (Pt := Pt) (.ite cE tE eE)).eval ρ₂ = .inr act)) := by
  rw [liftE2EExpr_ite (MP := MP),
      (ite_eval_work w _ _ _ ρ₁).1, (ite_eval_work w _ _ _ ρ₂).1,
      (ite_eval_work w _ _ _ ρ₁).2, (ite_eval_work w _ _ _ ρ₂).2,
      exprWork_eq_zero_of_exprNoOps w _ ρ₁ htNo,
      exprWork_eq_zero_of_exprNoOps w _ ρ₂ htNo,
      Nat.zero_max, Nat.zero_max, hc.1, hc.2]
  refine ⟨congrArg (_ + ·) he.1, ?_⟩
  cases (liftE2EExpr (Pt := Pt) cE).eval ρ₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact he.2
  · exact ht

private theorem letE_lift_scrub_step {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (xE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (bodyE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) (prepLocalSmOutTy S ℓ))
    (ρ₁ ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (hx : (liftE2EExpr (Pt := Pt) xE).eval ρ₁ = (liftE2EExpr (Pt := Pt) xE).eval ρ₂ ∧
      exprWork w (liftE2EExpr (Pt := Pt) xE) ρ₁ = exprWork w (liftE2EExpr (Pt := Pt) xE) ρ₂)
    (hb : ∀ v : (liftTy (Pt := Pt) a).denote,
      exprWork w (liftE2EExpr (Pt := Pt) bodyE) (.cons v ρ₁) =
        exprWork w (liftE2EExpr (Pt := Pt) bodyE) (.cons v ρ₂) ∧
      ((∃ a₁ a₂, (liftE2EExpr (Pt := Pt) bodyE).eval (.cons v ρ₁) = .inl a₁ ∧
          (liftE2EExpr (Pt := Pt) bodyE).eval (.cons v ρ₂) = .inl a₂) ∨
       (∃ act, (liftE2EExpr (Pt := Pt) bodyE).eval (.cons v ρ₁) = .inr act ∧
          (liftE2EExpr (Pt := Pt) bodyE).eval (.cons v ρ₂) = .inr act))) :
    exprWork w (liftE2EExpr (Pt := Pt) (.letE xE bodyE)) ρ₁ =
      exprWork w (liftE2EExpr (Pt := Pt) (.letE xE bodyE)) ρ₂ ∧
    ((∃ a₁ a₂, (liftE2EExpr (Pt := Pt) (.letE xE bodyE)).eval ρ₁ = .inl a₁ ∧
        (liftE2EExpr (Pt := Pt) (.letE xE bodyE)).eval ρ₂ = .inl a₂) ∨
     (∃ act, (liftE2EExpr (Pt := Pt) (.letE xE bodyE)).eval ρ₁ = .inr act ∧
        (liftE2EExpr (Pt := Pt) (.letE xE bodyE)).eval ρ₂ = .inr act)) := by
  rw [liftE2EExpr_letE (MP := MP),
      (letE_eval_work w _ _ ρ₁).1, (letE_eval_work w _ _ ρ₂).1,
      (letE_eval_work w _ _ ρ₁).2, (letE_eval_work w _ _ ρ₂).2,
      hx.1, hx.2]
  have h := hb ((liftE2EExpr (Pt := Pt) xE).eval ρ₂)
  exact ⟨congrArg (exprWork w (liftE2EExpr (Pt := Pt) xE) ρ₂ + ·) h.1, h.2⟩

private theorem ite_lift_scrub_step {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (cE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (tE eE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (prepLocalSmOutTy S ℓ))
    (ρ₁ ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (hcEv : (liftE2EExpr (Pt := Pt) cE).eval ρ₁ = (liftE2EExpr (Pt := Pt) cE).eval ρ₂)
    (hcNo : exprNoOps (liftE2EExpr (Pt := Pt) cE) = true)
    (htNo : exprNoOps (liftE2EExpr (Pt := Pt) tE) = true)
    (ht : (∃ a₁ a₂, (liftE2EExpr (Pt := Pt) tE).eval ρ₁ = .inl a₁ ∧
        (liftE2EExpr (Pt := Pt) tE).eval ρ₂ = .inl a₂) ∨
      (∃ act, (liftE2EExpr (Pt := Pt) tE).eval ρ₁ = .inr act ∧
        (liftE2EExpr (Pt := Pt) tE).eval ρ₂ = .inr act))
    (he : exprWork w (liftE2EExpr (Pt := Pt) eE) ρ₁ = exprWork w (liftE2EExpr (Pt := Pt) eE) ρ₂ ∧
      ((∃ a₁ a₂, (liftE2EExpr (Pt := Pt) eE).eval ρ₁ = .inl a₁ ∧
          (liftE2EExpr (Pt := Pt) eE).eval ρ₂ = .inl a₂) ∨
       (∃ act, (liftE2EExpr (Pt := Pt) eE).eval ρ₁ = .inr act ∧
          (liftE2EExpr (Pt := Pt) eE).eval ρ₂ = .inr act))) :
    exprWork w (liftE2EExpr (Pt := Pt) (.ite cE tE eE)) ρ₁ =
      exprWork w (liftE2EExpr (Pt := Pt) (.ite cE tE eE)) ρ₂ ∧
    ((∃ a₁ a₂, (liftE2EExpr (Pt := Pt) (.ite cE tE eE)).eval ρ₁ = .inl a₁ ∧
        (liftE2EExpr (Pt := Pt) (.ite cE tE eE)).eval ρ₂ = .inl a₂) ∨
     (∃ act, (liftE2EExpr (Pt := Pt) (.ite cE tE eE)).eval ρ₁ = .inr act ∧
        (liftE2EExpr (Pt := Pt) (.ite cE tE eE)).eval ρ₂ = .inr act)) := by
  rw [liftE2EExpr_ite (MP := MP),
      (ite_eval_work w _ _ _ ρ₁).1, (ite_eval_work w _ _ _ ρ₂).1,
      (ite_eval_work w _ _ _ ρ₁).2, (ite_eval_work w _ _ _ ρ₂).2,
      exprWork_eq_zero_of_exprNoOps w _ ρ₁ hcNo,
      exprWork_eq_zero_of_exprNoOps w _ ρ₂ hcNo,
      exprWork_eq_zero_of_exprNoOps w _ ρ₁ htNo,
      exprWork_eq_zero_of_exprNoOps w _ ρ₂ htNo,
      Nat.zero_add, Nat.zero_add, Nat.zero_max, Nat.zero_max, hcEv]
  refine ⟨he.1, ?_⟩
  cases (liftE2EExpr (Pt := Pt) cE).eval ρ₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact he.2
  · exact ht

private theorem caseOpt_lift_scrub_step {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a : Ty (e2eSig ℓ)}
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (nE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (prepLocalSmOutTy S ℓ))
    (sE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) (prepLocalSmOutTy S ℓ))
    (ρ₁ ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ))
    (he : (liftE2EExpr (Pt := Pt) e).eval ρ₁ = (liftE2EExpr (Pt := Pt) e).eval ρ₂ ∧
      exprWork w (liftE2EExpr (Pt := Pt) e) ρ₁ = exprWork w (liftE2EExpr (Pt := Pt) e) ρ₂)
    (hn : exprWork w (liftE2EExpr (Pt := Pt) nE) ρ₁ = exprWork w (liftE2EExpr (Pt := Pt) nE) ρ₂ ∧
      ((∃ a₁ a₂, (liftE2EExpr (Pt := Pt) nE).eval ρ₁ = .inl a₁ ∧
          (liftE2EExpr (Pt := Pt) nE).eval ρ₂ = .inl a₂) ∨
       (∃ act, (liftE2EExpr (Pt := Pt) nE).eval ρ₁ = .inr act ∧
          (liftE2EExpr (Pt := Pt) nE).eval ρ₂ = .inr act)))
    (hs : ∀ v : (liftTy (Pt := Pt) a).denote,
      exprWork w (liftE2EExpr (Pt := Pt) sE) (.cons v ρ₁) =
        exprWork w (liftE2EExpr (Pt := Pt) sE) (.cons v ρ₂) ∧
      ((∃ a₁ a₂, (liftE2EExpr (Pt := Pt) sE).eval (.cons v ρ₁) = .inl a₁ ∧
          (liftE2EExpr (Pt := Pt) sE).eval (.cons v ρ₂) = .inl a₂) ∨
       (∃ act, (liftE2EExpr (Pt := Pt) sE).eval (.cons v ρ₁) = .inr act ∧
          (liftE2EExpr (Pt := Pt) sE).eval (.cons v ρ₂) = .inr act))) :
    exprWork w (liftE2EExpr (Pt := Pt) (.caseOpt e nE sE)) ρ₁ =
      exprWork w (liftE2EExpr (Pt := Pt) (.caseOpt e nE sE)) ρ₂ ∧
    ((∃ a₁ a₂, (liftE2EExpr (Pt := Pt) (.caseOpt e nE sE)).eval ρ₁ = .inl a₁ ∧
        (liftE2EExpr (Pt := Pt) (.caseOpt e nE sE)).eval ρ₂ = .inl a₂) ∨
     (∃ act, (liftE2EExpr (Pt := Pt) (.caseOpt e nE sE)).eval ρ₁ = .inr act ∧
        (liftE2EExpr (Pt := Pt) (.caseOpt e nE sE)).eval ρ₂ = .inr act)) := by
  rw [liftE2EExpr_caseOpt (MP := MP),
      (caseOpt_eval_work w _ _ _ ρ₁).1, (caseOpt_eval_work w _ _ _ ρ₂).1,
      (caseOpt_eval_work w _ _ _ ρ₁).2, (caseOpt_eval_work w _ _ _ ρ₂).2,
      he.1, he.2]
  cases (liftE2EExpr (Pt := Pt) e).eval ρ₂ with
  | none =>
      dsimp only [Option.elim]
      exact ⟨congrArg (exprWork w (liftE2EExpr (Pt := Pt) e) ρ₂ + ·) hn.1, hn.2⟩
  | some v =>
      dsimp only [Option.elim]
      exact ⟨congrArg (exprWork w (liftE2EExpr (Pt := Pt) e) ρ₂ + ·) (hs v).1, (hs v).2⟩

private theorem listGetOptE_lift_eval_eq {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (K : ℕ)
    (lE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list t))
    (iE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    {ρ₁ ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt) Γ)}
    (hl : (liftE2EExpr (Pt := Pt) lE).eval ρ₁ = (liftE2EExpr (Pt := Pt) lE).eval ρ₂)
    (hi : (liftE2EExpr (Pt := Pt) iE).eval ρ₁ = (liftE2EExpr (Pt := Pt) iE).eval ρ₂) :
    (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE)).eval ρ₁ =
      (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE)).eval ρ₂ := by
  unfold listGetOptE
  rw [liftE2EExpr_letE (MP := MP), liftE2EExpr_pair (MP := MP),
      (letE_eval_work (fun _ _ => 0) _ _ ρ₁).1, (letE_eval_work (fun _ _ => 0) _ _ ρ₂).1,
      (pair_eval_work (fun _ _ => 0) _ _ ρ₁).1, (pair_eval_work (fun _ _ => 0) _ _ ρ₂).1,
      hl, hi]
  exact (expr_congr_of_depthLt (fun _ _ => 0) _ (envAgree_cons rfl (envAgree_zero ρ₁ ρ₂)) rfl).1

private theorem prepLocalSm_lift_oob {S : Setup} {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    (qSt nC nP : ℕ)
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (drv : (drvTy S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote)
    (hOob : drv.2.2.2.1.length < ix) :
    ∃ a,
      (liftE2EExpr (Pt := Pt) (prepLocalSmE2EE (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        qSt nC nP)).eval (.cons (drv, (ix, sq)) .nil) = .inl a ∧
      exprWork w (liftE2EExpr (Pt := Pt) (prepLocalSmE2EE (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        qSt nC nP)) (.cons (drv, (ix, sq)) .nil) = 0 := by
  let ρ0 : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
      (Pt := Pt) [prepLocalSmInTy S ℓ]) := .cons (drv, (ix, sq)) .nil
  let eC := liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE (S := S) (ℓ := ℓ)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (Γ := [prepLocalSmInTy S ℓ])
    qSt nC (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
    (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0)))
  have hClean : eC.eval ρ0 = true ∧ exprWork w eC ρ0 = 0 := by
    let eArg := liftE2EExpr (Pt := Pt)
      (Expr.pair (.fst (.fst (.snd (.snd (.fst .v0)))))
        (.pair (.fst (.snd (.snd (.snd (.fst .v0)))))
          (.pair (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0)))) :
        Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [prepLocalSmInTy S ℓ]
          (.prod (.list (.prod (SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_id)
                    (SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_recv)))
                  (.prod (.list (e2eModelInstTy S ℓ)) (.prod (.list (e2eInstMetaTy S ℓ)) .nat))))
    let eGet1 := liftE2EExpr (Pt := Pt)
      (listGetOptE qSt (.fst (.snd (.var .zero))) (.snd (.snd (.snd (.var .zero)))) :
        Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [.prod (.list (.prod (SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_id)
                    (SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_recv)))
                  (.prod (.list (e2eModelInstTy S ℓ)) (.prod (.list (e2eInstMetaTy S ℓ)) .nat)),
            prepLocalSmInTy S ℓ] _)
    change (Expr.letE eArg (Expr.caseOpt eGet1 (.bool true) _)).eval ρ0 = true ∧
      exprWork w (Expr.letE eArg (Expr.caseOpt eGet1 (.bool true) _)) ρ0 = 0
    rw [(letE_eval_work w eArg _ ρ0).1, (letE_eval_work w eArg _ ρ0).2,
        exprWork_eq_zero_of_exprNoOps w eArg ρ0 rfl, Nat.zero_add]
    have hArgEv : eArg.eval ρ0 = (drv.2.2.1.1, (drv.2.2.2.1, (drv.2.2.2.2.1, ix))) := rfl
    rw [hArgEv]
    let ρ_args : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
      (Pt := Pt)
      [.prod (.list (.prod (SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_id)
                (SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_recv)))
              (.prod (.list (e2eModelInstTy S ℓ)) (.prod (.list (e2eInstMetaTy S ℓ)) .nat)),
        prepLocalSmInTy S ℓ]) := .cons (drv.2.2.1.1, (drv.2.2.2.1, (drv.2.2.2.2.1, ix))) ρ0
    have hg1 := listGetOptE_lift_oob (Pt := Pt) (MP := MP)
      qSt (.fst (.snd (.var .zero))) (.snd (.snd (.snd (.var .zero)))) rfl rfl w ρ_args hOob
    rw [(caseOpt_eval_work w eGet1 (.bool true) _ ρ_args).1,
        (caseOpt_eval_work w eGet1 (.bool true) _ ρ_args).2, hg1.1, hg1.2]
    exact ⟨rfl, rfl⟩
  have hgTop := listGetOptE_lift_oob (Pt := Pt) (MP := MP) (Γ := [prepLocalSmInTy S ℓ])
    qSt (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd .v0)) rfl rfl w ρ0 hOob
  let early0 := liftE2EExpr (Pt := Pt)
    (.inl (.pair emptySmRespE (.fst .v0)) :
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        [prepLocalSmInTy S ℓ] (prepLocalSmOutTy S ℓ))
  refine ⟨(liftE2EExpr (Pt := Pt)
      (.pair emptySmRespE (.fst .v0) :
        Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [prepLocalSmInTy S ℓ] _)).eval ρ0, ?_, ?_⟩
  · change (Expr.ite (.not eC) early0 (Expr.caseOpt _ early0 _)).eval ρ0 = _
    rw [(ite_eval_work w (.not eC) early0 _ ρ0).1]
    have hnc : (Expr.not eC).eval ρ0 = false := by
      change (! eC.eval ρ0) = false; rw [hClean.1]; rfl
    rw [hnc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(caseOpt_eval_work w _ early0 _ ρ0).1, hgTop.1]
    rfl
  · change exprWork w (Expr.ite (.not eC) early0 (Expr.caseOpt _ early0 _)) ρ0 = 0
    rw [(ite_eval_work w (.not eC) early0 _ ρ0).2]
    have hncw : exprWork w (Expr.not eC) ρ0 = 0 := hClean.2
    rw [hncw, exprWork_eq_zero_of_exprNoOps w early0 ρ0 rfl,
        (caseOpt_eval_work w _ early0 _ ρ0).2, hgTop.1, hgTop.2,
        exprWork_eq_zero_of_exprNoOps w early0 ρ0 rfl]
    rfl

private theorem drvInstCleanDrvStateE_scrub_eq {S : Setup} {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    (qSt nC : ℕ) (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote) :
    let ρ₁ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
      (Pt := Pt) [prepLocalSmInTy S ℓ]) := .cons (s.1, (ix, sq)) .nil
    let ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
      (Pt := Pt) [prepLocalSmInTy S ℓ]) :=
      .cons ((scrubDrvForKind S ℓ Pt s).1, (ix, sq)) .nil
    (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := [prepLocalSmInTy S ℓ])
      qSt nC (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
      (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0)))).eval ρ₁ =
    (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := [prepLocalSmInTy S ℓ])
      qSt nC (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
      (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0)))).eval ρ₂ ∧
    exprWork w (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := [prepLocalSmInTy S ℓ])
      qSt nC (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
      (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0)))) ρ₁ =
    exprWork w (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := [prepLocalSmInTy S ℓ])
      qSt nC (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
      (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0)))) ρ₂ := by
  intro ρ₁ ρ₂
  unfold drvInstCleanDrvStateE eLet
  exact letE_lift_eval_work_eq w _ _ ρ₁ ρ₂ rfl rfl rfl

private theorem instIkACorrListE_scrub_eq {S : Setup} {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    (nC nP : ℕ) (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote)
    (d : (liftTy (Pt := Pt) (e2eModelInstTy S ℓ)).denote)
    (im : (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)).denote) :
    let τ₁ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
      (Pt := Pt) [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) :=
      .cons im (.cons d (.cons (s.1, (ix, sq)) .nil))
    let τ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
      (Pt := Pt) [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) :=
      .cons im (.cons d (.cons ((scrubDrvForKind S ℓ Pt s).1, (ix, sq)) .nil))
    (liftE2EExpr (Pt := Pt) (instIkACorrListE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      nC nP (.fst .v1) (.fst (.fst (.snd .v1)))
      (.fst (.snd (.fst .v2))) (.fst (.fst (.fst .v2))) :
      Expr _ [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)).eval τ₁ =
    (liftE2EExpr (Pt := Pt) (instIkACorrListE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      nC nP (.fst .v1) (.fst (.fst (.snd .v1)))
      (.fst (.snd (.fst .v2))) (.fst (.fst (.fst .v2))) :
      Expr _ [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)).eval τ₂ ∧
    exprWork w (liftE2EExpr (Pt := Pt) (instIkACorrListE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      nC nP (.fst .v1) (.fst (.fst (.snd .v1)))
      (.fst (.snd (.fst .v2))) (.fst (.fst (.fst .v2))) :
      Expr _ [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)) τ₁ =
    exprWork w (liftE2EExpr (Pt := Pt) (instIkACorrListE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      nC nP (.fst .v1) (.fst (.fst (.snd .v1)))
      (.fst (.snd (.fst .v2))) (.fst (.fst (.fst .v2))) :
      Expr _ [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)) τ₂ := by
  intro τ₁ τ₂
  have hct :
      (liftE2EExpr (Pt := Pt) (corrTblOfListE (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        nC (.fst (.snd (.fst .v2))) :
        Expr _ [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] (.tbl .bool))).eval τ₁ =
      (liftE2EExpr (Pt := Pt) (corrTblOfListE (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        nC (.fst (.snd (.fst .v2))) :
        Expr _ [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] (.tbl .bool))).eval τ₂ ∧
      exprWork w (liftE2EExpr (Pt := Pt) (corrTblOfListE (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        nC (.fst (.snd (.fst .v2))) :
        Expr _ [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] (.tbl .bool))) τ₁ =
      exprWork w (liftE2EExpr (Pt := Pt) (corrTblOfListE (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        nC (.fst (.snd (.fst .v2))) :
        Expr _ [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] (.tbl .bool))) τ₂ := by
    have hcp1 : ((liftE2EExpr (Pt := Pt)
        (Expr.v2 :
          Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)).eval τ₁).1.2.1 =
      s.1.2.1 := rfl
    have hcp2 : ((liftE2EExpr (Pt := Pt)
        (Expr.v2 :
          Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)).eval τ₂).1.2.1 =
      s.1.2.1 := rfl
    have hwk2₁ : exprWork w (liftE2EExpr (Pt := Pt)
        (Expr.v2 :
          Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)) τ₁ = 0 := rfl
    have hwk2₂ : exprWork w (liftE2EExpr (Pt := Pt)
        (Expr.v2 :
          Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)) τ₂ = 0 := rfl
    unfold corrTblOfListE
    dsimp only [liftE2EExpr, Expr.eval, exprWork]
    rw [hcp1, hcp2, hwk2₁, hwk2₂]
    exact ⟨rfl, rfl⟩
  unfold instIkACorrListE instIkACorrTblE
  rw [liftE2EExpr_eLet (MP := MP),
      (letE_eval_work w _ _ τ₁).1, (letE_eval_work w _ _ τ₂).1,
      (letE_eval_work w _ _ τ₁).2, (letE_eval_work w _ _ τ₂).2]
  rw [liftE2EExpr_pair (MP := MP), liftE2EExpr_pair (MP := MP),
      liftE2EExpr_pair (MP := MP),
      (pair_eval_work w _ _ τ₁).1, (pair_eval_work w _ _ τ₂).1,
      (pair_eval_work w _ _ τ₁).2, (pair_eval_work w _ _ τ₂).2,
      (pair_eval_work w _ _ τ₁).1, (pair_eval_work w _ _ τ₂).1,
      (pair_eval_work w _ _ τ₁).2, (pair_eval_work w _ _ τ₂).2,
      (pair_eval_work w _ _ τ₁).1, (pair_eval_work w _ _ τ₂).1,
      (pair_eval_work w _ _ τ₁).2, (pair_eval_work w _ _ τ₂).2,
      hct.1, hct.2,
      exprWork_eq_zero_of_exprNoOps w (liftE2EExpr (.fst .v1)) τ₁ rfl,
      exprWork_eq_zero_of_exprNoOps w (liftE2EExpr (.fst .v1)) τ₂ rfl,
      exprWork_eq_zero_of_exprNoOps w (liftE2EExpr (.fst (.fst (.snd .v1)))) τ₁ rfl,
      exprWork_eq_zero_of_exprNoOps w (liftE2EExpr (.fst (.fst (.snd .v1)))) τ₂ rfl,
      exprWork_eq_zero_of_exprNoOps w (liftE2EExpr (.fst (.fst (.fst .v2)))) τ₁ rfl,
      exprWork_eq_zero_of_exprNoOps w (liftE2EExpr (.fst (.fst (.fst .v2)))) τ₂ rfl]
  generalize (liftE2EExpr (Pt := Pt) (corrTblOfListE (S := S) (ℓ := ℓ)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    nC (.fst (.snd (.fst .v2))) :
    Expr _ [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] (.tbl .bool))).eval τ₂ = ctVal
  have hv1a₁ : (liftE2EExpr (Pt := Pt) (.fst .v1 :
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)).eval τ₁ = d.1 := rfl
  have hv1a₂ : (liftE2EExpr (Pt := Pt) (.fst .v1 :
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)).eval τ₂ = d.1 := rfl
  have hv1b₁ : (liftE2EExpr (Pt := Pt) (.fst (.fst (.snd .v1)) :
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)).eval τ₁ = d.2.1.1 := rfl
  have hv1b₂ : (liftE2EExpr (Pt := Pt) (.fst (.fst (.snd .v1)) :
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)).eval τ₂ = d.2.1.1 := rfl
  have hv2a₁ : (liftE2EExpr (Pt := Pt) (.fst (.fst (.fst .v2)) :
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)).eval τ₁ = s.1.1.1 := rfl
  have hv2a₂ : (liftE2EExpr (Pt := Pt) (.fst (.fst (.fst .v2)) :
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] _)).eval τ₂ = s.1.1.1 := rfl
  rw [hv1a₁, hv1a₂, hv1b₁, hv1b₂, hv2a₁, hv2a₂]
  refine And.imp id (congrArg₂ (· + ·) rfl)
    (expr_congr_of_depthLt w _ (envAgree_cons rfl (envAgree_zero τ₁ τ₂)) rfl)

private theorem prepLocalSm_lift_scrub {S : Setup} {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    (qSt nC nP : ℕ)
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote) :
    let eP := liftE2EExpr (Pt := Pt) (prepLocalSmE2EE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      qSt nC nP)
    let ρ₁ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
      (Pt := Pt) [prepLocalSmInTy S ℓ]) := .cons (s.1, (ix, sq)) .nil
    let ρ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
      (Pt := Pt) [prepLocalSmInTy S ℓ]) :=
      .cons ((scrubDrvForKind S ℓ Pt s).1, (ix, sq)) .nil
    exprWork w eP ρ₁ = exprWork w eP ρ₂ ∧
      ((∃ a₁ a₂, eP.eval ρ₁ = .inl a₁ ∧ eP.eval ρ₂ = .inl a₂) ∨
       (∃ act, eP.eval ρ₁ = .inr act ∧ eP.eval ρ₂ = .inr act)) := by
  intro eP ρ₁ ρ₂
  have hClean := drvInstCleanDrvStateE_scrub_eq MP qSt nC w s ix sq
  dsimp only [eP]
  unfold prepLocalSmE2EE
  refine ite_lift_scrub_step_of_cond w _ _ _ ρ₁ ρ₂ ?_ rfl (Or.inl ⟨_, _, rfl, rfl⟩) ?_
  · rw [liftE2EExpr_not (MP := MP),
        (not_eval_work w _ ρ₁).1, (not_eval_work w _ ρ₂).1,
        (not_eval_work w _ ρ₁).2, (not_eval_work w _ ρ₂).2]
    exact ⟨congrArg Bool.not hClean.1, hClean.2⟩
  refine caseOpt_lift_scrub_step w _ _ _ ρ₁ ρ₂ ?_ ?_ fun d => ?_
  · exact ⟨listGetOptE_lift_eval_eq (Pt := Pt) (MP := MP) (ρ₁ := ρ₁) (ρ₂ := ρ₂) qSt _ _ rfl rfl,
      (exprWork_eq_zero_of_exprNoOps w _ ρ₁ rfl).trans
        (exprWork_eq_zero_of_exprNoOps w _ ρ₂ rfl).symm⟩
  · exact ⟨(exprWork_eq_zero_of_exprNoOps w _ ρ₁ rfl).trans
      (exprWork_eq_zero_of_exprNoOps w _ ρ₂ rfl).symm, Or.inl ⟨_, _, rfl, rfl⟩⟩
  let δ₁ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
    (Pt := Pt) [e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) := .cons d ρ₁
  let δ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
    (Pt := Pt) [e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) := .cons d ρ₂
  refine caseOpt_lift_scrub_step w _ _ _ δ₁ δ₂ ?_ ?_ fun im => ?_
  · exact ⟨listGetOptE_lift_eval_eq (Pt := Pt) (MP := MP) (ρ₁ := δ₁) (ρ₂ := δ₂) qSt _ _ rfl rfl,
      (exprWork_eq_zero_of_exprNoOps w _ δ₁ rfl).trans
        (exprWork_eq_zero_of_exprNoOps w _ δ₂ rfl).symm⟩
  · exact ⟨(exprWork_eq_zero_of_exprNoOps w _ δ₁ rfl).trans
      (exprWork_eq_zero_of_exprNoOps w _ δ₂ rfl).symm, Or.inl ⟨_, _, rfl, rfl⟩⟩
  let τ₁ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
    (Pt := Pt) [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) := .cons im δ₁
  let τ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
    (Pt := Pt) [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) := .cons im δ₂
  refine letE_lift_scrub_step w _ _ τ₁ τ₂ (instIkACorrListE_scrub_eq MP nC nP w s ix sq d im) fun ikc => ?_
  let σ₁ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
    (Pt := Pt) [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) := .cons ikc τ₁
  let σ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
    (Pt := Pt) [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) := .cons ikc τ₂
  have hCondEv :
      (liftE2EExpr (Pt := Pt)
        (.and (.not (.fst .v1)) (.and (isBobRecvSmQueryE (.snd (.snd .v3))) .v0) :
          Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)).eval σ₁ =
      (liftE2EExpr (Pt := Pt)
        (.and (.not (.fst .v1)) (.and (isBobRecvSmQueryE (.snd (.snd .v3))) .v0) :
          Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)).eval σ₂ := by
    have hBob := isBobRecvSmQueryE_lift_eval_eq (Pt := Pt) (MP := MP)
      (.snd (.snd .v3) : Expr _ [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ,
        prepLocalSmInTy S ℓ] smQT)
      (ρ₁ := σ₁) (ρ₂ := σ₂) rfl
    have hIm1 : (liftE2EExpr (Pt := Pt) (.not (.fst .v1) :
        Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)).eval σ₁ =
      !im.1 := rfl
    have hIm2 : (liftE2EExpr (Pt := Pt) (.not (.fst .v1) :
        Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)).eval σ₂ =
      !im.1 := rfl
    have hIk1 : (liftE2EExpr (Pt := Pt) (.v0 :
        Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)).eval σ₁ =
      ikc := rfl
    have hIk2 : (liftE2EExpr (Pt := Pt) (.v0 :
        Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ] .bool)).eval σ₂ =
      ikc := rfl
    exact congrArg₂ Bool.and (hIm1.trans hIm2.symm)
      (congrArg₂ Bool.and hBob (hIk1.trans hIk2.symm))
  refine ite_lift_scrub_step w _ _ _ σ₁ σ₂ hCondEv rfl rfl (Or.inl ⟨_, _, rfl, rfl⟩) ?_
  refine caseOpt_lift_scrub_step w _ _ _ σ₁ σ₂ ?_ ?_ fun gs => ?_
  · exact ⟨rfl, (exprWork_eq_zero_of_exprNoOps w _ σ₁ rfl).trans
      (exprWork_eq_zero_of_exprNoOps w _ σ₂ rfl).symm⟩
  · exact ⟨(exprWork_eq_zero_of_exprNoOps w _ σ₁ rfl).trans
      (exprWork_eq_zero_of_exprNoOps w _ σ₂ rfl).symm, Or.inl ⟨_, _, rfl, rfl⟩⟩
  let γ₁ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
    (Pt := Pt) [e2eGsTy ℓ, .bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ,
      prepLocalSmInTy S ℓ]) := .cons gs σ₁
  let γ₂ : Env (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx
    (Pt := Pt) [e2eGsTy ℓ, .bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ,
      prepLocalSmInTy S ℓ]) := .cons gs σ₂
  refine caseOpt_lift_scrub_step w _ _ _ γ₁ γ₂ ?_ ?_ fun q' => ?_
  · exact filterLocalSmQueryE_lift_eval_work_eq w _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  · exact ⟨(exprWork_eq_zero_of_exprNoOps w _ γ₁ rfl).trans
      (exprWork_eq_zero_of_exprNoOps w _ γ₂ rfl).symm, Or.inl ⟨_, _, rfl, rfl⟩⟩
  · exact ⟨(exprWork_eq_zero_of_exprNoOps w _ (.cons q' γ₁) rfl).trans
      (exprWork_eq_zero_of_exprNoOps w _ (.cons q' γ₂) rfl).symm,
     Or.inr ⟨(gs, (q', (d, (im, ikc)))), rfl, rfl⟩⟩

private theorem appLiftPrep_oob {S : Setup} {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    (qSt nC nP : ℕ)
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ')
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote)
    (hOob : s.1.2.2.2.1.length < ix) :
    ∃ a,
      ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) qSt nC nP)
        (.pair (.fst (.fst .v0)) (.snd .v0)) :
        Expr (KO ℓ MP) (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') _).eval
        (.cons (s, (ix, sq)) (.cons (ix, sq) (.cons s ρ'))) = .inl a ∧
      exprWork w ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) qSt nC nP)
        (.pair (.fst (.fst .v0)) (.snd .v0)) :
        Expr (KO ℓ MP) (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') _)
        (.cons (s, (ix, sq)) (.cons (ix, sq) (.cons s ρ'))) = 0 := by
  let ρ0_top : Env (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') :=
    .cons (s, (ix, sq)) (.cons (ix, sq) (.cons s ρ'))
  obtain ⟨a, hev, hwk⟩ := prepLocalSm_lift_oob MP qSt nC nP w s.1 ix sq hOob
  dsimp only [stOps, haltedDrStepOps, mkHaltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Expr]
  rw [renExpr_eq_renameM]
  have hξ : ∀ ⦃u⦄ (v : Var [liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)] u),
      (Env.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s.1, (ix, sq)) ρ0_top).get
        (wk1Ren v) =
      (Env.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s.1, (ix, sq)) .nil).get v := by
    intro _ v; cases v with | zero => rfl | succ v => exact nomatch v
  have hArg0 : (Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ')
        (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ))).eval ρ0_top = (s.1, (ix, sq)) := rfl
  refine ⟨a, ?_, ?_⟩
  · rw [(letE_eval_work w _ _ ρ0_top).1, hArg0,
        Expr.renameM_eval (ξ := fun ⦃_⦄ v => wk1Ren v) _ hξ]
    exact hev
  · rw [(letE_eval_work w _ _ ρ0_top).2,
        exprWork_eq_zero_of_exprNoOps w _ ρ0_top rfl, Nat.zero_add, hArg0,
        exprWork_renameM w _ (fun ⦃_⦄ v => wk1Ren v)
          (.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s.1, (ix, sq)) .nil)
          (.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s.1, (ix, sq)) ρ0_top) hξ]
    exact hwk

private theorem appLiftPrep_scrub {S : Setup} {ℓ : ℕ} {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    (qSt nC nP : ℕ)
    (w : (o : (KO ℓ MP).Op) → ((KO ℓ MP).dom o).denote → ℕ)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ')
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote) :
    let eA : Expr (KO ℓ MP) (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') _ :=
      (stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) qSt nC nP)
        (.pair (.fst (.fst .v0)) (.snd .v0))
    let s' := scrubDrvForKind S ℓ Pt s
    let ρ₁ : Env (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') :=
      .cons (s, (ix, sq)) (.cons (ix, sq) (.cons s ρ'))
    let ρ₂ : Env (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') :=
      .cons (s', (ix, sq)) (.cons (ix, sq) (.cons s' ρ'))
    exprWork w eA ρ₁ = exprWork w eA ρ₂ ∧
      ((∃ a₁ a₂, eA.eval ρ₁ = .inl a₁ ∧ eA.eval ρ₂ = .inl a₂) ∨
       (∃ act, eA.eval ρ₁ = .inr act ∧ eA.eval ρ₂ = .inr act)) := by
  intro eA s' ρ₁ ρ₂
  obtain ⟨hwk, hsum⟩ := prepLocalSm_lift_scrub MP qSt nC nP w s ix sq
  dsimp only [eA, stOps, haltedDrStepOps, mkHaltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Expr]
  rw [renExpr_eq_renameM]
  have hξ₁ : ∀ ⦃u⦄ (v : Var [liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)] u),
      (Env.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s.1, (ix, sq)) ρ₁).get (wk1Ren v) =
      (Env.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s.1, (ix, sq)) .nil).get v := by
    intro _ v; cases v with | zero => rfl | succ v => exact nomatch v
  have hξ₂ : ∀ ⦃u⦄ (v : Var [liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)] u),
      (Env.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s'.1, (ix, sq)) ρ₂).get (wk1Ren v) =
      (Env.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s'.1, (ix, sq)) .nil).get v := by
    intro _ v; cases v with | zero => rfl | succ v => exact nomatch v
  have hArg₁ : (Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ')
        (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ))).eval ρ₁ = (s.1, (ix, sq)) := rfl
  have hArg₂ : (Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ')
        (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ))).eval ρ₂ = (s'.1, (ix, sq)) := rfl
  refine ⟨?_, ?_⟩
  · rw [(letE_eval_work w _ _ ρ₁).2, (letE_eval_work w _ _ ρ₂).2,
        exprWork_eq_zero_of_exprNoOps w _ ρ₁ rfl,
        exprWork_eq_zero_of_exprNoOps w _ ρ₂ rfl,
        Nat.zero_add, Nat.zero_add, hArg₁, hArg₂,
        exprWork_renameM w _ (fun ⦃_⦄ v => wk1Ren v)
          (.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s.1, (ix, sq)) .nil)
          (.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s.1, (ix, sq)) ρ₁) hξ₁,
        exprWork_renameM w _ (fun ⦃_⦄ v => wk1Ren v)
          (.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s'.1, (ix, sq)) .nil)
          (.cons (t := liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) (s'.1, (ix, sq)) ρ₂) hξ₂]
    exact hwk
  · rw [(letE_eval_work w _ _ ρ₁).1, (letE_eval_work w _ _ ρ₂).1, hArg₁, hArg₂,
        Expr.renameM_eval (ξ := fun ⦃_⦄ v => wk1Ren v) _ hξ₁,
        Expr.renameM_eval (ξ := fun ⦃_⦄ v => wk1Ren v) _ hξ₂]
    exact hsum

private theorem lowerKindOpC_bind {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ a)
    (k : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b) :
    lowerKindOpC S ℓ Pt MP w hw0 (.bind c k) =
      .bind (lowerKindOpC S ℓ Pt MP w hw0 c) (lowerKindOpC S ℓ Pt MP w hw0 k) :=
  rfl

private theorem lowerKindOpC_ret_of_qFree {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (KO ℓ MP) Γ t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true) :
    lowerKindOpC S ℓ Pt MP w hw0 (.ret e) = .ret e :=
  liftE_eq_ret_of_qFree _ _ _ _ e hq

private theorem lowerKindOpC_caseSum_of_qFree {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (KO ℓ MP) Γ (.sum a b))
    (l : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t)
    (r : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (b :: Γ) t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true) :
    lowerKindOpC S ℓ Pt MP w hw0 (.caseSum e l r) =
      .caseSum e (lowerKindOpC S ℓ Pt MP w hw0 l) (lowerKindOpC S ℓ Pt MP w hw0 r) := by
  simp only [lowerKindOpC, reSampC, liftC, hq, ↓reduceIte]

private theorem wireEval_bind_ret_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.bind (.ret e) k) ρ = wireEval k (.cons (e.eval ρ) ρ) :=
  rfl

private theorem dynX_bind_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    dynX A W (.bind c k) ρ =
      dynX A W c ρ + sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) :=
  rfl

private theorem dynX_bind_ret_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    dynX A W (.bind (.ret e) k) ρ = exprWork W.f e ρ + dynX A W k (.cons (e.eval ρ) ρ) := by
  have hg : gsupp I A (wireEval (.ret e) ρ) = {e.eval ρ} := by
    ext z; simp [wireEval, gsupp]
  rw [dynX_bind_eq, hg, Set.image_singleton, csSup_singleton]
  rfl

private theorem dynX_caseSum_inl_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (e : Expr O Γ (.sum a b)) (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t)
    (ρ : Env Γ) {va : a.denote} (h : e.eval ρ = .inl va) :
    dynX A W (.caseSum e l r) ρ = exprWork W.f e ρ + dynX A W l (.cons va ρ) := by
  change exprWork W.f e ρ + Sum.elim (fun x => dynX A W l (.cons x ρ))
    (fun y => dynX A W r (.cons y ρ)) (e.eval ρ) = _
  rw [h]; rfl

private theorem dynX_caseSum_inr_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (e : Expr O Γ (.sum a b)) (l : Comp O I (a :: Γ) t) (r : Comp O I (b :: Γ) t)
    (ρ : Env Γ) {vb : b.denote} (h : e.eval ρ = .inr vb) :
    dynX A W (.caseSum e l r) ρ = exprWork W.f e ρ + dynX A W r (.cons vb ρ) := by
  change exprWork W.f e ρ + Sum.elim (fun x => dynX A W l (.cons x ρ))
    (fun y => dynX A W r (.cons y ρ)) (e.eval ρ) = _
  rw [h]; rfl

private theorem wireEval_caseOpt_var_zero_none {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (n : Comp O I (Ty.opt a :: Γ) b) (s : Comp O I (a :: Ty.opt a :: Γ) b) (ρ : Env Γ) :
    wireEval (.caseOpt (.var .zero) n s) (.cons (t := .opt a) none ρ) =
      wireEval n (.cons (t := .opt a) none ρ) := rfl

private theorem wireEval_caseOpt_var_zero_some {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (n : Comp O I (Ty.opt a :: Γ) b) (s : Comp O I (a :: Ty.opt a :: Γ) b)
    (v : a.denote) (ρ : Env Γ) :
    wireEval (.caseOpt (.var .zero) n s) (.cons (t := .opt a) (some v) ρ) =
      wireEval s (.cons v (.cons (t := .opt a) (some v) ρ)) := rfl

private theorem dynX_caseOpt_var_zero_none {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S₀)} {a b : Ty S₀}
    (n : Comp O I (Ty.opt a :: Γ) b) (s : Comp O I (a :: Ty.opt a :: Γ) b) (ρ : Env Γ) :
    dynX A W (.caseOpt (.var .zero) n s) (.cons (t := .opt a) none ρ) =
      0 + dynX A W n (.cons (t := .opt a) none ρ) := rfl

private theorem dynX_caseOpt_var_zero_some {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S₀)} {a b : Ty S₀}
    (n : Comp O I (Ty.opt a :: Γ) b) (s : Comp O I (a :: Ty.opt a :: Γ) b)
    (v : a.denote) (ρ : Env Γ) :
    dynX A W (.caseOpt (.var .zero) n s) (.cons (t := .opt a) (some v) ρ) =
      0 + dynX A W s (.cons v (.cons (t := .opt a) (some v) ρ)) := rfl

private theorem liftE_caseOpt_of_not_qFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ (.opt a)) (n : Expr O Γ b) (s : Expr O (a :: Γ) b)
    (h : qFree tbl (.caseOpt e n s) = false) :
    liftE I E tbl stbl (.caseOpt e n s) =
      .bind (liftE I E tbl stbl e)
        (.caseOpt (.var .zero) (liftE I E tbl stbl n).wk1
          ((liftE I E tbl stbl s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  dsimp only [liftE, guardQ]; rw [h]; rfl

private theorem dynX_stepLocalSm_scrub_core {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (nInst u : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ')
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (hsLen : s.1.2.2.2.1.length ≤ u)
    (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote)
    (prepExpr : Expr (KO ℓ MP) (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') (prepOutAT S ℓ Pt))
    (kArms : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (armCtx S ℓ Pt Γ') (stepOutT ℓ Pt))
    (finExpr : Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') (outT S ℓ Pt))
    (hqfPrep : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) prepExpr = true)
    (hqfFin : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) finExpr = true)
    (hnoFin : exprNoOps finExpr = true)
    (hArmDepth : compDepthLt 2 (lowerKindOpC S ℓ Pt MP w hw0 kArms) = true)
    (hOob : ∀ ix0, s.1.2.2.2.1.length < ix0 →
      ∃ a, prepExpr.eval (.cons (s, (ix0, sq)) (.cons (ix0, sq) (.cons s ρ'))) = .inl a ∧
        exprWork (kindLiftSiteD0 S ℓ Pt MP w hw0 hw4).f prepExpr
          (.cons (s, (ix0, sq)) (.cons (ix0, sq) (.cons s ρ'))) = 0)
    (hScrub : ∀ ix0,
      let s' := scrubDrvForKind S ℓ Pt s
      let ρ₁ : Env (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') :=
        .cons (s, (ix0, sq)) (.cons (ix0, sq) (.cons s ρ'))
      let ρ₂ : Env (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') :=
        .cons (s', (ix0, sq)) (.cons (ix0, sq) (.cons s' ρ'))
      exprWork (kindLiftSiteD0 S ℓ Pt MP w hw0 hw4).f prepExpr ρ₁ =
        exprWork (kindLiftSiteD0 S ℓ Pt MP w hw0 hw4).f prepExpr ρ₂ ∧
        ((∃ a₁ a₂, prepExpr.eval ρ₁ = .inl a₁ ∧ prepExpr.eval ρ₂ = .inl a₂) ∨
         (∃ act, prepExpr.eval ρ₁ = .inr act ∧ prepExpr.eval ρ₂ = .inr act))) :
    let AK := AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 (2 ^ 17))
    let WK := kindLiftSiteD0 S ℓ Pt MP w hw0 hw4
    let stepC : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (haltedStepCtx S ℓ Pt Γ') (outT S ℓ Pt) :=
      .bind (.ret (.pair .v1 (.pair (.fst .v0) (.snd .v0))))
        (.bind (.ret prepExpr)
          (.caseSum .v0
            (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v2)))))
            (.bind (.ret (.caseOpt
                ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
                (stOps ℓ MP).initTrackZeroE .v0))
              (.bind kArms (.ret finExpr)))))
    dynX AK WK (lowerKindOpC S ℓ Pt MP w hw0 stepC) (.cons (ix, sq) (.cons s ρ')) ≤
      dynX AK WK (lowerKindOpC S ℓ Pt MP w hw0 stepC)
        (.cons (min ix (u + 1), sq) (.cons (scrubDrvForKind S ℓ Pt s) ρ')) := by
  intro AK WK stepC
  have hTopFree : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (Expr.pair .v1 (.pair (.fst .v0) (.snd .v0)) :
        Expr (KO ℓ MP) (haltedStepCtx S ℓ Pt Γ') (topT S ℓ Pt)) = true := rfl
  have hTopNo : exprNoOps
      (Expr.pair .v1 (.pair (.fst .v0) (.snd .v0)) :
        Expr (KO ℓ MP) (haltedStepCtx S ℓ Pt Γ') (topT S ℓ Pt)) = true := rfl
  let inlLocT : Ty (atomicSig ℓ Pt) :=
    liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.smRT
      CryptoVerification.E2E.Costed.GhostStT) (e2eDrvStateTy S ℓ))
  have hInlFree : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (Expr.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v2))) :
        Expr (KO ℓ MP)
          (inlLocT :: prepOutAT S ℓ Pt :: topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ')
          (outT S ℓ Pt)) = true := rfl
  have hInlNo : exprNoOps
      (Expr.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v2))) :
        Expr (KO ℓ MP)
          (inlLocT :: prepOutAT S ℓ Pt :: topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ')
          (outT S ℓ Pt)) = true := rfl
  by_cases hIx : u + 1 ≤ ix
  · suffices hZero :
        dynX AK WK (lowerKindOpC S ℓ Pt MP w hw0 stepC) (.cons (ix, sq) (.cons s ρ')) = 0 by
      rw [hZero]; exact Nat.zero_le _
    obtain ⟨aInl, hEvInl, hWkInl⟩ := hOob ix (by omega)
    dsimp only [stepC]
    rw [lowerKindOpC_bind, lowerKindOpC_ret_of_qFree _ hTopFree,
        dynX_bind_ret_eq, exprWork_eq_zero_of_exprNoOps WK.f _ _ hTopNo, Nat.zero_add]
    have hTopEv : (Expr.pair .v1 (.pair (.fst .v0) (.snd .v0)) :
        Expr (KO ℓ MP) (haltedStepCtx S ℓ Pt Γ') (topT S ℓ Pt)).eval
        (.cons (ix, sq) (.cons s ρ')) = (s, (ix, sq)) := rfl
    rw [hTopEv, lowerKindOpC_bind, lowerKindOpC_ret_of_qFree _ hqfPrep,
        lowerKindOpC_caseSum_of_qFree _ _ _ rfl,
        dynX_bind_ret_eq, hWkInl, Nat.zero_add,
        dynX_caseSum_inl_eq _ _ _ _ _ _ (by rw [hEvInl]; rfl),
        exprWork_eq_zero_of_exprNoOps WK.f Expr.v0 _ rfl, Nat.zero_add,
        lowerKindOpC_ret_of_qFree _ hInlFree]
    exact exprWork_eq_zero_of_exprNoOps WK.f _ _ hInlNo
  · have hMinEq : min ix (u + 1) = ix := Nat.min_eq_left (by omega)
    rw [hMinEq]
    apply le_of_eq
    set s' := scrubDrvForKind S ℓ Pt s
    obtain ⟨hWkEq, hSum⟩ := hScrub ix
    dsimp only [stepC]
    rw [lowerKindOpC_bind, lowerKindOpC_ret_of_qFree _ hTopFree,
        dynX_bind_ret_eq, dynX_bind_ret_eq,
        exprWork_eq_zero_of_exprNoOps WK.f _ _ hTopNo,
        exprWork_eq_zero_of_exprNoOps WK.f _ _ hTopNo,
        Nat.zero_add, Nat.zero_add]
    have hTopEv₁ : (Expr.pair .v1 (.pair (.fst .v0) (.snd .v0)) :
        Expr (KO ℓ MP) (haltedStepCtx S ℓ Pt Γ') (topT S ℓ Pt)).eval
        (.cons (ix, sq) (.cons s ρ')) = (s, (ix, sq)) := rfl
    have hTopEv₂ : (Expr.pair .v1 (.pair (.fst .v0) (.snd .v0)) :
        Expr (KO ℓ MP) (haltedStepCtx S ℓ Pt Γ') (topT S ℓ Pt)).eval
        (.cons (ix, sq) (.cons s' ρ')) = (s', (ix, sq)) := rfl
    rw [hTopEv₁, hTopEv₂, lowerKindOpC_bind, lowerKindOpC_ret_of_qFree _ hqfPrep,
        lowerKindOpC_caseSum_of_qFree _ _ _ rfl,
        dynX_bind_ret_eq, dynX_bind_ret_eq, hWkEq]
    rcases hSum with ⟨a₁, a₂, h₁, h₂⟩ | ⟨act, h₁, h₂⟩
    · rw [dynX_caseSum_inl_eq _ _ _ _ _ _ (by rw [h₁]; rfl),
          dynX_caseSum_inl_eq _ _ _ _ _ _ (by rw [h₂]; rfl),
          exprWork_eq_zero_of_exprNoOps WK.f Expr.v0 _ rfl,
          exprWork_eq_zero_of_exprNoOps WK.f Expr.v0 _ rfl,
          Nat.zero_add, Nat.zero_add, lowerKindOpC_ret_of_qFree _ hInlFree]
      dsimp only [dynX]
      rw [exprWork_eq_zero_of_exprNoOps WK.f _ _ hInlNo,
          exprWork_eq_zero_of_exprNoOps WK.f _ _ hInlNo]
    · rw [dynX_caseSum_inr_eq _ _ _ _ _ _ (by rw [h₁]; rfl),
          dynX_caseSum_inr_eq _ _ _ _ _ _ (by rw [h₂]; rfl),
          exprWork_eq_zero_of_exprNoOps WK.f Expr.v0 _ rfl,
          exprWork_eq_zero_of_exprNoOps WK.f Expr.v0 _ rfl,
          Nat.zero_add, Nat.zero_add, h₁, h₂]
      refine congrArg (exprWork WK.f prepExpr _ + ·) ?_
      rw [lowerKindOpC_bind, lowerKindOpC_bind]
      let ρR₁ : Env (trkCtx S ℓ Pt Γ') :=
        .cons act (.cons (.inr act) (.cons (s, (ix, sq)) (.cons (ix, sq) (.cons s ρ'))))
      let ρR₂ : Env (trkCtx S ℓ Pt Γ') :=
        .cons act (.cons (.inr act) (.cons (s', (ix, sq)) (.cons (ix, sq) (.cons s' ρ'))))
      have hTrkEq :
          let cTrk := lowerKindOpC S ℓ Pt MP w hw0 (.ret (.caseOpt
            ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
            (stOps ℓ MP).initTrackZeroE .v0))
          wireEval cTrk ρR₁ = wireEval cTrk ρR₂ ∧ dynX AK WK cTrk ρR₁ = dynX AK WK cTrk ρR₂ := by
        intro cTrk
        dsimp only [cTrk, lowerKindOpC, reSampC, liftC]
        have hqfGet : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
            ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)) :
              Expr (KO ℓ MP) (trkCtx S ℓ Pt Γ') _) = true := rfl
        have hnoGet : exprNoOps
            ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)) :
              Expr (KO ℓ MP) (trkCtx S ℓ Pt Γ') _) = true := rfl
        have hEvGet :
            ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)) :
              Expr (KO ℓ MP) (trkCtx S ℓ Pt Γ') _).eval ρR₁ =
            ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)) :
              Expr (KO ℓ MP) (trkCtx S ℓ Pt Γ') _).eval ρR₂ := by
          dsimp only [stOps, haltedDrStepOps, mkHaltedDrStepOps,
            Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.atomicListGetOptE, Expr.eval, Expr.v2,
            Env.get]
          rfl
        have hInitDepth :
            compDepthLt 0
              ((liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
                (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _)
                ((stOps ℓ MP).initTrackZeroE :
                  Expr (KO ℓ MP) (trkCtx S ℓ Pt Γ') _)).renameM
                (fun ⦃_⦄ (v : Var (trkCtx S ℓ Pt Γ') _) =>
                  (v.succ : Var (.opt (sessHTy ℓ Pt) :: trkCtx S ℓ Pt Γ') _))) = true :=
          compDepthLt_renameM (k₁ := 0) _ _ (fun _ _ hv => nomatch hv)
            (compDepthLt_liftE _ _ _ (noStbl _) ((stOps ℓ MP).initTrackZeroE) rfl)
        have hqfTrkF : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
            (Expr.caseOpt
              ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
              (stOps ℓ MP).initTrackZeroE .v0 :
              Expr (KO ℓ MP) (trkCtx S ℓ Pt Γ') _) = false := rfl
        rw [liftE_caseOpt_of_not_qFree _ _ _ _ _ _ _ hqfTrkF,
            liftE_eq_ret_of_qFree _ _ _ _ _ hqfGet,
            wireEval_bind_ret_eq, wireEval_bind_ret_eq,
            dynX_bind_ret_eq, dynX_bind_ret_eq,
            exprWork_eq_zero_of_exprNoOps WK.f _ ρR₁ hnoGet,
            exprWork_eq_zero_of_exprNoOps WK.f _ ρR₂ hnoGet,
            Nat.zero_add, Nat.zero_add, hEvGet]
        generalize (((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)) :
          Expr (KO ℓ MP) (trkCtx S ℓ Pt Γ') (.opt (sessHTy ℓ Pt))).eval ρR₂ :
            Option (sessHTy ℓ Pt).denote) = optSh
        cases optSh with
        | none =>
            rw [wireEval_caseOpt_var_zero_none, wireEval_caseOpt_var_zero_none,
                dynX_caseOpt_var_zero_none, dynX_caseOpt_var_zero_none]
            have hCg := comp_congr_of_depthLt AK WK _
              (ρ₁ := .cons (t := .opt (sessHTy ℓ Pt)) none ρR₁)
              (ρ₂ := .cons (t := .opt (sessHTy ℓ Pt)) none ρR₂) (k := 0) trivial hInitDepth
            exact ⟨hCg.1, congrArg (0 + ·) hCg.2⟩
        | some sh =>
            rw [wireEval_caseOpt_var_zero_some, wireEval_caseOpt_var_zero_some,
                dynX_caseOpt_var_zero_some, dynX_caseOpt_var_zero_some,
                liftE_eq_ret_of_qFree _ _ _ _ _ rfl]
            dsimp only [Comp.renameM, liftRen, Expr.renameM, wireEval, dynX, exprWork, Expr.eval, Env.get]
            exact ⟨rfl, rfl⟩
      rw [dynX_bind_eq, dynX_bind_eq, hTrkEq.1, hTrkEq.2]
      refine add_sSup_image_congr _ _ fun sh => ?_
      rw [dynX_bind_eq, dynX_bind_eq]
      have hArmCg := comp_congr_of_depthLt AK WK _
        (ρ₁ := .cons sh ρR₁) (ρ₂ := .cons sh ρR₂) (k := 2)
        (And.intro rfl (And.intro rfl trivial)) hArmDepth
      rw [hArmCg.1, hArmCg.2]
      have hFinZero : ∀ (ρF : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ')),
          dynX AK WK (lowerKindOpC S ℓ Pt MP w hw0 (.ret finExpr)) ρF = 0 := by
        intro ρF
        rw [lowerKindOpC_ret_of_qFree _ hqfFin]
        exact exprWork_eq_zero_of_exprNoOps WK.f _ ρF hnoFin
      congr 1
      rw [csSup_eq_zero_of_forall_zero (by rintro _ ⟨y, _, rfl⟩; exact hFinZero _),
          csSup_eq_zero_of_forall_zero (by rintro _ ⟨y, _, rfl⟩; exact hFinZero _)]

/-! ### Context-Tail Erasure (`stepBodyK_renameM`) & Master `CSpec` Bridge -/

private theorem liftRen_comp_loc {S₀ : Sig} {Γ Δ Ξ : List (Ty S₀)} {a : Ty S₀}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftRen g (liftRen f v)) =
      liftRen (fun ⦃_⦄ v => g (f v)) := by
  funext _ v; cases v <;> rfl

private theorem expr_renameM_renameM_loc {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (e.renameM f).renameM g = e.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t e
  induction e generalizing Δ Ξ with
  | var _ | unit | bool _ | nat _ | none | nil => intros; rfl
  | op _ a iha | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha
  | snd a iha | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      intro f g; dsimp only [Expr.renameM]; rw [iha f g]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
      intro f g; dsimp only [Expr.renameM]; rw [iha f g, ihb f g]
  | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      intro f g; dsimp only [Expr.renameM]; rw [iha f g, ihb (liftRen f) (liftRen g), liftRen_comp_loc]
  | ite a b c iha ihb ihc | tset a b c iha ihb ihc =>
      intro f g; dsimp only [Expr.renameM]; rw [iha f g, ihb f g, ihc f g]
  | caseOpt a b c iha ihb ihc =>
      intro f g; dsimp only [Expr.renameM]; rw [iha f g, ihb f g, ihc (liftRen f) (liftRen g), liftRen_comp_loc]
  | caseSum a b c iha ihb ihc =>
      intro f g; dsimp only [Expr.renameM]
      rw [iha f g, ihb (liftRen f) (liftRen g), ihc (liftRen f) (liftRen g),
          liftRen_comp_loc, liftRen_comp_loc]
  | foldrB _ a b c iha ihb ihc =>
      intro f g; dsimp only [Expr.renameM]
      rw [iha f g, ihb f g, ihc (liftRen (liftRen f)) (liftRen (liftRen g)),
          liftRen_comp_loc, liftRen_comp_loc]

private theorem comp_renameM_renameM_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (c.renameM f).renameM g = c.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t c
  induction c generalizing Δ Ξ with
  | ret e => intro f g; exact congrArg Comp.ret (expr_renameM_renameM_loc e f g)
  | sample s e => intro f g; exact congrArg (Comp.sample s) (expr_renameM_renameM_loc e f g)
  | query q e => intro f g; exact congrArg (Comp.query q) (expr_renameM_renameM_loc e f g)
  | bind c k ihc ihk =>
      intro f g
      exact congrArg₂ Comp.bind (ihc f g)
        ((ihk (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc]))
  | ite b c d ihc ihd =>
      intro f g
      exact (congrArg (fun x => Comp.ite x _ _) (expr_renameM_renameM_loc b f g)).trans
        (congrArg₂ (Comp.ite _) (ihc f g) (ihd f g))
  | caseOpt e n s ihn ihs =>
      intro f g
      exact (congrArg (fun x => Comp.caseOpt x _ _) (expr_renameM_renameM_loc e f g)).trans
        (congrArg₂ (Comp.caseOpt _) (ihn f g)
          ((ihs (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc])))
  | caseSum e l r ihl ihr =>
      intro f g
      exact (congrArg (fun x => Comp.caseSum x _ _) (expr_renameM_renameM_loc e f g)).trans
        (congrArg₂ (Comp.caseSum _)
          ((ihl (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc]))
          ((ihr (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc])))
  | iter n e body ihb =>
      intro f g
      exact congrArg₂ (Comp.iter n) (expr_renameM_renameM_loc e f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc]))
  | findM K l p ihp =>
      intro f g
      exact congrArg₂ (Comp.findM K) (expr_renameM_renameM_loc l f g)
        ((ihp (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc]))
  | anyM K l p ihp =>
      intro f g
      exact congrArg₂ (Comp.anyM K) (expr_renameM_renameM_loc l f g)
        ((ihp (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc]))
  | mapM K l body ihb =>
      intro f g
      exact congrArg₂ (Comp.mapM K) (expr_renameM_renameM_loc l f g)
        ((ihb (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc]))
  | consumeFirstM K l p mk ihp =>
      intro f g
      exact (congrArg (fun x => Comp.consumeFirstM K x _ _) (expr_renameM_renameM_loc l f g)).trans
        (congrArg₂ (Comp.consumeFirstM K _)
          ((ihp (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc]))
          ((expr_renameM_renameM_loc mk (liftRen f) (liftRen g)).trans (by rw [liftRen_comp_loc])))
  | foldM K l z body ihb =>
      intro f g
      exact (congrArg (fun x => Comp.foldM K x _ _) (expr_renameM_renameM_loc l f g)).trans
        (congrArg₂ (Comp.foldM K _) (expr_renameM_renameM_loc z f g)
          ((ihb (liftRen (liftRen f)) (liftRen (liftRen g))).trans
            (by rw [liftRen_comp_loc, liftRen_comp_loc])))

private theorem appLiftE_renameM_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {a b : Ty (e2eSig ℓ)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).appLiftE f argE).renameM ξ = (stOps ℓ MP).appLiftE f (argE.renameM ξ) := by
  change Expr.letE (argE.renameM ξ)
      ((renExpr wk1Ren (liftE2EExpr (Pt := Pt) f)).renameM (liftRen ξ)) =
    Expr.letE (argE.renameM ξ) (renExpr wk1Ren (liftE2EExpr (Pt := Pt) f))
  rw [renExpr_eq_renameM, renExpr_eq_renameM, expr_renameM_renameM_loc]
  exact congrArg (Expr.letE (argE.renameM ξ))
    (congrArg (Expr.renameM · (liftE2EExpr (Pt := Pt) f))
      (funext fun _ => funext fun v => by cases v with | zero => rfl | succ w => cases w))

private theorem appLiftC_renameM_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt)
    {a b : Ty (e2eSig ℓ)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftC I hsmp c argE).renameM ξ =
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftC I hsmp c (argE.renameM ξ) := by
  change Comp.bind (.ret (argE.renameM ξ))
      ((Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp wk1Ren
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp (Pt := Pt) I hsmp c)).renameM
        (liftRen ξ)) =
    Comp.bind (.ret (argE.renameM ξ))
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp wk1Ren
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp (Pt := Pt) I hsmp c))
  rw [renComp_eq_renameM, renComp_eq_renameM, comp_renameM_renameM_loc]
  exact congrArg (Comp.bind (.ret (argE.renameM ξ)))
    (congrArg (Comp.renameM ·
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp (Pt := Pt) I hsmp c))
      (funext fun _ => funext fun v => by cases v with | zero => rfl | succ w => cases w))

private theorem trArmC_renameM_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)) (argE : Expr (KO ℓ MP) Γ _)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).trArmC I hsmp q qep gsE shE argE).renameM ξ =
      (stOps ℓ MP).trArmC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (argE.renameM ξ) := by
  dsimp only [stOps, haltedDrStepOps, mkHaltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrArmC, Comp.renameM, Expr.renameM]
  rw [appLiftC_renameM_loc]; rfl

private theorem chArmC_renameM_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)) (argE : Expr (KO ℓ MP) Γ _)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).chArmC I hsmp q qep gsE shE argE).renameM ξ =
      (stOps ℓ MP).chArmC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (argE.renameM ξ) := by
  dsimp only [stOps, haltedDrStepOps, mkHaltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChArmC, Comp.renameM, Expr.renameM]
  rw [appLiftC_renameM_loc]; rfl

private theorem wk5Comp_renameM_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a b c d e : Ty S₀} {Γ' Δ' : List (Ty S₀)} {t : Ty S₀}
    (k : Comp O I [a, b, c, d, e] t) (ζ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u) :
    (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.wk5Ren (Γ := Γ')) k).renameM
      (liftRen (liftRen (liftRen (liftRen (liftRen ζ))))) =
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.wk5Ren (Γ := Δ')) k := by
  rw [renComp_eq_renameM, renComp_eq_renameM, comp_renameM_renameM_loc]
  refine congrArg (Comp.renameM · k) (funext fun _ => funext fun v => ?_)
  rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩ <;> first | rfl | exact nomatch v

private theorem wk6Comp_renameM_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a b c d e f : Ty S₀} {Γ' Δ' : List (Ty S₀)} {t : Ty S₀}
    (k : Comp O I [a, b, c, d, e, f] t) (ζ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u) :
    (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.wk6Ren (Γ := Γ')) k).renameM
      (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen ζ)))))) =
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.wk6Ren (Γ := Δ')) k := by
  rw [renComp_eq_renameM, renComp_eq_renameM, comp_renameM_renameM_loc]
  refine congrArg (Comp.renameM · k) (funext fun _ => funext fun v => ?_)
  rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩⟩ <;> first | rfl | exact nomatch v

private theorem recvTailC_renameM_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt))
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).recvTailC I hsmp q qep gsE shE tailE).renameM ξ =
      (stOps ℓ MP).recvTailC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (tailE.renameM ξ) := by
  dsimp only [stOps, haltedDrStepOps, mkHaltedDrStepOps, haltedDrRecvTailC, haltedDrDlArmC,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrIjArmC,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrCrArmC, runLiftedDlCore,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedIjCore,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedCrCore, Comp.renameM,
    Expr.renameM]
  rw [wk5Comp_renameM_loc, wk6Comp_renameM_loc, wk6Comp_renameM_loc]
  rfl

private theorem exprDepthLt_of_varLt {S₀ : Sig} {O : Ops S₀} :
    ∀ {Δ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (e : Expr O Δ t),
      (∀ ⦃u⦄ (v : Var Δ u), varLt k v = true) → exprDepthLt k e = true
  | _, _, _, .var v, hv => hv v
  | _, _, _, .unit, _ | _, _, _, .bool _, _ | _, _, _, .nat _, _
  | _, _, _, .none, _ | _, _, _, .nil, _ => rfl
  | _, _, _, .op _ a, hv | _, _, _, .mulK _ a, hv | _, _, _, .divK _ a, hv
  | _, _, _, .modK _ a, hv | _, _, _, .not a, hv | _, _, _, .fst a, hv
  | _, _, _, .snd a, hv | _, _, _, .inl a, hv | _, _, _, .inr a, hv
  | _, _, _, .some a, hv | _, _, _, .len a, hv | _, _, _, .tconst a, hv =>
      exprDepthLt_of_varLt a hv
  | _, _, _, .add a b, hv | _, _, _, .sub a b, hv | _, _, _, .lt a b, hv
  | _, _, _, .eqN a b, hv | _, _, _, .and a b, hv | _, _, _, .pair a b, hv
  | _, _, _, .cons a b, hv | _, _, _, .take a b, hv | _, _, _, .appendL _ a b, hv
  | _, _, _, .tget a b, hv =>
      Bool.and_eq_true_iff.2 ⟨exprDepthLt_of_varLt a hv, exprDepthLt_of_varLt b hv⟩
  | _, _, _, .letE a b, hv | _, _, _, .findB _ a b, hv
  | _, _, _, .anyB _ a b, hv | _, _, _, .mapB _ a b, hv =>
      Bool.and_eq_true_iff.2 ⟨exprDepthLt_of_varLt a hv,
        exprDepthLt_of_varLt b fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
  | _, _, _, .ite a b c, hv | _, _, _, .tset a b c, hv =>
      Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_of_varLt a hv, exprDepthLt_of_varLt b hv⟩,
         exprDepthLt_of_varLt c hv⟩
  | _, _, _, .caseOpt a b c, hv =>
      Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_of_varLt a hv, exprDepthLt_of_varLt b hv⟩,
         exprDepthLt_of_varLt c fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
  | _, _, _, .caseSum a b c, hv =>
      Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2
          ⟨exprDepthLt_of_varLt a hv,
           exprDepthLt_of_varLt b fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩,
         exprDepthLt_of_varLt c fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
  | _, _, _, .foldrB _ a b c, hv =>
      Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_of_varLt a hv, exprDepthLt_of_varLt b hv⟩,
         exprDepthLt_of_varLt c fun _ v => by
           cases v with | zero => rfl | succ w => cases w with | zero => rfl | succ z => exact hv z⟩

private theorem compDepthLt_of_varLt {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Δ : List (Ty S₀)} {t : Ty S₀} {k : ℕ} (c : Comp O I Δ t),
      (∀ ⦃u⦄ (v : Var Δ u), varLt k v = true) → compDepthLt k c = true
  | _, _, _, .ret e, hv | _, _, _, .sample _ e, hv | _, _, _, .query _ e, hv =>
      exprDepthLt_of_varLt e hv
  | _, _, _, .bind c m, hv =>
      Bool.and_eq_true_iff.2 ⟨compDepthLt_of_varLt c hv,
        compDepthLt_of_varLt m fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
  | _, _, _, .ite b c d, hv =>
      Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_of_varLt b hv, compDepthLt_of_varLt c hv⟩,
         compDepthLt_of_varLt d hv⟩
  | _, _, _, .caseOpt e n s, hv =>
      Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_of_varLt e hv, compDepthLt_of_varLt n hv⟩,
         compDepthLt_of_varLt s fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
  | _, _, _, .caseSum e l r, hv =>
      Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2
          ⟨exprDepthLt_of_varLt e hv,
           compDepthLt_of_varLt l fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩,
         compDepthLt_of_varLt r fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
  | _, _, _, .iter _ e b, hv | _, _, _, .findM _ e b, hv
  | _, _, _, .anyM _ e b, hv | _, _, _, .mapM _ e b, hv =>
      Bool.and_eq_true_iff.2 ⟨exprDepthLt_of_varLt e hv,
        compDepthLt_of_varLt b fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
  | _, _, _, .consumeFirstM _ l p mk, hv =>
      Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2
          ⟨exprDepthLt_of_varLt l hv,
           compDepthLt_of_varLt p fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩,
         exprDepthLt_of_varLt mk fun _ v => by cases v with | zero => rfl | succ w => exact hv w⟩
  | _, _, _, .foldM _ l z f, hv =>
      Bool.and_eq_true_iff.2
        ⟨Bool.and_eq_true_iff.2 ⟨exprDepthLt_of_varLt l hv, exprDepthLt_of_varLt z hv⟩,
         compDepthLt_of_varLt f fun _ v => by
           cases v with | zero => rfl | succ w => cases w with | zero => rfl | succ z => exact hv z⟩

/-- **`dynX` reduction on `haltedStepLocalSmGenC` (`lowerKindC` in `haltedStepCtx S ℓ Pt Γ'`):**
replacing `s` by `scrubDrvForKind S ℓ Pt s` and `ix` by `min ix (u + 1)` never decreases `dynX`
whenever `s.1.2.2.2.1.length ≤ u` (`0` when `u + 1 ≤ ix`, exact `=` when `ix < u + 1`). -/
theorem dynX_stepLocalSm_scrub_le {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (b_on : QueryBudget) (qStart qInst qep u : ℕ)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ' : Env Γ')
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (hsLen : s.1.2.2.2.1.length ≤ u)
    (ix : ℕ) (sq : (atomicSmQT ℓ Pt).denote) :
    let A := compKindAnsPred S ℓ Pt MP w hw0 (2 ^ 17)
    let W := rkSiteD S ℓ Pt MP w hw0 (compKindQueryCode17 S ℓ Pt MP w hw0 hw4)
    let c := lowerKindC S ℓ MP w hw0
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
        b_on qStart qInst qep (Γ := haltedStepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
    dynX A W c (.cons (ix, sq) (.cons s ρ')) ≤
      dynX A W c (.cons (min ix (u + 1), sq) (.cons (scrubDrvForKind S ℓ Pt s) ρ')) := by
  intro A W c
  dsimp only [c]
  rw [← dynX_lowerKindOpC_eq_lowerKindC, ← dynX_lowerKindOpC_eq_lowerKindC]
  let nInst := nInstOf S b_on qStart
  have hqfPrep : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) nInst b_on.q_total b_on.q_total)
        (.pair (.fst (.fst .v0)) (.snd .v0)) :
        Expr (KO ℓ MP) (topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') _) = true := by
    dsimp only [stOps, haltedDrStepOps, mkHaltedDrStepOps,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Expr, qFree]
    rw [renExpr_eq_renameM, qFree_renameM_loc]
    exact qFree_prepLocalSm (keyIndSpec S) MP nInst b_on.q_total b_on.q_total
  let kArms0 : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt)
      [sessHTy ℓ Pt, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk.activeT S ℓ Pt]
      (stepOutT ℓ Pt) :=
    .caseSum (.fst (.snd .v1))
      ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst (min qep (qInst + 4))
        (.fst .v2) .v1 .v0)
      (.caseSum .v0
        ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst (min qep (qInst + 4))
          (.fst .v3) .v2 .v0)
        ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst (min qep (qInst + 4))
          (.fst .v3) .v2 .v0))
  let ξ₀ : ∀ ⦃u⦄,
      Var ([] : List (Ty (atomicSig ℓ Pt))) u →
      Var (prepOutAT S ℓ Pt :: topT S ℓ Pt :: haltedStepCtx S ℓ Pt Γ') u :=
    fun _ v => nomatch v
  let ξArm : ∀ ⦃u⦄,
      Var [sessHTy ℓ Pt,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk.activeT S ℓ Pt] u →
      Var (armCtx S ℓ Pt Γ') u :=
    liftRen (liftRen ξ₀)
  have hkArms0Depth : compDepthLt 2 kArms0 = true :=
    compDepthLt_of_varLt kArms0 fun _ v => by
      rcases v with _ | ⟨_ | v⟩ <;> first | rfl | exact nomatch v
  have hkArmsRen :
      kArms0.renameM ξArm =
      (.caseSum (.fst (.snd .v1))
        ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst (min qep (qInst + 4))
          (.fst .v2) .v1 .v0)
        (.caseSum .v0
          ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst (min qep (qInst + 4))
            (.fst .v3) .v2 .v0)
          ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst (min qep (qInst + 4))
            (.fst .v3) .v2 .v0)) :
        Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (armCtx S ℓ Pt Γ') (stepOutT ℓ Pt)) := by
    dsimp only [kArms0, ξArm]
    simp only [Comp.renameM, Expr.renameM, trArmC_renameM_loc, chArmC_renameM_loc,
      recvTailC_renameM_loc]
    rfl
  have hkArmsDepth :
      compDepthLt 2
        (lowerKindOpC S ℓ Pt MP w hw0
          (.caseSum (.fst (.snd .v1))
            ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst (min qep (qInst + 4))
              (.fst .v2) .v1 .v0)
            (.caseSum .v0
              ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst (min qep (qInst + 4))
                (.fst .v3) .v2 .v0)
              ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst (min qep (qInst + 4))
                (.fst .v3) .v2 .v0)) :
            Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (armCtx S ℓ Pt Γ') (stepOutT ℓ Pt))) = true := by
    rw [← hkArmsRen]
    exact compDepthLt_lowerKindOpC _
      (compDepthLt_renameM kArms0 ξArm
        (fun _ v _ => by rcases v with _ | ⟨_ | v⟩ <;> first | rfl | exact nomatch v)
        hkArms0Depth)
  exact dynX_stepLocalSm_scrub_core S ℓ w MP hw0 hw4 nInst u ρ' s hsLen ix sq
    ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) nInst b_on.q_total b_on.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0)))
    _ (finRetE (S := S) (MP := MP) Γ' b_on qStart)
    hqfPrep rfl rfl hkArmsDepth
    (fun ix0 hO => appLiftPrep_oob MP nInst b_on.q_total b_on.q_total _ ρ' s ix0 sq hO)
    (fun ix0 => appLiftPrep_scrub MP nInst b_on.q_total b_on.q_total _ ρ' s ix0 sq)

private def stepBodyKLoc (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b_on : QueryBudget) (qStart qInst qep : ℕ) (Δ : List (Ty (atomicSig ℓ Pt))) :
    Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (topT S ℓ Pt :: Δ) (outT S ℓ Pt) :=
  let nInst := nInstOf S b_on qStart
  let qepC := min qep (qInst + 4)
  .bind (.ret ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) nInst b_on.q_total b_on.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0))))
    (.caseSum .v0
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v2)))))
      (.bind (.ret (.caseOpt
          ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
          (stOps ℓ MP).initTrackZeroE
          .v0))
        (.bind
          (.caseSum (.fst (.snd .v1))
            ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst qepC (.fst .v2) .v1 .v0)
            (.caseSum .v0
              ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst qepC (.fst .v3) .v2 .v0)
              ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst qepC
                (.fst .v3) .v2 .v0)))
          (.ret (.pair (.fst .v0)
            (.pair ((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) nInst)
                (.pair (.fst (.fst .v4))
                  (.pair (.fst (.snd .v4))
                    (.pair (.snd (.snd .v2))
                      (.pair (.fst (.snd .v2))
                        (.pair (.fst .v0) (.fst (.snd .v0))))))))
              ((stOps ℓ MP).listSetE nInst (.snd (.fst .v4)) (.fst (.snd .v4))
                (.snd (.snd .v0)))))))))

private theorem stepBodyKLoc_renameM {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (b_on : QueryBudget) (qStart qInst qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep Γ).renameM (liftRen ξ) =
      stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep Δ := by
  dsimp only [stepBodyKLoc]
  simp only [Comp.renameM, Expr.renameM, appLiftE_renameM_loc, trArmC_renameM_loc,
    chArmC_renameM_loc, recvTailC_renameM_loc]
  rfl

private theorem sameKeySessNoQ_bind_inv {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ a}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ a}
    {kK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b}
    {kP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) b}
    (h : HaltedPrefixSmSem.SameKeySessNoQ (.bind cK kK) (.bind cP kP)) :
    HaltedPrefixSmSem.SameKeySessNoQ kK kP := by
  cases h with
  | bind _ hk => exact hk

/-- **Master `CSpec` bridge from Prefix `haltedStepLocalSmGenC` to scrubbed Kind `lowerKindC`:**
eliminates arbitrary `(σHE, iE, sqE)` in `Γ` directly to `haltedStepCtx S ℓ Pt []` at
`(min (iE.eval ρ) (u + 1), smQenc sq)` and `scrubDrvForKind S ℓ Pt s`! -/
theorem cspec_haltedStepLocalSmGenC_of_kind_dynX {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b_on : QueryBudget) (qStart qInst u B : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (hsLen : s.1.2.2.2.1.length ≤ u)
    (sq : (SessG ℓ).Domain)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (iE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) iE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    (hwkS : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f σHE ρ = 0)
    (hwkI : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f iE ρ = 0)
    (hwkQ : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)).f sqE ρ = 0)
    (hσ : σHE.eval ρ = s)
    (hsq : sqE.eval ρ = ReductionDsl.smQenc sq)
    (hKind :
      dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (rkSiteD S ℓ Pt MP w (hwPos hWin) (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
        (lowerKindC S ℓ MP w (hwPos hWin)
          (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
            b_on qStart qInst qep (Γ := haltedStepCtx S ℓ Pt []) .v1 (.fst .v0) (.snd .v0)))
        (.cons (min (iE.eval ρ) (u + 1), ReductionDsl.smQenc sq)
          (.cons (scrubDrvForKind S ℓ Pt s) .nil)) ≤ B) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (haltedStepLocalSmGenC
          (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep σHE iE sqE))
      ρ (fun _ => True) B := by
  intro qcs
  refine ⟨fun _ _ => trivial, ?_⟩
  have hqfPair : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair σHE (.pair iE sqE)) = true := by
    simp only [qFree, hqfS, hqfI, hqfQ, Bool.and_self]
  have hWkPair : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (.pair σHE (.pair iE sqE)) ρ = 0 := by
    dsimp only [exprWork]
    rw [hwkS, hwkI, hwkQ]
  have hEvPair : (Expr.pair σHE (.pair iE sqE)).eval ρ =
      (s, (iE.eval ρ, ReductionDsl.smQenc sq)) := by
    dsimp only [Expr.eval]
    rw [hσ, hsq]
  have hPeel :
      ∀ (k0 : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (topT S ℓ Pt :: Γ) (outT S ℓ Pt)),
        dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
          (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
            (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
              (.bind (.ret (.pair σHE (.pair iE sqE))) k0))) ρ =
        dynX (AnsPred.inl qcs.A) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
          (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) k0)
          (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) ρ) := by
    intro k0
    let A0 : AnsPred _ := fun g x y => qcs.A (.inl g) x y
    let W0 := tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs
    let k0L := liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) k0)
    have h1 :
        dynX A0 W0 (.bind (liftE (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
          (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (.pair σHE (.pair iE sqE))) k0L) ρ =
        dynX A0 W0 (.bind (.ret (.pair σHE (.pair iE sqE))) k0L) ρ :=
      congrArg (fun c0 => dynX A0 W0 (.bind c0 k0L) ρ)
        (liftE_eq_ret_of_qFree _ _ _ _ _ hqfPair)
    have h2 :
        dynX A0 W0 (.bind (.ret (.pair σHE (.pair iE sqE))) k0L) ρ =
        exprWork W0.f (.pair σHE (.pair iE sqE)) ρ +
          dynX A0 W0 k0L (.cons ((Expr.pair σHE (.pair iE sqE)).eval ρ) ρ) :=
      dynX_bind_ret_eq A0 W0 (.pair σHE (.pair iE sqE)) k0L ρ
    have h3 :
        exprWork W0.f (.pair σHE (.pair iE sqE)) ρ +
          dynX A0 W0 k0L (.cons ((Expr.pair σHE (.pair iE sqE)).eval ρ) ρ) =
        0 + dynX A0 W0 k0L (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) ρ) :=
      congrArg₂ Nat.add hWkPair
        (congrArg (fun v0 => dynX A0 W0 k0L (.cons (t := topT S ℓ Pt) v0 ρ)) hEvPair)
    exact h1.trans (h2.trans (h3.trans (Nat.zero_add _)))
  have hSK := HaltedPrefixSmSem.sameKeySessNoQ_haltedStepLocalSmGenC (S := S) (MP := MP)
    b_on qStart qInst qep σHE iE sqE
  unfold haltedStepLocalSmGenC at hSK ⊢
  have hBody := sameKeySessNoQ_bind_inv hSK
  refine le_of_eq_of_le (hPeel _) ?_
  have hSame := dynX_sameOpComp_le S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    (HaltedPrefixSmSem.sameOpComp_lower_of_sameKeySessNoQ hBody)
    (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) ρ)
  refine le_trans hSame ?_
  rw [dynX_lowerKindOpC_eq_lowerKindC]
  change dynX _ _
    (lowerKindC S ℓ MP w (hwPos hWin) (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep Γ))
    (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) ρ) ≤ B
  let ξ₁ : ∀ ⦃u⦄, Var ([] : List (Ty (atomicSig ℓ Pt))) u → Var Γ u := fun _ v => nomatch v
  let ξ₂ : ∀ ⦃u⦄, Var ([] : List (Ty (atomicSig ℓ Pt))) u →
      Var (haltedStepCtx S ℓ Pt []) u := fun _ v => nomatch v
  have hRen1 :
      dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (rkSiteD S ℓ Pt MP w (hwPos hWin) (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
        (lowerKindC S ℓ MP w (hwPos hWin) (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep Γ))
        (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) ρ) =
      dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (rkSiteD S ℓ Pt MP w (hwPos hWin) (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
        (lowerKindC S ℓ MP w (hwPos hWin) (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep []))
        (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) .nil) := by
    rw [← stepBodyKLoc_renameM S ℓ MP b_on qStart qInst qep ξ₁, lowerKindC_renameM]
    exact dynX_renameM _ _ _ (liftRen ξ₁)
      (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) .nil)
      (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) ρ)
      (fun _ v => by cases v with | zero => rfl | succ w => exact nomatch w)
  have hRen2 :
      dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (rkSiteD S ℓ Pt MP w (hwPos hWin) (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
        (lowerKindC S ℓ MP w (hwPos hWin)
          (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep (haltedStepCtx S ℓ Pt [])))
        (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq))
          (.cons (iE.eval ρ, ReductionDsl.smQenc sq) (.cons s .nil))) =
      dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (rkSiteD S ℓ Pt MP w (hwPos hWin) (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
        (lowerKindC S ℓ MP w (hwPos hWin) (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep []))
        (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) .nil) := by
    rw [← stepBodyKLoc_renameM S ℓ MP b_on qStart qInst qep ξ₂, lowerKindC_renameM]
    exact dynX_renameM _ _ _ (liftRen ξ₂)
      (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq)) .nil)
      (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq))
        (.cons (iE.eval ρ, ReductionDsl.smQenc sq) (.cons s .nil)))
      (fun _ v => by cases v with | zero => rfl | succ w => exact nomatch w)
  rw [hRen1, ← hRen2]
  have hUnpack :
      dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (rkSiteD S ℓ Pt MP w (hwPos hWin) (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
        (lowerKindC S ℓ MP w (hwPos hWin)
          (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
            b_on qStart qInst qep (Γ := haltedStepCtx S ℓ Pt []) .v1 (.fst .v0) (.snd .v0)))
        (.cons (iE.eval ρ, ReductionDsl.smQenc sq) (.cons s .nil)) =
      dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (rkSiteD S ℓ Pt MP w (hwPos hWin) (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
        (lowerKindC S ℓ MP w (hwPos hWin)
          (stepBodyKLoc S ℓ Pt MP b_on qStart qInst qep (haltedStepCtx S ℓ Pt [])))
        (.cons (t := topT S ℓ Pt) (s, (iE.eval ρ, ReductionDsl.smQenc sq))
          (.cons (iE.eval ρ, ReductionDsl.smQenc sq) (.cons s .nil))) := by
    rw [← dynX_lowerKindOpC_eq_lowerKindC, ← dynX_lowerKindOpC_eq_lowerKindC]
    unfold haltedStepLocalSmGenC
    rw [lowerKindOpC_bind, lowerKindOpC_ret_of_qFree _ rfl,
        dynX_bind_ret_eq, exprWork_eq_zero_of_exprNoOps _ _ _ rfl, Nat.zero_add]
    rfl
  rw [← hUnpack]
  exact (dynX_stepLocalSm_scrub_le S ℓ w MP (hwPos hWin) (hwFour hWin) b_on qStart qInst qep u
    .nil s hsLen (iE.eval ρ) (ReductionDsl.smQenc sq)).trans hKind

end ScrubInvariance

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXLocalSmAux
