/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg -- proof-setup: allow-public-import spkLeakRedRInProgHaltedReal appears in dynSpkLeakRedReal
public import Computational.Proofs.WordRAM.Compile.DynSites -- proof-setup: allow-public-import SiteD and dynX appear in wtSite, wCost_of_dynX_wt, and dynX_wt_le_div
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1 -- proof-setup: allow-public-import sessBaseTight_s1Phases_at underpins dynSpkLeakRed_s1Spec_closed_at
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Closed -- proof-setup: allow-public-import BankedSessionSpecsS1/S1Closed types appear in #27 closed theorem signatures
public import Computational.Proofs.WordRAM.Session.SpkLeakSimReach -- proof-setup: allow-public-import SpkLeakReach appears in dynSpkLeakRedReal_tightRuntime
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SessionAllPrimCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend
import Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping
import Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse
import Computational.Proofs.WordRAM.Session.SpkEpoch0SendArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach
import Computational.Proofs.WordRAM.Session.SpkEpoch0Step
import Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms
import Computational.Proofs.WordRAM.Session.SpkLeakSendArm
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

/-!
# Closed `#27` (`spkLeakRed`) Extra-Word & `SessAdv1Spec` Discharger (`BankedSessionSpecsS1SpkLeakExtra`)

**Not trusted.** Unconditionally discharges the extra-word (`WCost`) and `SessAdv1Spec` obligations
for ledger leaf `#27` (`dynSessionRAMRedsTight.spk.spkLeakRed` / `dynSpkLeakRedTier1`):

1. **`§1` Generic `dynX` ↔ `WCost` & `D`-Divisor `dynX` Transfer (`wtSite`, `wCost_of_dynX_wt`,
   `dynX_wt_le_div`)**:
   * Shows that setting `W.f = 0` and `W.s = 0` (`wtSite wt`) turns `dynX A (wtSite wt) cm ρ` into
     an exact upper bound on `WCost (fun q' y => A q'.1 q'.2 y) wt (wireEval cm ρ)` whenever
     `GsuppFiniteAll I A`.
   * Proves `dynX A (wtSite wt) cm ρ ≤ dynX A W cm ρ / D` whenever `∀ g x, D * wt ⟨g, x⟩ ≤ W.q g x`.
2. **`§2` `q`-Free `spkCtxZeroF` Step Bound on `spkStepHaltedC` (`spkStep_zeroF_dyn_le`)**:
   * Eliminates pure-expression scan work (`findRevHonestWiresIdxE`, `dlPreE2EE`, `e2eInTransitE`,
     `dlPostE2EE`, `ijPostE2EE`) via `W.f = 0`, bounding `dynX` across all 4 arms of
     `spkStepHaltedC` within `512 * n_red + 16384 * ℓ + 10 * 2 ^ 36` (`0` `q` dependence).
3. **`§3` Explicit `SessBaseTightRuntimeBounds` & Closed `dynSpkLeakRed_s1Spec_closed`**:
   * Exposes `SpkLeakReach` directly on `dynSpkLeakRedReal`, bounds `init` at `q := 0`
     (`wExI = spkSessXI ℓ 0 n_red / 1024`) and `handle` at
     `wExS = (512 * n_red + 16384 * ℓ + 10 * 2 ^ 36) / 1024`, proves
     `wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1)`, and closes
     `SessAdv1Spec` for `(dynSessionRAMRedsTight …).spk.spkLeakRed`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (boolEq isSomeE minN leN healedByE orE otherE pGet posEq posEpoch posIdx
  posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes spkHopBudgetN)
open CryptoVerification.E2E.Abstract (ptPrfAnsBudget sessGameAnsBudget sessionGameAnsBound
  sessionWireMin)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp B BV256 Comp CostedReduction Env Expr GhostStT Iface Ops Sig
  Ty Var atomicSessionOps atomicSig e2eSessionCodec extractPtPrfBaseIface liftRen recvResultT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eChallContainsE
  e2eCompContainsE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks
  e2eGsMaxAcc e2eGsMk e2eGsSetWin e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE
  e2eRecPos e2eRecTy e2eSafeInjE e2eTrivialE ratchetKeyAdmissibleE recvResultAccE recvResultRejE
  smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 liftCtx
  liftExpr liftTy renExpr wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC
  spkStepHaltedC_queries)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (findRevHonestWiresIdxE
  sendOrChallArgT spkDlArmHaltedC spkHaltedStTy spkInitHaltedC spkInitHaltedC_queries
  spkSendOrChallHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemOnDeliverPostE
  kemSessionTrackT kemTrackT sessionEmbed)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (dlPostE2EE dlPreE2EE
  ijPostE2EE ijPreE2EE spkDlArmC spkIjArmC spkInitAliceE2EE spkInitGsE2EE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_length_mul loopX
  loopX_le_mul)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW ansGuard exprFitsW
  gsupp wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (sessAllPrimCap_le_spkOpCapTight
  wtStageExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec sessPhaseTimeStd
  sessQueryMaxPtPrf)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (comp_renameM_queries_eq
  dynX_wt_le_div dynX_zeroFS_le exprWork_zero liftStaticC_queries_eq mul_dynX_wt_le
  patchIdsInComp_queries_eq wCost_mono_rem wCost_of_dynX_wt wtSite)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1 (SessStaticOK
  sessBaseTight_s1Phases_budget sessGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Closed
  (dynSessionRAMRedsTight_s1StaticBounds mul_1024_wtStageExtra_le_baseTight_XQ)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv
  appendEnv_get_wkBotVar defaultIdKey dynExtOps dynIdKeyE elimDynComp elimDynComp_queries
  elimDynExpr elimDynExpr_eval instDynComp instDynExpr instDynExpr_liftStaticE liftStaticC
  liftStaticE noLIdsE pureOpLiftSession ren2 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynPatchInitOnlyRed dynSpkLeakRedTier1
  elimDynInitOnlyRed mkInitOnlyDynRed noLIdsE_patchIdsInExpr patchIdPairBound patchIdPairExpr
  patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynSpkLeakRedTier1_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSpkLeakRedTier1_gameQueries_le
  dynSpkLeakRedTier1_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight
  dynSessionRAMRedsTight_regs_bounds dynSpkLeakRedTier1_size_and_costs)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK compFitsW_renameM dynX_renameM envHd
  envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt
  liftSessBaseRed noSamp noSamplePt_sessPt_liftC ptStbl sessBaseIface sessBaseReSampFn
  sessBaseReSampWireBij sessPtIface withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (dynX_bind_le)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW env_get_zero
  exprFitsW_of_trivFits exprWork_le_zero_of_noOp fitsW_of_lt64 ok_bind ok_caseOptE ok_caseSum
  ok_iteE ok_letE ok_monoB ok_noOpE ok_pairE ok_postQ ok_pureE ok_trivE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_receiveSpkAtomicC)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_checkRatchetKeyOnCurve)
open Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm (eval_liftExpr_pair exprConstMax
  exprFitsW_of_shapeOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm (e0KemTrFit_of_trackFit e0TrackFit_blob
  e0TrackFit_post e0_inTransit_mem)
open Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping (fw_e2eAcceptE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm (fw_e2eTrivialA ijConstMax
  ijFitsW_of_shapeOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (e0IjRefuseCondE e0IjXT fw_inTransitScan
  fw_isSome ok_notE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SendArm (e0SendB e0SendB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_hnW_of_widthOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsFit E0RecFit E0RespFit E0TrackFit
  e0Cap e0Grow e0KemDlB e0_bv256_fit e0_capFit e0_qenc_valFitsW)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Step (e0_qenc_ch e0_qenc_dl e0_qenc_ij e0_qenc_tr)
open Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms (fw_spkFindRevHonestWiresIdxE
  ok_kemOnDeliverPostPolyE spkLeakCrArm_cert spkLeakDlArm_cert spkLeakDlB_le_XS spkLeakIjArm_cert
  spkLeakIjB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkLeakSendArm (spkLeakSendArm_cert)
open Computational.Proofs.WordRAM.Session.SpkLeakSimReach (SpkLeakReach SpkLeakStFit SpkSendReqOK
  spkCrA spkCtx spkLeakFinCert spkLeakInitCert spkLeakReach_valFitsW spkLeakStepCert_of_armBudgets)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
  (v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (reSamp_liftSessBaseRedPt_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds SpkLiftCtx
  dropSamplePtC_renameM_eq elimDynComp_liftStaticC liftC_renameM_eq liftE_of_qFree_local
  noSamp_liftC_local reSampC_renameM_eq sessBasePtPrfAnsPredTight sessBasePtPrfQueryCodeTight
  sessBasePtPrfTightDynKit sessBasePtPrf_gsuppFiniteAll_tight
  sessBaseTightRuntimeBounds_dynPatchInitOnlyRed smRBits_length_le_spkSessRespCap
  spkFlatInputTy2048_dynInTy_bv256 spkOpCapTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXF spkSessXI
  spkSessXS)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkLeakExtra


/-! ## §2. `q`-Free `spkCtxZeroF` Step Bound on `spkStepHaltedC` -/

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

section SpkStepZeroF

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PrfI" => ReductionDsl.extractPtPrfIface ℓ Pt
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

/-- `spkCtx` with operator and sampler weights zeroed out (`W.q` unchanged), eliminating pure
expression scan costs (`findRevHonestWiresIdxE`, `dlPreE2EE`, `e2eInTransitE`) while preserving
every query certificate. -/
noncomputable abbrev spkCtxZeroF : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  { ctx with
    W := ⟨fun _ _ => 0, fun _ _ => 0, ctx.W.q⟩
    wf_le_nonPtEq := fun _ _ _ => Nat.zero_le _
    ws_le := fun _ _ => Nat.zero_le _ }

private theorem ok_zeroF_of_spkCtx {Γ : List (Ty ASig)} {t : Ty ASig}
    {P : Env Γ → Prop}
    {c : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P c Q B) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P c Q B := by
  let hw0 := pos_of_ramWordWindow hWin
  have hFin : GsuppFiniteAll _ _ :=
    fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w hw0
  exact
    { fits := h.fits
      post := h.post
      dyn := fun ρ hp hρ =>
        (dynX_zeroFS_le hFin
          (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).W _ ρ).trans
          (h.dyn ρ hp hρ) }

local macro "sl_dl_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRRecvE, e2eGsWin, e2eGsSt, e2eGsTrans,
    boolEq, posSender, otherE, e2eRecPos, pGet, recvResultRejE, recvResultAccE, e2eChallContainsE,
    e2eGsChall, posEq, posEpoch, posIdx, max_le_iff, Nat.zero_le, true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

local macro "sl_e0_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRRecvE, e2eGsWin, e2eGsEpoch,
    e2eGsTrans, e2eGsTL, boolEq, posSender, otherE, e2eRecPos, orE, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

local macro "sl_ij_cmax" : tactic => `(tactic| (
  simp only [ijConstMax, liftExpr, Expr.v0, Expr.v1, smRRecvE, recvResultRejE, recvResultAccE,
    e2eGsWin, e2eGsSt, e2eGsSetWin, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, e2eCompContainsE, e2eRecPos,
    posEq, posEpoch, pGet, orE, otherE, boolEq, posSender, posIdx, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

private abbrev slDlPreInT : Ty ESig :=
  .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))

private abbrev slDlPostInT : Ty ESig :=
  .prod (slDlPreInT ℓ) (.prod posTy (drRecvOutT ℓ))

private abbrev slDlQuadT : Ty ESig :=
  .prod CryptoVerification.E2E.Costed.GhostStT
    (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))

private theorem ok_dlPreE2EE_zeroF {n q e N : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (slDlPreInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ v => match v with
        | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
        | .inr y => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N)
      0 := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1
  have hw192 := hWin.2
  dsimp only [dlPreE2EE, liftExpr]
  refine ok_monoB ctxZ (B := 0 + (0 + 0)) (ok_iteE ctxZ _ _ _
    (Bb := 0) (Bbody := 0 + 0)
    (ok_noOpE ctxZ _ rfl fun _ _ _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _, trivial⟩)
    (ok_monoB ctxZ (ok_noOpE ctxZ _ (B := 0) rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _,
        fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩) (Nat.zero_le _))
    (ok_caseOptE ctxZ _ _ _ (Pn := fun _ => True)
      (Qa := fun _ (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) => E0RecFit ℓ Pt N r)
      (Be := 0) (Bbody := 0) ?_ ?_ ?_)) (by omega)
  · refine ok_pureE ctxZ _ rfl rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    obtain ⟨⟨_, _, _, _, _, _, _, _, hTrans, _⟩, hcl⟩ := hP
    have hs := fw_inTransitScan ctxZ hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0)
      (Γ := [slDlPreInT ℓ]) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
      (.cons (g, p, c) ρ0)
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      (fun r hr => (hTrans r hr).2.2.2) hcl
    refine ⟨hs.1, (exprWork_zero _ _).le, ?_⟩
    split
    · trivial
    · rename_i r hr
      exact hTrans r (e0_inTransit_mem q (Γ := [slDlPreInT ℓ])
        (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (.cons (g, p, c) ρ0) r hr)
  · exact ok_noOpE ctxZ _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _,
        fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · exact ok_noOpE ctxZ _ rfl fun ρ' hP _ => by
      rcases ρ' with _ | ⟨r, _ | ⟨⟨g, p, c⟩, _⟩⟩
      refine ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _, ?_, hP.2.1, hP.2.2.1⟩
      cases p
      · exact hP.1.1.1
      · exact hP.1.1.2.1

private theorem ok_dlPostE2EE_zeroF {q e N : ℕ} (hq : q < 2 ^ 40) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (slDlPostInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1.1 ∧ (envHd ρ).2.1.2.1 ≤ N ∧ (envHd ρ).2.1.2.2 ≤ N ∧
        ∀ v, (envHd ρ).2.2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (.ret (LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2) 0 := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1
  have hw192 := hWin.2
  have hEq : LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) =
      .caseOpt (LE (.snd (.snd .v0) : Expr EOps [slDlPostInT ℓ] _))
        (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some recvResultRejE)) (.fst (.fst .v0)) : Expr EOps [slDlPostInT ℓ] _))
        (.pair
          (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.ite (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1))) .none
                (.some (.snd (.snd (.snd .v0)))))))
            : Expr EOps [slDlQuadT ℓ, slDlPostInT ℓ] _))
          (LE (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
            (.fst (.snd .v1)) : Expr EOps [slDlQuadT ℓ, slDlPostInT ℓ] _))) := rfl
  rw [hEq]
  refine ok_monoB ctxZ (B := 0 + 0) (ok_caseOptE ctxZ _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (slDlQuadT ℓ)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl
  · refine ok_trivE ctxZ _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨u, ρ0⟩
    have hv : (LE (.snd (.snd .v0) : Expr EOps [slDlPostInT ℓ] _)).eval (.cons u ρ0) = u.2.2 := by
      simp only [liftExpr, Expr.v0,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
        env_get_zero]
    rw [hv]
    cases ho : u.2.2 with
    | none => trivial
    | some v => exact hP.2.2.2 v ho
  · refine ok_noOpE ctxZ _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨⟨g, p, c⟩, rPos, out⟩, _⟩
    exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _,
      fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h),
      hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · refine ok_noOpE ctxZ _ rfl fun ρ' hP hρ' => ?_
    rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
    obtain ⟨⟨hG, hpe, hpi, -⟩, hv⟩ := hP
    have hfr := exprFitsW_of_shapeOK (w := w) (aEnc ℓ Pt)
      (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
        (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.ite (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1))) .none
            (.some (.snd (.snd (.snd .v0)))))))
        : Expr EOps [slDlQuadT ℓ, slDlPostInT ℓ] _))
      rfl (fits_le40 hw64 (by sl_dl_cmax)) (.cons v (.cons u ρ0))
    have hacc := fw_e2eAcceptE ctxZ (Γ := [slDlQuadT ℓ, slDlPostInT ℓ]) q (by omega)
      (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) (.fst (.snd .v1))
      (.cons v (.cons u ρ0))
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _)
      (e := e) (e' := e + 1) (N := N) (Nat.le_succ e) hG hv.1 hpe
      (hpi.trans (Nat.le_add_right _ _))
    exact ⟨⟨hfr, hacc.1⟩,
      fun t => smRBits_length_le_spkSessRespCap hw192 t _
        (exprFitsW_val w (aEnc ℓ Pt) _ _ hρ' hfr)
        (by intro _ h; cases h) (by intro _ h; cases h),
      hacc.2.mono le_rfl (Nat.le_add_right N e0Grow)⟩

/-- `q`-free `CtxOK` over `spkCtxZeroF` for `spkDlArmC` (`6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)`). -/
private theorem ok_spkDlArmC_zeroF {n q e N : ℕ} (he1 : 1 ≤ e) (hN : N < 2 ^ 40) (he : e ≤ N)
    (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]) =>
        E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkDlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) := by
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1
  have hepFit1 : Fits w (e + 1) := fits_le40 hw64 (by omega)
  have hep144 : e + 1 ≤ 2 ^ 144 := by omega
  have hWFit : Fits w (16 * w * (n + 64)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [spkDlArmC, atomicDraw256]
  let dlSumL : Ty (atomicSig ℓ Pt) :=
    .prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))
  let dlSumR : Ty (atomicSig ℓ Pt) :=
    .prod GhostStT (liftTy (Pt := Pt) posTy)
  let dlOutT : Ty (atomicSig ℓ Pt) :=
    .prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))
  refine ok_caseSum ctxZ (a := dlSumL) (b := dlSumR) (t := dlOutT) _ _ _
    (Qa := fun _ (x : dlSumL.denote) => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
    (Qb := fun _ (y : dlSumR.denote) => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N)
    (Be := 0) (Bbody := 6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))
    ?_ ?_ ?_ (by omega)
  · refine ok_letE ctxZ
      (Γ := [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))])
      (a := liftTy (Pt := Pt) (slDlPreInT ℓ)) (u := .sum dlSumL dlSumR)
      (P := fun ρ => E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (.snd .v0) (wk1Expr (LE (dlPreE2EE q)))
      (Qa := fun _ (u : (liftTy (Pt := Pt) (slDlPreInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
      (Ba := 0) (Bb := 0) (B := 0)
      (ok_trivE ctxZ (.snd .v0) rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP)
      (ctxZ.ok_wk1Comp (a := liftTy (Pt := Pt) (slDlPreInT ℓ))
        (.ret (LE (dlPreE2EE q)))
        (P := fun u => E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
        (Q := fun _ v => match v with
          | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
          | .inr y => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N)
        (SessOK.conseq (ok_dlPreE2EE_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT
            decT lam hq hℓ hnW)
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ v _ hy => by rcases v with _ | _ <;> exact hy))
      le_rfl
  · exact ok_monoB ctxZ (ok_trivE ctxZ _ (B := 0) rfl fun ρ' hP _ => by
      rcases ρ' with _ | ⟨x, _ | ⟨_, _⟩⟩
      exact hP.2) (Nat.zero_le _)
  · refine ok_bind ctxZ (Qa := fun _ _ => True) (Bc := 6)
      (Bk := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36)
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam ctx.ok_draw256)
      ?_ (by omega)
    refine ok_bind ctxZ
      (Qa := fun _ (out : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) =>
        ∀ v, out = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) (Bk := 0)
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        (ok_receiveSpkAtomicC hLaw hWin hPt768 hCapFit he1 hepFit1 hep144 hWFit
          (.fst .v2) (.fst .v1) (.snd (.snd (.snd .v2))) .v0
          (Bs := 0) (Bg := 0) (Bc := 0) (Brc := 0)
          (ok_trivE ctx _ rfl fun _ _ _ => trivial)
          (ok_trivE ctx _ rfl fun ρ hP _ => by
            rcases ρ with _ | ⟨_, _ | ⟨y, _⟩⟩
            exact hP.1.2.1)
          (ok_trivE ctx _ rfl fun ρ hP _ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩
            exact hP.1.1.2)
          (ok_trivE ctx _ rfl fun _ _ _ => trivial)))
      ?_ (by omega)
    refine ok_letE ctxZ (a := liftTy (Pt := Pt) (slDlPostInT ℓ)) (u := dlOutT) _ _
      (Qa := fun _ (u : (liftTy (Pt := Pt) (slDlPostInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1.1 ∧ u.2.1.2.1 ≤ N ∧ u.2.1.2.2 ≤ N ∧
        ∀ v, u.2.2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Qu := fun _ (y : dlOutT.denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ok_trivE ctxZ _ rfl fun ρ hP _ => by
        rcases ρ with _ | ⟨out, _ | ⟨_, _ | ⟨y, _ | ⟨v0, _⟩⟩⟩⟩
        exact ⟨hP.1.1.1.1, hP.1.1.2.2.1, hP.1.1.2.2.2, hP.2⟩)
      ?_ le_rfl
    refine ok_letE ctxZ (a := dlSumL) (u := dlOutT) _ _
      (Qa := fun _ (z : dlSumL.denote) =>
        E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
      (Qu := fun _ (y : dlOutT.denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ctxZ.ok_wk1Comp (a := liftTy (Pt := Pt) (slDlPostInT ℓ))
        (.ret (LE (dlPostE2EE q)))
        (P := fun u => E0GsFit ℓ Pt e N u.1.1 ∧ u.2.1.2.1 ≤ N ∧ u.2.1.2.2 ≤ N ∧
          ∀ v, u.2.2 = some v →
            GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
        (Q := fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
        (SessOK.conseq (ok_dlPostE2EE_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT
            decT lam hq)
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ _ _ hy => hy))
      (ok_trivE ctxZ _ rfl fun ρ' hP _ => by
        rcases ρ' with _ | ⟨z, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
        exact hP.2)
      le_rfl

/-- `q`-free `CtxOK` over `spkCtxZeroF` for `spkDlArmHaltedC`. -/
private theorem ok_spkDlArmHaltedC_zeroF {n q e N : ℕ} (he1 : 1 ≤ e) (hN : N < 2 ^ 40) (he : e ≤ N)
    (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))]) =>
        SpkLeakStFit ℓ Pt w e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (spkDlArmHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e + 1) (N + e0Grow) y.2)
      ((6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) + e0KemDlB) := by
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1
  dsimp only [spkDlArmHaltedC]
  refine ok_bind ctxZ
    (Qa := fun _ (j : Option ℕ) => ∀ i, j = some i → i < q)
    (Bc := 0) (Bk := (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) + e0KemDlB) ?_ ?_ (by omega)
  · refine ok_pureE ctxZ _ rfl rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨v, ρ0⟩
    have hf := fw_spkFindRevHonestWiresIdxE ctx (q := q) (n := n) hq hℓ hnW
      (Bl := 0) (Bq := 0) (Bw := 0)
      (.snd (.snd (.fst .v0))) (.fst (.snd .v0)) (.snd (.snd .v0)) (.cons v ρ0)
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _,
        e0TrackFit_blob hp.1.2⟩
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _, hp.2⟩
    exact ⟨hf.1, (exprWork_zero _ _).le, hf.2.2⟩
  refine ok_bind ctxZ
    (Qa := fun _ (u : (Ty.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
      (.prod .bool (B 32)))).denote) =>
      E0GsFit ℓ Pt e N u.2.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2.2).length ≤ n)
    (Bc := 0) (Bk := (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) + e0KemDlB)
    (ok_trivE ctxZ _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨v, _⟩⟩
      exact ⟨hp.1.1.1, hp.1.2⟩)
    ?_ (by omega)
  refine ok_bind ctxZ
    (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256
      (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
    (Bc := 6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) (Bk := e0KemDlB)
    (ctxZ.ok_wk1Comp
      (a := .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))))
      (spkDlArmC C K Dh encPt encT decT lam q)
      (P := fun u => E0GsFit ℓ Pt e N u.2.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2.2).length ≤ n)
      (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (SessOK.conseq (ok_spkDlArmC_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
          he1 hN he hq hℓ hnW)
        (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
      (fun _ hp => hp.2) (fun _ _ _ hy => hy))
    ?_ le_rfl
  exact ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    (ok_postQ (B' := e0KemDlB) ctx
      (ok_pairE ctx _ _
        (ok_trivE ctx _ (B := 0) (Q := fun _ x => E0RespFit ℓ Pt x) rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨y, _⟩; exact hp.2.1)
        (ok_pairE ctx _ _
          (ok_trivE ctx _ (B := 0)
            (Q := fun _ (x : (Ty.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
              E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
            rfl fun ρ hp _ => by rcases ρ with _ | ⟨y, _⟩; exact hp.2.2)
          (ok_pairE ctx _ _
            (ok_kemOnDeliverPostPolyE ctx q N hq _ _ _ _ (Bq := 0) (Bj := 0) (Br := 0) (Bt := 0)
              (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
              (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
              (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
              (ok_trivE ctx _ (B := 0) rfl fun ρ hp _ => by
                rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v, _⟩⟩⟩⟩
                exact e0KemTrFit_of_trackFit hp.1.1.1.1.2))
            (ok_trivE ctx _ (B := 0)
              (Q := fun _ ws => ∃ tr : (kemSessionTrackT ℓ Pt).denote,
                E0TrackFit ℓ Pt w N tr ∧ ws = tr.2) rfl
              fun ρ hp _ => by
                rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v, _⟩⟩⟩⟩
                exact ⟨_, hp.1.1.1.1.2, rfl⟩))))
      (fun _ out _ ⟨hr, hg, hk, tr, htr, hws⟩ =>
        ⟨hr, hg, (e0TrackFit_post htr hk hws).mono (Nat.le_add_right N e0Grow)⟩)
      (by omega))

/-- `q`-free refuse-condition certificate over `spkCtxZeroF` (`97 * n + 2 ^ 21`). -/
private theorem e0IjRefuse_ok_zeroF {n q Δ e N : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) (hN : N < 2 ^ 40) (hΔ : Δ < 2 ^ 40) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (e0IjXT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (e0IjRefuseCondE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT)
        (q := q) (Δ := Δ) (Γ := []))))
      (fun _ _ => True) (97 * n + 2 ^ 21) := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1
  refine ok_monoB ctxZ (B := 0 + (0 + (0 + (97 * n + 2 ^ 21)))) ?_ (by omega)
  refine ok_iteE ctxZ _ _ _ ?_ ?_ ?_
  · exact ok_noOpE ctxZ _ rfl fun _ _ _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _, trivial⟩
  · exact ok_noOpE ctxZ _ rfl fun _ _ _ => ⟨trivial, trivial⟩
  refine ok_iteE ctxZ _ _ _ ?_ ?_ ?_
  · refine ok_pureE ctxZ _ rfl rfl fun ρ hp _ => ?_
    obtain ⟨hG, hcl⟩ := hp
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩; cases ρ0
    have hs := fw_inTransitScan ctxZ hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0)
      (Γ := [e0IjXT ℓ]) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
      (Env.cons (g, p, c) .nil)
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      (fun r hr => (hG.2.2.2.2.2.2.2.2.1 r hr).2.2.2) hcl
    have hs' := fw_isSome _ _ hs
    exact ⟨hs'.1, (exprWork_zero _ _).le, trivial⟩
  · exact ok_noOpE ctxZ _ rfl fun _ _ _ => ⟨trivial, trivial⟩
  refine ok_iteE ctxZ _ _ _ ?_ ?_ ?_
  · refine ok_noOpE ctxZ _ rfl fun ρ hp _ => ⟨?_, trivial⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩; cases ρ0
    have htL := hp.1.2.2.2.2.2.2.1
    simp only [e2eSafeInjE, healedByE, minN, leN, e2eGsTL, e2eGsEpoch, liftExpr, exprFitsW,
      Expr.v0, Expr.v1, true_and, and_true]
    refine ⟨by split <;> trivial, ?_⟩
    split
    · trivial
    · rename_i x hx
      have hxN : x ≤ N := htL x hx
      exact ⟨fitsW_of_lt64 hw64 (by omega),
        fitsW_of_lt64 hw64 (Nat.lt_of_le_of_lt (Nat.add_le_add_right hxN Δ) (by omega))⟩
  · exact ok_noOpE ctxZ _ rfl fun _ _ _ => ⟨trivial, trivial⟩
  · refine ok_notE ctxZ _ (Q := fun _ _ => True) ?_
    refine ok_monoB ctxZ (ok_checkRatchetKeyOnCurve ctxZ (W_c := n) (Ba := 0) _ ?_) (by omega)
    refine ok_noOpE ctxZ _ rfl fun ρ hp _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩; cases ρ0
    exact hp.2

private abbrev slIjPreInT : Ty ESig :=
  .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))

private abbrev slIjPostInT : Ty ESig :=
  .prod (slIjPreInT ℓ) (drRecvOutT ℓ)

private abbrev slIjQuadT : Ty ESig :=
  .prod CryptoVerification.E2E.Costed.GhostStT
    (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem e0GsFit_setWin_local {e N : ℕ}
    {g g' : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote}
    (h1 : g'.1 = g.1) (h2 : g'.2.2.2 = g.2.2.2) (h : E0GsFit ℓ Pt e N g) :
    E0GsFit ℓ Pt e N g' := by
  unfold E0GsFit at h ⊢
  rw [h1, h2]
  exact h

omit [BitCodec Pt] [SampleableType Pt] in
private theorem setWin_rest_local {Γ : List (Ty ESig)}
    (s : Expr EOps Γ (e2eGsTy ℓ)) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).1 = ((LE s).eval ρ).1 ∧
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).2.2.2 = ((LE s).eval ρ).2.2.2 :=
  ⟨rfl, rfl⟩

/-- `q`-free `CtxOK` over `spkCtxZeroF` for `ijPreE2EE`. -/
private theorem ok_ijPreE2EE_zeroF {n q e N : ℕ} (hN : N < 2 ^ 40) (hq : q < 2 ^ 40)
    (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (slIjPreInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))))
      (fun _ v => match v with
        | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
        | .inr stP => GhostSnapTightW ℓ Pt e stP)
      (97 * n + 2 ^ 21) := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1
  have hw192 := hWin.2
  have hEq : LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1)) =
      .ite
        (LE (e0IjRefuseCondE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
          (encT := encT) (decT := decT) q (2 + 1) []))
        (LE (.inl (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) .none)
          (.fst .v0)) : Expr EOps [slIjPreInT ℓ] _))
        (LE (.inr (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) : Expr EOps [slIjPreInT ℓ] _)) := rfl
  rw [hEq]
  refine ok_monoB ctxZ (B := (97 * n + 2 ^ 21) + 0) (ok_iteE ctxZ _ _ _
    (Bb := 97 * n + 2 ^ 21) (Bbody := 0)
    (e0IjRefuse_ok_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      hq hℓ hnW hN (by norm_num))
    (ok_noOpE ctxZ _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _,
        fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        hP.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
    (ok_noOpE ctxZ _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      refine ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _, ?_⟩
      cases p
      · exact hP.1.1
      · exact hP.1.2.1))
    (by omega)

private theorem ok_ijPostE2EE_zeroF {q qep e N : ℕ} (hN : N < 2 ^ 40) (he : e ≤ N)
    (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (slIjPostInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1.1 ∧
        ∀ v, (envHd ρ).2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (.ret (LE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
        q (2 + 1) qep)))
      (fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2) 0 := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1
  have hw192 := hWin.2
  have hEq : LE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
        q (2 + 1) qep) =
      .caseOpt (LE (.snd .v0 : Expr EOps [slIjPostInT ℓ] _))
        (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some recvResultRejE)) (.fst (.fst .v0)) : Expr EOps [slIjPostInT ℓ] _))
        (.ite
          (LE (.lt (.nat (qep + 1)) (.fst (.snd .v0)) : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _))
          (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
              (.some recvResultRejE)) (.fst (.fst .v1)) : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _))
          (.ite
            (LE (e2eTrivialE q (2 + 1) (.fst (.fst .v1))
              (.pair (otherE (.fst (.snd (.fst .v1))))
                (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
              : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _))
            (.pair
              (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
                (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
                  (.some (.snd (.snd (.snd .v0))))))
                : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _))
              (LE (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
                (.pair (otherE (.fst (.snd (.fst .v1))))
                  (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
                : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _)))
            (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
                (.some recvResultRejE))
              (e2eGsSetWin (.fst (.fst .v1)) (.bool true))
              : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _)))) := rfl
  rw [hEq]
  refine ok_monoB ctxZ (B := 0 + 0) (ok_caseOptE ctxZ _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (slIjQuadT ℓ)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl
  · refine ok_trivE ctxZ _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨u, ρ0⟩
    have hv : (LE (.snd .v0 : Expr EOps [slIjPostInT ℓ] _)).eval (.cons u ρ0) = u.2 := by
      simp only [liftExpr, Expr.v0,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval,
        env_get_zero]
    rw [hv]
    cases ho : u.2 with
    | none => trivial
    | some v => exact hP.2 v ho
  · refine ok_noOpE ctxZ _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨⟨g, p, c⟩, out⟩, _⟩
    exact ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _,
      fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h),
      hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · refine ok_monoB ctxZ (B := 0 + 0) (ok_iteE ctxZ _ _ _
      (Bb := 0) (Bbody := 0)
      (ok_noOpE ctxZ _ rfl fun _ _ _ =>
        ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _, trivial⟩)
      (ok_noOpE ctxZ _ rfl fun ρ' hP _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨g, p, c⟩, out⟩, _⟩⟩
        exact ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _,
          fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
            (by intro _ h; cases h) (by intro _ h; cases h),
          hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
      (ok_monoB ctxZ (B := 0 + 0) (ok_iteE ctxZ _ _ _
        (Bb := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl)) le_rfl
    · refine ok_noOpE ctxZ _ rfl fun ρ' hP _ => ⟨?_, trivial⟩
      rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
      exact fw_e2eTrivialA (Γ := [slIjQuadT ℓ, slIjPostInT ℓ]) hw64 q (2 + 1) (by omega)
        (by norm_num) (.fst (.fst .v1))
        (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
        (.cons v (.cons u ρ0)) trivial
        (ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _)
        (fun t ht => (hP.1.1.2.2.2.2.2.2.1 t ht).trans (Nat.le_of_lt hN))
    · refine ok_noOpE ctxZ _ rfl fun ρ' hP hEnv => ?_
      rcases ρ' with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨u, ρ0⟩⟩
      have hG1 : E0GsFit ℓ Pt e (N + 1) u.1.1 := hP.1.1.mono le_rfl (by omega)
      have hAcc := fw_e2eAcceptE ctxZ (Γ := [slIjQuadT ℓ, slIjPostInT ℓ]) q (by omega)
        (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
        (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
        (.cons (st', t', i', m') (.cons u ρ0)) trivial trivial trivial
        (ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _) (Nat.le_succ e) hG1 hP.2.1
        (hP.2.2.1.trans (Nat.add_le_add_right he 1))
        (hP.2.2.2.trans (Nat.le_add_left _ _))
      refine ⟨⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _, hAcc.1⟩, ?_, ?_⟩
      · intro t
        exact smRBits_length_le_spkSessRespCap hw192 t _
          ⟨trivial, ⟨hEnv.1.2.1, hEnv.1.2.2.1, hEnv.1.2.2.2⟩, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h)
      · exact hAcc.2.mono le_rfl (by simp only [e0Grow]; omega)
    · refine ok_noOpE ctxZ _ rfl fun ρ' hP _ =>
        ⟨ijFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _, ?_⟩
      rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
      have hG' : E0GsFit ℓ Pt (e + 1) (N + e0Grow) u.1.1 :=
        hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)
      rw [eval_liftExpr_pair]
      have hW := setWin_rest_local ℓ Pt C K Dh encPt encT decT lam (Γ := [slIjQuadT ℓ, slIjPostInT ℓ])
        (.fst (.fst .v1)) (.cons v (.cons u ρ0))
      exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        e0GsFit_setWin_local ℓ Pt hW.1 hW.2 hG'⟩

/-- `q`-free `CtxOK` over `spkCtxZeroF` for `spkIjArmC`. -/
private theorem ok_spkIjArmC_zeroF {n q qep e N : ℕ} (he1 : 1 ≤ e) (hN : N < 2 ^ 40) (he : e ≤ N)
    (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]) =>
        E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      ((97 * n + 2 ^ 21) + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))) := by
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1
  have hepFit1 : Fits w (e + 1) := fits_le40 hw64 (by omega)
  have hep144 : e + 1 ≤ 2 ^ 144 := by omega
  have hWFit : Fits w (16 * w * (n + 64)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [spkIjArmC, atomicDraw256]
  let ijSumL : Ty (atomicSig ℓ Pt) :=
    .prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))
  let ijOutT : Ty (atomicSig ℓ Pt) :=
    .prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))
  refine ok_caseSum ctxZ (a := ijSumL) (b := GhostStT) (t := ijOutT) _ _ _
    (Qa := fun _ (x : ijSumL.denote) => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
    (Qb := fun _ (stP : GhostStT.denote) => GhostSnapTightW ℓ Pt e stP)
    (Be := 97 * n + 2 ^ 21) (Bbody := 6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))
    ?_ ?_ ?_ (by omega)
  · refine ok_letE ctxZ
      (Γ := [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))])
      (a := liftTy (Pt := Pt) (slIjPreInT ℓ)) (u := .sum ijSumL GhostStT)
      (P := fun ρ => E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (.snd .v0) (wk1Expr (LE (ijPreE2EE q (2 + 1))))
      (Qa := fun _ (u : (liftTy (Pt := Pt) (slIjPreInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
      (Ba := 0) (Bb := 97 * n + 2 ^ 21) (B := 97 * n + 2 ^ 21)
      (ok_trivE ctxZ (.snd .v0) rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP)
      (ctxZ.ok_wk1Comp (a := liftTy (Pt := Pt) (slIjPreInT ℓ))
        (.ret (LE (ijPreE2EE q (2 + 1))))
        (P := fun u => E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
        (Q := fun _ v => match v with
          | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
          | .inr stP => GhostSnapTightW ℓ Pt e stP)
        (SessOK.conseq (ok_ijPreE2EE_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT
            decT lam hN (by omega) hℓ hnW)
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ v _ hy => by rcases v with _ | _ <;> exact hy))
      (by omega)
  · exact ok_monoB ctxZ (ok_trivE ctxZ _ (B := 0) rfl fun ρ' hP _ => by
      rcases ρ' with _ | ⟨x, _ | ⟨_, _⟩⟩
      exact hP.2) (Nat.zero_le _)
  · refine ok_bind ctxZ (Qa := fun _ _ => True) (Bc := 6)
      (Bk := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36)
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam ctx.ok_draw256)
      ?_ (by omega)
    refine ok_bind ctxZ
      (Qa := fun _ (out : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) =>
        ∀ v, out = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) (Bk := 0)
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        (ok_receiveSpkAtomicC hLaw hWin hPt768 hCapFit he1 hepFit1 hep144 hWFit
          (.fst .v2) .v1 (.snd (.snd (.snd .v2))) .v0
          (Bs := 0) (Bg := 0) (Bc := 0) (Brc := 0)
          (ok_trivE ctx _ rfl fun _ _ _ => trivial)
          (ok_trivE ctx _ rfl fun ρ hP _ => by
            rcases ρ with _ | ⟨_, _ | ⟨stP, _⟩⟩
            exact hP.1.2)
          (ok_trivE ctx _ rfl fun ρ hP _ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩
            exact hP.1.1.2)
          (ok_trivE ctx _ rfl fun _ _ _ => trivial)))
      ?_ (by omega)
    refine ok_letE ctxZ (a := liftTy (Pt := Pt) (slIjPostInT ℓ)) (u := ijOutT) _ _
      (Qa := fun _ (u : (liftTy (Pt := Pt) (slIjPostInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1.1 ∧
        ∀ v, u.2 = some v →
          GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Qu := fun _ (y : ijOutT.denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ok_trivE ctxZ _ rfl fun ρ hP _ => by
        rcases ρ with _ | ⟨out, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _⟩⟩⟩⟩
        exact ⟨hP.1.1.1.1, hP.2⟩)
      ?_ le_rfl
    refine ok_letE ctxZ (a := ijSumL) (u := ijOutT) _ _
      (Qa := fun _ (z : ijSumL.denote) =>
        E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
      (Qu := fun _ (y : ijOutT.denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ctxZ.ok_wk1Comp (a := liftTy (Pt := Pt) (slIjPostInT ℓ))
        (.ret (LE (ijPostE2EE q (2 + 1) qep)))
        (P := fun u => E0GsFit ℓ Pt e N u.1.1 ∧
          ∀ v, u.2 = some v →
            GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
        (Q := fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
        (SessOK.conseq (ok_ijPostE2EE_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT
            decT lam hN he hq hqep)
          (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ _ _ hy => hy))
      (ok_trivE ctxZ _ rfl fun ρ' hP _ => by
        rcases ρ' with _ | ⟨z, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
        exact hP.2)
      le_rfl

/-- Unified `q`-free `spkCtxZeroF` step budget across all 4 arms of `spkStepHaltedC`. -/
@[expose] def spkLeakStepZeroFB (ℓ n : ℕ) : ℕ :=
  512 * n + 16384 * ℓ + 11 * 2 ^ 36

/-- **Full 4-arm `q`-free `CtxOK` over `spkCtxZeroF`** for `spkStepHaltedC` within
`spkLeakStepZeroFB ℓ n = 512 * n + 16384 * ℓ + 11 * 2 ^ 36`. -/
theorem spkStep_zeroF_ok {n q qep : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (x : BitVec 256) (k : ℕ) (t : (SessG ℓ).Domain)
    (hk : k < q) (ht : (BitCodec.encode t).length ≤ n) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => SpkLeakReach ℓ Pt w q x (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q (min qep (q + 4)))
      (fun _ (v : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote) =>
        (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ SpkLeakReach ℓ Pt w q x k v.2)
      (spkLeakStepZeroFB ℓ n) := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let qep' := min qep (q + 4)
  let Barm := spkLeakStepZeroFB ℓ n
  have hq39 : q < 2 ^ 39 := by omega
  have hqep39 : qep' < 2 ^ 39 := by dsimp only [qep']; omega
  let e0 := (q - (k + 1)) + 1
  let N0 := e0Cap (q - (k + 1))
  have he1 : 1 ≤ e0 := Nat.succ_pos _
  have hN : N0 < 2 ^ 40 := by show 8 + 4 * (q - (k + 1)) < 2 ^ 40; omega
  have he : e0 ≤ N0 := by show (q - (k + 1)) + 1 ≤ 8 + 4 * (q - (k + 1)); omega
  have hSendZ : CtxOK ctxZ
      (fun (ρ : Env [.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)]) =>
        SpkLeakStFit ℓ Pt w e0 N0 (envHd ρ).1 ∧ SpkSendReqOK ℓ Pt n (envHd ρ).2)
      (spkSendOrChallHaltedC C K Dh encPt encT decT lam q qep')
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2) Barm :=
    ok_monoB ctxZ
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        (spkLeakSendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
          q qep' hq39 hqep39 e0 N0 he1 hN he))
      (by dsimp only [Barm, spkLeakStepZeroFB]; unfold e0SendB; omega)
  have hDlZ : CtxOK ctxZ
      (fun (ρ : Env [.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))]) =>
        SpkLeakStFit ℓ Pt w e0 N0 (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (spkDlArmHaltedC C K Dh encPt encT decT lam q)
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2) Barm :=
    ok_monoB ctxZ
      (ok_spkDlArmHaltedC_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        he1 hN he (by omega) hℓ hnW)
      (by dsimp only [Barm, spkLeakStepZeroFB]; unfold e0KemDlB; omega)
  have hIjZ : CtxOK ctxZ
      (fun (ρ : Env [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]) =>
        E0GsFit ℓ Pt e0 N0 (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkIjArmC C K Dh encPt encT decT lam q qep')
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2.2) Barm :=
    ok_monoB ctxZ
      (ok_spkIjArmC_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        he1 hN he hq39 hqep39 hℓ hnW)
      (by dsimp only [Barm, spkLeakStepZeroFB]; omega)
  have hCrZ : CtxOK ctxZ
      (fun (ρ : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]) =>
        E0GsFit ℓ Pt e0 N0 (envHd ρ).1)
      (spkCrA ℓ Pt C K Dh encPt encT decT lam q)
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2) Barm :=
    ok_monoB ctxZ
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        (spkLeakCrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
          (by omega) e0 N0 he1 hN he))
      (Nat.zero_le _)
  have hpost : ∀ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote),
      E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2 →
      (smRBits t y.1).length ≤ spkSessRespCap ℓ ∧ SpkLeakReach ℓ Pt w q x k y.2 := by
    intro y h
    have he_eq : e0 + 1 = (q - k) + 1 := by dsimp only [e0]; omega
    have hN_eq : N0 + e0Grow = e0Cap (q - k) := by
      show 8 + 4 * (q - (k + 1)) + 4 = 8 + 4 * (q - k); omega
    rw [he_eq, hN_eq] at h
    exact ⟨h.1 t, by omega, h.2⟩
  dsimp only [spkStepHaltedC]
  refine ok_caseSum ctxZ _ _ _
    (Qa := fun _ a => SpkSendReqOK ℓ Pt n a)
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr b))
    (Be := 0) (Bbody := Barm)
    (ok_trivE ctxZ _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨st, _ | ⟨qq, _⟩⟩
      have hqenc : qq = (e2eSessionCodec ℓ Pt).qenc t := hp.2
      rcases hqq : qq with trA | (chA | restB)
      · rw [hqq] at hqenc
        have htr := (e0_qenc_tr t hqenc.symm).trans ht
        exact ⟨htr, htr⟩
      · rw [hqq] at hqenc
        have hch := e0_qenc_ch t hqenc.symm
        exact ⟨hch.1.trans ht, hch.2.trans ht⟩
      · rw [hqq] at hqenc
        exact hqenc.symm)
    ?_ ?_ (by omega)
  · refine ok_bind ctxZ
      (Qa := fun _ (v : (Ty.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)).denote) =>
        SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ SpkSendReqOK ℓ Pt n v.2)
      (Bc := 0) (Bk := Barm)
      (ok_trivE ctxZ _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨a, _ | ⟨st, _ | ⟨_, _⟩⟩⟩
        exact ⟨hp.1.1.2, hp.2⟩)
      (ctxZ.ok_wk1Comp (a := .prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt))
        (spkSendOrChallHaltedC C K Dh encPt encT decT lam q qep')
        (P := fun v => SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ SpkSendReqOK ℓ Pt n v.2)
        (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2)
        (SessOK.conseq hSendZ (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
          (fun _ _ _ hy => hy) le_rfl)
        (fun _ hp => hp.2) (fun _ y _ hy => hpost y hy))
      (by omega)
  · refine ok_caseSum ctxZ _ _ _
      (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl a)))
      (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr b)))
      (Be := 0) (Bbody := Barm)
      (ok_trivE ctxZ _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨dlA | ijCrB, _⟩ <;> exact hp.2)
      ?_ ?_ (by omega)
    · refine ok_bind ctxZ
        (Qa := fun _ (v : (Ty.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))).denote) =>
          SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
        (Bc := 0) (Bk := Barm)
        (ok_trivE ctxZ _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨dlA, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨hp.1.1.1.2, (e0_qenc_dl t hp.2).trans ht⟩)
        (ctxZ.ok_wk1Comp (a := .prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32)))
          (spkDlArmHaltedC C K Dh encPt encT decT lam q)
          (P := fun v => SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
          (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2)
          (SessOK.conseq hDlZ (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
            (fun _ _ _ hy => hy) le_rfl)
          (fun _ hp => hp.2) (fun _ y _ hy => hpost y hy))
        (by omega)
    · refine ok_caseSum ctxZ _ _ _
        (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl a))))
        (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inr b))))
        (Be := 0) (Bbody := Barm)
        (ok_trivE ctxZ _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨ijA | crB, _⟩ <;> exact hp.2)
        ?_ ?_ (by omega)
      · refine ok_bind ctxZ
          (Qa := fun _ (v : (Ty.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
            (.prod .bool (B 32)))).denote) =>
            E0GsFit ℓ Pt e0 N0 v.2.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2.2).length ≤ n)
          (Bc := 0) (Bk := Barm)
          (ok_trivE ctxZ _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨ijA, _ | ⟨_, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩⟩
            exact ⟨hp.1.1.1.1.2.1, (e0_qenc_ij t hp.2).trans ht⟩)
          ?_ (by omega)
        refine ok_bind ctxZ
          (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256
            (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
            E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2.2)
          (Bc := Barm) (Bk := 0)
          (ctxZ.ok_wk1Comp
            (a := .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))))
            (spkIjArmC C K Dh encPt encT decT lam q qep')
            (P := fun v => E0GsFit ℓ Pt e0 N0 v.2.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2.2).length ≤ n)
            (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2.2)
            (SessOK.conseq hIjZ (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
              (fun _ _ _ hy => hy) le_rfl)
            (fun _ hp => hp.2) (fun _ _ _ hy => hy))
          (ok_trivE ctxZ _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨y, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
            exact hpost _ ⟨hp.2.1, hp.2.2, hp.1.1.1.1.1.1.2.2.mono (Nat.le_add_right _ _)⟩)
          (by omega)
      · refine ok_bind ctxZ
          (Qa := fun _ (v : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool).denote) =>
            E0GsFit ℓ Pt e0 N0 v.1)
          (Bc := 0) (Bk := Barm)
          (ok_trivE ctxZ _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨crB, _ | ⟨_, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩⟩
            exact hp.1.1.1.1.2.1)
          ?_ (by omega)
        refine ok_bind ctxZ
          (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
            E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2)
          (Bc := Barm) (Bk := 0)
          (ctxZ.ok_wk1Comp (a := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool)
            (spkCrA ℓ Pt C K Dh encPt encT decT lam q)
            (P := fun v => E0GsFit ℓ Pt e0 N0 v.1)
            (Q := fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2)
            (SessOK.conseq hCrZ (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp)
              (fun _ _ _ hy => hy) le_rfl)
            (fun _ hp => hp.2) (fun _ _ _ hy => hy))
          (ok_trivE ctxZ _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨y, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨st, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
            exact hpost _ ⟨hp.2.1, hp.2.2, hp.1.1.1.1.1.1.2.2.mono (Nat.le_add_right _ _)⟩)
          (by omega)

end SpkStepZeroF

/-! ## §3. Explicit `SessBaseTightRuntimeBounds`, `WCost` Discharger, & Closed `SessAdv1Spec` -/

section RealRuntimeAndClosedSpec




private theorem dynPatchInitOnlyRed_init_queries_eq_local {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (dynPatchInitOnlyRed L R₀).init.queries wq ws = R₀.init.queries wq ws := by
  dsimp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed]
  simp only [Comp.queries, comp_renameM_queries_eq, elimDynComp_queries,
    patchIdsInComp_queries_eq, Nat.zero_add]

private def noIdPairLetE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → Bool
  | _, _, .pair a b => noIdPairLetE a && noIdPairLetE b
  | _, _, .fst a => noIdPairLetE a
  | _, _, .letE a b => (patchIdPairExpr a).isNone && noIdPairLetE a && noIdPairLetE b
  | _, _, _ => true

private theorem instDynExpr_patchIdsInExpr_of_noIdPairLet_local {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ t) (h : noIdPairLetE e = true) :
    instDynExpr L idA idB (patchIdsInExpr e) = e := by
  induction e with
  | pair a b iha ihb =>
      simp only [noIdPairLetE, Bool.and_eq_true] at h
      simp only [patchIdsInExpr, instDynExpr, iha h.1, ihb h.2]
  | fst a iha =>
      simp only [noIdPairLetE] at h
      simp only [patchIdsInExpr, instDynExpr, iha h]
  | letE a b iha ihb =>
      simp only [noIdPairLetE, Bool.and_eq_true] at h
      have h0 : patchIdPairExpr a = none := Option.isNone_iff_eq_none.mp h.1.1
      simp only [patchIdsInExpr, h0, instDynExpr, iha h.1.2, ihb h.2]
  | _ => exact instDynExpr_liftStaticE L idA idB _

private theorem instDynComp_patch_spkInitHaltedC_local {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam)) =
      spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam := by
  dsimp only [spkInitHaltedC, atomicDraw256, liftTy, wk1Expr,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    liftStaticC, liftStaticE, instDynComp, instDynExpr]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
  dsimp only [spkInitGsE2EE, spkInitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE,
    liftExpr, renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    instDynExpr, dynIdKeyE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
  repeat rw [instDynExpr_liftStaticE]
  rfl

/-- Constructor for `SessBaseTightRuntimeBounds` from `SessOK` on `init`, `handle`, `finish`
keeping `.Reach` transparent inside this module. -/
private noncomputable def sessBaseTightRuntimeBounds_of_sessOK_local {ℓ w n q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, q > 0 → (BitCodec.encode t).length ≤ n →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote,
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => ρ.get .zero = x)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R)).init
        (fun _ (v : Unit × R.σ.denote) => Reach x q v.2)
        (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R)).handle
        (fun _ (v : (e2eSessionCodec ℓ Pt).R.denote × R.σ.denote) =>
          (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2)
        (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R)).finish
        (fun _ _ => True)
        (spkSessXF ℓ q n)) :
    SessBaseTightRuntimeBounds n q hLaw hWin R :=
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  let hOpsRs := reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps
  { Reach := Reach
    hio := fun x =>
      { sitesInit := sitesOK_of_compOps _ _ _ hOpsRs.1
        dynInit := (hInit x).dyn (.cons x .nil) rfl ⟨hInFit x, trivial⟩
        sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsRs.2.1
        dynStep := fun k t s hk ht hR =>
          (hStep x k t hk ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
            ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t (by omega) ht, trivial⟩
        sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsRs.2.2
        dynFin := fun k s b hk hR =>
          (hFin x k b hk).dyn (.cons s (.cons b .nil)) ⟨hR, rfl⟩
            ⟨hReachFit x k s hk hR, trivial, trivial⟩ }
    smR := fun x k t s hk ht hR v hv =>
      ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t (by omega) ht, trivial⟩ v hv).1
    fitsInit := fun x => (hInit x).fits (.cons x .nil) rfl ⟨hInFit x, trivial⟩
    fitsStep := fun x k t s hk ht hR =>
      (hStep x k t hk ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t (by omega) ht, trivial⟩
    fitsFin := fun x k s b hk hR =>
      (hFin x k b hk).fits (.cons s (.cons b .nil)) ⟨hR, rfl⟩
        ⟨hReachFit x k s hk hR, trivial, trivial⟩
    reachInit := fun x v hv => (hInit x).post (.cons x .nil) rfl ⟨hInFit x, trivial⟩ v hv
    reachStep := fun x k s hk hR t ht v hv =>
      ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
        ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t (by omega) ht, trivial⟩ v hv).2 }

/-- Real-branch dynamic `#27` reduction (`spkLeakRedRInProgHaltedReal` under `dynPatchInitOnlyRed`),
whose `.σ` is definitionally `spkHaltedStTy ℓ Pt` and which equals `dynSpkLeakRedTier1` whenever
`ℓ < 10 ^ 6`. -/
@[expose] def dynSpkLeakRedReal (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (ReductionDsl.extractPtPrfIface ℓ Pt)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (DynIdBase.dynInTy BV256) .unit .bool .bool :=
  dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
      ℓ q (qepClamp qep q))

theorem dynSpkLeakRedTier1_eq_real {ℓ qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q =
      dynSpkLeakRedReal ℓ Pt C K Dh encPt encT decT lam qep q := by
  dsimp only [dynSpkLeakRedTier1, dynSpkLeakRedReal]
  refine congrArg (dynPatchInitOnlyRed _) ?_
  unfold spkLeakRedHaltedTier1
  simp only [hℓ, ↓reduceIte]

private theorem spkLeakReal_redOps {ℓ qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (idA idB : IdentityKey)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    RedOps (fun o => sessOkOpB o = true)
      (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q)) := by
  have h := v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep q
  dsimp only [ChainLink.v1SpkHaltedTier1] at h
  rw [SessionCostedHalt.mkSpkCostedRedsHalted_spkLeakRed] at h
  unfold spkLeakRedHaltedTier1 at h
  simpa only [hℓ, ↓reduceIte] using h

private theorem qFree_elimDynExpr_eq_instDynExpr_local {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}
    (L : PureOpLift ℓ Pt O) (tbl : OpQTbl O T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true →
      qFree tbl (elimDynExpr L e) = qFree tbl (instDynExpr L idA idB e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h =>
      qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [elimDynExpr, instDynExpr, qFree,
        qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB a h.1,
        qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB b h.2]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [elimDynExpr, instDynExpr, qFree,
        qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB a h.1.1,
        qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB b h.1.2,
        qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB c h.2]
  | _, _, .op (Sum.inl o) a, h => by
      simp only [elimDynExpr, instDynExpr, qFree,
        qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB a h]
  | _, _, .op (Sum.inr (.idKey isB)) a, h => by
      have ih := qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB a h
      dsimp only [elimDynExpr, instDynExpr]
      rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure, ← ih]
      cases isB <;> simp [qFree]
  | _, _, .op (Sum.inr (.lIds66 _)) _, h => nomatch h

private theorem noLIdsE_liftStaticE_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      noLIdsE (liftStaticE e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a
  | _, _, .op _ a => noLIdsE_liftStaticE_local a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b =>
      Bool.and_eq_true_iff.mpr ⟨noLIdsE_liftStaticE_local a, noLIdsE_liftStaticE_local b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c =>
      Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨noLIdsE_liftStaticE_local a, noLIdsE_liftStaticE_local b⟩,
         noLIdsE_liftStaticE_local c⟩

private theorem patchIdsInExpr_ind_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (PE : ∀ {Γ t}, Expr (dynExtOps O) Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : Expr O Γ t), PE (liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (dynIdKeyE false) (dynIdKeyE true))) :
    ∀ {Γ t} (e₀ : Expr O Γ t), PE (patchIdsInExpr e₀)
  | _, _, .pair a b =>
      hPair _ _ (noLIdsE_patchIdsInExpr a) (noLIdsE_patchIdsInExpr b)
        (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds a)
        (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds b)
  | _, _, .fst a =>
      hFst _ (noLIdsE_patchIdsInExpr a)
        (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds a)
  | _, _, .letE a b => by
      dsimp only [patchIdsInExpr]
      cases hp : patchIdPairExpr a with
      | none =>
          exact hLet _ _ (noLIdsE_patchIdsInExpr a) (noLIdsE_patchIdsInExpr b)
            (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds a)
            (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds b)
      | some a' =>
          cases a with
          | pair p restE =>
              cases p with
              | pair k₁ k₂ =>
                  dsimp only [patchIdPairExpr, patchIdPairFst] at hp
                  unfold patchIdPairBound at hp
                  split at hp
                  · cases hp
                    exact hLet _ _
                      (Bool.and_eq_true_iff.mpr ⟨rfl, noLIdsE_liftStaticE_local restE⟩)
                      (noLIdsE_liftStaticE_local b)
                      (hPair _ _ rfl (noLIdsE_liftStaticE_local restE) hIds (hStaticE restE))
                      (hStaticE b)
                  · cases hp
              | _ => cases hp
          | _ => cases hp
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil
  | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ | _, _, .not _ | _, _, .snd _
  | _, _, .inl _ | _, _, .inr _ | _, _, .some _ | _, _, .len _ | _, _, .tconst _ | _, _, .op _ _
  | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _ | _, _, .eqN _ _ | _, _, .and _ _
  | _, _, .cons _ _ | _, _, .take _ _ | _, _, .appendL _ _ _ | _, _, .findB _ _ _
  | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .tget _ _ | _, _, .ite _ _ _
  | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .foldrB _ _ _ _ | _, _, .tset _ _ _ =>
      hStaticE _

private theorem patchIdsInComp_ind_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (PE : ∀ {Γ t}, Expr (dynExtOps O) Γ t → Prop)
    (PC : ∀ {Γ t}, Comp (dynExtOps O) I Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : Expr O Γ t), PE (liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (dynIdKeyE false) (dynIdKeyE true)))
    (hStaticC : ∀ {Γ t} (c : Comp O I Γ t), PC (liftStaticC c))
    (hRet : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t), PE e → PC (.ret e))
    (hBind : ∀ {Γ a b} (c : Comp (dynExtOps O) I Γ a) (k : Comp (dynExtOps O) I (a :: Γ) b),
      PC c → PC k → PC (.bind c k)) :
    ∀ {Γ t} (c₀ : Comp O I Γ t), PC (patchIdsInComp c₀)
  | _, _, .ret e₀ => hRet _ (patchIdsInExpr_ind_local PE hStaticE hPair hFst hLet hIds e₀)
  | _, _, .bind c₁ c₂ =>
      hBind _ _
        (patchIdsInComp_ind_local PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₁)
        (patchIdsInComp_ind_local PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₂)
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .sample _ _
  | _, _, .query _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ =>
      hStaticC _

private theorem wireEval_elimDyn_liftC_patchIdsInComp_local {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ι₀ ι₁ : Type}
    {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
    (I₀ : Iface (atomicSig ℓ Pt) T₀)
    (Emb : TEmbed T₀ T₁)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T₁)
    (hPure : ∀ p : AtomicPureOp,
      qFree tbl ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure
        (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (stbl : SampQTbl (withAtomicSmp I₀) T₁)
    (hbad : ∀ s : (withAtomicSmp I₀).smp.Samp, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (idA idB : IdentityKey) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let hnoC : ∀ {Δ u} (x : Comp _ (withAtomicSmp I₀) Δ u),
        noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl x) = true :=
      fun x => noSamp_liftC_local _ Emb tbl stbl isSamplePt hbad x
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c₀ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I₀) Γ t)
      (ρ : Env Γ),
      wireEval
        (reSampC f (dropSamplePtC
          (liftC (withAtomicSmp I₀) Emb tbl stbl (elimDynComp L (patchIdsInComp c₀))) (hnoC _)))
        (appendEnv ρ (.cons (idA, idB) .nil)) =
      wireEval
        (reSampC f (dropSamplePtC
          (liftC (withAtomicSmp I₀) Emb tbl stbl (instDynComp L idA idB (patchIdsInComp c₀)))
          (hnoC _)))
        ρ := by
  intro L hnoC
  let J_pt := withOpQ (withAtomicSmp I₀) Emb tbl stbl
  let J_rs := reSampI (withBaseSmp J_pt) f
  let lReC : ∀ {Δ u}, Comp _ (withAtomicSmp I₀) Δ u → Comp _ J_rs Δ u :=
    fun c => reSampC f (dropSamplePtC (J := J_pt)
      (liftC (withAtomicSmp I₀) Emb tbl stbl c) (hnoC c))
  have hlReC_ren : ∀ {Δ Θ u} (c : Comp _ (withAtomicSmp I₀) Δ u) (ξ : ∀ ⦃r⦄, Var Δ r → Var Θ r),
      lReC (c.renameM ξ) = (lReC c).renameM ξ := fun c ξ => by
    dsimp only [lReC]
    have h1 := liftC_renameM_eq (withAtomicSmp I₀) Emb tbl stbl c ξ
    generalize hnoC (c.renameM ξ) = p
    revert p; rw [h1]; intro p
    exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ (hnoC c) ξ p)).trans
      (reSampC_renameM_eq f _ ξ)
  have hStaticC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp _ (withAtomicSmp I₀) Γ t) (ρ : Env Γ),
      wireEval (lReC (elimDynComp L (liftStaticC c))) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (instDynComp L idA idB (liftStaticC c))) ρ := by
    intro Γ t c ρ
    rw [elimDynComp_liftStaticC, DynIdBase.instDynComp_liftStaticC, hlReC_ren]
    exact wireEval_renameM _ _ _ _ fun _ v => appendEnv_get_wkBotVar (u := IdsT ℓ Pt) ρ (idA, idB) v
  have hQFreeBase : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t) (ρ : Env Γ),
      noLIdsE e = true → qFree tbl (instDynExpr L idA idB e) = true →
      wireEval (lReC (.ret (elimDynExpr L e))) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (.ret (instDynExpr L idA idB e))) ρ := by
    intro Γ t e ρ hNL hqf
    have hqfe : qFree tbl (elimDynExpr L e) = true := by
      rw [qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB e hNL]; exact hqf
    have hli : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (instDynExpr L idA idB e)) =
        .ret (instDynExpr L idA idB e) :=
      liftE_of_qFree_local (withAtomicSmp I₀) Emb tbl stbl _ hqf
    have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L e)) =
        .ret (elimDynExpr L e) :=
      liftE_of_qFree_local (withAtomicSmp I₀) Emb tbl stbl _ hqfe
    have hce : lReC (.ret (elimDynExpr L e)) = .ret (elimDynExpr L e) := by
      dsimp only [lReC]; generalize hnoC (.ret (elimDynExpr L e)) = p; revert p; rw [hle]; intro; rfl
    have hci : lReC (.ret (instDynExpr L idA idB e)) = .ret (instDynExpr L idA idB e) := by
      dsimp only [lReC]
      generalize hnoC (.ret (instDynExpr L idA idB e)) = p; revert p; rw [hli]; intro; rfl
    rw [hce, hci]
    exact congrArg pure (elimDynExpr_eval L idA idB e ρ)
  let O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  have hBind : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
      (ce₁ : Comp O J_rs (Γ ++ [IdsT ℓ Pt]) a) (ci₁ : Comp O J_rs Γ a)
      (ce₂ : Comp O J_rs (a :: (Γ ++ [IdsT ℓ Pt])) b) (ci₂ : Comp O J_rs (a :: Γ) b)
      (ρ : Env Γ),
      wireEval ce₁ (appendEnv ρ (.cons (idA, idB) .nil)) = wireEval ci₁ ρ →
      (∀ x, wireEval ce₂ (.cons x (appendEnv ρ (.cons (idA, idB) .nil))) =
        wireEval ci₂ (.cons x ρ)) →
      wireEval (.bind ce₁ ce₂) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (.bind ci₁ ci₂) ρ := by
    intro Γ a b ce₁ ci₁ ce₂ ci₂ ρ hw₁ hk
    dsimp only [wireEval]; rw [hw₁]; exact bind_congr hk
  let PE : ∀ {Γ t},
      Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t → Prop :=
    fun e => ∀ ρ,
      wireEval (lReC (.ret (elimDynExpr L e))) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (.ret (instDynExpr L idA idB e))) ρ
  let PC : ∀ {Γ t},
      Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
        (withAtomicSmp I₀) Γ t → Prop :=
    fun c => ∀ ρ,
      wireEval (lReC (elimDynComp L c)) (appendEnv ρ (.cons (idA, idB) .nil)) =
        wireEval (lReC (instDynComp L idA idB c)) ρ
  intro Γ t c₀
  exact patchIdsInComp_ind_local PE PC
    (fun e ρ => hStaticC (.ret e) ρ)
    (fun ae be hNLa hNLb iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.pair ae be)) = true
      · exact hQFreeBase (.pair ae be) ρ (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩) hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.pair ae be)) = false := by
          rw [qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB (.pair ae be)
            (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩)]; exact hqf
        have hli : liftC (withAtomicSmp I₀) Emb tbl stbl
            (.ret (instDynExpr L idA idB (.pair ae be))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB ae))
              (.bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB be)).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [instDynExpr] at hqf
          dsimp only [liftC, instDynExpr, liftE, guardQ]
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L (.pair ae be))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L ae))
              (.bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L be)).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [elimDynExpr] at hqfe
          dsimp only [liftC, elimDynExpr, liftE, guardQ]
          simp only [hqfe, Bool.false_eq_true, ↓reduceIte]
        have hce : lReC (.ret (elimDynExpr L (.pair ae be))) =
            .bind (lReC (.ret (elimDynExpr L ae)))
              (.bind (lReC (.ret (elimDynExpr L be))).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (elimDynExpr L (.pair ae be))) = p; revert p; rw [hle]; intro p
          dsimp only [dropSamplePtC, reSampC, Comp.wk1]
          congr 1; congr 1
          exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ _ _ _)).trans
            (reSampC_renameM_eq f _ _)
        have hci : lReC (.ret (instDynExpr L idA idB (.pair ae be))) =
            .bind (lReC (.ret (instDynExpr L idA idB ae)))
              (.bind (lReC (.ret (instDynExpr L idA idB be))).wk1
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (instDynExpr L idA idB (.pair ae be))) = p; revert p; rw [hli]
          intro p
          dsimp only [dropSamplePtC, reSampC, Comp.wk1]
          congr 1; congr 1
          exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ _ _ _)).trans
            (reSampC_renameM_eq f _ _)
        rw [hce, hci]
        refine hBind _ _ _ _ ρ (iha ρ) fun va => hBind _ _ _ _ (.cons va ρ) ?_ fun _ => rfl
        have hξe : ∀ ⦃r⦄ (vr : Var (_ ++ [IdsT ℓ Pt]) r),
            (Env.cons va (appendEnv ρ (.cons (idA, idB) .nil))).get (.succ vr) =
              (appendEnv ρ (.cons (idA, idB) .nil)).get vr := fun _ _ => rfl
        have hξi : ∀ ⦃r⦄ (vr : Var _ r), (Env.cons va ρ).get (.succ vr) = ρ.get vr :=
          fun _ _ => rfl
        exact (wireEval_renameM _ _ _ _ hξe).trans
          ((ihb ρ).trans (wireEval_renameM _ _ _ _ hξi).symm))
    (fun ea hNLa iha ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.fst ea)) = true
      · exact hQFreeBase (.fst ea) ρ hNLa hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.fst ea)) = false := by
          rw [qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB (.fst ea) hNLa]; exact hqf
        have hli : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (instDynExpr L idA idB (.fst ea))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB ea))
              (.ret (.fst (.var .zero))) := by
          dsimp only [instDynExpr] at hqf
          dsimp only [liftC, instDynExpr, liftE, guardQ]
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L (.fst ea))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L ea))
              (.ret (.fst (.var .zero))) := by
          dsimp only [elimDynExpr] at hqfe
          dsimp only [liftC, elimDynExpr, liftE, guardQ]
          simp only [hqfe, Bool.false_eq_true, ↓reduceIte]
        have hce : lReC (.ret (elimDynExpr L (.fst ea))) =
            .bind (lReC (.ret (elimDynExpr L ea))) (.ret (.fst (.var .zero))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (elimDynExpr L (.fst ea))) = p; revert p; rw [hle]; intro; rfl
        have hci : lReC (.ret (instDynExpr L idA idB (.fst ea))) =
            .bind (lReC (.ret (instDynExpr L idA idB ea))) (.ret (.fst (.var .zero))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (instDynExpr L idA idB (.fst ea))) = p; revert p; rw [hli]; intro; rfl
        rw [hce, hci]
        exact hBind _ _ _ _ ρ (iha ρ) fun _ => rfl)
    (fun ea eb hNLa hNLb iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.letE ea eb)) = true
      · exact hQFreeBase (.letE ea eb) ρ (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩) hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.letE ea eb)) = false := by
          rw [qFree_elimDynExpr_eq_instDynExpr_local L tbl hPure idA idB (.letE ea eb)
            (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩)]; exact hqf
        have hli : liftC (withAtomicSmp I₀) Emb tbl stbl
            (.ret (instDynExpr L idA idB (.letE ea eb))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB ea))
              (liftE (withAtomicSmp I₀) Emb tbl stbl (instDynExpr L idA idB eb)) := by
          dsimp only [instDynExpr] at hqf
          dsimp only [liftC, instDynExpr, liftE, guardQ]
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        have hle : liftC (withAtomicSmp I₀) Emb tbl stbl (.ret (elimDynExpr L (.letE ea eb))) =
            .bind (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L ea))
              (liftE (withAtomicSmp I₀) Emb tbl stbl (elimDynExpr L eb)) := by
          dsimp only [elimDynExpr] at hqfe
          dsimp only [liftC, elimDynExpr, liftE, guardQ]
          simp only [hqfe, Bool.false_eq_true, ↓reduceIte]
        have hce : lReC (.ret (elimDynExpr L (.letE ea eb))) =
            .bind (lReC (.ret (elimDynExpr L ea))) (lReC (.ret (elimDynExpr L eb))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (elimDynExpr L (.letE ea eb))) = p; revert p; rw [hle]; intro; rfl
        have hci : lReC (.ret (instDynExpr L idA idB (.letE ea eb))) =
            .bind (lReC (.ret (instDynExpr L idA idB ea)))
              (lReC (.ret (instDynExpr L idA idB eb))) := by
          dsimp only [lReC]
          generalize hnoC (.ret (instDynExpr L idA idB (.letE ea eb))) = p; revert p; rw [hli]
          intro; rfl
        rw [hce, hci]
        exact hBind _ _ _ _ ρ (iha ρ) fun x => ihb (.cons x ρ))
    (fun {Γ₀} ρ => by
      have hIdsQ : qFree tbl (instDynExpr (Γ := Γ₀) L idA idB
          (.pair (dynIdKeyE false) (dynIdKeyE true))) = true := by
        dsimp only [instDynExpr, dynIdKeyE, qFree]
        rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure,
          L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure]
        rfl
      exact hQFreeBase _ ρ rfl hIdsQ)
    (fun c ρ => hStaticC c ρ)
    (fun _ h => h)
    (fun _ _ ihc ihk ρ => hBind _ _ _ _ ρ (ihc ρ) fun x => ihk (.cons x ρ))
    c₀

private theorem dynPatchInitOnlyRed_init_gsupp_subset_local {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ R₁ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (idA idB : IdentityKey) (x : rIn.denote)
    (hσ : R₁.σ = R₀.σ)
    (hInit₁ : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp R₀.init) = hσ ▸ R₁.init) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f
    let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R_dyn_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀))
    let R_1_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R₁)
    ∀ v ∈ gsupp J_rs A (wireEval R_dyn_rs.init (.cons ((idA, idB), x) .nil)),
      (hσ ▸ v : Unit × R₁.σ.denote) ∈ gsupp J_rs A (wireEval R_1_rs.init (.cons x .nil)) := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩
  rcases R₁ with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ; subst hσ
  dsimp only at hInit₁
  intro L hw0 f J_rs A R_dyn_rs R_1_rs v hv
  have hPure : ∀ p : AtomicPureOp,
      qFree (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true := fun _ => rfl
  have hbad : ∀ s, isSamplePt s = true →
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt) s).isSome = true := by
    rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
  have htr := wireEval_elimDyn_liftC_patchIdsInComp_local (extractPtPrfBaseIface ℓ Pt)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) hPure
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) hbad f
    idA idB init₀ (.cons x .nil)
  rw [hInit₁] at htr
  let hno0 := noSamp_liftC_local (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) isSamplePt hbad
    (elimDynComp L (patchIdsInComp init₀))
  let ce := reSampC f (dropSamplePtC
    (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
      (elimDynComp L (patchIdsInComp init₀))) hno0)
  let ren2₀ : ∀ ⦃u⦄, Var [rIn, IdsT ℓ Pt] u → Var [rIn, IdsT ℓ Pt, .prod (IdsT ℓ Pt) rIn] u :=
    ren2 (Γ := [.prod (IdsT ℓ Pt) rIn])
  have hren2 : ∀ {p}, reSampC f (dropSamplePtC
      (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
        ((elimDynComp L (patchIdsInComp init₀)).renameM ren2₀)) p) =
      ce.renameM ren2₀ := by
    intro p
    have h1 := liftC_renameM_eq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
      (elimDynComp L (patchIdsInComp init₀)) ren2₀
    revert p; rw [h1]; intro p
    exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq
      (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
      _ hno0 ren2₀ p)).trans (reSampC_renameM_eq f _ ren2₀)
  have hDynInitEq : R_dyn_rs.init =
      .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) (ce.renameM ren2₀)) := by
    dsimp only [R_dyn_rs, reSampR, liftSessBaseRed, liftRed, dynPatchInitOnlyRed,
      elimDynInitOnlyRed, mkInitOnlyDynRed, liftC]
    have hf0 : ∀ {p}, reSampC f (dropSamplePtC
        (liftE (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
          (Γ := [DynIdBase.dynInTy rIn]) (.fst .v0)) p) =
        .ret (.fst .v0) := fun {_} => rfl
    have hs1 : ∀ {p}, reSampC f (dropSamplePtC
        (liftE (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
          (Γ := [IdsT ℓ Pt, DynIdBase.dynInTy rIn]) (.snd .v1)) p) =
        .ret (.snd .v1) := fun {_} => rfl
    dsimp only [dropSamplePtC, reSampC]
    rw [hf0, hs1, hren2]
  have hξ2 : ∀ ⦃u⦄ (v : Var [rIn, IdsT ℓ Pt] u),
      (Env.cons x (Env.cons (t := IdsT ℓ Pt) (idA, idB)
        (Env.cons (t := .prod (IdsT ℓ Pt) rIn) ((idA, idB), x) .nil))).get (ren2₀ v) =
        (appendEnv (.cons x .nil) (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro u v; rcases v with _ | ⟨_ | w⟩ <;> first | rfl | exact nomatch w
  have hceWire := (wireEval_renameM ce ren2₀ _ _ hξ2).trans htr
  rw [hDynInitEq] at hv
  obtain ⟨ids, hids, hv1⟩ := mem_gsupp_bind hv
  cases mem_gsupp_pure hids
  obtain ⟨x', hx', hv2⟩ := mem_gsupp_bind hv1
  cases mem_gsupp_pure hx'
  have hv2' : v ∈ gsupp J_rs A
      (wireEval (ce.renameM ren2₀)
        (.cons x (.cons (idA, idB) (.cons ((idA, idB), x) .nil)))) := hv2
  exact hceWire ▸ hv2'

private theorem dynPatchInitOnlyRed_handle_gsupp_subset_local {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ R₁ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hσ : R₁.σ = R₀.σ) (hHdl : hσ ▸ R₁.handle = R₀.handle) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f
    let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R_dyn_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀))
    let R_1_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R₁)
    ∀ (s : R₀.σ.denote) (q_enc : (e2eSessionCodec ℓ Pt).Q.denote) v,
      v ∈ gsupp J_rs A (wireEval R_dyn_rs.handle (.cons s (.cons q_enc .nil))) →
      (hσ ▸ v : (e2eSessionCodec ℓ Pt).R.denote × R₁.σ.denote) ∈
        gsupp J_rs A (wireEval R_1_rs.handle (.cons (hσ ▸ s) (.cons q_enc .nil))) := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩
  rcases R₁ with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ; subst hσ
  dsimp only at hHdl; subst hHdl
  intro _ _ _ _ _ _ _ _ _ _ h
  exact h

private theorem dynPatch_reachInit_aux_local
    {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ R₁ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (Reach₀ : rIn.denote → ℕ → R₀.σ.denote → Prop)
    (idA idB : IdentityKey) (x : rIn.denote)
    (hσ : R₁.σ = R₀.σ)
    (hInit : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp R₀.init) = hσ ▸ R₁.init)
    (hSt : SessBaseTightRuntimeBounds n_red q hLaw hWin R₁)
    (hReach : ∀ x' k s, hSt.Reach x' k (hσ.symm ▸ s) ↔ Reach₀ x' k s) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f
    let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R_dyn_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀))
    ∀ v ∈ gsupp J_rs A (wireEval R_dyn_rs.init (.cons ((idA, idB), x) .nil)),
      Reach₀ x q v.2 := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩
  rcases R₁ with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ; cases hσ
  dsimp only at hInit hReach
  intro hw0 f J_rs A R_dyn_rs v hv
  exact (hReach x q v.2).mp
    (hSt.reachInit x v
      (dynPatchInitOnlyRed_init_gsupp_subset_local hWin ⟨σ₀, init₀, hdl₀, fin₀⟩
        ⟨σ₀, init₁, hdl₁, fin₁⟩ idA idB x rfl hInit v hv))

private theorem dynPatch_reachStep_aux_local
    {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ R₁ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (Reach₀ : rIn.denote → ℕ → R₀.σ.denote → Prop)
    (x : rIn.denote) (k : ℕ) (s : R₀.σ.denote) (hk : k < q) (hR2 : Reach₀ x (k + 1) s)
    (t : (SessG ℓ).Domain) (ht : (BitCodec.encode t).length ≤ n_red)
    (hσ : R₁.σ = R₀.σ) (hHdl : hσ ▸ R₁.handle = R₀.handle)
    (hSt : SessBaseTightRuntimeBounds n_red q hLaw hWin R₁)
    (hReach : ∀ x' k' s', hSt.Reach x' k' (hσ.symm ▸ s') ↔ Reach₀ x' k' s') :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f
    let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R_dyn_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀))
    ∀ v ∈ gsupp J_rs A (wireEval R_dyn_rs.handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      Reach₀ x k v.2 := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩
  rcases R₁ with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ; cases hσ
  dsimp only at hHdl hReach
  intro hw0 f J_rs A R_dyn_rs v hv
  exact (hReach x k v.2).mp
    (hSt.reachStep x k s hk ((hReach x (k + 1) s).mpr hR2) t ht v
      (dynPatchInitOnlyRed_handle_gsupp_subset_local hWin ⟨σ₀, init₀, hdl₀, fin₀⟩
        ⟨σ₀, init₁, hdl₁, fin₁⟩ rfl hHdl s ((e2eSessionCodec ℓ Pt).qenc t) v hv))

private noncomputable def sessBaseTightRuntimeBounds_dynPatch_withReach_local
    {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (Reach₀ : rIn.denote → ℕ → R₀.σ.denote → Prop)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (R_id : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hInit : ∀ idA idB,
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (patchIdsInComp R₀.init) = hσ idA idB ▸ (R_id idA idB).init)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hStatic : ∀ idA idB, SessBaseTightRuntimeBounds n_red q hLaw hWin (R_id idA idB))
    (hReach : ∀ idA idB x k s,
      (hStatic idA idB).Reach x k ((hσ idA idB).symm ▸ s) ↔ Reach₀ x k s) :
    SessBaseTightRuntimeBounds n_red q hLaw hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀) :=
  let raw :=
    sessBaseTightRuntimeBounds_dynPatchInitOnlyRed n_red q hLaw hWin hInFit R₀ hOps₀ R_id
      hσ hInit hHdl hFin hStatic
  { Reach := fun ux k s => raw.Reach ux k s ∧ Reach₀ ux.2 k s
    hio := fun ux =>
      { sitesInit := (raw.hio ux).sitesInit
        dynInit := (raw.hio ux).dynInit
        sitesStep := fun k t s hk ht hR => (raw.hio ux).sitesStep k t s hk ht hR.1
        dynStep := fun k t s hk ht hR => (raw.hio ux).dynStep k t s hk ht hR.1
        sitesFin := fun k s b hk hR => (raw.hio ux).sitesFin k s b hk hR.1
        dynFin := fun k s b hk hR => (raw.hio ux).dynFin k s b hk hR.1 }
    smR := fun ux k t s hk ht hR => raw.smR ux k t s hk ht hR.1
    fitsInit := raw.fitsInit
    fitsStep := fun ux k t s hk ht hR => raw.fitsStep ux k t s hk ht hR.1
    fitsFin := fun ux k s b hk hR => raw.fitsFin ux k s b hk hR.1
    reachInit := fun ux v hv =>
      ⟨raw.reachInit ux v hv,
        dynPatch_reachInit_aux_local hWin hLaw R₀ (R_id ux.1.1 ux.1.2) Reach₀
          ux.1.1 ux.1.2 ux.2 (hσ ux.1.1 ux.1.2) (hInit ux.1.1 ux.1.2)
          (hStatic ux.1.1 ux.1.2) (hReach ux.1.1 ux.1.2) v hv⟩
    reachStep := fun ux k s hk hR t ht v hv =>
      ⟨raw.reachStep ux k s hk hR.1 t ht v hv,
        dynPatch_reachStep_aux_local hWin hLaw R₀ (R_id ux.1.1 ux.1.2) Reach₀
          ux.2 k s hk hR.2 t ht (hσ ux.1.1 ux.1.2) (hHdl ux.1.1 ux.1.2)
          (hStatic ux.1.1 ux.1.2) (hReach ux.1.1 ux.1.2) v hv⟩ }

/-- `SessBaseTightRuntimeBounds` on `dynSpkLeakRedReal`, with `.Reach.2` implying
`SpkLeakReach ℓ Pt w q x₀ k s`. -/
noncomputable def dynSpkLeakRedReal_tightRuntime {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    SessBaseTightRuntimeBounds n_red q hLaw hWin
      (dynSpkLeakRedReal ℓ Pt C K Dh encPt encT decT lam qep q) :=
  let hCapFit := e0_capFit ℓ w hWin.1 hℓ
  let hnW := e0_hnW_of_widthOK hℓ hq32 hWRAM
  let hq39 : q < 2 ^ 39 := by omega
  let hqep39 : min qep (q + 4) < 2 ^ 39 := by omega
  sessBaseTightRuntimeBounds_dynPatch_withReach_local hWin hLaw
    (fun x => e0_bv256_fit ℓ w Pt hWin.1 x)
    (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey
      defaultIdKey lam ℓ q (qepClamp qep q))
    (SpkLeakReach ℓ Pt w q)
    (spkLeakReal_redOps hℓ C K Dh defaultIdKey defaultIdKey encPt encT decT lam)
    (fun idA' idB' => spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam
      ℓ q (qepClamp qep q))
    (fun _ _ => rfl)
    (fun idA' idB' => instDynComp_patch_spkInitHaltedC_local ℓ C K Dh encPt encT decT lam idA' idB')
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun idA' idB' =>
      sessBaseTightRuntimeBounds_of_sessOK_local hLaw hWin
        (fun x => e0_bv256_fit ℓ w Pt hWin.1 x)
        (fun t _ ht => e0_qenc_valFitsW ℓ w Pt hWin.1 hWRAM t ht)
        _ (spkLeakReal_redOps hℓ C K Dh idA' idB' encPt encT decT lam)
        (SpkLeakReach ℓ Pt w q)
        (fun x k _ _ hR => spkLeakReach_valFitsW hCapFit hWin.1 (by omega) x k hR)
        (spkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA' idB')
        (spkLeakStepCert_of_armBudgets ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
          (by omega)
          (spkLeakSendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
            q (min qep (q + 4)) hq39 hqep39)
          (spkLeakDlArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
            (by omega) hℓ hnW)
          (spkLeakIjArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
            hq39 hqep39 hℓ hnW)
          (spkLeakCrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega))
          (fun hq1 => ⟨e0SendB_le_XS ℓ hq1 hℓ, spkLeakDlB_le_XS ℓ hq1 hℓ,
            spkLeakIjB_le_XS ℓ hq1 hℓ, Nat.zero_le _⟩))
        (spkLeakFinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA' idB'))
    (fun _ _ _ _ _ => Iff.rfl)

private theorem dynSpkLeakRedReal_tightRuntime_reach {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {ux : (IdentityKey × IdentityKey) × BitVec 256} {k : ℕ} {s : (spkHaltedStTy ℓ Pt).denote} :
    (dynSpkLeakRedReal_tightRuntime (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPt768 C K Dh encPt encT decT lam hℓ hq32 hWRAM).Reach ux k s →
    SpkLeakReach ℓ Pt w q ux.2 k s :=
  fun h => h.2

/-- Arithmetic budget closure for `#27`:
`(spkSessXI ℓ 0 n_red / 1024) + q * (spkLeakStepZeroFB ℓ n_red / 1024) ≤
  64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1)` for all `ℓ < 10 ^ 6`. -/
theorem spkLeak_wPrimExtra_sum_le_hopBudget {ℓ q qep n_red : ℕ} (hℓ : ℓ < 10 ^ 6) :
    spkSessXI ℓ 0 n_red / 1024 + q * (spkLeakStepZeroFB ℓ n_red / 1024) ≤
      64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) := by
  have hHop : 12800000 * (q + 1) ≤ spkHopBudgetN q qep ℓ := by
    have hmfj : maxForwardJumps = 25000 := rfl
    unfold spkHopBudgetN
    rw [hmfj]
    exact le_min (by omega)
      (by
        have h1 : 12800000 ≤
            64 * (ℓ + 512) + 64 * (Nat.log 2 (q + 1) + 1) +
              64 * (Nat.log 2 qep + 1) + 2 ^ 9 * 25000 := by omega
        calc 12800000 * (q + 1)
            = (q + 1) * 12800000 := Nat.mul_comm _ _
          _ ≤ _ := Nat.mul_le_mul_left (q + 1) h1)
  have hI : spkSessXI ℓ 0 n_red / 1024 ≤ n_red + 400000000 := by
    unfold spkSessXI; omega
  have hS : spkLeakStepZeroFB ℓ n_red / 1024 ≤ n_red + 760000000 := by
    unfold spkLeakStepZeroFB; omega
  have hqS : q * (spkLeakStepZeroFB ℓ n_red / 1024) ≤ q * n_red + 760000000 * q := by
    calc q * (spkLeakStepZeroFB ℓ n_red / 1024)
        ≤ q * (n_red + 760000000) := Nat.mul_le_mul_left q hS
      _ = q * n_red + 760000000 * q := by ring
  have hRHS : 819200000 * (q + 1) + 4 * (q + 1) * (n_red + 1) ≤
      64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) :=
    Nat.add_le_add_right (by omega) _
  have hExp : 4 * (q + 1) * (n_red + 1) = 4 * n_red + 4 * (q * n_red) + 4 * q + 4 := by ring
  omega

private theorem spkCtxZeroF_liftReC_handle_eq_local {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀))).handle =
    (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).liftReC
      R₀.handle := by
  rcases R₀ with ⟨σ, i, h, fn⟩
  rfl

private theorem sessBaseTight_dynPatch_s1ExtraWords_local {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (Reach₀ : rIn.denote → ℕ → R₀.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach₀ x k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s)
    (hQFit : ∀ gq : (SessG ℓ).Domain, (BitCodec.encode gq).length ≤ n_red →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc gq))
    (hRun : SessBaseTightRuntimeBounds n_red q hLaw hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀))
    (hRunReach : ∀ ux k s, hRun.Reach ux k s → Reach₀ ux.2 k s)
    (hRun0 : SessBaseTightRuntimeBounds n_red 0 hLaw hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀))
    {QStep : rIn.denote → ℕ → (SessG ℓ).Domain → Env [R₀.σ, (e2eSessionCodec ℓ Pt).Q] →
      (Ty.prod (e2eSessionCodec ℓ Pt).R R₀.σ).denote → Prop}
    (hStepZ : ∀ x₀ k gq, k < q → (BitCodec.encode gq).length ≤ n_red →
      CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
        (fun ρ => Reach₀ x₀ (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc gq)
        R₀.handle
        (QStep x₀ k gq)
        (spkLeakStepZeroFB ℓ n_red)) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let A : AnsPred (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f) :=
      sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R)
    ∃ wExI wExS : ℕ,
      wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
        (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
        (wireEval R_rs.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
          (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) := by
  intro hw0 f BR A R R_rs
  have hFin : GsuppFiniteAll _ _ :=
    fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w hw0
  let wt := fun q' : (wireSpec (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f)).Domain =>
    wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)
  have hXQ := mul_1024_wtStageExtra_le_baseTight_XQ (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin.1 hw0 hbPrimHi
  let K_kit := sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1
  have hWq : ∀ g z, 1024 * wt ⟨g, z⟩ ≤ K_kit.W.q g z := by
    intro g z
    exact (hXQ g z).trans (Nat.le_add_right _ 6)
  have hWqZ : ∀ g z, 1024 * wt ⟨g, z⟩ ≤
      (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).W.q g z := hWq
  refine ⟨spkSessXI ℓ 0 n_red / 1024, spkLeakStepZeroFB ℓ n_red / 1024,
    spkLeak_wPrimExtra_sum_le_hopBudget hℓ, ?_, ?_⟩
  · intro x
    have hInitDyn : dynX A K_kit.W R_rs.init (.cons x .nil) ≤ spkSessXI ℓ 0 n_red :=
      (hRun0.hio x).dynInit
    exact wCost_mono_rem (wCost_of_dynX_wt hFin wt R_rs.init (.cons x .nil))
      ((dynX_wt_le_div hFin (by decide : 0 < 1024) hWq R_rs.init (.cons x .nil)).trans
        (Nat.div_le_div_right hInitDyn))
  · intro ux k gq s hk hgq hR
    have hR' : Reach₀ ux.2 (k + 1) s := hRunReach ux (k + 1) s hR
    have hStepZ' := hStepZ ux.2 k gq hk hgq
    have hρ : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) :=
      ⟨hReachFit ux.2 (k + 1) s (by omega) hR', hQFit gq hgq, trivial⟩
    have hHdlEq : R_rs.handle =
        (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).liftReC
          R₀.handle :=
      spkCtxZeroF_liftReC_handle_eq_local hLaw hWin hPt768 hCapFit R₀
    have hStepDyn : dynX A (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).W
        R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ≤
        spkLeakStepZeroFB ℓ n_red := by
      rw [hHdlEq]
      exact hStepZ'.dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ⟨hR', rfl⟩ hρ
    exact wCost_mono_rem
      (wCost_of_dynX_wt hFin wt R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)))
      ((dynX_wt_le_div hFin (by decide : 0 < 1024) hWqZ R_rs.handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))).trans
        (Nat.div_le_div_right hStepDyn))

/-- **Unconditional `#27` (`dynSpkLeakRedReal`) extra-word (`WCost`) bounds** against
`dynSpkLeakRedReal_tightRuntime` for any `bPrim ≤ spkOpCapTight`. -/
theorem dynSpkLeakRedReal_s1ExtraWords {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let A := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R := dynSpkLeakRedReal ℓ Pt C K Dh encPt encT decT lam qep q
    let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R)
    let hRun := dynSpkLeakRedReal_tightRuntime (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPt768 C K Dh encPt encT decT lam hℓ hq32 hWRAM
    ∃ wExI wExS : ℕ,
      wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
        (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
        (wireEval R_rs.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
          (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) :=
  let hCapFit := e0_capFit ℓ w hWin.1 hℓ
  let hnW := e0_hnW_of_widthOK hℓ hq32 hWRAM
  sessBaseTight_dynPatch_s1ExtraWords_local hWin hLaw hPt768 hCapFit hℓ bPrim hbPrimHi
    (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
      ℓ q (qepClamp qep q))
    (SpkLeakReach ℓ Pt w q)
    (fun x k _ _ hR => spkLeakReach_valFitsW hCapFit hWin.1 (by omega) x k hR)
    (fun gq hgq => e0_qenc_valFitsW ℓ w Pt hWin.1 hWRAM gq hgq)
    (dynSpkLeakRedReal_tightRuntime (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPt768 C K Dh encPt encT decT lam hℓ hq32 hWRAM)
    (fun _ _ _ h => dynSpkLeakRedReal_tightRuntime_reach hWin hLaw hPt768 C K Dh encPt encT
      decT lam hℓ hq32 hWRAM h)
    (sessBaseTightRuntimeBounds_dynPatchInitOnlyRed n_red 0 hLaw hWin
      (fun x => e0_bv256_fit ℓ w Pt hWin.1 x)
      (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam
        ℓ q (qepClamp qep q))
      (spkLeakReal_redOps hℓ C K Dh defaultIdKey defaultIdKey encPt encT decT lam)
      (fun idA' idB' => spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam
        ℓ q (qepClamp qep q))
      (fun _ _ => rfl)
      (fun idA' idB' => instDynComp_patch_spkInitHaltedC_local ℓ C K Dh encPt encT decT lam idA' idB')
      (fun _ _ => rfl)
      (fun _ _ => rfl)
      (fun idA' idB' =>
        sessBaseTightRuntimeBounds_of_sessOK_local hLaw hWin
          (fun x => e0_bv256_fit ℓ w Pt hWin.1 x)
          (fun _ h0 => absurd h0 (Nat.lt_irrefl 0))
          _ (spkLeakReal_redOps hℓ C K Dh idA' idB' encPt encT decT lam)
          (SpkLeakReach ℓ Pt w 0)
          (fun x k _ _ hR0 => spkLeakReach_valFitsW hCapFit hWin.1 (by decide) x k hR0)
          (spkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA' idB')
          (fun _ _ _ hk => absurd hk (Nat.not_lt_zero _))
          (fun _ _ _ _ =>
            ok_trivE (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) _ rfl
              fun _ _ _ => trivial)))
    (fun x₀ k gq hk hgq =>
      spkStep_zeroF_ok (qep := qep) ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        hq32 hℓ hnW x₀ k gq hk hgq)

private theorem transport_baseTight_extra {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    {rIn : Ty (atomicSig ℓ Pt)}
    {R₁ R₂ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool}
    (hEq : R₁ = R₂)
    (hRun₂ : SessBaseTightRuntimeBounds n_red q hLaw hWin R₂)
    (hEx₂ :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
      let A := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
      let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R₂)
      ∃ wExI wExS : ℕ,
        wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
        (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
          (wireEval R_rs.init (.cons x .nil)) wExI) ∧
        (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun₂.Reach x (k + 1) s →
          WCost (fun q' y => A q'.1 q'.2 y)
            (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
            (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS)) :
    ∃ (hRun₁ : SessBaseTightRuntimeBounds n_red q hLaw hWin R₁) (wExI wExS : ℕ),
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
      let A := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
      let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R₁)
      wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
        (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
        (wireEval R_rs.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun₁.Reach x (k + 1) s →
        WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
          (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) := by
  cases hEq
  obtain ⟨wExI, wExS, h1, h2, h3⟩ := hEx₂
  exact ⟨hRun₂, wExI, wExS, h1, h2, h3⟩

/-- **Closed `#27` (`spkLeakRed`) `SessAdv1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynSpkLeakRed_s1Spec_closed_budget {ℓ w n_red qep q : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      ansSess n_red
      ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q).spk.spkLeakRed
      (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtFixed; exact fun p => (hEq p).trans_le hk
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt512 p).trans (by decide)
  have hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim :=
    shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo
  have hStat : SessStaticOK (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0
      n_red qep q).spk.spkLeakRed :=
    (dynSessionRAMRedsTight_s1StaticBounds hPtFixed hWin hℓ hWRAM C K Dh encPt encT decT
      lam).spkLeakRed
  have hReg := (dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) C K Dh encPt encT decT lam w hw0
    n_red qep q).1
  obtain ⟨hSz, hcI, hcS, hcF⟩ :=
    dynSpkLeakRedTier1_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam
      (qep := qep) (q := q)
  let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q)
  have hR₀ : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  have hQI : (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).init.queries
      (fun _ => 1) (fun _ => 0) ≤ 4 := by
    dsimp only [dynSpkLeakRedTier1]
    rw [dynPatchInitOnlyRed_init_queries_eq_local]
    change R₀.init.queries (fun _ => 1) (fun _ => 0) ≤ 4
    rw [hR₀]; dsimp only [spkLeakRedRInProgHaltedReal]
    rw [spkInitHaltedC_queries (lam := lam)]; decide
  have hQS : (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).handle.queries
      (fun _ => 1) (fun _ => 0) ≤ 2 := by
    change R₀.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2
    rw [hR₀]; dsimp only [spkLeakRedRInProgHaltedReal]
    rw [spkStepHaltedC_queries (lam := lam)]; decide
  have hQF0 : (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).finish.queries
      (fun _ => 1) (fun _ => 0) = 0 :=
    congrArg (fun R₁ => (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R₁).finish.queries (fun _ => 1) (fun _ => 0)) hR₀
  obtain ⟨hRun₁, wExI, wExS, hwTot, hwI, hwS⟩ :=
    transport_baseTight_extra hWin hLaw bPrim
      (dynSpkLeakRedTier1_eq_real (Pt := Pt) (qep := qep) (q := q) hℓ C K Dh encPt encT decT lam)
      (dynSpkLeakRedReal_tightRuntime hWin hLaw hPt768 C K Dh encPt encT decT lam hℓ hq32 hWRAM)
      (dynSpkLeakRedReal_s1ExtraWords (n_red := n_red) (qep := qep) (q := q)
        hWin hLaw hPt768 hℓ hq32 hWRAM C K Dh encPt encT decT lam bPrim hbPrimHi)
  obtain ⟨hQOut, hPh⟩ := sessBaseTight_s1Phases_budget hLaw hPtFixed hWin hℓ hAnsSess hWRAM primImpl
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n_red Pt hWin.2)
    (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (dynSpkLeakRedTier1_redOps_spqrSplit C K Dh encPt encT decT lam qep q)
    hSz hcI hcS hcF hRun₁
    (dynSpkLeakRedTier1_wOpSamp_le C K Dh encPt encT decT lam qep q)
    hQI hQS hQF0
    (dynSpkLeakRedTier1_gameQueries_le C K Dh encPt encT decT lam qep q)
    bPrim hbPrimNE hbPrimHi hwTot hwI hwS
  exact ⟨hReg.1, hReg.2, hStat.1, hStat.2, hQOut, hPh⟩

/-- **Closed `#27` (`spkLeakRed`) `SessAdv1Spec` at arbitrary `nAns_sess ≥ sessionGameAnsBound ℓ qep 0`**
on `dynSessionRAMRedsTight` at any `sessAllPrimCap ℓ pq.1 ≤ bPrim pq ≤ spkOpCapTight ℓ pq.1`
(`0` residual hypotheses). -/
theorem dynSpkLeakRed_s1Spec_closed_at {ℓ w n_red qep q nAns_sess : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      (fun _ => nAns_sess) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q).spk.spkLeakRed
      (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim :=
  dynSpkLeakRed_s1Spec_closed_budget hLaw hPtFixed hWin hℓ
    (fun gq => (sessGameAnsBudget_le_sessionGameAnsBound hℓ gq).trans hnAns)
    hq32 hWRAM primImpl C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi

/-- **Closed `#27` (`spkLeakRed`) `SessAdv1Spec`** on `dynSessionRAMRedsTight` at default
`nAns_sess = sessionGameAnsBound ℓ qep n_red` and any
`sessAllPrimCap ℓ pq.1 ≤ bPrim pq ≤ spkOpCapTight ℓ pq.1` (`0` residual hypotheses). -/
theorem dynSpkLeakRed_s1Spec_closed {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      (fun _ => sessionGameAnsBound ℓ qep n_red) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q).spk.spkLeakRed
      (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim :=
  dynSpkLeakRed_s1Spec_closed_at hLaw hPtFixed hWin hℓ
    (by unfold sessionGameAnsBound; omega)
    hq32 hWRAM primImpl C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi

end RealRuntimeAndClosedSpec

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkLeakExtra
