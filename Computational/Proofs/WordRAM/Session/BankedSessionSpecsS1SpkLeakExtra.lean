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
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms
import Computational.Proofs.WordRAM.Session.SpkLeakSendArm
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
open CryptoGames.SM (boolEq minN leN healedByE orE otherE pGet posEq posEpoch posIdx posSender posTy)
open CryptoVerification.E2E (Bytes spkHopBudgetN)
open CryptoVerification.E2E.Abstract (ptPrfAnsBudget sessGameAnsBudget sessionGameAnsBound)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp B BV256 Comp CostedReduction Env Expr GhostStT Iface Ops Ty Var atomicSessionOps atomicSig e2eSessionCodec extractPtPrfBaseIface recvResultT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eChallContainsE e2eCompContainsE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin e2eInTransitE e2eRecPos e2eRecTy e2eSafeInjE e2eTrivialE recvResultAccE recvResultRejE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 liftCtx liftExpr liftTy renExpr wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1 spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC spkStepHaltedC_queries)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (findRevHonestWiresIdxE sendOrChallArgT spkDlArmHaltedC spkHaltedStTy spkInitHaltedC spkInitHaltedC_queries spkSendOrChallHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemSessionTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (dlPostE2EE dlPreE2EE ijPostE2EE ijPreE2EE spkDlArmC spkIjArmC spkInitAliceE2EE spkInitGsE2EE)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (wtStageExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec sessPhaseTimeStd sessQueryMaxPtPrf)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (comp_renameM_queries_eq dynX_wt_le_div dynX_zeroFS_le exprWork_zero patchIdsInComp_queries_eq wCost_mono_rem wCost_of_dynX_wt)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1 (sessBaseTight_s1Phases_budget sessGameAnsBudget_le_sessionGameAnsBound)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Closed (dynSessionRAMRedsTight_s1StaticBounds mul_1024_wtStageExtra_le_baseTight_XQ)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey dynIdKeyE elimDynComp_queries instDynComp instDynExpr instDynExpr_liftStaticE liftStaticC liftStaticE pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynPatchInitOnlyRed dynSpkLeakRedTier1 elimDynInitOnlyRed mkInitOnlyDynRed patchIdPairBound patchIdPairExpr patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynSpkLeakRedTier1_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSpkLeakRedTier1_gameQueries_le dynSpkLeakRedTier1_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynSessionRAMRedsTight dynSessionRAMRedsTight_regs_bounds dynSpkLeakRedTier1_size_and_costs)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (isSamplePt liftSessBaseRed noSamplePt_sessPt_liftC ptStbl sessBaseIface sessBaseReSampFn sessBaseReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW env_get_zero exprFitsW_of_trivFits exprWork_le_zero_of_noOp fitsW_of_lt64 ok_bind ok_caseOptE ok_caseSum ok_iteE ok_letE ok_monoB ok_noOpE ok_pairE ok_postQ ok_pureE ok_trivE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_receiveSpkAtomicC)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_checkRatchetKeyOnCurve)
open Computational.Proofs.WordRAM.Session.SpkEpoch0CorrArm (eval_liftExpr_pair)
open Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm (e0KemTrFit_of_trackFit e0TrackFit_blob e0TrackFit_post e0_inTransit_mem)
open Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping (fw_e2eAcceptE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm (fw_e2eTrivialA)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (e0IjRefuseCondE e0IjXT exprConstMax exprFitsW_of_shapeOK fw_inTransitScan fw_isSome ok_notE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SendArm (e0SendB e0SendB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_hnW_of_widthOK)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsFit E0RecFit E0RespFit E0TrackFit e0Cap e0Grow e0KemDlB e0_bv256_fit e0_capFit e0_qenc_valFitsW)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Step (e0_qenc_ch e0_qenc_dl e0_qenc_ij e0_qenc_tr)
open Computational.Proofs.WordRAM.Session.SpkLeakDlInjCrArms (fw_spkFindRevHonestWiresIdxE ok_kemOnDeliverPostPolyE spkLeakCrArm_cert spkLeakDlArm_cert spkLeakDlB_le_XS spkLeakIjArm_cert spkLeakIjB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkLeakSendArm (spkLeakSendArm_cert)
open Computational.Proofs.WordRAM.Session.SpkLeakSimReach (SpkLeakReach SpkLeakStFit SpkSendReqOK spkCrA spkCtx spkLeakFinCert spkLeakInitCert spkLeakReach_valFitsW spkLeakStepCert_of_armBudgets)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (reSamp_liftSessBaseRedPt_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds SpkLiftCtx sessBasePtPrfAnsPredTight sessBasePtPrfTightDynKit sessBasePtPrf_gsuppFiniteAll_tight sessBaseTightRuntimeBounds_dynPatchInitOnlyRed smRBits_length_le_spkSessRespCap spkFlatInputTy2048_dynInTy_bv256 spkOpCapTight spkTight_transfer_init)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXF spkSessXI spkSessXS)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkLeakExtra


/-! ## §2. `q`-Free `spkCtxZeroF` Step Bound on `spkStepHaltedC` -/

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

private theorem sl_wk1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctxZ : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P₁ : Env [a] → Prop} {Q₁ : Env [a] → b.denote → Prop}
    {P' : Env (a :: Γ) → Prop} {Q' : Env (a :: Γ) → b.denote → Prop} {B : ℕ}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctxZ.I₀) [a] b)
    (h : CtxOK ctxZ P₁ cm Q₁ B)
    (hP : ∀ ρ', P' ρ' → P₁ (.cons (envHd ρ') .nil))
    (hQ : ∀ ρ' y, P' ρ' → Q₁ (.cons (envHd ρ') .nil) y → Q' ρ' y) :
    CtxOK ctxZ P' (wk1Comp (Γ := Γ) cm) Q' B :=
  ctxZ.ok_wk1Comp cm (P := fun x => P₁ (.cons x .nil)) (Q := fun x y => Q₁ (.cons x .nil) y)
    (SessOK.conseq h (fun ρ hp => by rcases ρ with _ | ⟨_, _ | _⟩; exact hp)
      (fun ρ _ _ hy => by rcases ρ with _ | ⟨_, _ | _⟩; exact hy) le_rfl) hP hQ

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
    {P : Env Γ → Prop} {c : Comp AOps (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : CtxOK (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P c Q B) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P c Q B := by
  let hw0 := pos_of_ramWordWindow hWin
  have hFin : GsuppFiniteAll _ _ :=
    fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w hw0
  exact ⟨h.fits, h.post, fun ρ hp hρ =>
    (dynX_zeroFS_le hFin (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).W _ ρ).trans (h.dyn ρ hp hρ)⟩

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
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, smRRecvE, recvResultRejE, recvResultAccE,
    e2eGsWin, e2eGsSt, e2eGsSetWin, e2eGsMk, e2eGsB, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, e2eCompContainsE, e2eRecPos,
    posEq, posEpoch, pGet, orE, otherE, boolEq, posSender, posIdx, max_le_iff, Nat.zero_le,
    true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem e0RespFit_recv_triv (hw192 : w ≤ 192)
    (x : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote)
    (hvf : ValFitsW w (aEnc ℓ Pt) (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) x) :
    E0RespFit ℓ Pt ((none, x, none) : (smRATy ℓ Pt).denote) :=
  fun t => smRBits_length_le_spkSessRespCap hw192 t (none, x, none) ⟨trivial, hvf, trivial⟩
    (fun _ h => by cases h) (fun _ h => by cases h)

private abbrev slDlPreInT : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))
private abbrev slDlPostInT : Ty ESig := .prod (slDlPreInT ℓ) (.prod posTy (drRecvOutT ℓ))
private abbrev slDlQuadT : Ty ESig :=
  .prod CryptoVerification.E2E.Costed.GhostStT (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))
private abbrev slIjPreInT : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))
private abbrev slIjPostInT : Ty ESig := .prod (slIjPreInT ℓ) (drRecvOutT ℓ)
private abbrev slIjQuadT : Ty ESig :=
  .prod CryptoVerification.E2E.Costed.GhostStT (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))

private theorem ok_dlPreE2EE_zeroF {n q e N : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (slDlPreInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ v => match v with
        | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
        | .inr y => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N) 0 := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1; have hw192 := hWin.2
  dsimp only [dlPreE2EE, liftExpr]
  refine ok_monoB ctxZ (B := 0 + (0 + 0)) (ok_iteE ctxZ _ _ _ (Bb := 0) (Bbody := 0 + 0)
    (ok_noOpE ctxZ _ rfl fun _ _ _ => ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _, trivial⟩)
    (ok_monoB ctxZ (ok_noOpE ctxZ _ (B := 0) rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _,
        e0RespFit_recv_triv ℓ w Pt hw192 _ trivial, hP.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩) (Nat.zero_le _))
    (ok_caseOptE ctxZ _ _ _ (Pn := fun _ => True) (Qa := fun _ (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) => E0RecFit ℓ Pt N r)
      (Be := 0) (Bbody := 0) ?_ ?_ ?_)) (by omega)
  · refine ok_pureE ctxZ _ rfl rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩; obtain ⟨⟨_, _, _, _, _, _, _, _, hTrans, _⟩, hcl⟩ := hP
    have hs := fw_inTransitScan ctxZ hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0)
      (Γ := [slDlPreInT ℓ]) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (.cons (g, p, c) ρ0)
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      (fun r hr => (hTrans r hr).2.2.2) hcl
    refine ⟨hs.1, (exprWork_zero _ _).le, ?_⟩
    split; trivial
    · rename_i r hr
      exact hTrans r (e0_inTransit_mem q (Γ := [slDlPreInT ℓ]) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (.cons (g, p, c) ρ0) r hr)
  · exact ok_noOpE ctxZ _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _,
        e0RespFit_recv_triv ℓ w Pt hw192 _ trivial, hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · exact ok_noOpE ctxZ _ rfl fun ρ' hP _ => by
      rcases ρ' with _ | ⟨r, _ | ⟨⟨g, p, c⟩, _⟩⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _, by cases p; exact hP.1.1.1; exact hP.1.1.2.1, hP.2.1, hP.2.2.1⟩

private theorem ok_dlPostE2EE_zeroF {q e N : ℕ} (hq : q < 2 ^ 40) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (slDlPostInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1.1 ∧ (envHd ρ).2.1.2.1 ≤ N ∧ (envHd ρ).2.1.2.2 ≤ N ∧
        ∀ v, (envHd ρ).2.2 = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (.ret (LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
      (fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2) 0 := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1; have hw192 := hWin.2
  have hEq : LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) =
      .caseOpt (LE (.snd (.snd .v0) : Expr EOps [slDlPostInT ℓ] _))
        (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE)) (.fst (.fst .v0)) : Expr EOps [slDlPostInT ℓ] _))
        (.pair
          (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
            (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.ite (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1))) .none (.some (.snd (.snd (.snd .v0)))))))
            : Expr EOps [slDlQuadT ℓ, slDlPostInT ℓ] _))
          (LE (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) (.fst (.snd .v1)) : Expr EOps [slDlQuadT ℓ, slDlPostInT ℓ] _))) := rfl
  rw [hEq]
  refine ok_monoB ctxZ (B := 0 + 0) (ok_caseOptE ctxZ _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (slDlQuadT ℓ)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32) (Be := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl
  · refine ok_trivE ctxZ _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨u, ρ0⟩
    simp only [liftExpr, Expr.v0, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, env_get_zero]
    cases ho : u.2.2 with | none => trivial | some v => exact hP.2.2.2 v ho
  · exact ok_noOpE ctxZ _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨⟨g, p, c⟩, rPos, out⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _,
        e0RespFit_recv_triv ℓ w Pt hw192 _ trivial, hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · refine ok_noOpE ctxZ _ rfl fun ρ' hP hρ' => ?_
    rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩; obtain ⟨⟨hG, hpe, hpi, -⟩, hv⟩ := hP
    have hfr := exprFitsW_of_shapeOK (w := w) (aEnc ℓ Pt)
      (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
        (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.ite (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1))) .none (.some (.snd (.snd (.snd .v0)))))))
        : Expr EOps [slDlQuadT ℓ, slDlPostInT ℓ] _)) rfl (fits_le40 hw64 (by sl_dl_cmax)) (.cons v (.cons u ρ0))
    have hacc := fw_e2eAcceptE ctxZ (Γ := [slDlQuadT ℓ, slDlPostInT ℓ]) q (by omega)
      (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) (.fst (.snd .v1)) (.cons v (.cons u ρ0))
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _)
      (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_dl_cmax)) _)
      (e := e) (e' := e + 1) (N := N) (Nat.le_succ e) hG hv.1 hpe (hpi.trans (Nat.le_add_right _ _))
    exact ⟨⟨hfr, hacc.1⟩,
      fun t => smRBits_length_le_spkSessRespCap hw192 t _ (exprFitsW_val w (aEnc ℓ Pt) _ _ hρ' hfr)
        (fun _ h => by cases h) (fun _ h => by cases h),
      hacc.2.mono le_rfl (Nat.le_add_right N e0Grow)⟩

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
  have hw64 := hWin.1; have hepFit1 : Fits w (e + 1) := fits_le40 hw64 (by omega)
  have hWFit : Fits w (16 * w * (n + 64)) := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [spkDlArmC, atomicDraw256]
  let dlSumL : Ty (atomicSig ℓ Pt) := .prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))
  let dlSumR : Ty (atomicSig ℓ Pt) := .prod GhostStT (liftTy (Pt := Pt) posTy)
  let dlOutT : Ty (atomicSig ℓ Pt) := .prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))
  refine ok_caseSum ctxZ (a := dlSumL) (b := dlSumR) (t := dlOutT) _ _ _
    (Qa := fun _ (x : dlSumL.denote) => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
    (Qb := fun _ (y : dlSumR.denote) => GhostSnapTightW ℓ Pt e y.1 ∧ y.2.2.1 ≤ N ∧ y.2.2.2 ≤ N)
    (Be := 0) (Bbody := 6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) ?_ ?_ ?_ (by omega)
  · exact ok_letE ctxZ (a := liftTy (Pt := Pt) (slDlPreInT ℓ)) (u := .sum dlSumL dlSumR) (.snd .v0) (wk1Expr (LE (dlPreE2EE q)))
      (Qa := fun _ (u : (liftTy (Pt := Pt) (slDlPreInT ℓ)).denote) => E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
      (Ba := 0) (Bb := 0) (B := 0)
      (ok_trivE ctxZ (.snd .v0) rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP)
      (sl_wk1 ctxZ (a := liftTy (Pt := Pt) (slDlPreInT ℓ)) (.ret (LE (dlPreE2EE q)))
        (ok_dlPreE2EE_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq hℓ hnW)
        (fun _ hp => hp.2) (fun _ v _ hy => by rcases v with _ | _ <;> exact hy)) le_rfl
  · exact ok_monoB ctxZ (ok_trivE ctxZ _ (B := 0) rfl fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.2) (Nat.zero_le _)
  · refine ok_bind ctxZ (Qa := fun _ _ => True) (Bc := 6) (Bk := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36)
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam ctx.ok_draw256) ?_ (by omega)
    refine ok_bind ctxZ (Qa := fun _ (out : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) =>
        ∀ v, out = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) (Bk := 0)
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        (ok_receiveSpkAtomicC hLaw hWin hPt768 hCapFit he1 hepFit1 (by omega) hWFit
          (.fst .v2) (.fst .v1) (.snd (.snd (.snd .v2))) .v0 (Bs := 0) (Bg := 0) (Bc := 0) (Brc := 0)
          (ok_trivE ctx _ rfl fun _ _ _ => trivial)
          (ok_trivE ctx _ rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.1.2.1)
          (ok_trivE ctx _ rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hP.1.1.2)
          (ok_trivE ctx _ rfl fun _ _ _ => trivial))) ?_ (by omega)
    refine ok_letE ctxZ (a := liftTy (Pt := Pt) (slDlPostInT ℓ)) (u := dlOutT) _ _
      (Qa := fun _ (u : (liftTy (Pt := Pt) (slDlPostInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1.1 ∧ u.2.1.2.1 ≤ N ∧ u.2.1.2.2 ≤ N ∧
        ∀ v, u.2.2 = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Qu := fun _ (y : dlOutT.denote) => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ok_trivE ctxZ _ rfl fun ρ hP _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hP.1.1.1.1, hP.1.1.2.2.1, hP.1.1.2.2.2, hP.2⟩) ?_ le_rfl
    exact ok_letE ctxZ (a := dlSumL) (u := dlOutT) _ _
      (Qa := fun _ (z : dlSumL.denote) => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
      (Qu := fun _ (y : dlOutT.denote) => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (sl_wk1 ctxZ (a := liftTy (Pt := Pt) (slDlPostInT ℓ)) (.ret (LE (dlPostE2EE q)))
        (ok_dlPostE2EE_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq)
        (fun _ hp => hp.2) (fun _ _ _ hy => hy))
      (ok_trivE ctxZ _ rfl fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩; exact hP.2) le_rfl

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
  have hw64 := hWin.1; dsimp only [spkDlArmHaltedC]
  refine ok_bind ctxZ (Qa := fun _ (j : Option ℕ) => ∀ i, j = some i → i < q)
    (Bc := 0) (Bk := (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) + e0KemDlB) ?_ ?_ (by omega)
  · refine ok_pureE ctxZ _ rfl rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨v, ρ0⟩
    have hf := fw_spkFindRevHonestWiresIdxE ctx (q := q) (n := n) hq hℓ hnW (Bl := 0) (Bq := 0) (Bw := 0)
      (.snd (.snd (.fst .v0))) (.fst (.snd .v0)) (.snd (.snd .v0)) (.cons v ρ0)
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _, e0TrackFit_blob hp.1.2⟩
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _, hp.2⟩
    exact ⟨hf.1, (exprWork_zero _ _).le, hf.2.2⟩
  refine ok_bind ctxZ
    (Qa := fun _ (u : (Ty.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))).denote) =>
      E0GsFit ℓ Pt e N u.2.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2.2).length ≤ n)
    (Bc := 0) (Bk := (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) + e0KemDlB)
    (ok_trivE ctxZ _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1.1.1, hp.1.2⟩) ?_ (by omega)
  refine ok_bind ctxZ
    (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
    (Bc := 6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) (Bk := e0KemDlB)
    (sl_wk1 ctxZ (spkDlArmC C K Dh encPt encT decT lam q)
      (ok_spkDlArmC_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam he1 hN he hq hℓ hnW)
      (fun _ hp => hp.2) (fun _ _ _ hy => hy)) ?_ le_rfl
  exact ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    (ok_postQ (B' := e0KemDlB) ctx
      (ok_pairE ctx _ _
        (ok_trivE ctx _ (B := 0) (Q := fun _ x => E0RespFit ℓ Pt x) rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.1)
        (ok_pairE ctx _ _
          (ok_trivE ctx _ (B := 0) (Q := fun _ (x : (Ty.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
            E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2) rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.2)
          (ok_pairE ctx _ _
            (ok_kemOnDeliverPostPolyE ctx q N hq _ _ _ _ (Bq := 0) (Bj := 0) (Br := 0) (Bt := 0)
              (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial) (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
              (ok_trivE ctx _ (B := 0) rfl fun _ _ _ => trivial)
              (ok_trivE ctx _ (B := 0) rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact e0KemTrFit_of_trackFit hp.1.1.1.1.2))
            (ok_trivE ctx _ (B := 0) (Q := fun _ ws => ∃ tr : (kemSessionTrackT ℓ Pt).denote, E0TrackFit ℓ Pt w N tr ∧ ws = tr.2) rfl
              fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨_, hp.1.1.1.1.2, rfl⟩))))
      (fun _ _ _ ⟨hr, hg, hk, _, htr, hws⟩ => ⟨hr, hg, (e0TrackFit_post htr hk hws).mono (Nat.le_add_right N e0Grow)⟩) (by omega))

private theorem e0IjRefuse_ok_zeroF {n q Δ e N : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) (hN : N < 2 ^ 40) (hΔ : Δ < 2 ^ 40) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (e0IjXT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (e0IjRefuseCondE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) (q := q) (Δ := Δ) (Γ := []))))
      (fun _ _ => True) (97 * n + 2 ^ 21) := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1
  refine ok_monoB ctxZ (B := 0 + (0 + (0 + (97 * n + 2 ^ 21)))) ?_ (by omega)
  refine ok_iteE ctxZ _ _ _ (ok_noOpE ctxZ _ rfl fun _ _ _ => ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _, trivial⟩)
    (ok_noOpE ctxZ _ rfl fun _ _ _ => ⟨trivial, trivial⟩) ?_
  refine ok_iteE ctxZ _ _ _ ?_ (ok_noOpE ctxZ _ rfl fun _ _ _ => ⟨trivial, trivial⟩) ?_
  · refine ok_pureE ctxZ _ rfl rfl fun ρ hp _ => ?_
    obtain ⟨hG, hcl⟩ := hp; rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩; cases ρ0
    have hs := fw_inTransitScan ctxZ hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0)
      (Γ := [e0IjXT ℓ]) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (Env.cons (g, p, c) .nil)
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      (fun r hr => (hG.2.2.2.2.2.2.2.2.1 r hr).2.2.2) hcl
    exact ⟨(fw_isSome _ _ hs).1, (exprWork_zero _ _).le, trivial⟩
  refine ok_iteE ctxZ _ _ _ ?_ (ok_noOpE ctxZ _ rfl fun _ _ _ => ⟨trivial, trivial⟩) ?_
  · refine ok_noOpE ctxZ _ rfl fun ρ hp _ => ⟨?_, trivial⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩; cases ρ0
    have htL := hp.1.2.2.2.2.2.2.1
    simp only [e2eSafeInjE, healedByE, minN, leN, e2eGsTL, e2eGsEpoch, liftExpr, exprFitsW, Expr.v0, Expr.v1, true_and, and_true]
    refine ⟨by split <;> trivial, ?_⟩
    split; trivial
    · rename_i x hx; have hxN : x ≤ N := htL x hx
      exact ⟨fitsW_of_lt64 hw64 (by omega), fitsW_of_lt64 hw64 (Nat.lt_of_le_of_lt (Nat.add_le_add_right hxN Δ) (by omega))⟩
  · exact ok_notE ctxZ _ (Q := fun _ _ => True)
      (ok_monoB ctxZ (ok_checkRatchetKeyOnCurve ctxZ (W_c := n) (Ba := 0) _
        (ok_noOpE ctxZ _ rfl fun ρ hp _ => ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_e0_cmax)) _, by
          rcases ρ with _ | ⟨⟨_, _, _⟩, ρ0⟩; cases ρ0; exact hp.2⟩)) (by omega))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem e0GsFit_setWin_local {e N : ℕ} {g g' : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote}
    (h1 : g'.1 = g.1) (h2 : g'.2.2.2 = g.2.2.2) (h : E0GsFit ℓ Pt e N g) : E0GsFit ℓ Pt e N g' := by
  unfold E0GsFit at h ⊢; rw [h1, h2]; exact h

omit [BitCodec Pt] [SampleableType Pt] in
private theorem setWin_rest_local {Γ : List (Ty ESig)} (s : Expr EOps Γ (e2eGsTy ℓ)) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).1 = ((LE s).eval ρ).1 ∧
    ((LE (e2eGsSetWin s (.bool true))).eval ρ).2.2.2 = ((LE s).eval ρ).2.2.2 := ⟨rfl, rfl⟩

private theorem ok_ijPreE2EE_zeroF {n q e N : ℕ} (hN : N < 2 ^ 40) (hq : q < 2 ^ 40)
    (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (slIjPreInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2).length ≤ n)
      (.ret (LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))))
      (fun _ v => match v with
        | .inl x => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2
        | .inr stP => GhostSnapTightW ℓ Pt e stP) (97 * n + 2 ^ 21) := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1; have hw192 := hWin.2
  have hEq : LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1)) =
      .ite (LE (e0IjRefuseCondE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT) q (2 + 1) []))
        (LE (.inl (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) .none) (.fst .v0)) : Expr EOps [slIjPreInT ℓ] _))
        (LE (.inr (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) : Expr EOps [slIjPreInT ℓ] _)) := rfl
  rw [hEq]
  exact ok_monoB ctxZ (B := (97 * n + 2 ^ 21) + 0) (ok_iteE ctxZ _ _ _ (Bb := 97 * n + 2 ^ 21) (Bbody := 0)
    (e0IjRefuse_ok_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq hℓ hnW hN (by norm_num))
    (ok_noOpE ctxZ _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _,
        e0RespFit_recv_triv ℓ w Pt hw192 _ trivial, hP.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
    (ok_noOpE ctxZ _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨g, p, c⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _, by cases p; exact hP.1.1; exact hP.1.2.1⟩)) (by omega)

private theorem ok_ijPostE2EE_zeroF {q qep e N : ℕ} (hN : N < 2 ^ 40) (he : e ≤ N)
    (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [liftTy (Pt := Pt) (slIjPostInT ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1.1 ∧
        ∀ v, (envHd ρ).2 = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (.ret (LE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)))
      (fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2) 0 := by
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1; have hw192 := hWin.2
  have hEq : LE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep) =
      .caseOpt (LE (.snd .v0 : Expr EOps [slIjPostInT ℓ] _))
        (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE)) (.fst (.fst .v0)) : Expr EOps [slIjPostInT ℓ] _))
        (.ite (LE (.lt (.nat (qep + 1)) (.fst (.snd .v0)) : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _))
          (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE)) (.fst (.fst .v1)) : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _))
          (.ite (LE (e2eTrivialE q (2 + 1) (.fst (.fst .v1)) (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
              : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _))
            (.pair
              (LE (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
                (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.some (.snd (.snd (.snd .v0))))))
                : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _))
              (LE (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
                (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
                : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _)))
            (LE (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT) (.some recvResultRejE))
              (e2eGsSetWin (.fst (.fst .v1)) (.bool true)) : Expr EOps [slIjQuadT ℓ, slIjPostInT ℓ] _)))) := rfl
  rw [hEq]
  refine ok_monoB ctxZ (B := 0 + 0) (ok_caseOptE ctxZ _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (slIjQuadT ℓ)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32) (Be := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl
  · refine ok_trivE ctxZ _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨u, ρ0⟩
    simp only [liftExpr, Expr.v0, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Expr.eval, env_get_zero]
    cases ho : u.2 with | none => trivial | some v => exact hP.2 v ho
  · exact ok_noOpE ctxZ _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨⟨⟨g, p, c⟩, out⟩, _⟩
      exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _,
        e0RespFit_recv_triv ℓ w Pt hw192 _ trivial, hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩
  · refine ok_monoB ctxZ (B := 0 + 0) (ok_iteE ctxZ _ _ _ (Bb := 0) (Bbody := 0)
      (ok_noOpE ctxZ _ rfl fun _ _ _ => ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _, trivial⟩)
      (ok_noOpE ctxZ _ rfl fun ρ' hP _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨⟨g, p, c⟩, out⟩, _⟩⟩
        exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _,
          e0RespFit_recv_triv ℓ w Pt hw192 _ trivial, hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow)⟩)
      (ok_monoB ctxZ (B := 0 + 0) (ok_iteE ctxZ _ _ _ (Bb := 0) (Bbody := 0) ?_ ?_ ?_) le_rfl)) le_rfl
    · refine ok_noOpE ctxZ _ rfl fun ρ' hP _ => ⟨?_, trivial⟩
      rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩
      exact fw_e2eTrivialA (Γ := [slIjQuadT ℓ, slIjPostInT ℓ]) hw64 q (2 + 1) (by omega) (by norm_num)
        (.fst (.fst .v1)) (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
        (.cons v (.cons u ρ0)) trivial (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _)
        (fun t ht => (hP.1.1.2.2.2.2.2.2.1 t ht).trans (Nat.le_of_lt hN))
    · refine ok_noOpE ctxZ _ rfl fun ρ' hP hEnv => ?_
      rcases ρ' with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨u, ρ0⟩⟩
      have hAcc := fw_e2eAcceptE ctxZ (Γ := [slIjQuadT ℓ, slIjPostInT ℓ]) q (by omega)
        (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0)
        (.pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
        (.cons (st', t', i', m') (.cons u ρ0)) trivial trivial trivial
        (exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _) (Nat.le_succ e)
        (hP.1.1.mono le_rfl (by omega)) hP.2.1 (hP.2.2.1.trans (Nat.add_le_add_right he 1)) (hP.2.2.2.trans (Nat.le_add_left _ _))
      exact ⟨⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _, hAcc.1⟩,
        e0RespFit_recv_triv ℓ w Pt hw192 _ ⟨hEnv.1.2.1, hEnv.1.2.2.1, hEnv.1.2.2.2⟩,
        hAcc.2.mono le_rfl (by simp only [e0Grow]; omega)⟩
    · refine ok_noOpE ctxZ _ rfl fun ρ' hP _ => ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40 hw64 (by sl_ij_cmax)) _, ?_⟩
      rcases ρ' with _ | ⟨v, _ | ⟨u, ρ0⟩⟩; rw [eval_liftExpr_pair]
      have hW := setWin_rest_local ℓ Pt C K Dh encPt encT decT lam (Γ := [slIjQuadT ℓ, slIjPostInT ℓ]) (.fst (.fst .v1)) (.cons v (.cons u ρ0))
      exact ⟨e0RespFit_recv_triv ℓ w Pt hw192 _ trivial,
        e0GsFit_setWin_local ℓ Pt hW.1 hW.2 (hP.1.1.mono (Nat.le_succ e) (Nat.le_add_right N e0Grow))⟩

private theorem ok_spkIjArmC_zeroF {n q qep e N : ℕ} (he1 : 1 ≤ e) (hN : N < 2 ^ 40) (he : e ≤ N)
    (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]) =>
        E0GsFit ℓ Pt e N (envHd ρ).2.1 ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2.2.2).length ≤ n)
      (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      ((97 * n + 2 ^ 21) + (6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36))) := by
  let ctx := spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let ctxZ := spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hw64 := hWin.1; have hepFit1 : Fits w (e + 1) := fits_le40 hw64 (by omega)
  have hWFit : Fits w (16 * w * (n + 64)) := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [spkIjArmC, atomicDraw256]
  let ijSumL : Ty (atomicSig ℓ Pt) := .prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))
  let ijOutT : Ty (atomicSig ℓ Pt) := .prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))
  refine ok_caseSum ctxZ (a := ijSumL) (b := GhostStT) (t := ijOutT) _ _ _
    (Qa := fun _ (x : ijSumL.denote) => E0RespFit ℓ Pt x.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) x.2)
    (Qb := fun _ (stP : GhostStT.denote) => GhostSnapTightW ℓ Pt e stP)
    (Be := 97 * n + 2 ^ 21) (Bbody := 6 + (360 * n + 16384 * ℓ + 9 * 2 ^ 36)) ?_ ?_ ?_ (by omega)
  · exact ok_letE ctxZ (a := liftTy (Pt := Pt) (slIjPreInT ℓ)) (u := .sum ijSumL GhostStT) (.snd .v0) (wk1Expr (LE (ijPreE2EE q (2 + 1))))
      (Qa := fun _ (u : (liftTy (Pt := Pt) (slIjPreInT ℓ)).denote) => E0GsFit ℓ Pt e N u.1 ∧ (aEnc ℓ Pt (.bytes 32) u.2.2).length ≤ n)
      (Ba := 0) (Bb := 97 * n + 2 ^ 21) (B := 97 * n + 2 ^ 21)
      (ok_trivE ctxZ (.snd .v0) rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP)
      (sl_wk1 ctxZ (a := liftTy (Pt := Pt) (slIjPreInT ℓ)) (.ret (LE (ijPreE2EE q (2 + 1))))
        (ok_ijPreE2EE_zeroF (q := q) ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hN (by omega) hℓ hnW)
        (fun _ hp => hp.2) (fun _ v _ hy => by rcases v with _ | _ <;> exact hy)) (by omega)
  · exact ok_monoB ctxZ (ok_trivE ctxZ _ (B := 0) rfl fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.2) (Nat.zero_le _)
  · refine ok_bind ctxZ (Qa := fun _ _ => True) (Bc := 6) (Bk := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36)
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam ctx.ok_draw256) ?_ (by omega)
    refine ok_bind ctxZ (Qa := fun _ (out : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) =>
        ∀ v, out = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Bc := 0 + 0 + 0 + 0 + 360 * n + 16384 * ℓ + 9 * 2 ^ 36) (Bk := 0)
      (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        (ok_receiveSpkAtomicC hLaw hWin hPt768 hCapFit he1 hepFit1 (by omega) hWFit
          (.fst .v2) .v1 (.snd (.snd (.snd .v2))) .v0 (Bs := 0) (Bg := 0) (Bc := 0) (Brc := 0)
          (ok_trivE ctx _ rfl fun _ _ _ => trivial)
          (ok_trivE ctx _ rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.1.2)
          (ok_trivE ctx _ rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hP.1.1.2)
          (ok_trivE ctx _ rfl fun _ _ _ => trivial))) ?_ (by omega)
    refine ok_letE ctxZ (a := liftTy (Pt := Pt) (slIjPostInT ℓ)) (u := ijOutT) _ _
      (Qa := fun _ (u : (liftTy (Pt := Pt) (slIjPostInT ℓ)).denote) =>
        E0GsFit ℓ Pt e N u.1.1 ∧ ∀ v, u.2 = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Qu := fun _ (y : ijOutT.denote) => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0)
      (ok_trivE ctxZ _ rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hP.1.1.1.1, hP.2⟩) ?_ le_rfl
    refine ok_letE ctxZ (a := ijSumL) (u := ijOutT) _ _
      (Qa := fun _ (z : ijSumL.denote) => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
      (Qu := fun _ (y : ijOutT.denote) => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2.2)
      (Ba := 0) (Bb := 0) (B := 0) ?_
      (ok_trivE ctxZ _ rfl fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩; exact hP.2) le_rfl
    exact ctxZ.ok_wk1Comp (a := liftTy (Pt := Pt) (slIjPostInT ℓ)) (.ret (LE (ijPostE2EE q (2 + 1) qep)))
      (P := fun u => E0GsFit ℓ Pt e N u.1.1 ∧ ∀ v, u.2 = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
      (Q := fun _ z => E0RespFit ℓ Pt z.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) z.2)
      (SessOK.conseq (ok_ijPostE2EE_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hN he hq hqep)
        (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) (fun _ _ _ hy => hy) le_rfl)
      (fun _ hp => hp.2) (fun _ _ _ hy => hy)

/-- Unified `q`-free `spkCtxZeroF` step budget across all 4 arms of `spkStepHaltedC`. -/
@[expose] def spkLeakStepZeroFB (ℓ n : ℕ) : ℕ := 512 * n + 16384 * ℓ + 11 * 2 ^ 36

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
  let qep' := min qep (q + 4); let Barm := spkLeakStepZeroFB ℓ n
  have hq39 : q < 2 ^ 39 := by omega
  have hqep39 : qep' < 2 ^ 39 := by dsimp only [qep']; omega
  let e0 := (q - (k + 1)) + 1; let N0 := e0Cap (q - (k + 1))
  have he1 : 1 ≤ e0 := Nat.succ_pos _
  have hN : N0 < 2 ^ 40 := by show 8 + 4 * (q - (k + 1)) < 2 ^ 40; omega
  have he : e0 ≤ N0 := by show (q - (k + 1)) + 1 ≤ 8 + 4 * (q - (k + 1)); omega
  have hSendZ := ok_monoB ctxZ (B' := Barm)
    (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (spkLeakSendArm_cert (n := n) ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q qep' hq39 hqep39 e0 N0 he1 hN he))
    (by dsimp only [Barm, spkLeakStepZeroFB]; unfold e0SendB; omega)
  have hDlZ := ok_monoB ctxZ (B' := Barm)
    (ok_spkDlArmHaltedC_zeroF (q := q) ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam he1 hN he (by omega) hℓ hnW)
    (by dsimp only [Barm, spkLeakStepZeroFB]; unfold e0KemDlB; omega)
  have hIjZ := ok_monoB ctxZ (B' := Barm)
    (ok_spkIjArmC_zeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam he1 hN he hq39 hqep39 hℓ hnW)
    (by dsimp only [Barm, spkLeakStepZeroFB]; omega)
  have hCrZ := ok_monoB ctxZ (B' := Barm)
    (ok_zeroF_of_spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (spkLeakCrArm_cert (q := q) ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) e0 N0 he1 hN he)) (Nat.zero_le _)
  have hpost : ∀ (y : (Ty.prod (smRATy ℓ Pt) (spkHaltedStTy ℓ Pt)).denote),
      E0RespFit ℓ Pt y.1 ∧ SpkLeakStFit ℓ Pt w (e0 + 1) (N0 + e0Grow) y.2 →
      (smRBits t y.1).length ≤ spkSessRespCap ℓ ∧ SpkLeakReach ℓ Pt w q x k y.2 := fun y h => by
    have he_eq : e0 + 1 = (q - k) + 1 := by dsimp only [e0]; omega
    have hN_eq : N0 + e0Grow = e0Cap (q - k) := by show 8 + 4 * (q - (k + 1)) + 4 = 8 + 4 * (q - k); omega
    rw [he_eq, hN_eq] at h; exact ⟨h.1 t, by omega, h.2⟩
  dsimp only [spkStepHaltedC]
  refine ok_caseSum ctxZ _ _ _ (Qa := fun _ a => SpkSendReqOK ℓ Pt n a)
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr b)) (Be := 0) (Bbody := Barm)
    (ok_trivE ctxZ _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨qq, _⟩⟩; have hqenc : qq = (e2eSessionCodec ℓ Pt).qenc t := hp.2
      rcases hqq : qq with trA | (chA | restB)
      · rw [hqq] at hqenc; have htr := (e0_qenc_tr t hqenc.symm).trans ht; exact ⟨htr, htr⟩
      · rw [hqq] at hqenc; have hch := e0_qenc_ch t hqenc.symm; exact ⟨hch.1.trans ht, hch.2.trans ht⟩
      · rw [hqq] at hqenc; exact hqenc.symm) ?_ ?_ (by omega)
  · refine ok_bind ctxZ (Qa := fun _ (v : (Ty.prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)).denote) =>
        SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ SpkSendReqOK ℓ Pt n v.2) (Bc := 0) (Bk := Barm)
      (ok_trivE ctxZ _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp.1.1.2, hp.2⟩) ?_ (by omega)
    exact sl_wk1 ctxZ (a := .prod (spkHaltedStTy ℓ Pt) (sendOrChallArgT ℓ Pt)) (spkSendOrChallHaltedC C K Dh encPt encT decT lam q qep')
      hSendZ (fun _ hp => hp.2) (fun _ y _ hy => hpost y hy)
  · refine ok_caseSum ctxZ _ _ _ (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl a)))
      (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr b))) (Be := 0) (Bbody := Barm)
      (ok_trivE ctxZ _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_ | _, _⟩ <;> exact hp.2) ?_ ?_ (by omega)
    · refine ok_bind ctxZ (Qa := fun _ (v : (Ty.prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))).denote) =>
          SpkLeakStFit ℓ Pt w e0 N0 v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n) (Bc := 0) (Bk := Barm)
        (ok_trivE ctxZ _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hp.1.1.1.2, (e0_qenc_dl t hp.2).trans ht⟩) ?_ (by omega)
      exact sl_wk1 ctxZ (a := .prod (spkHaltedStTy ℓ Pt) (.prod .bool (B 32))) (spkDlArmHaltedC C K Dh encPt encT decT lam q)
        hDlZ (fun _ hp => hp.2) (fun _ y _ hy => hpost y hy)
    · refine ok_caseSum ctxZ _ _ _ (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl a))))
        (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inr b)))) (Be := 0) (Bbody := Barm)
        (ok_trivE ctxZ _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_ | _, _⟩ <;> exact hp.2) ?_ ?_ (by omega)
      · refine ok_bind ctxZ (Qa := fun _ (v : (Ty.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))).denote) =>
            E0GsFit ℓ Pt e0 N0 v.2.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2.2).length ≤ n) (Bc := 0) (Bk := Barm)
          (ok_trivE ctxZ _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact ⟨hp.1.1.1.1.2.1, (e0_qenc_ij t hp.2).trans ht⟩) ?_ (by omega)
        refine ok_bind ctxZ (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))).denote) =>
            E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2.2) (Bc := Barm) (Bk := 0) ?_
          (ok_trivE ctxZ _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
            exact hpost _ ⟨hp.2.1, hp.2.2, hp.1.1.1.1.1.1.2.2.mono (Nat.le_add_right _ _)⟩) (by omega)
        exact sl_wk1 ctxZ (a := .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))) (spkIjArmC C K Dh encPt encT decT lam q qep')
          hIjZ (fun _ hp => hp.2) (fun _ _ _ hy => hy)
      · refine ok_bind ctxZ (Qa := fun _ (v : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool).denote) => E0GsFit ℓ Pt e0 N0 v.1)
          (Bc := 0) (Bk := Barm)
          (ok_trivE ctxZ _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp.1.1.1.1.2.1) ?_ (by omega)
        refine ok_bind ctxZ (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
            E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e0 + 1) (N0 + e0Grow) y.2) (Bc := Barm) (Bk := 0) ?_
          (ok_trivE ctxZ _ rfl fun ρ hp _ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
            exact hpost _ ⟨hp.2.1, hp.2.2, hp.1.1.1.1.1.1.2.2.mono (Nat.le_add_right _ _)⟩) (by omega)
        exact sl_wk1 ctxZ (a := .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool) (spkCrA ℓ Pt C K Dh encPt encT decT lam q)
          hCrZ (fun _ hp => hp.2) (fun _ _ _ hy => hy)

end SpkStepZeroF

/-! ## §3. Explicit `SessBaseTightRuntimeBounds`, `WCost` Discharger, & Closed `SessAdv1Spec` -/

section RealRuntimeAndClosedSpec

private theorem dynPatchInitOnlyRed_init_queries_eq_local {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (R₀ : CostedReduction O I G Cd rIn aIn aOut out)
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (dynPatchInitOnlyRed L R₀).init.queries wq ws = R₀.init.queries wq ws := by
  dsimp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed]
  simp only [Comp.queries, comp_renameM_queries_eq, elimDynComp_queries, patchIdsInComp_queries_eq, Nat.zero_add]

private def noIdPairLetE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr O Γ t → Bool
  | _, _, .pair a b => noIdPairLetE a && noIdPairLetE b
  | _, _, .fst a => noIdPairLetE a
  | _, _, .letE a b => (patchIdPairExpr a).isNone && noIdPairLetE a && noIdPairLetE b
  | _, _, _ => true

private theorem instDynExpr_patchIdsInExpr_of_noIdPairLet_local {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t) (h : noIdPairLetE e = true) :
    instDynExpr L idA idB (patchIdsInExpr e) = e := by
  induction e with
  | pair a b iha ihb => simp only [noIdPairLetE, Bool.and_eq_true] at h; simp only [patchIdsInExpr, instDynExpr, iha h.1, ihb h.2]
  | fst a iha => simp only [noIdPairLetE] at h; simp only [patchIdsInExpr, instDynExpr, iha h]
  | letE a b iha ihb =>
      simp only [noIdPairLetE, Bool.and_eq_true] at h
      simp only [patchIdsInExpr, Option.isNone_iff_eq_none.mp h.1.1, instDynExpr, iha h.1.2, ihb h.2]
  | _ => exact instDynExpr_liftStaticE L idA idB _

private theorem instDynComp_patch_spkInitHaltedC_local {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ : ℕ) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp (spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam)) =
      spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam := by
  dsimp only [spkInitHaltedC, atomicDraw256, liftTy, wk1Expr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInComp, patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound,
    liftStaticC, liftStaticE, instDynComp, instDynExpr]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
  dsimp only [spkInitGsE2EE, spkInitAliceE2EE, initFixedSpkBobE, eLet, idKeyPairLitE, idKeyLitE,
    liftExpr, renExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    patchIdsInExpr, patchIdPairExpr, patchIdPairFst, patchIdPairBound, instDynExpr, dynIdKeyE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet_local _ idA idB _ rfl]
  repeat rw [instDynExpr_liftStaticE]
  rfl

private noncomputable def sessBaseTightRuntimeBounds_of_sessOK_local {ℓ w n q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, q > 0 → (BitCodec.encode t).length ≤ n → ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote,
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W (fun ρ => ρ.get .zero = x)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R)).init (fun _ (v : Unit × R.σ.denote) => Reach x q v.2) (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R)).handle (fun _ (v : (e2eSessionCodec ℓ Pt).R.denote × R.σ.denote) => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2) (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q →
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
      SessOK (I := reSampI J f) w (aEnc ℓ Pt) (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R)).finish (fun _ _ => True) (spkSessXF ℓ q n)) :
    SessBaseTightRuntimeBounds n q hLaw hWin R :=
  let hOpsRs := reSamp_liftSessBaseRedPt_redOps_spqrSplit (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)) hOps
  { Reach := Reach
    hio := fun x =>
      { sitesInit := sitesOK_of_compOps _ _ _ hOpsRs.1, dynInit := (hInit x).dyn (.cons x .nil) rfl ⟨hInFit x, trivial⟩
        sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsRs.2.1
        dynStep := fun k t s hk ht hR => (hStep x k t hk ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t (by omega) ht, trivial⟩
        sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsRs.2.2
        dynFin := fun k s b hk hR => (hFin x k b hk).dyn (.cons s (.cons b .nil)) ⟨hR, rfl⟩ ⟨hReachFit x k s hk hR, trivial, trivial⟩ }
    smR := fun x k t s hk ht hR v hv => ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t (by omega) ht, trivial⟩ v hv).1
    fitsInit := fun x => (hInit x).fits (.cons x .nil) rfl ⟨hInFit x, trivial⟩
    fitsStep := fun x k t s hk ht hR => (hStep x k t hk ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t (by omega) ht, trivial⟩
    fitsFin := fun x k s b hk hR => (hFin x k b hk).fits (.cons s (.cons b .nil)) ⟨hR, rfl⟩ ⟨hReachFit x k s hk hR, trivial, trivial⟩
    reachInit := fun x v hv => (hInit x).post (.cons x .nil) rfl ⟨hInFit x, trivial⟩ v hv
    reachStep := fun x k s hk hR t ht v hv => ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t (by omega) ht, trivial⟩ v hv).2 }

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
  refine congrArg (dynPatchInitOnlyRed _) ?_; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]

private theorem spkLeakReal_redOps {ℓ qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (idA idB : IdentityKey)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    RedOps (fun o => sessOkOpB o = true)
      (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q (qepClamp qep q)) := by
  have h := v1SpkHaltedTier1_spkLeakRed_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt) C K idA idB Dh encPt encT decT lam qep q
  dsimp only [ChainLink.v1SpkHaltedTier1] at h; rw [SessionCostedHalt.mkSpkCostedRedsHalted_spkLeakRed] at h
  unfold spkLeakRedHaltedTier1 at h; simpa only [hℓ, ↓reduceIte] using h

private theorem dynPatch_reach_aux_local {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ R₁ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Reach₀ : rIn.denote → ℕ → R₀.σ.denote → Prop) (idA idB : IdentityKey) (x : rIn.denote) (hσ : R₁.σ = R₀.σ)
    (hInit₁ : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (patchIdsInComp R₀.init) = hσ ▸ R₁.init)
    (hHdl₁ : hσ ▸ R₁.handle = R₀.handle) (hStatic : SessBaseTightRuntimeBounds n_red q hLaw hWin R₁)
    (hReach : ∀ x' k s, hStatic.Reach x' k (hσ.symm ▸ s) ↔ Reach₀ x' k s) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f
    let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀))
    (∀ v ∈ gsupp J_rs A (wireEval R_rs.init (.cons ((idA, idB), x) .nil)), Reach₀ x q v.2) ∧
    (∀ k s, k < q → Reach₀ x (k + 1) s → ∀ (t : (SessG ℓ).Domain), (BitCodec.encode t).length ≤ n_red →
      ∀ v ∈ gsupp J_rs A (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), Reach₀ x k v.2) := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩; rcases R₁ with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ; cases hσ; dsimp only at hInit₁ hHdl₁ hReach; subst hHdl₁
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
  refine ⟨fun v hv => (hReach x q v.2).mp ((spkTight_transfer_init n_red q hWin (extractPtPrfBaseIface ℓ Pt)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) (fun _ => rfl)
      (by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl)
      f (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) (sessBasePtPrf_gsuppFiniteAll_tight hLaw w hw0)
      (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W hInFit
      ⟨σ₀, init₀, hdl₁, fin₀⟩ init₁ idA idB x hInit₁
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) init₁)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) _)
      (fun k s => hStatic.Reach x k s) (hStatic.fitsInit x) (hStatic.hio x).dynInit (hStatic.reachInit x)).2.2 v hv),
    fun k s hk hR t ht v hv => (hReach x k v.2).mp (hStatic.reachStep x k s hk ((hReach x (k + 1) s).mpr hR) t ht v hv)⟩

private noncomputable def sessBaseTightRuntimeBounds_dynPatch_withReach_local
    {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Reach₀ : rIn.denote → ℕ → R₀.σ.denote → Prop) (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (R_id : IdentityKey → IdentityKey → CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hInit : ∀ idA idB, instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (patchIdsInComp R₀.init) = hσ idA idB ▸ (R_id idA idB).init)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle) (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hStatic : ∀ idA idB, SessBaseTightRuntimeBounds n_red q hLaw hWin (R_id idA idB))
    (hReach : ∀ idA idB x k s, (hStatic idA idB).Reach x k ((hσ idA idB).symm ▸ s) ↔ Reach₀ x k s) :
    SessBaseTightRuntimeBounds n_red q hLaw hWin (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀) :=
  let raw := sessBaseTightRuntimeBounds_dynPatchInitOnlyRed n_red q hLaw hWin hInFit R₀ hOps₀ R_id hσ hInit hHdl hFin hStatic
  { Reach := fun ux k s => raw.Reach ux k s ∧ Reach₀ ux.2 k s
    hio := fun ux =>
      { sitesInit := (raw.hio ux).sitesInit, dynInit := (raw.hio ux).dynInit
        sitesStep := fun k t s hk ht hR => (raw.hio ux).sitesStep k t s hk ht hR.1, dynStep := fun k t s hk ht hR => (raw.hio ux).dynStep k t s hk ht hR.1
        sitesFin := fun k s b hk hR => (raw.hio ux).sitesFin k s b hk hR.1, dynFin := fun k s b hk hR => (raw.hio ux).dynFin k s b hk hR.1 }
    smR := fun ux k t s hk ht hR => raw.smR ux k t s hk ht hR.1
    fitsInit := raw.fitsInit, fitsStep := fun ux k t s hk ht hR => raw.fitsStep ux k t s hk ht hR.1, fitsFin := fun ux k s b hk hR => raw.fitsFin ux k s b hk hR.1
    reachInit := fun ⟨⟨idA, idB⟩, x⟩ v hv => ⟨raw.reachInit ((idA, idB), x) v hv,
      (dynPatch_reach_aux_local hWin hLaw hInFit R₀ (R_id idA idB) Reach₀ idA idB x (hσ idA idB) (hInit idA idB) (hHdl idA idB) (hStatic idA idB) (hReach idA idB)).1 v hv⟩
    reachStep := fun ⟨⟨idA, idB⟩, x⟩ k s hk hR t ht v hv => ⟨raw.reachStep ((idA, idB), x) k s hk hR.1 t ht v hv,
      (dynPatch_reach_aux_local hWin hLaw hInFit R₀ (R_id idA idB) Reach₀ idA idB x (hσ idA idB) (hInit idA idB) (hHdl idA idB) (hStatic idA idB) (hReach idA idB)).2 k s hk hR.2 t ht v hv⟩ }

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
    (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q))
    (SpkLeakReach ℓ Pt w q)
    (spkLeakReal_redOps hℓ C K Dh defaultIdKey defaultIdKey encPt encT decT lam)
    (fun idA' idB' => spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q (qepClamp qep q))
    (fun _ _ => rfl) (fun idA' idB' => instDynComp_patch_spkInitHaltedC_local ℓ C K Dh encPt encT decT lam idA' idB')
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun idA' idB' =>
      sessBaseTightRuntimeBounds_of_sessOK_local hLaw hWin (fun x => e0_bv256_fit ℓ w Pt hWin.1 x)
        (fun t _ ht => e0_qenc_valFitsW ℓ w Pt hWin.1 hWRAM t ht)
        _ (spkLeakReal_redOps hℓ C K Dh idA' idB' encPt encT decT lam) (SpkLeakReach ℓ Pt w q)
        (fun x k _ _ hR => spkLeakReach_valFitsW hCapFit hWin.1 (by omega) x k hR)
        (spkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA' idB')
        (spkLeakStepCert_of_armBudgets ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega)
          (spkLeakSendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q (min qep (q + 4)) hq39 hqep39)
          (spkLeakDlArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) hℓ hnW)
          (spkLeakIjArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq39 hqep39 hℓ hnW)
          (spkLeakCrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega))
          (fun hq1 => ⟨e0SendB_le_XS ℓ hq1 hℓ, spkLeakDlB_le_XS ℓ hq1 hℓ, spkLeakIjB_le_XS ℓ hq1 hℓ, Nat.zero_le _⟩))
        (spkLeakFinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA' idB'))
    (fun _ _ _ _ _ => Iff.rfl)

/-- Arithmetic budget closure for `#27`:
`(spkSessXI ℓ 0 n_red / 1024) + q * (spkLeakStepZeroFB ℓ n_red / 1024) ≤
  64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1)` for all `ℓ < 10 ^ 6`. -/
theorem spkLeak_wPrimExtra_sum_le_hopBudget {ℓ q qep n_red : ℕ} (hℓ : ℓ < 10 ^ 6) :
    spkSessXI ℓ 0 n_red / 1024 + q * (spkLeakStepZeroFB ℓ n_red / 1024) ≤
      64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) := by
  have hHop : 12800000 * (q + 1) ≤ spkHopBudgetN q qep ℓ := by
    have hmfj : maxForwardJumps = 25000 := rfl
    unfold spkHopBudgetN; rw [hmfj]
    exact le_min (by omega) ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left (q + 1) (by omega)))
  have hI : spkSessXI ℓ 0 n_red / 1024 ≤ n_red + 400000000 := by unfold spkSessXI; omega
  have hS : spkLeakStepZeroFB ℓ n_red / 1024 ≤ n_red + 760000000 := by unfold spkLeakStepZeroFB; omega
  have hqS : q * (spkLeakStepZeroFB ℓ n_red / 1024) ≤ q * n_red + 760000000 * q :=
    (Nat.mul_le_mul_left q hS).trans_eq (by ring)
  have hExp : 4 * (q + 1) * (n_red + 1) = 4 * n_red + 4 * (q * n_red) + 4 * q + 4 := by ring
  omega

private theorem wcost_of_dyn_le {S : ReductionDsl.Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} (hFin : GsuppFiniteAll I A) {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O I}
    {wt : (wireSpec I).Domain → ℕ} (hWq : ∀ g z, 1024 * wt ⟨g, z⟩ ≤ W.q g z) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ρ : Env Γ) {B : ℕ} (hdyn : dynX A W c ρ ≤ B) :
    WCost (fun q' y => A q'.1 q'.2 y) wt (wireEval c ρ) (B / 1024) :=
  wCost_mono_rem (wCost_of_dynX_wt hFin wt c ρ)
    ((dynX_wt_le_div hFin (by decide : 0 < 1024) hWq c ρ).trans (Nat.div_le_div_right hdyn))

private theorem sessBaseTight_dynPatch_s1ExtraWords_local {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26)) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Reach₀ : rIn.denote → ℕ → R₀.σ.denote → Prop) (hReachFit : ∀ x k s, k ≤ q → Reach₀ x k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s)
    (hQFit : ∀ gq : (SessG ℓ).Domain, (BitCodec.encode gq).length ≤ n_red → ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc gq))
    (hRun : SessBaseTightRuntimeBounds n_red q hLaw hWin (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀))
    (hRunReach : ∀ ux k s, hRun.Reach ux k s → Reach₀ ux.2 k s)
    (hRun0 : SessBaseTightRuntimeBounds n_red 0 hLaw hWin (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀))
    {QStep : rIn.denote → ℕ → (SessG ℓ).Domain → Env [R₀.σ, (e2eSessionCodec ℓ Pt).Q] → (Ty.prod (e2eSessionCodec ℓ Pt).R R₀.σ).denote → Prop}
    (hStepZ : ∀ x₀ k gq, k < q → (BitCodec.encode gq).length ≤ n_red →
      CtxOK (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) (fun ρ => Reach₀ x₀ (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc gq) R₀.handle (QStep x₀ k gq) (spkLeakStepZeroFB ℓ n_red)) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let A : AnsPred (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f) := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R)
    ∃ wExI wExS : ℕ, wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)) (wireEval R_rs.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)) (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) := by
  intro hw0 f BR A R R_rs
  have hFin : GsuppFiniteAll _ _ := fun {α} => sessBasePtPrf_gsuppFiniteAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (α := α) hLaw w hw0
  let wt := fun q' : (wireSpec (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f)).Domain => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)
  have hWq : ∀ g z, 1024 * wt ⟨g, z⟩ ≤ (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W.q g z :=
    fun g z => (mul_1024_wtStageExtra_le_baseTight_XQ (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin.1 hw0 hbPrimHi g z).trans (Nat.le_add_right _ 6)
  have hHdlEq : R_rs.handle = (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).liftReC R₀.handle := by rcases R₀ with ⟨_, _, _, _⟩; rfl
  refine ⟨spkSessXI ℓ 0 n_red / 1024, spkLeakStepZeroFB ℓ n_red / 1024, spkLeak_wPrimExtra_sum_le_hopBudget hℓ,
    fun x => wcost_of_dyn_le hFin hWq R_rs.init (.cons x .nil) (hRun0.hio x).dynInit, fun ux k gq s hk hgq hR => ?_⟩
  have hR' := hRunReach ux (k + 1) s hR
  exact wcost_of_dyn_le hFin (W := (spkCtxZeroF ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).W) hWq R_rs.handle
    (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))
    (by rw [hHdlEq]; exact (hStepZ ux.2 k gq hk hgq).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ⟨hR', rfl⟩ ⟨hReachFit ux.2 (k + 1) s (by omega) hR', hQFit gq hgq, trivial⟩)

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
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let A := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R := dynSpkLeakRedReal ℓ Pt C K Dh encPt encT decT lam qep q
    let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R)
    let hRun := dynSpkLeakRedReal_tightRuntime (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPt768 C K Dh encPt encT decT lam hℓ hq32 hWRAM
    ∃ wExI wExS : ℕ,
      wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
        (wireEval R_rs.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
          (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) :=
  let hCapFit := e0_capFit ℓ w hWin.1 hℓ; let hnW := e0_hnW_of_widthOK hℓ hq32 hWRAM
  sessBaseTight_dynPatch_s1ExtraWords_local hWin hLaw hPt768 hCapFit hℓ bPrim hbPrimHi
    (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q))
    (SpkLeakReach ℓ Pt w q) (fun x k _ _ hR => spkLeakReach_valFitsW hCapFit hWin.1 (by omega) x k hR)
    (fun gq hgq => e0_qenc_valFitsW ℓ w Pt hWin.1 hWRAM gq hgq)
    (dynSpkLeakRedReal_tightRuntime (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPt768 C K Dh encPt encT decT lam hℓ hq32 hWRAM)
    (fun _ _ _ h => h.2)
    (sessBaseTightRuntimeBounds_dynPatchInitOnlyRed n_red 0 hLaw hWin (fun x => e0_bv256_fit ℓ w Pt hWin.1 x)
      (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q))
      (spkLeakReal_redOps hℓ C K Dh defaultIdKey defaultIdKey encPt encT decT lam)
      (fun idA' idB' => spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA' idB' lam ℓ q (qepClamp qep q))
      (fun _ _ => rfl) (fun idA' idB' => instDynComp_patch_spkInitHaltedC_local ℓ C K Dh encPt encT decT lam idA' idB') (fun _ _ => rfl) (fun _ _ => rfl)
      (fun idA' idB' => sessBaseTightRuntimeBounds_of_sessOK_local hLaw hWin (fun x => e0_bv256_fit ℓ w Pt hWin.1 x)
        (fun _ h0 => absurd h0 (Nat.lt_irrefl 0)) _ (spkLeakReal_redOps hℓ C K Dh idA' idB' encPt encT decT lam) (SpkLeakReach ℓ Pt w 0)
        (fun x k _ _ hR0 => spkLeakReach_valFitsW hCapFit hWin.1 (by decide) x k hR0)
        (spkLeakInitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA' idB')
        (fun _ _ _ hk => absurd hk (Nat.not_lt_zero _))
        (fun _ _ _ _ => ok_trivE (spkCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) _ rfl fun _ _ _ => trivial)))
    (fun x₀ k gq hk hgq => spkStep_zeroF_ok (qep := qep) ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq32 hℓ hnW x₀ k gq hk hgq)

private theorem transport_baseTight_extra {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) {rIn : Ty (atomicSig ℓ Pt)}
    {R₁ R₂ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool}
    (hEq : R₁ = R₂) (hRun₂ : SessBaseTightRuntimeBounds n_red q hLaw hWin R₂)
    (hEx₂ : let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
      let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin) (extractPtPrfBaseWireBij ℓ Pt)
      let A := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
      let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R₂)
      ∃ wExI wExS : ℕ, wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
        (∀ x, WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)) (wireEval R_rs.init (.cons x .nil)) wExI) ∧
        (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun₂.Reach x (k + 1) s →
          WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)) (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS)) :
    ∃ (hRun₁ : SessBaseTightRuntimeBounds n_red q hLaw hWin R₁) (wExI wExS : ℕ),
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
      let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin) (extractPtPrfBaseWireBij ℓ Pt)
      let A := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
      let R_rs := reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R₁)
      wExI + q * wExS ≤ 64 * spkHopBudgetN q qep ℓ + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)) (wireEval R_rs.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun₁.Reach x (k + 1) s →
        WCost (fun q' y => A q'.1 q'.2 y) (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2)) (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) := by
  cases hEq; obtain ⟨wExI, wExS, h1, h2, h3⟩ := hEx₂; exact ⟨hRun₂, wExI, wExS, h1, h2, h3⟩

/-- **Closed `#27` (`spkLeakRed`) `SessAdv1Spec` at per-query `ansSess`**
dominating `sessGameAnsBudget ℓ qep`. -/
theorem dynSpkLeakRed_s1Spec_closed_budget {ℓ w n_red qep q : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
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
      ansSess n_red ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q).spk.spkLeakRed
      (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by obtain ⟨k, hk, hEq⟩ := hPtFixed; exact fun p => (hEq p).trans_le hk
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt512 p).trans (by decide)
  have hStat := (dynSessionRAMRedsTight_s1StaticBounds hPtFixed hWin hℓ hWRAM C K Dh encPt encT decT lam).spkLeakRed
  have hReg := (dynSessionRAMRedsTight_regs_bounds (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n_red qep q).1
  obtain ⟨hSz, hcI, hcS, hcF⟩ := dynSpkLeakRedTier1_size_and_costs hWin hWRAM hℓ C K Dh encPt encT decT lam (qep := qep) (q := q)
  let R₀ := spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q)
  have hR₀ : R₀ = spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey lam ℓ q (qepClamp qep q) := by
    dsimp only [R₀]; unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  have hQI : (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).init.queries (fun _ => 1) (fun _ => 0) ≤ 4 := by
    dsimp only [dynSpkLeakRedTier1]; rw [dynPatchInitOnlyRed_init_queries_eq_local]
    change R₀.init.queries (fun _ => 1) (fun _ => 0) ≤ 4; rw [hR₀]; dsimp only [spkLeakRedRInProgHaltedReal]; rw [spkInitHaltedC_queries (lam := lam)]; decide
  have hQS : (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q).handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
    change R₀.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2; rw [hR₀]; dsimp only [spkLeakRedRInProgHaltedReal]; rw [spkStepHaltedC_queries (lam := lam)]; decide
  have hQF0 : (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)).finish.queries (fun _ => 1) (fun _ => 0) = 0 :=
    congrArg (fun R₁ => (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R₁).finish.queries (fun _ => 1) (fun _ => 0)) hR₀
  obtain ⟨hRun₁, wExI, wExS, hwTot, hwI, hwS⟩ := transport_baseTight_extra hWin hLaw bPrim
    (dynSpkLeakRedTier1_eq_real (Pt := Pt) (qep := qep) (q := q) hℓ C K Dh encPt encT decT lam)
    (dynSpkLeakRedReal_tightRuntime hWin hLaw hPt768 C K Dh encPt encT decT lam hℓ hq32 hWRAM)
    (dynSpkLeakRedReal_s1ExtraWords (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPt768 hℓ hq32 hWRAM C K Dh encPt encT decT lam bPrim hbPrimHi)
  obtain ⟨hQOut, hPh⟩ := sessBaseTight_s1Phases_budget hLaw hPtFixed hWin hℓ hAnsSess hWRAM primImpl
    (spkFlatInputTy2048_dynInTy_bv256 ℓ w n_red Pt hWin.2) (dynSpkLeakRedTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (dynSpkLeakRedTier1_redOps_spqrSplit C K Dh encPt encT decT lam qep q) hSz hcI hcS hcF hRun₁
    (dynSpkLeakRedTier1_wOpSamp_le C K Dh encPt encT decT lam qep q) hQI hQS hQF0
    (dynSpkLeakRedTier1_gameQueries_le C K Dh encPt encT decT lam qep q) bPrim (shortAnsNonemptyAt_sessAllPrimCap hPt512 bPrim hbPrimLo) hbPrimHi hwTot hwI hwS
  exact ⟨hReg.1, hReg.2, hStat.1, hStat.2, hQOut, hPh⟩

/-- **Closed `#27` (`spkLeakRed`) `SessAdv1Spec` at arbitrary `nAns_sess ≥ sessionGameAnsBound ℓ qep 0`**
on `dynSessionRAMRedsTight` at any `sessAllPrimCap ℓ pq.1 ≤ bPrim pq ≤ spkOpCapTight ℓ pq.1`
(`0` residual hypotheses). -/
theorem dynSpkLeakRed_s1Spec_closed_at {ℓ w n_red qep q nAns_sess : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      (fun _ => nAns_sess) n_red ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q).spk.spkLeakRed
      (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim :=
  dynSpkLeakRed_s1Spec_closed_budget hLaw hPtFixed hWin hℓ
    (fun gq => (sessGameAnsBudget_le_sessionGameAnsBound hℓ gq).trans hnAns)
    hq32 hWRAM primImpl C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi

/-- **Closed `#27` (`spkLeakRed`) `SessAdv1Spec`** on `dynSessionRAMRedsTight` at default
`nAns_sess = sessionGameAnsBound ℓ qep n_red` and any
`sessAllPrimCap ℓ pq.1 ≤ bPrim pq ≤ spkOpCapTight ℓ pq.1` (`0` residual hypotheses). -/
theorem dynSpkLeakRed_s1Spec_closed {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimLo : ∀ pq, sessAllPrimCap ℓ pq.1 ≤ bPrim pq)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      (fun _ => sessionGameAnsBound ℓ qep n_red) n_red ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red) primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q).spk.spkLeakRed
      (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim :=
  dynSpkLeakRed_s1Spec_closed_at hLaw hPtFixed hWin hℓ (by unfold sessionGameAnsBound; omega)
    hq32 hWRAM primImpl C K Dh encPt encT decT lam bPrim hbPrimLo hbPrimHi

end RealRuntimeAndClosedSpec

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1SpkLeakExtra
