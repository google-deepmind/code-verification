/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec and sessAllPrimCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile  -- proof-setup: allow-public-import SessHonestAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported signatures
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedStage34
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4SessCore
import Computational.Proofs.WordRAM.Session.DFChalNatInvStep
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim
import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFSimBridge
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe
import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLePresDF
import Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric
import Computational.Proofs.WordRAM.Session.SimDelivForgeQPred52
import Computational.Proofs.WordRAM.Session.SimStaticSums

/-!
# `#67`-Compatible `nAns_sess` Slack Closer for `#52` (`BankedSessionSpecsS4DelivForgeSlack`)

**Not trusted.** Unconditional slack-parameterized `#52` (`simDeliverForge`) `SessAdv1Spec`
closer at arbitrary `(nAns_sess : ℕ)` satisfying `sessionGameAnsBound ℓ qep 0 ≤ nAns_sess`,
matching `BankedSessionSpecs.SessionRedsPhaseSpecs.simDeliverForge` verbatim.

LEAVES: `#22`, `#67` (`TCH-2` Session `s4` `#52`).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN)
open CryptoVerification.E2E.Abstract (sessGameAnsBudget sessionGameAnsBound sessionWireMin)
open CryptoVerification.E2E.RAM (Fig8DFG PtPrfG SessG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMWidthOK
  RAMWordWindow)
open ReductionDsl (B BV256 BV512 Comp CostedReduction Env Expr GameCodec GhostStT Iface Ops PlainT
  Sig Ty U32 Var atomicSessionOps atomicSig e2eSessionCodec extractPtPrfBaseIface fig8CtT
  fig8SmIfaceDF smQT smRT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DelivForgeSlack

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256 emptyE2EIface
  liftCompEmpty renComp spqrRecvAtomicC spqrSendAtomicC wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted (honestExchangeFailsPolyC
  honestExchangeFailsPolyC_queries_zero issue1275FixEsPolyC swapChunk64StepC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfDrawRcOptC dfDrawRqC
  dfHaltedT dfRecvArgTH dfSendArgTH dfSendStepHaltedC dfStepHaltedC nextKemCandPolyC
  simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC stepKemFailSendPolyC wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost
  (simDeliverForgeFinishHaltedC_queries_zero simDeliverForgeInitHaltedC_queries_zero)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC
  dfRecvHookC_queries)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfStepT
  fwdAnswerC fwdEvalCKSC fwdEvictC fwdHookC fwdOnAcceptC fwdProbeC fwdRecvDispatchC fwdRecvNewC
  fwdRecvSameC fwdResyncC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfSendCorrStateT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  knownSeedBAtomicFastC knownSeedDecryptAtomicFastC parseRecvAtomicC parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simBaseT simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eraseFirstNatC ghostAcceptC
  modifyChainAcceptC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (mkPubAtomicC
  mkPubAtomicC_queries)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampI reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec stageQBufOKWhere)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (ramPhaseHaltsStepAt_mono_post)
open Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 (sessAdv1Spec_congr_R
  sessAllPrimCap_le_sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (isNonChalTag sessChalQDom)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (NoChalInLoops)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec sessAllPrimCap
  sessFig8DFAnsCap sessFig8DFAnsCap_pos sessFig8DFQPred sessPhaseTimeStd sessQueryMaxF8
  sessRefuseCtCap shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4SessCore (OuterSessPhaseTriple
  compQFit_and_of compQFit_liftSessReC_where_of_noChalQueries dynOuterSess_df_phases_closed
  dynOuterSess_sessAdv1Spec_budget_core elimDynComp_queries fits_min_qep_succ idKey_valFitsW_s4
  instDynComp_queries liftSessReC_queries_wSessGame noChalInLoops_elimDynComp
  noChalInLoops_liftSessReC noChalInLoops_renameM noChalLoopsB noChalLoopsB_instDynComp
  noChalLoopsB_of_noQueriesB noChalLoopsB_renameM noChalLoopsB_sound noQueriesB sessChalQDomWhere
  sessChalQDomWhere_of sessChalQPred sessG_outBits_len_le_of_sigma_eq sessGameAnsBudget_le_slack0_s4
  smQenc_valFitsW_of_ramWidthOK_s4 smRTFitsTS_encode_rdec_le_budget
  stageQBufOKWhere_of_sessChalQDomWhere wSessGame wSessPrim)
open Computational.Proofs.WordRAM.Session.DFChalNatInvStep (dfExtra dfExtra_chalNat_init)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynExtOps dynInTy elimDynRed
  instDynComp_liftStaticC instDynRed noLIdsC pureOpLiftSession ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dfStepHaltedCExt dynSimDeliverForge
  dynSimDeliverForge_inst dynSimDeliverForge_redOps)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterSessRed dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim (dynSimDeliverForgeExt_eq_real
  dynSimDeliverForgeRealExt dynSimDeliverForge_outerSessPremises_extra
  dynSimDeliverForge_sessHonestAns dynSimDeliverForge_wOpSamp_le
  elimDynRed_liftSessReC_runtime_transfer elimDynRed_phases_size_cost_le_of_noLIds
  instDynRed_dynSimDeliverForgeRealExt_handle noLIds_dynSimDeliverForgeExt)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (DFChalNatInv)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC liftSessBaseRed
  liftSessBaseRed_totalQueries ptStbl reSampEC sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess liftSessReC liftSessReC_cost_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (outerPrimCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach dfReach_valFitsW
  simDeliverForgeClamped_cost_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLePresDF (dfStepHaltedC_honestSerLe)
open Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF (dfStepHaltedC_compQFit_minQep
  ramWidthOK_mono_qep')
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerSessXF outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  df_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SimDelivForgeQPred52 (dfExtra_chalNat_step
  dfStepHaltedC_qpred)
open Computational.Proofs.WordRAM.Session.SimStaticSums
  (dynSessionRAMRedsTight_simDeliverForge_static_closed)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)

/-! ## §1. `#52` Query-Bound, `NoChalInLoops`, & `WireQDom` Helpers -/

private theorem dfStepHaltedC_queries_le_one {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  let AOps := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  let Γs : List (Ty (atomicSig ℓ Pt)) := [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γc : List (Ty (atomicSig ℓ Pt)) := [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  have hs : (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB qep q (Γ := Γs)
      (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
      (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero))))).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
    simp only [dfSendStepHaltedC, dfDrawRqC, dfDrawRcOptC, stepKemFailSendPolyC,
      nextKemCandPolyC, Comp.queries, honestExchangeFailsPolyC_queries_zero, mkPubAtomicC_queries]
    omega
  have hr : Comp.queries (O := AOps) (I := fig8SmIfaceDF ℓ Pt) (fun _ => 1) (fun _ => 0)
      (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤ 1 :=
    dfRecvHookC_queries (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
  have hc := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_q
    (Γ := Γc) (.fst (.var (.succ (.succ .zero)))) (.var .zero)
  simp only [dfStepHaltedC, wkTop1CompH, Comp.queries, Comp.renameM_queries] at hs hr hc ⊢
  omega

private theorem dynSimDeliverForge_qBounds {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let wP := wSessPrim (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let wG := wSessGame (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    R_re.init.queries (I := J_re) wP (fun _ => 0) +
        q * R_re.handle.queries (I := J_re) wP (fun _ => 0) +
        R_re.finish.queries (I := J_re) wP (fun _ => 0) ≤ ratchetCostBudgetN q (qep + 1) ∧
    R_re.init.queries (I := J_re) wG (fun _ => 0) = 0 ∧
    R_re.handle.queries (I := J_re) wG (fun _ => 0) ≤ 1 ∧
    R_re.finish.queries (I := J_re) wG (fun _ => 0) = 0 := by
  intro SL R_dyn J f J_re R_re wP wG
  let R_ext := dynSimDeliverForgeRealExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q
  have hRdyn_eq : dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q = R_dyn := by
    dsimp only [dynSimDeliverForge, R_dyn, R_ext]; rw [dynSimDeliverForgeExt_eq_real hℓ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change R_re.totalQueries (I := J_re) wP (fun _ => 0) q ≤ _
    rw [show R_re.totalQueries (I := J_re) wP (fun _ => 0) q =
        (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIfaceDF ℓ Pt) R_dyn).totalQueries wP (fun _ => 0) q from
      totalQueries_reSampR (I := J) (f := f) _ wP (fun _ => 0) q,
      liftSessBaseRed_totalQueries, ← hRdyn_eq]
    have hwP : wP = wOpSamp (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
        (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) := by funext g; rcases g with _ | (_ | _) <;> rfl
    rw [hwP]; exact dynSimDeliverForge_wOpSamp_le C K Dh encPt encT decT lam qep q
  · change (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn.init).queries
      (I := J_re) wG (fun _ => 0) = 0
    rw [liftSessReC_queries_wSessGame]; dsimp only [R_dyn, elimDynRed]
    simp only [Comp.queries, Comp.renameM_queries, elimDynComp_queries, Nat.zero_add, Nat.add_zero]
    rw [← instDynComp_queries SL defaultIdKey defaultIdKey]
    change (instDynRed SL defaultIdKey defaultIdKey R_ext).init.queries (fun _ => 1) (fun _ => 0) = 0
    dsimp only [instDynRed, R_ext, dynSimDeliverForgeRealExt]
    rw [instDynComp_liftStaticC SL defaultIdKey defaultIdKey _]
    exact simDeliverForgeInitHaltedC_queries_zero C K Dh encPt encT decT lam (fun _ => 1)
  · change (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn.handle).queries
      (I := J_re) wG (fun _ => 0) ≤ 1
    rw [liftSessReC_queries_wSessGame]; dsimp only [R_dyn, elimDynRed]
    simp only [Comp.queries, Comp.renameM_queries, elimDynComp_queries, Nat.zero_add, Nat.add_zero]
    rw [← instDynComp_queries SL defaultIdKey defaultIdKey]
    change (instDynRed SL defaultIdKey defaultIdKey R_ext).handle.queries (fun _ => 1) (fun _ => 0) ≤ 1
    rw [instDynRed_dynSimDeliverForgeRealExt_handle hℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q]
    exact dfStepHaltedC_queries_le_one C K defaultIdKey defaultIdKey Dh encPt encT decT lam (min qep (q + 4)) q
  · change (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn.finish).queries
      (I := J_re) wG (fun _ => 0) = 0
    rw [liftSessReC_queries_wSessGame]; dsimp only [R_dyn, elimDynRed]
    simp only [Comp.queries, Comp.renameM_queries, elimDynComp_queries, Nat.zero_add]
    rw [← instDynComp_queries SL defaultIdKey defaultIdKey]
    change (instDynRed SL defaultIdKey defaultIdKey R_ext).finish.queries (fun _ => 1) (fun _ => 0) = 0
    dsimp only [instDynRed, R_ext, dynSimDeliverForgeRealExt]
    rw [instDynComp_liftStaticC SL defaultIdKey defaultIdKey _]
    exact simDeliverForgeFinishHaltedC_queries_zero C K Dh encPt encT decT lam (fun _ => 1)

private theorem noQueriesB_renComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noQueriesB (renComp f c) = noQueriesB c := by
  intro Γ₁ Γ₂ t f c; induction c generalizing Γ₂ <;> simp [renComp, noQueriesB, *]

private theorem noChalLoopsB_renComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noChalLoopsB (renComp f c) = noChalLoopsB c := by
  intro Γ₁ Γ₂ t f c; induction c generalizing Γ₂ <;> simp [renComp, noChalLoopsB, noQueriesB, noQueriesB_renComp, *]

private theorem noQueriesB_liftCompEmpty {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ} {t} (c : Comp _ (emptyE2EIface I') Γ t),
      noQueriesB (liftCompEmpty (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I' := I') c) = true := by
  intro Γ t c
  induction c with
  | ret _ => rfl
  | sample s _ => exact s.elim
  | query g _ => exact g.elim
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp [liftCompEmpty, noQueriesB, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp [liftCompEmpty, noQueriesB, ih]

private theorem noChalLoopsB_dfStepHaltedC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    noChalLoopsB (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q) = true := by
  let AOps := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  have hHonEx : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (sE : Expr AOps Γ BV512) (rE : Expr AOps Γ BV256),
      noQueriesB (honestExchangeFailsPolyC (I := fig8SmIfaceDF ℓ Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) sE rE) = true := fun _ _ => by
    simp [honestExchangeFailsPolyC, issue1275FixEsPolyC, swapChunk64StepC, noQueriesB]
  have hStepKem : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (trE : Expr AOps Γ (kemTrackT ℓ Pt))
      (qBE : Expr AOps Γ .bool) (rqE : Expr AOps Γ BV512),
      noChalLoopsB (stepKemFailSendPolyC q (I := fig8SmIfaceDF ℓ Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) trE qBE rqE) = true := fun _ _ _ =>
    noChalLoopsB_of_noQueriesB _ (by simp [stepKemFailSendPolyC, nextKemCandPolyC, noQueriesB, hHonEx])
  have hMkPub : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (inpE : Expr AOps Γ (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32)))))),
      noChalLoopsB (mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmIfaceDF ℓ Pt) inpE) = true := fun _ =>
    noChalLoopsB_of_noQueriesB _ (by simp [mkPubAtomicC, spqrSendAtomicC, wk1Comp, noQueriesB, noQueriesB_renComp, noQueriesB_liftCompEmpty])
  have hSend : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (stE : Expr AOps Γ (dfHaltedT ℓ Pt))
      (qE : Expr AOps Γ .bool) (m0E : Expr AOps Γ PlainT) (chalE : Expr AOps Γ (.opt PlainT))
      (rE : Expr AOps Γ (.opt BV512)),
      noChalLoopsB (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB qep q stE qE m0E chalE rE) = true := fun _ _ _ _ _ => by
    simp [dfSendStepHaltedC, dfDrawRqC, dfDrawRcOptC, noChalLoopsB, hStepKem, hMkPub]
  have hGhost : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (gE : Expr AOps Γ (ghostChainT ℓ Pt))
      (iE : Expr AOps Γ .nat), noChalLoopsB (ghostAcceptC (fig8SmIfaceDF ℓ Pt) gE iE) = true := fun _ _ =>
    noChalLoopsB_of_noQueriesB _ (by simp [ghostAcceptC, eraseFirstNatC, noQueriesB])
  have hOnAcc : ∀ (Lq : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (sE : Expr AOps Γ (simBaseT ℓ Pt))
      (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ ReductionDsl.PK) (qBE : Expr AOps Γ .bool)
      (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool) (tE iE : Expr AOps Γ .nat)
      (mE : Expr AOps Γ PlainT) (pq'E : Expr AOps Γ (B 32)),
      noChalLoopsB (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE
        tE iE mE pq'E) = true := fun _ _ _ _ _ _ _ _ _ _ _ => by
    simp [fwdOnAcceptC, modifyChainAcceptC, noChalLoopsB, hGhost]
  have hEvalCKS : ∀ (Lq T Kc B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (sCE : Expr AOps Γ (simFullT ℓ Pt))
      (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))),
      noChalLoopsB (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E) = true := by
    intro Lq T Kc B_cap Γ sCE qBE wE cE c'E
    exact noChalLoopsB_of_noQueriesB _ (by
      simp [fwdEvalCKSC, knownSeedDecryptAtomicFastC, knownSeedBAtomicFastC, candFinishIterC, chainSeedIterC, noQueriesB])
  have hParse : ∀ (Bc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (qBE : Expr AOps Γ .bool)
      (pqE wE : Expr AOps Γ (B 32)),
      noChalLoopsB (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmIfaceDF ℓ Pt) idA idB Bc qBE pqE wE) = true := by
    intro Bc Γ qBE pqE wE
    exact noChalLoopsB_of_noQueriesB _ (by
      simp [parseRecvAtomicC, parseRecvRawAtomicC, spqrRecvAtomicC, wk1Comp, noQueriesB, noQueriesB_renComp, noQueriesB_liftCompEmpty])
  have hHook : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (stE : Expr AOps Γ (dfStepT ℓ Pt))
      (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
      (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ ReductionDsl.PK) (pq'E : Expr AOps Γ (B 32))
      (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))),
      noChalLoopsB (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E
        pkE pq'E honestCE c'E) = true := fun _ _ _ _ _ _ _ _ _ => by
    simp [fwdHookC, fwdAnswerC, fwdResyncC, fwdProbeC, noChalLoopsB, hOnAcc, hEvalCKS]
  have hNew : noChalLoopsB (fwdRecvNewC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) = true := by
    simp [fwdRecvNewC, fwdEvictC, fwdAnswerC, fwdProbeC, noChalLoopsB, hOnAcc, hHook]
  have hSame : noChalLoopsB (fwdRecvSameC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) = true := by
    simp [fwdRecvSameC, noChalLoopsB, hHook]
  have hRecv : noChalLoopsB (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) = true := by
    simp [dfRecvHookC, fwdRecvDispatchC, noChalLoopsB, noChalLoopsB_renComp, hParse, hNew, hSame]
  have hCorr : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (stE : Expr AOps Γ (dfSendCorrStateT ℓ Pt))
      (qE : Expr AOps Γ .bool),
      noChalLoopsB (dfCorrStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q stE qE) = true := fun _ _ => by simp [dfCorrStepC, noChalLoopsB]
  simp [dfStepHaltedC, simDeliverForgeSendCorrSpec, wkTop1CompH, noChalLoopsB,
    noChalLoopsB_renameM, hSend, hRecv, hCorr]

private theorem dynSimDeliverForge_noChalInLoops {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    NoChalInLoops isNonChalTag R_re.init ∧
    NoChalInLoops isNonChalTag R_re.handle ∧
    NoChalInLoops isNonChalTag R_re.finish := by
  intro SL R_dyn f R_re
  let R_ext := dynSimDeliverForgeRealExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q
  refine ⟨?_, ?_, ?_⟩
  · apply noChalInLoops_liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn.init
    dsimp only [R_dyn, elimDynRed, NoChalInLoops]
    refine ⟨trivial, trivial, noChalInLoops_renameM _ ren2 _
      (noChalInLoops_elimDynComp SL _ R_ext.init (noChalLoopsB_sound _ ?_)), trivial⟩
    rw [← noChalLoopsB_instDynComp SL defaultIdKey defaultIdKey]
    change noChalLoopsB (instDynRed SL defaultIdKey defaultIdKey R_ext).init = true
    dsimp only [instDynRed, R_ext, dynSimDeliverForgeRealExt]
    rw [instDynComp_liftStaticC SL defaultIdKey defaultIdKey _]
    simp [simDeliverForgeInitHaltedC, atomicDraw256, noChalLoopsB]
  · apply noChalInLoops_liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn.handle
    dsimp only [R_dyn, elimDynRed, NoChalInLoops]
    refine ⟨trivial, trivial, trivial, noChalInLoops_renameM _ ren3 _
      (noChalInLoops_elimDynComp SL _ R_ext.handle (noChalLoopsB_sound _ ?_)), trivial⟩
    rw [← noChalLoopsB_instDynComp SL defaultIdKey defaultIdKey]
    change noChalLoopsB (instDynRed SL defaultIdKey defaultIdKey R_ext).handle = true
    rw [instDynRed_dynSimDeliverForgeRealExt_handle hℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q]
    exact noChalLoopsB_dfStepHaltedC C K defaultIdKey defaultIdKey Dh encPt encT decT lam (min qep (q + 4)) q
  · apply noChalInLoops_liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn.finish
    dsimp only [R_dyn, elimDynRed, NoChalInLoops]
    refine ⟨trivial, trivial, trivial, noChalInLoops_renameM _ ren3 _
      (noChalInLoops_elimDynComp SL _ R_ext.finish (noChalLoopsB_sound _ ?_))⟩
    rw [← noChalLoopsB_instDynComp SL defaultIdKey defaultIdKey]
    change noChalLoopsB (instDynRed SL defaultIdKey defaultIdKey R_ext).finish = true
    dsimp only [instDynRed, R_ext, dynSimDeliverForgeRealExt]
    rw [instDynComp_liftStaticC SL defaultIdKey defaultIdKey _]; rfl

private theorem dynSimDeliverForge_lifted_cost_le {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let RL := liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q))
    RL.init.cost ≤ 2 ^ 34 * (q + 2) ∧ RL.handle.cost ≤ 2 ^ 34 * (q + 2) ∧
    RL.finish.cost ≤ 2 ^ 34 * (q + 2) := by
  intro RL
  let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let R_ext := dynSimDeliverForgeRealExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q
  let R_dyn := elimDynRed SL R_ext
  let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
  have hno : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true := by
    have h0 := noLIds_dynSimDeliverForgeExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q
    dsimp only at h0; rwa [dynSimDeliverForgeExt_eq_real hℓ] at h0
  obtain ⟨_, _, _, hcI_dyn, hcS_dyn, hcF_dyn⟩ := elimDynRed_phases_size_cost_le_of_noLIds defaultIdKey defaultIdKey R_ext hno
  change R_dyn.init.cost ≤ (instDynRed SL defaultIdKey defaultIdKey R_ext).init.cost + 25 at hcI_dyn
  change R_dyn.handle.cost ≤ (instDynRed SL defaultIdKey defaultIdKey R_ext).handle.cost + 25 at hcS_dyn
  change R_dyn.finish.cost ≤ (instDynRed SL defaultIdKey defaultIdKey R_ext).finish.cost + 25 at hcF_dyn
  have hStatEq : instDynRed SL defaultIdKey defaultIdKey R_ext =
      (CryptoVerification.E2E.v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).simDeliverForge := by
    dsimp only [SL, R_ext]; rw [← dynSimDeliverForgeExt_eq_real hℓ, dynSimDeliverForge_inst]
  rw [hStatEq] at hcI_dyn hcS_dyn hcF_dyn
  obtain ⟨hcI_st, hcS_st, hcF_st⟩ := simDeliverForgeClamped_cost_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam
  have hI_le : RL.init.cost ≤ 20 * R_dyn.init.cost := by
    change (dropSamplePtC _ _).cost ≤ _; rw [← cost_reSampC f]
    exact liftSessReC_cost_le C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn.init
  have hS_le : RL.handle.cost ≤ 20 * R_dyn.handle.cost := by
    change (dropSamplePtC _ _).cost ≤ _; rw [← cost_reSampC f]
    exact liftSessReC_cost_le C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn.handle
  have hF_le : RL.finish.cost ≤ 20 * R_dyn.finish.cost := by
    change (dropSamplePtC _ _).cost ≤ _; rw [← cost_reSampC f]
    exact liftSessReC_cost_le C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R_dyn.finish
  norm_num at hcI_st hcS_st hcF_st ⊢
  exact ⟨by omega, by omega, by omega⟩

private theorem noLIdsC_phases_congr {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I : Iface (atomicSig ℓ Pt) T} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R₁ R₂ : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out} (hEq : R₁ = R₂)
    (h : noLIdsC R₁.init = true ∧ noLIdsC R₁.handle = true ∧ noLIdsC R₁.finish = true) :
    noLIdsC R₂.init = true ∧ noLIdsC R₂.handle = true ∧ noLIdsC R₂.finish = true := by
  subst hEq; exact h

private theorem reSampR_liftSessBaseRed_df_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool) :
    let R_re := reSampR (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R)
    R_re.init = liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R.init ∧
    R_re.handle = liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R.handle ∧
    R_re.finish = liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 R.finish :=
  ⟨rfl, rfl, rfl⟩

private theorem dynSessionRAMRedsTight_simDeliverForge_indep {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8).simDeliverForge =
    (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).simDeliverForge := by
  dsimp only [dynSessionRAMRedsTight]

private theorem compQFit_dom_of_dfsokLift {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t)
    (ρ : Env Γ)
    (h : compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
        C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ) :
    compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ := h

private theorem gsupp_honestSerLe_of_dfsokLift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ (.prod a (dfHaltedT ℓ Pt))) (ρ : Env Γ)
    (h : ∀ y ∈ gsupp _ A (wireEval (Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
        C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ),
      Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe.HonestSerLeDF y.2) :
    ∀ v ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ),
      Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe.HonestSerLeDF v.2 := h

section SlackCloser

attribute [local irreducible]
  WireQDom
  compileDynOuterSessRed
  dfStepHaltedCExt
  dfSessQueryCodeAll_opCap
  liftSessReC
  Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
  sessSpqrExtCode
  simDeliverForgeInitHaltedC
  dfStepHaltedC
  simDeliverForgeFinishHaltedC
  gsupp
  wireEval
  DFChalNatInv

private theorem dynSimDeliverForge_wireQDomWhere_of_stepQFit {ℓ w n qep q n_out : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qPredOut : (Fig8DFG Pt ℓ).Domain → Prop) (Extra : (dfHaltedT ℓ Pt).denote → Prop)
    (hStepQFit :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
      let Ans : AnsPred (reSampI J f) := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
        (fig8DFAnsCap ℓ q n) fig8CapNat
      ∀ k s t, k < q → DFReach ℓ q (k + 1) s → Extra s → Q_sess ℓ n t →
        compQFit (I := reSampI J f) Ans
          (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) n_out)
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
          (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))
    (hStepQPred :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
      let Ans : AnsPred (reSampI J f) := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
        (fig8DFAnsCap ℓ q n) fig8CapNat
      ∀ k s t, k < q → DFReach ℓ q (k + 1) s → Extra s → Q_sess ℓ n t →
        compQFit (I := reSampI J f) Ans
          (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) qPredOut)
          (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
          (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) :
    let hw0 := pos_of_ramWordWindow hWin
    let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    let R_dyn := elimDynRed SL (dynSimDeliverForgeRealExt C K Dh encPt encT decT lam qep q)
    let J := sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI J f
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
    let Ans : AnsPred J_re := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let Q := sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) n_out qPredOut
    (compQFit (I := J_re) Ans Q R_dyn_re.init (Env.cons ((idA, idB), ()) .nil) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.init (Env.cons ((idA, idB), ()) .nil))) ∧
    (∀ k (s : (dfHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) t,
      k < q → s.2 = (idA, idB) → DFReach ℓ q (k + 1) s.1 → Extra s.1 → Q_sess ℓ n t →
      compQFit (I := J_re) Ans Q R_dyn_re.handle (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.handle (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) ∧
    (∀ (s : (dfHaltedT ℓ Pt).denote × (IdentityKey × IdentityKey)) (b : Bool), s.2 = (idA, idB) →
      compQFit (I := J_re) Ans Q R_dyn_re.finish (Env.cons s (Env.cons (t := .bool) b .nil)) ∧
      WireQDom (I := J_re) Ans Q (wireEval R_dyn_re.finish (Env.cons s (Env.cons (t := .bool) b .nil)))) := by
  intro hw0 SL R_dyn J f J_re R_dyn_re Ans Q
  obtain ⟨hEqI, hEqS, hEqF⟩ := reSampR_liftSessBaseRed_df_eq (hw0 := hw0) R_dyn
  dsimp only [R_dyn_re]; rw [hEqI, hEqS, hEqF]
  let R_ext := dynSimDeliverForgeRealExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q
  have hfin : GsuppFiniteAll J_re Ans := fun {_} oa =>
    df_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ) hLawfulPt
      (fun o => (sessOpAnsCap_le_primCap ℓ o).trans
        (by dsimp only [outerPrimCap]; exact Nat.add_le_add_right (Nat.mul_le_mul_right ℓ (by decide)) _))
      (fig8DFAnsCap ℓ q n) f oa
  have hno := noLIdsC_phases_congr (dynSimDeliverForgeExt_eq_real hℓ C K Dh encPt encT decT lam qep q)
    (noLIds_dynSimDeliverForgeExt C K Dh encPt encT decT lam qep q)
  let qc := dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    (fig8DFAnsCap ℓ q n) fig8CapNat
  obtain ⟨_, _, _, hQ_init, hQ_step, hQ_fin, _, _, _⟩ :=
    elimDynRed_liftSessReC_runtime_transfer hWin C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      hw0 Ans hfin Q (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (reSampEC f (sessBaseExtCodeC w hw0 qc)) idA idB R_ext hno
  refine ⟨?_, ?_, ?_⟩
  · have hStInit : compQFit (I := J_re) Ans Q
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (instDynRed SL idA idB R_ext).init)
        (Env.cons () .nil) := by
      rw [show (instDynRed SL idA idB R_ext).init = simDeliverForgeInitHaltedC C K Dh encPt encT decT lam from
        instDynComp_liftStaticC SL idA idB _]
      exact compQFit_liftSessReC_where_of_noChalQueries (fig8SmDFWireBij ℓ Pt) hw0 qPredOut Ans
        (simDeliverForgeInitHaltedC C K Dh encPt encT decT lam)
        (by unfold simDeliverForgeInitHaltedC; simp [atomicDraw256, QueriesIn]) (Env.cons () .nil)
    exact ⟨hQ_init.2 hStInit, wireQDom_of_compQFit (I := J_re) _ _ (hQ_init.2 hStInit)⟩
  · intro k ⟨s, ids⟩ t hk hids hR hEx ht; subst hids
    have hStStep : compQFit (I := J_re) Ans Q
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (instDynRed SL idA idB R_ext).handle)
        (Env.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) := by
      rw [instDynRed_dynSimDeliverForgeRealExt_handle hℓ C K idA idB Dh encPt encT decT lam qep q]
      exact compQFit_and_of Ans (sessChalQDomWhere_of (fig8SmDFWireBij ℓ Pt) n_out qPredOut) _ _
        (hStepQFit k s t hk hR hEx ht) (hStepQPred k s t hk hR hEx ht)
    have hDyn := (hQ_step s ((e2eSessionCodec ℓ Pt).qenc t)).2 hStStep
    exact ⟨hDyn, wireQDom_of_compQFit (I := J_re) _ _ hDyn⟩
  · intro ⟨s, ids⟩ b hids; subst hids
    have hStFin : compQFit (I := J_re) Ans Q
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (instDynRed SL idA idB R_ext).finish)
        (Env.cons s (Env.cons (t := .bool) b .nil)) := by
      rw [show (instDynRed SL idA idB R_ext).finish = simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam from
        instDynComp_liftStaticC SL idA idB _]
      exact compQFit_liftSessReC_where_of_noChalQueries (fig8SmDFWireBij ℓ Pt) hw0 qPredOut Ans
        (simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam)
        (by unfold simDeliverForgeFinishHaltedC; simp [QueriesIn]) (Env.cons s (Env.cons (t := .bool) b .nil))
    have hDyn := (hQ_fin s b).2 hStFin
    exact ⟨hDyn, wireQDom_of_compQFit (I := J_re) _ _ hDyn⟩

/-! ## §2. Exported Unconditional `#52` Slack Closer (`dynSimDeliverForge_sessAdv1Spec_closed_of_slack_at`) -/

/-- Unconditional arbitrary-`q`, arbitrary-`qep`, per-query-budget `#52` (`simDeliverForge`)
`SessAdv1Spec` closer on `dynSessionRAMRedsTight`. -/
theorem dynSimDeliverForge_sessAdv1Spec_closed_budget_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (ansSess : (SessG ℓ).Domain → ℕ)
    (hAns : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ)
      ansSess n_red
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).simDeliverForge
      (fun _ => True) (sessFig8DFQPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  let hw0 := pos_of_ramWordWindow hWin
  refine sessAdv1Spec_congr_R (dynSessionRAMRedsTight_simDeliverForge_indep C K Dh encPt encT decT lam hw0
    hop2PrgParams hop2PrfParams xSFig8) ?_
  let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let R_dyn := elimDynRed SL (dynSimDeliverForgeRealExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q)
  let qc := dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    (fig8DFAnsCap ℓ q n_red) fig8CapNat
  have hRdyn_eq : dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q = R_dyn := by
    dsimp only [dynSimDeliverForge, R_dyn]; rw [dynSimDeliverForgeExt_eq_real hℓ]
  have hT_eq : (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q).simDeliverForge =
      compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n_red q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn :=
    congrArg (compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n_red q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc) hRdyn_eq
  refine sessAdv1Spec_congr_R hT_eq ?_
  have hStat : Computational.Proofs.WordRAM.Session.SessStaticOKGeneric.SessStaticOK
      (compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n_red q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn) :=
    hT_eq ▸ dynSessionRAMRedsTight_simDeliverForge_static_closed hWin hℓ hW (ptBitsOf_spec hPtF).1
      C K Dh encPt encT decT lam hw0
      (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q)
      (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q)
      (dynFig8XS ℓ n_red q)
  obtain ⟨hPt512, hPt0⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt0 p).le.trans hPt512
  have hOps : RedOps (fun o => sessOkOpB o = true) R_dyn := by
    rw [← hRdyn_eq]; exact dynSimDeliverForge_redOps C K Dh encPt encT decT lam qep q
  obtain ⟨hNoI, hNoS, hNoF⟩ := dynSimDeliverForge_noChalInLoops (Pt := Pt) hℓ hw0 C K Dh encPt encT decT lam (qep := qep) (q := q)
  have hW_min : RAMWidthOK w (2 * sessionRAMTimeMax ℓ (min qep (q + 4)) q n_red) n_red :=
    ramWidthOK_mono_qep' (Nat.min_le_left qep (q + 4)) hW
  have hqep_min : Fits w (min qep (q + 4) + 1) := fits_min_qep_succ hWin hq32
  have hInvEq : min (min qep (q + 4)) (q + 4) = min qep (q + 4) := by omega
  let Extra := dfExtra (ℓ := ℓ) (Pt := Pt) (DFChalNatInv (min qep (q + 4)))
  have hExI := dfExtra_chalNat_init (ℓ := ℓ) (n := n_red) (q := q) hWin C K Dh encPt encT decT lam (min qep (q + 4))
  have hExS := dfExtra_chalNat_step (ℓ := ℓ) (n := n_red) (qep := qep) (q := q) hWin C K Dh encPt encT decT lam
    (fun idA idB s qv hHon => gsupp_honestSerLe_of_dfsokLift hw0 _ _ _
      (dfStepHaltedC_honestSerLe hw0 C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q _
        (.cons s (.cons qv .nil)) hHon))
  refine dynOuterSess_sessAdv1Spec_budget_core (n_out := sessQueryMaxF8 ℓ n_red) hWin hℓ
    (sessGameAnsBudget ℓ qep) ansSess hAns
    C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) qc (sessFig8DFAnsCap ℓ q n_red) (sessFig8DFQPred ℓ n_red)
    primImpl R_dyn hStat
    (dynSimDeliverForge_qBounds (Pt := Pt) hℓ hw0 C K Dh encPt encT decT lam (qep := qep) (q := q))
    (dynSimDeliverForge_lifted_cost_le (Pt := Pt) hw0 hℓ hq32 C K Dh encPt encT decT lam (qep := qep) (q := q))
    (fun ⟨⟨idA, idB⟩, u⟩ => by
      cases u
      obtain ⟨hLI, hLS, hLF, hcI, hcS, hcF, ⟨XI, hXI, hXI_le⟩, ⟨XS, hXS, hXS_le⟩,
          ⟨XF, hXF, hXF_le⟩, hReachI, hOutM, hFitsI, hFitsS, hFitsF⟩ :=
        dynSimDeliverForge_outerSessPremises_extra hWin hLaw hPtF hℓ hq32 hW
          C K idA idB Dh encPt encT decT lam Extra hExI (hExS idA idB)
      have hHonAns := dynSimDeliverForge_sessHonestAns hWin hLaw hPtF hℓ hq32 hW C K idA idB Dh encPt encT decT lam
      obtain ⟨⟨_, hWQ_I⟩, hWQ_S, hWQ_F⟩ :=
        dynSimDeliverForge_wireQDomWhere_of_stepQFit (n_out := sessQueryMaxF8 ℓ n_red)
          hWin hLaw hℓ C K idA idB Dh encPt encT decT lam (sessFig8DFQPred ℓ n_red) Extra
          (fun _ s t hk hR hEx ht => by
            have h0 := compQFit_dom_of_dfsokLift hw0 _ _ _
              (dfStepHaltedC_compQFit_minQep (qep := min qep (q + 4))
                hWin hLaw hPtF hnMin hℓ hq32 hk hW_min hqep_min C K idA idB Dh encPt encT decT lam t ht s hR hEx.1)
            rwa [hInvEq] at h0)
          (fun _ s t hk hR hEx ht => by
            have h2 : DFChalNatInv (min (min qep (q + 4)) (q + 4)) s := hInvEq.symm ▸ hEx.2
            have h0 := dfStepHaltedC_qpred (qep := min qep (q + 4))
              hWin hLaw hPtF hnMin hℓ hq32 hk hW_min hqep_min C K idA idB Dh encPt encT decT lam t ht s hR hEx.1 h2
            dsimp only at h0; rwa [hInvEq] at h0)
      let ansPredIn' : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop := fun gq r =>
        ((OracleRangeCodec.codec (G := SessG ℓ) gq).encode r).length ≤ sessGameAnsBudget ℓ qep gq ∧
        SessHonestAns (sessRefuseCtCap ℓ) w gq r
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R_dyn)
      obtain ⟨Inv_x, hI, hS, hF⟩ :=
        dynOuterSess_df_phases_closed hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam R_dyn hOps
          (shortAnsNonemptyAt_sessAllPrimCap hPtLe) (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
          (fun _ : (SessG ℓ).Domain => le_rfl (a := sessionGameAnsBound ℓ qep n_red))
          (sessFig8DFAnsCap_pos ℓ q n_red) (fun g₀ _ => by cases g₀ <;> exact le_rfl)
          hNoI hNoS hNoF ((idA, idB), ()) (Q_sess ℓ n_red) ansPredIn'
          (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red))
          (stageQBufOKWhere (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ) (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red))
          (fun _ h => h) (stageQBufOKWhere_of_sessChalQDomWhere hw0 (fig8SmDFWireBij ℓ Pt) (sessFig8DFQPred ℓ n_red))
          hLI hLS hLF hcI hcS hcF (fun k s => s.2 = (idA, idB) ∧ DFReach ℓ q k s.1 ∧ Extra s.1)
          XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hReachI
          (fun k t s hk ht hR v hv => by
            obtain ⟨hTS, hR'⟩ := hOutM k t s hk ht hR v hv
            have hvFit : ValFitsW w (aEnc ℓ Pt) (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v.1 :=
              (compFitsW_val w (aEnc ℓ Pt) _ R_re.handle
                (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
                ⟨⟨dfReach_valFitsW hWin.1 hℓ hq32 (by omega) hR.2.1,
                  idKey_valFitsW_s4 hWin.1 s.2.1, idKey_valFitsW_s4 hWin.1 s.2.2⟩,
                  smQenc_valFitsW_of_ramWidthOK_s4 hWin hW ht, trivial⟩
                (hFitsS k t s hk ht hR) v hv).1
            exact ⟨hTS, ⟨smRTFitsTS_encode_rdec_le_budget hWin.2 hℓ t v.1 hvFit hTS,
              hHonAns k s t hk hR.1 hR.2.1 ht v hv⟩, hR'⟩)
          hFitsI hFitsS hFitsF hWQ_I
          (fun k t s hk ht hR => (hWQ_S k s t hk hR.1 hR.2.1 hR.2.2 ht).2)
          (fun _ s b _ hR => (hWQ_F s b hR.1).2)
      refine ⟨Inv_x, hI, fun fuel snap hInv gq hgq => ?_, hF⟩
      obtain ⟨hSHalt, hSCan, hSQ⟩ := hS fuel snap hInv gq hgq
      exact ⟨ramPhaseHaltsStepAt_mono_post
        (fun outBits _ h =>
          ⟨sessG_outBits_len_le_of_sigma_eq gq outBits h.2.1 h.2.2.1.1, h.2.1, h.2.2.1.2, h.2.2.2⟩) hSHalt,
        hSCan, hSQ⟩)

/-- Default-parameter per-query-budget `#52` (`simDeliverForge`) `SessAdv1Spec` closer on
`dynSessionRAMRedsTight`. -/
theorem dynSimDeliverForge_sessAdv1Spec_closed_budget {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (ansSess : (SessG ℓ).Domain → ℕ)
    (hAns : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ)
      ansSess n_red
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q).simDeliverForge
      (fun _ => True) (sessFig8DFQPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynSimDeliverForge_sessAdv1Spec_closed_budget_at hWin hLaw hPtF hnMin hℓ hq32 hW ansSess hAns
    C K Dh encPt encT decT lam primImpl _ _ _

/-- Unconditional arbitrary-`q`, arbitrary-`qep`, slack-parameterized `#52` (`simDeliverForge`)
`SessAdv1Spec` closer on `dynSessionRAMRedsTight`. -/
theorem dynSimDeliverForge_sessAdv1Spec_closed_of_slack_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (nAns_sess : ℕ) (hnAns : sessionGameAnsBound ℓ qep 0 ≤ nAns_sess)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8DFG Pt ℓ)
      (fun _ => nAns_sess) n_red
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).simDeliverForge
      (fun _ => True) (sessFig8DFQPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynSimDeliverForge_sessAdv1Spec_closed_budget_at hWin hLaw hPtF hnMin hℓ hq32 hW
    (fun _ => nAns_sess) (fun gq => (sessGameAnsBudget_le_slack0_s4 hℓ gq).trans hnAns)
    C K Dh encPt encT decT lam primImpl hop2PrgParams hop2PrfParams xSFig8

end SlackCloser

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DelivForgeSlack
