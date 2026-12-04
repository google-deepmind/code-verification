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
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompFitsVal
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
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim
import Computational.Proofs.WordRAM.Session.DynSimWireQDomWhere
import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef
import Computational.Proofs.WordRAM.Session.F8ChalNatInvPres
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFSimBridge
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase
import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric
import Computational.Proofs.WordRAM.Session.SessionAllPrimCap
import Computational.Proofs.WordRAM.Session.SimFig8QPred51
import Computational.Proofs.WordRAM.Session.SimStaticSums

/-!
# `#67`-Compatible `nAns_sess` Slack Closer for `#51` (`BankedSessionSpecsS4SessSlack`)

**Not trusted.** Unconditional slack-parameterized `#51` (`simFig8`) `SessAdv1Spec`
closer at arbitrary `(nAns_sess : ℕ)` satisfying `sessionGameAnsBound ℓ qep 0 ≤ nAns_sess`,
matching `BankedSessionSpecs.SessionRedsPhaseSpecs.simFig8` verbatim.

LEAVES: `#22`, `#67` (`TCH-2` Session `s4` `#51`).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Abstract (sessGameAnsBudget sessionGameAnsBound sessionWireMin)
open CryptoVerification.E2E.RAM (Fig8G PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp GhostStT Ops Ty atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec
  extractPtPrfBaseIface fig8SmIface smQT smRT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4SessSlack

open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (knownSeedBAtomicFastC mkPubAtomicC
  mkPubAtomicC_queries parseRecvAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C liftCoinToFig8C
  simFig8HaltedFinishC simFig8HaltedInitC simFig8HaltedRawStepC simFig8HaltedSendHookC
  simFig8HaltedStepSendC simFig8RedProgHalted simFig8RedProgHaltedReal simHaltedStepDispatchC
  simHaltedT stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (simFig8StepCorrC_queries)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C recvHookInpT
  recvHookOfBranchesC_queries recvOutT wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (onAcceptPureAtomicC
  onAnswerPureAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (simSendQueryC
  simSendQueryC_queries)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampI reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Link.BankedChainStages (stageQBufOKWhere)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (ramPhaseHaltsStepAt_mono_post)
open Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 (sessAdv1Spec_congr_R)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (isNonChalTag)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (NoChalInLoops)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec sessAllPrimCap
  sessFig8AnsCap sessFig8QPred sessPhaseTimeStd sessQueryMaxF8 sessRefuseCtCap)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4SessCore
  (dynOuterSess_f8_phases_closed dynOuterSess_sessAdv1Spec_budget_core elimDynComp_queries
  fits_min_qep_succ idKey_valFitsW_s4 instDynComp_queries liftSessReC_queries_wSessGame
  noChalInLoops_elimDynComp noChalInLoops_liftSessReC noChalInLoops_renameM noChalLoopsB
  noChalLoopsB_liftStaticC noChalLoopsB_renameM noChalLoopsB_sound sessChalQDomWhere
  sessG_outBits_len_le_of_sigma_eq sessGameAnsBudget_le_slack0_s4 sessionAllPrimCap_eq
  smQenc_valFitsW_of_ramWidthOK_s4 smRTFitsTS_encode_rdec_le_budget
  stageQBufOKWhere_of_sessChalQDomWhere wSessGame wSessPrim)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey elimDynRed instDynRed liftStaticC
  noLIdsC pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynSimFig8 dynSimFig8Ext dynSimFig8_inst
  dynSimFig8_redOps evalCKSAtomicCExt knownSeedDecryptAtomicFastCExt recvHookOfBranchesCExt
  recvNewOfFwdCExt recvSameBranchAtomicCExt semFwdAnswerAtomicCExt semFwdHookAtomicCExt
  semResyncAtomicCExt simFig8HaltedRawStepCExt simFig8HaltedSendHookCExt simFig8HaltedStepSendCExt
  simFig8StepCorrCExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterSessRed dynFig8XS
  dynOuterDFCompiled)
open Computational.Proofs.WordRAM.Session.DynOuterDFRuntimeSim (dynSimFig8Ext_eq_real
  dynSimFig8RealExt dynSimFig8_outerSessPremises_extra dynSimFig8_sessHonestAns
  dynSimFig8_wOpSamp_le elimDynRed_phases_size_cost_le_of_noLIds noLIds_dynSimFig8Ext)
open Computational.Proofs.WordRAM.Session.DynSimWireQDomWhere
  (dynSimFig8_wireQDomWhere_of_stepQFit_and_qPred)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (F8ChalNatInv)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvPres (f8Extra51_hExtraInit
  f8Extra51_hExtraStep)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC liftSessBaseRed
  liftSessBaseRed_totalQueries ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess liftSessReC liftSessReC_cost_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOK (ramWidthOK_mono_qep)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach f8Reach_valFitsW
  simFig8Clamped_cost_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble (simFig8HaltedRawStepC_compQFit)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap_le_opCap
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SimFig8QPred51 (simFig8HaltedRawStepC_sessChalQPred)
open Computational.Proofs.WordRAM.Session.SimStaticSums
  (dynSessionRAMRedsTight_simFig8_static_closed)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)

/-! ## §1. `#51` `NoChalInLoops`, Query-Bound, Cost, & Answer-Cap Helpers -/

private theorem noChalLoopsB_liftCoinToFig8C {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {O' : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
      (c : Comp O' (coinOnlyIface ℓ Pt) Γ τ),
      noChalLoopsB (liftCoinToFig8C (ℓ := ℓ) (Pt := Pt) c) = true := by
  have hQ : ∀ {Γ τ} (c : Comp O' (coinOnlyIface ℓ Pt) Γ τ),
      BankedSessionSpecsS4SessCore.noQueriesB (liftCoinToFig8C (ℓ := ℓ) (Pt := Pt) c) = true := by
    intro Γ τ c
    induction c with
    | ret _ | sample _ _ => rfl
    | query g _ => exact nomatch g
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        simp only [liftCoinToFig8C, BankedSessionSpecsS4SessCore.noQueriesB, ih1, ih2, Bool.and_self]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  intro Γ τ c
  exact BankedSessionSpecsS4SessCore.noChalLoopsB_of_noQueriesB _ (hQ c)

private theorem noChalLoopsB_simFig8HaltedRawStepCExt {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    noChalLoopsB (simFig8HaltedRawStepCExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q) =
      true := by
  have hStepKem : ∀ {Γ} trE qBE rqE,
      noChalLoopsB (stepKemFailSendFig8C (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q trE qBE rqE (Γ := Γ)) = true :=
    fun _ _ _ => noChalLoopsB_liftCoinToFig8C _
  have hMkPub : ∀ {Γ} idA idB sBaseE qBE rqE pnE,
      noChalLoopsB (mkPubAtomicC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fig8SmIface ℓ Pt) idA idB sBaseE qBE rqE pnE (Γ := Γ)) = true := fun _ _ _ _ _ _ => rfl
  have hSendQ : ∀ {Γ} qBE m0E chalE pubE rkE,
      noChalLoopsB (simSendQueryC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        qBE m0E chalE pubE rkE (Γ := Γ)) = true := fun _ _ _ _ _ => rfl
  have hKnown : ∀ {Γ} L Kc sE qBE iE ctE,
      noChalLoopsB (knownSeedBAtomicFastC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fig8SmIface ℓ Pt) L Kc sE qBE iE ctE (Γ := Γ)) = true := fun _ _ _ _ _ _ => rfl
  have hOnAcc : ∀ {Γ} L qep0 inpE,
      noChalLoopsB (onAcceptPureAtomicC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        L qep0 inpE (Γ := Γ)) = true := fun _ _ _ => rfl
  have hOnAns : ∀ {Γ} L qep0 inpE,
      noChalLoopsB (onAnswerPureAtomicC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        L qep0 inpE (Γ := Γ)) = true := fun _ _ _ => rfl
  have hParse : ∀ {Γ} idA idB Bc qBE pqE wE,
      noChalLoopsB (parseRecvAtomicC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (fig8SmIface ℓ Pt) idA idB Bc qBE pqE wE (Γ := Γ)) = true := fun _ _ _ _ _ _ => rfl
  simp only [simFig8HaltedRawStepCExt, simFig8HaltedStepSendCExt, simFig8HaltedSendHookCExt,
    simFig8StepCorrCExt, semFwdHookAtomicCExt, recvSameBranchAtomicCExt, recvNewOfFwdCExt,
    recvHookOfBranchesCExt, evalCKSAtomicCExt, knownSeedDecryptAtomicFastCExt,
    semResyncAtomicCExt, semFwdAnswerAtomicCExt, callSub1C, callSub2C,
    ReductionDsl.AtomicUnifBase.sort,
    noChalLoopsB, noChalLoopsB_liftStaticC, noChalLoopsB_renameM,
    hStepKem, hMkPub, hSendQ, hKnown, hOnAcc, hOnAns, hParse, Bool.and_self]

private theorem dynSimFig8_re_noChalInLoops {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R)
    NoChalInLoops isNonChalTag R_re.init ∧
    NoChalInLoops isNonChalTag R_re.handle ∧
    NoChalInLoops isNonChalTag R_re.finish := by
  intro R f R_re
  let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hExt : dynSimFig8Ext (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q =
      { σ := _
        init := liftStaticC (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
        handle := simFig8HaltedRawStepCExt C K Dh encPt encT decT lam (min qep (q + 4)) q
        finish := liftStaticC (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) } := by
    dsimp only [dynSimFig8Ext]; simp only [hℓ, ↓reduceIte]
  have hInit0 : NoChalInLoops (fun _ => False) R.init := by
    dsimp only [R, dynSimFig8, elimDynRed]; rw [hExt]; dsimp only [NoChalInLoops]
    exact ⟨trivial, trivial, noChalInLoops_renameM _ _ _
      (noChalInLoops_elimDynComp SL _ _ (noChalLoopsB_sound _ (by rw [noChalLoopsB_liftStaticC]; rfl))), trivial⟩
  have hStep0 : NoChalInLoops (fun _ => False) R.handle := by
    dsimp only [R, dynSimFig8, elimDynRed]; rw [hExt]; dsimp only [NoChalInLoops]
    exact ⟨trivial, trivial, trivial, noChalInLoops_renameM _ _ _
      (noChalInLoops_elimDynComp SL _ _ (noChalLoopsB_sound _ (noChalLoopsB_simFig8HaltedRawStepCExt C K Dh encPt encT decT lam))),
      trivial⟩
  have hFin0 : NoChalInLoops (fun _ => False) R.finish := by
    dsimp only [R, dynSimFig8, elimDynRed]; rw [hExt]; dsimp only [NoChalInLoops]
    exact ⟨trivial, trivial, trivial, noChalInLoops_renameM _ _ _
      (noChalInLoops_elimDynComp SL _ _ (noChalLoopsB_sound _ (by rw [noChalLoopsB_liftStaticC]; rfl)))⟩
  exact ⟨noChalInLoops_liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R.init hInit0,
    noChalInLoops_liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R.handle hStep0,
    noChalInLoops_liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R.finish hFin0⟩

private theorem dynSimFig8_re_qGame_bounds {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R)
    let wG := wSessGame (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    Comp.queries (I := J_re) wG (fun _ => 0) R_re.init = 0 ∧
    Comp.queries (I := J_re) wG (fun _ => 0) R_re.handle ≤ 1 ∧
    Comp.queries (I := J_re) wG (fun _ => 0) R_re.finish = 0 := by
  intro R f J_re R_re wG
  let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  have hInst := dynSimFig8_inst (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam defaultIdKey defaultIdKey qep q
  rw [v1SessionRedsHaltedClamped_simFig8_eq] at hInst
  have hReal : simFig8RedProgHalted (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam (min qep (q + 4)) q =
      simFig8RedProgHaltedReal (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam (min qep (q + 4)) q := by
    dsimp only [simFig8RedProgHalted]; simp only [hℓ, ↓reduceIte]
  rw [hReal] at hInst
  have hInitEq : R.init.queries (fun _ => 1) (fun _ => 0) =
      (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).queries (fun _ => 1) (fun _ => 0) := by
    dsimp only [R, dynSimFig8, elimDynRed]
    simp only [Comp.queries, Comp.renameM_queries, elimDynComp_queries, ← instDynComp_queries SL defaultIdKey defaultIdKey, Nat.zero_add]
    exact congrArg (fun Rd => Rd.init.queries (fun _ => 1) (fun _ => 0)) hInst
  have hStepEq : R.handle.queries (fun _ => 1) (fun _ => 0) =
      (simFig8HaltedRawStepC (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam
        (min qep (q + 4)) q).queries (fun _ => 1) (fun _ => 0) := by
    dsimp only [R, dynSimFig8, elimDynRed]
    simp only [Comp.queries, Comp.renameM_queries, elimDynComp_queries, ← instDynComp_queries SL defaultIdKey defaultIdKey, Nat.zero_add]
    exact congrArg (fun Rd => Rd.handle.queries (fun _ => 1) (fun _ => 0)) hInst
  have hFinEq : R.finish.queries (fun _ => 1) (fun _ => 0) =
      (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).queries (fun _ => 1) (fun _ => 0) := by
    dsimp only [R, dynSimFig8, elimDynRed]
    simp only [Comp.queries, Comp.renameM_queries, elimDynComp_queries, ← instDynComp_queries SL defaultIdKey defaultIdKey, Nat.zero_add]
    exact congrArg (fun Rd => Rd.finish.queries (fun _ => 1) (fun _ => 0)) hInst
  have hDispLe : ∀ (cSend : Comp _ (fig8SmIface ℓ Pt) [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] _)
      (cCorr : Comp _ (fig8SmIface ℓ Pt) [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] _)
      (cRecv : Comp _ (fig8SmIface ℓ Pt) [recvHookInpT ℓ Pt] (recvOutT ℓ Pt)),
      (simHaltedStepDispatchC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q cSend cCorr cRecv).queries (fun _ => 1) (fun _ => 0) ≤
        max (max (cSend.queries (fun _ => 1) (fun _ => 0)) (cCorr.queries (fun _ => 1) (fun _ => 0)))
          (cRecv.queries (fun _ => 1) (fun _ => 0)) := fun _ _ _ => by
    simp only [simHaltedStepDispatchC, callSub1C, wkTop1Comp, callSub2C, Comp.wkTop2, Comp.queries, Comp.renameM_queries]
    omega
  have hStepLe : (simFig8HaltedRawStepC (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam (min qep (q + 4)) q).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
    let qep' := min qep (q + 4)
    unfold simFig8HaltedRawStepC
    let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep' q
    let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep' q
    let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam defaultIdKey defaultIdKey qep' q
      fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
    have hSendQ : (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        defaultIdKey defaultIdKey qep' q).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
      have hStepKemQ : ∀ {Γ} trE qBE rqE,
          (stepKemFailSendFig8C (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q trE qBE rqE (Γ := Γ)).queries
            (fun _ => 1) (fun _ => 0) = 0 := by
        intro Γ trE qBE rqE; unfold stepKemFailSendFig8C
        have hLift0 : ∀ {Γ₀ τ₀} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ₀ τ₀),
            (liftCoinToFig8C (ℓ := ℓ) (Pt := Pt) c).queries (fun _ => 1) (fun _ => 0) = 0 := by
          intro Γ₀ τ₀ c; induction c with | query g _ => exact nomatch g | _ => simp [liftCoinToFig8C, Comp.queries, *]
        exact hLift0 _
      let Γu := Ty.prod .bool (.prod ReductionDsl.PlainT (.prod (.opt ReductionDsl.PlainT) (.opt ReductionDsl.BV512))) ::
        [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      have hh : (simFig8HaltedSendHookC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey qep' q (Γ := Γu)
          .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))).queries
          (fun _ => 1) (fun _ => 0) ≤ 1 := by
        dsimp only [simFig8HaltedSendHookC, ReductionDsl.AtomicUnifBase.sort]
        simp only [Comp.queries, hStepKemQ, mkPubAtomicC_queries, simSendQueryC_queries]; omega
      dsimp only [simFig8HaltedStepSendC]
      generalize simFig8HaltedSendHookC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey qep' q (Γ := Γu) _ _ _ _ _ = ch at hh ⊢
      dsimp only [Comp.queries] at hh ⊢; omega
    have hCorrQ := simFig8StepCorrC_queries (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey q
    have hRecvQ := recvHookOfBranchesC_queries C K Dh encPt encT decT lam defaultIdKey defaultIdKey
      q sameSpec.comp newSpec.comp (fun _ => 1) (fun _ => 0)
    exact (hDispLe _ _ _).trans (Nat.max_le.2 ⟨Nat.max_le.2 ⟨hSendQ, hCorrQ⟩, hRecvQ.le.trans (Nat.max_le.2 ⟨newSpec.hq, sameSpec.hq⟩)⟩)
  exact ⟨((liftSessReC_queries_wSessGame C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R.init).trans hInitEq),
    ((liftSessReC_queries_wSessGame C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R.handle).trans hStepEq).le.trans hStepLe,
    ((liftSessReC_queries_wSessGame C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R.finish).trans hFinEq)⟩

private theorem sessFig8AnsCap_bounds {ℓ q n : ℕ} {Pt : Type} [Zero Pt] [SampleableType Pt] :
    (∀ gq : (Fig8G Pt ℓ).Domain, 1 ≤ sessFig8AnsCap ℓ q n gq) ∧
    (∀ g₀ x', sessFig8AnsCap ℓ q n ((fig8SmWireBij ℓ Pt).toQ g₀ x') ≤ fig8AnsCap ℓ q n g₀) := by
  refine ⟨fun gq => by rcases gq with ((((_ | _) | _) | _) | _) <;> dsimp only [sessFig8AnsCap] <;> omega, ?_⟩
  rintro (_ | _ | _ | _ | _) x'
  · rcases x' with ⟨_, ⟨_, _⟩, _⟩; exact le_rfl
  · rcases x' with ⟨_, ⟨_, _⟩, ⟨_, _⟩, _⟩; exact le_rfl
  · rcases x' with ⟨_, _⟩; exact le_rfl
  · rcases x' with ⟨_, _⟩; exact le_rfl
  · exact le_rfl

private theorem dynSimFig8_lifted_cost_le {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let RL := liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (dynSimFig8RealExt C K Dh encPt encT decT lam qep q))
    RL.init.cost ≤ 2 ^ 34 * (q + 2) ∧ RL.handle.cost ≤ 2 ^ 34 * (q + 2) ∧
    RL.finish.cost ≤ 2 ^ 34 * (q + 2) := by
  intro RL
  let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let R_ext := dynSimFig8RealExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q
  let R_dyn := elimDynRed SL R_ext
  let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
  have hExt : dynSimFig8Ext (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q = R_ext := by
    dsimp only [dynSimFig8Ext, R_ext, dynSimFig8RealExt]; simp only [hℓ, ↓reduceIte]
  have hno : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true := by
    have h0 := noLIds_dynSimFig8Ext (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q
    dsimp only at h0; rwa [hExt] at h0
  obtain ⟨_, _, _, hcI_dyn, hcS_dyn, hcF_dyn⟩ := elimDynRed_phases_size_cost_le_of_noLIds defaultIdKey defaultIdKey R_ext hno
  change R_dyn.init.cost ≤ (instDynRed SL defaultIdKey defaultIdKey R_ext).init.cost + 25 at hcI_dyn
  change R_dyn.handle.cost ≤ (instDynRed SL defaultIdKey defaultIdKey R_ext).handle.cost + 25 at hcS_dyn
  change R_dyn.finish.cost ≤ (instDynRed SL defaultIdKey defaultIdKey R_ext).finish.cost + 25 at hcF_dyn
  have hStatEq : instDynRed SL defaultIdKey defaultIdKey R_ext =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).simFig8 := by
    rw [← hExt]; exact dynSimFig8_inst C K Dh encPt encT decT lam defaultIdKey defaultIdKey qep q
  rw [hStatEq] at hcI_dyn hcS_dyn hcF_dyn
  obtain ⟨hcI_cl, hcS_cl, hcF_cl⟩ := simFig8Clamped_cost_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam
  have hI_le : RL.init.cost ≤ 20 * R_dyn.init.cost := by
    change (dropSamplePtC _ _).cost ≤ _; rw [← cost_reSampC f]
    exact liftSessReC_cost_le C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R_dyn.init
  have hS_le : RL.handle.cost ≤ 20 * R_dyn.handle.cost := by
    change (dropSamplePtC _ _).cost ≤ _; rw [← cost_reSampC f]
    exact liftSessReC_cost_le C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R_dyn.handle
  have hF_le : RL.finish.cost ≤ 20 * R_dyn.finish.cost := by
    change (dropSamplePtC _ _).cost ≤ _; rw [← cost_reSampC f]
    exact liftSessReC_cost_le C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 R_dyn.finish
  have h28 : (2 : ℕ) ^ 28 = 268435456 := by decide
  have h34 : (2 : ℕ) ^ 34 = 17179869184 := by decide
  rw [h28] at hcI_cl hcS_cl hcF_cl; rw [h34]
  exact ⟨by omega, by omega, by omega⟩

private theorem dynSessionRAMRedsTight_simFig8_indep {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (p₁ p₂ : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (f₁ f₂ : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) (x₁ x₂ : ℕ) :
    (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q p₁ f₁ x₁).simFig8 =
    (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q p₂ f₂ x₂).simFig8 := by
  unfold dynSessionRAMRedsTight; rfl

/-! ## §2. Exported Unconditional `#51` Slack Closer (`dynSimFig8_sessAdv1Spec_closed_of_slack_at`) -/

section SlackCloser

attribute [local irreducible]
  WireQDom
  compileDynOuterSessRed
  simFig8HaltedRawStepCExt
  f8SessQueryCodeAll_opCap
  simFig8HaltedInitC
  simFig8HaltedRawStepC
  simFig8HaltedFinishC
  gsupp
  wireEval
  F8ChalNatInv

/-- Unconditional arbitrary-`q`, arbitrary-`qep`, per-query-budget `#51` (`simFig8`)
`SessAdv1Spec` closer on `dynSessionRAMRedsTight`. -/
theorem dynSimFig8_sessAdv1Spec_closed_budget_at {ℓ w n_red qep q : ℕ} {Pt : Type}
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
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ)
      ansSess n_red
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).simFig8
      (fun _ => True) (sessFig8QPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  let hw0 := pos_of_ramWordWindow hWin
  refine sessAdv1Spec_congr_R (dynSessionRAMRedsTight_simFig8_indep C K Dh encPt encT decT lam w hw0
    n_red qep q hop2PrgParams
    (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q)
    hop2PrfParams
    (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q)
    xSFig8 (dynFig8XS ℓ n_red q)) ?_
  let SL := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let R_dyn := elimDynRed SL (dynSimFig8RealExt (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep q)
  let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    (fig8AnsCap ℓ q n_red) fig8CapNat
  have hRdyn_eq : dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q = R_dyn := by
    dsimp only [dynSimFig8, R_dyn]; rw [dynSimFig8Ext_eq_real hℓ]
  have hT_eq : (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q).simFig8 =
      compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn :=
    congrArg (compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc) hRdyn_eq
  refine sessAdv1Spec_congr_R hT_eq ?_
  have hStat : Computational.Proofs.WordRAM.Session.SessStaticOKGeneric.SessStaticOK
      (compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn) :=
    hT_eq ▸ dynSessionRAMRedsTight_simFig8_static_closed hWin hℓ hW (ptBitsOf_spec hPtF).1
      C K Dh encPt encT decT lam hw0
      (dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q)
      (dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red qep q)
      (dynFig8XS ℓ n_red q)
  obtain ⟨hPt512, hPt0⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt0 p).le.trans hPt512
  have hOps : RedOps (fun o => sessOkOpB o = true) R_dyn := by
    rw [← hRdyn_eq]; exact dynSimFig8_redOps C K Dh encPt encT decT lam qep q
  have hNoAll := dynSimFig8_re_noChalInLoops (Pt := Pt) hw0 hℓ C K Dh encPt encT decT lam (qep := qep) (q := q)
  dsimp only at hNoAll; rw [hRdyn_eq] at hNoAll
  obtain ⟨hNoI, hNoS, hNoF⟩ := hNoAll
  have hqGAll := dynSimFig8_re_qGame_bounds (Pt := Pt) hw0 hℓ C K Dh encPt encT decT lam (qep := qep) (q := q)
  dsimp only at hqGAll; rw [hRdyn_eq] at hqGAll
  have hqPrimSum :
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn)
      R_re.init.queries (I := J_re) (wSessPrim (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) +
        q * R_re.handle.queries (I := J_re) (wSessPrim (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) +
        R_re.finish.queries (I := J_re) (wSessPrim (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) ≤
        ratchetCostBudgetN q (qep + 1) := by
    intro f J_re R_re
    change R_re.totalQueries (I := J_re) _ (fun _ => 0) q ≤ _
    rw [show R_re.totalQueries (I := J_re) _ (fun _ => 0) q =
        (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn).totalQueries
          (wSessPrim (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) q from
      totalQueries_reSampR (I := sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (f := f) _ _ (fun _ => 0) q,
      liftSessBaseRed_totalQueries, ← hRdyn_eq]
    have hwP : wSessPrim (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) =
        wOpSamp (withAtomicSmp (fig8SmIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
          (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt)) := by funext g; rcases g with _ | (_ | _) <;> rfl
    rw [hwP]; exact dynSimFig8_wOpSamp_le C K Dh encPt encT decT lam qep q
  obtain ⟨hAnsLo, hAnsHi⟩ := sessFig8AnsCap_bounds (ℓ := ℓ) (q := q) (n := n_red) (Pt := Pt)
  have hW_min : RAMWidthOK w (2 * sessionRAMTimeMax ℓ (min qep (q + 4)) q n_red) n_red :=
    ramWidthOK_mono_qep (Nat.min_le_left qep (q + 4)) hW
  have hqep_min : Fits w (min qep (q + 4) + 1) := fits_min_qep_succ hWin hq32
  have hMinIdem : min (min qep (q + 4)) (q + 4) = min qep (q + 4) := Nat.min_eq_left (Nat.min_le_right _ _)
  let Extra : (simHaltedT ℓ Pt).denote → Prop :=
    fun s => HonestSerLeF8 s ∧ F8ChalNatInv (ℓ := ℓ) (Pt := Pt) (min qep (q + 4)) s
  refine dynOuterSess_sessAdv1Spec_budget_core (n_out := sessQueryMaxF8 ℓ n_red) hWin hℓ
    (sessGameAnsBudget ℓ qep) ansSess hAns
    C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) qc (sessFig8AnsCap ℓ q n_red) (sessFig8QPred ℓ n_red)
    primImpl R_dyn hStat ⟨hqPrimSum, hqGAll.1, hqGAll.2.1, hqGAll.2.2⟩
    (dynSimFig8_lifted_cost_le (Pt := Pt) hw0 hℓ hq32 C K Dh encPt encT decT lam (qep := qep) (q := q))
    (fun ⟨⟨idA, idB⟩, u⟩ => by
      cases u
      obtain ⟨hLI, hLS, hLF, hcI, hcS, hcF, ⟨XI, hXI, hXI_le⟩, ⟨XS, hXS, hXS_le⟩,
          ⟨XF, hXF, hXF_le⟩, hReachI, hOutM, hFitsI, hFitsS, hFitsF⟩ :=
        dynSimFig8_outerSessPremises_extra hWin hLaw hPtF hℓ hq32 hW C K idA idB Dh encPt encT decT lam
          Extra (fun v hv => f8Extra51_hExtraInit hWin C K Dh encPt encT decT lam v hv)
          (fun k s hk hR hEx t ht v hv => f8Extra51_hExtraStep hWin C K Dh encPt encT decT lam idA idB k s hk hR hEx t ht v hv)
      have hHonAns := dynSimFig8_sessHonestAns hWin hLaw hPtF hℓ hq32 hW C K idA idB Dh encPt encT decT lam
      obtain ⟨⟨_, hWQ_I⟩, hWQ_S, hWQ_F⟩ :=
        dynSimFig8_wireQDomWhere_of_stepQFit_and_qPred (qep := qep) (n_out := sessQueryMaxF8 ℓ n_red)
          (qPredOut := sessFig8QPred ℓ n_red) hWin hLaw hℓ C K idA idB Dh encPt encT decT lam Extra
          (fun k s t hk hR hEx ht =>
            simFig8HaltedRawStepC_compQFit hWin hLaw hPtF hnMin hℓ hq32 hk hW_min hqep_min
              C K idA idB Dh encPt encT decT lam t ht s hR hEx.1)
          (fun k s t hk hR hEx ht => by
            have h := simFig8HaltedRawStepC_sessChalQPred (qep := min qep (q + 4))
              hWin hLaw hPtF hnMin hℓ hq32 hW_min hqep_min C K Dh encPt encT decT lam idA idB k s t hk hR
              ⟨hEx.1, hMinIdem.symm ▸ hEx.2⟩ ht
            rwa [hMinIdem] at h)
      let ansPredIn' : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop := fun gq r =>
        ((OracleRangeCodec.codec (G := SessG ℓ) gq).encode r).length ≤ sessGameAnsBudget ℓ qep gq ∧
        SessHonestAns (sessRefuseCtCap ℓ) w gq r
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R_dyn)
      obtain ⟨Inv_x, hI, hS, hF⟩ :=
        dynOuterSess_f8_phases_closed hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam R_dyn hOps
          (shortAnsNonemptyAt_sessAllPrimCap hPtLe (fun pq => sessAllPrimCap ℓ pq.1) (fun pq => (sessionAllPrimCap_eq ℓ pq.1).le))
          (fun pq => (sessionAllPrimCap_eq ℓ pq.1) ▸ sessAllPrimCap_le_opCap ℓ pq.1)
          (fun _ => le_rfl) hAnsLo hAnsHi hNoI hNoS hNoF ((idA, idB), ()) (Q_sess ℓ n_red) ansPredIn'
          (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n_red) (sessFig8QPred ℓ n_red))
          (stageQBufOKWhere (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ) (sessQueryMaxF8 ℓ n_red) (sessFig8QPred ℓ n_red))
          (fun _ h => h) (stageQBufOKWhere_of_sessChalQDomWhere hw0 (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n_red))
          hLI hLS hLF hcI hcS hcF (fun k s => s.2 = (idA, idB) ∧ F8Reach ℓ q k s.1 ∧ Extra s.1)
          XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hReachI
          (fun k t s hk ht hR v hv => by
            obtain ⟨hTS, hR'⟩ := hOutM k t s hk ht hR v hv
            have hvFit : ValFitsW w (aEnc ℓ Pt) (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v.1 :=
              (compFitsW_val w (aEnc ℓ Pt) _ R_re.handle
                (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
                ⟨⟨f8Reach_valFitsW hWin.1 hℓ hq32 (by omega) hR.2.1,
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

/-- Default-parameter per-query-budget `#51` (`simFig8`) `SessAdv1Spec` closer on
`dynSessionRAMRedsTight`. -/
theorem dynSimFig8_sessAdv1Spec_closed_budget {ℓ w n_red qep q : ℕ} {Pt : Type}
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
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ)
      ansSess n_red
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q).simFig8
      (fun _ => True) (sessFig8QPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynSimFig8_sessAdv1Spec_closed_budget_at hWin hLaw hPtF hnMin hℓ hq32 hW ansSess hAns
    C K Dh encPt encT decT lam primImpl _ _ _

/-- Unconditional arbitrary-`q`, arbitrary-`qep`, slack-parameterized `#51` (`simFig8`)
`SessAdv1Spec` closer on `dynSessionRAMRedsTight`. -/
theorem dynSimFig8_sessAdv1Spec_closed_of_slack_at {ℓ w n_red qep q : ℕ} {Pt : Type}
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
    SessAdv1Spec ℓ Pt (SessG ℓ) (Fig8G Pt ℓ)
      (fun _ => nAns_sess) n_red
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8).simFig8
      (fun _ => True) (sessFig8QPred ℓ n_red) (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  dynSimFig8_sessAdv1Spec_closed_budget_at hWin hLaw hPtF hnMin hℓ hq32 hW
    (fun _ => nAns_sess) (fun gq => (sessGameAnsBudget_le_slack0_s4 hℓ gq).trans hnAns)
    C K Dh encPt encT decT lam primImpl hop2PrgParams hop2PrfParams xSFig8

end SlackCloser

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4SessSlack
