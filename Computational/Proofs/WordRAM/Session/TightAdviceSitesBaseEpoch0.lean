/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynOuterCoinCompiledTight / dynSessionRAMRedsTight appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import Red1StaticCap appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy  -- proof-setup: allow-public-import Red1CoinCap / Red1RelocCap / SessRelocBudget appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy / sessRelocBudget_tight33 appear in exported theorem types
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessCoinCapsOps
import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps
import Computational.Proofs.WordRAM.Session.SessCoinQueryClamp
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessPcCaps
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.SpkWidthCapOps
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceQC
import Computational.Proofs.WordRAM.Session.TightAdviceSharp
import Computational.Proofs.WordRAM.Session.TightAdviceSitesCore
import Computational.Proofs.WordRAM.Session.TightAdviceSpkSharp
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Sharp `2 ^ 33` (`1 GiB`) Coin & Site-Aware Reloc Caps for `epoch0Red` & `uniformStartRed`

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Specifications/` or `Theorems/`).

Uses `TightAdviceSharp` + `TightAdviceSpkSharp` per-opcode query lengths and sharp DR/SPQR
weights to sharpen both outer-coin reductions:
* **`epoch0Red`:** `Red1StaticCap 360000000 610000` (`b ≤ 360M`, `l ≤ 610k`), unlocking:
  - **`Red1CoinCap sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.coin1_M1_I`:**
    `360M + 10000 * 610k = 6,460,000,000 ≤ 8,500,000,000` (`2.04B` spare headroom!).
  - **Bonus `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`:**
    `L_min = 114` (`qSites ≤ 5,350`, `hSites ≤ 5,353`) → `relocBits ≤ 664.39M ≤ 1,620M`.
* **`uniformStartRed`:** `Red1StaticCap 315000000 505000` (`b ≤ 315M`, `l ≤ 505k`), unlocking:
  - **`Red1CoinCap sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.coin1_M1_I`:**
    `315M + 10000 * 505k = 5,365,000,000 ≤ 8,500,000,000` (`3.135B` spare headroom!).
  - **Bonus `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`:**
    `L_min = 114` (`qSites ≤ 4,429`, `hSites ≤ 4,432`) → `relocBits ≤ 567.04M ≤ 1,620M`.
-/

public section

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (posTy orE boolEq isSomeE otherE pGet pSet)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Costed (e2eSig e2eOps GhostStT PlainT B BV256 BV512 IdKey smQT smRT)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig Ty
  UniformSamplerTag Var atomicSamplers atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseEpoch0

open Computational.Proofs.E2E.Dsl.DrSessionSim (E2ECoinSamplers drDlArmC drIjArmC
  mkE2ECoinSamplers)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eChallContainsE e2eCorrAllowedE e2eEpMgmtE e2eGsB e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsMaxAcc
  e2eGsSetWin e2eGsSt e2eGsTy e2eGsWin e2eInTransitE e2eInWindowE e2eRecPos e2eRecTy e2eRecordE
  e2eSafeChE e2eSafeInjE e2eSendOKE e2eTrivialE ratchetKeyAdmissibleE recvResultAccE recvResultRejE
  smRCorrE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpCEps)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkAliceE initFixedSpkBobE
  initFixedSpkGsE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  coinE2ESamplers liftCompCoins liftExpr liftTy sessPureOp wk1Comp wk1Expr zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg (epoch0CorrOKE
  epoch0CrArmC epoch0FinishE epoch0IjArmC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted
  epoch0DistinguisherProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (dlArmTrackC
  epoch0HaltedFinishE epoch0OracleStepTrackC liftGsArmTrackC sendOrChallTrackC smRWireAE)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init (noAliceBelow10E r1CrArmC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartHaltedFinishE
  uniformStartRedHalted uniformStartRedHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (classifyQryE
  r1OracleStepTrackC sendArmC sendSomeContC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (wire_lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC asmExtWC
  concreteCompMapCfmCode concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.CoinUniformStartSessStaticOK
  (dynUniformStartRed_size_le_tight)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynIdKeyE elimDynComp instDynComp
  instDynExpr instDynExpr_liftStaticE liftStaticE pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynPatchInitOnlyRed elimDynInitOnlyRed
  instDynExpr_patchIdsInExpr_of_noIdPairLet mkInitOnlyDynRed patchIdPairBound patchIdPairExpr
  patchIdPairFst patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynOuterCoinCompiledTight
  dynOuterCoinParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC liftSessCoinBaseRed
  reSampEC sessCoinBaseIface sessCoinBaseReSampFn sessTblC)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_le_four_size
  compLitW_liftSessCoinBase_finish_le compLitW_liftSessCoinBase_handle_le
  compLitW_liftSessCoinBase_init_le compNodes_liftSessCoinBase_finish_le
  compNodes_liftSessCoinBase_handle_le compNodes_liftSessCoinBase_init_le)
open Computational.Proofs.WordRAM.Session.SessCoinCapsOps (redOps_sessSmallHmacOpB_of_spkCapOpB)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag
  sessCoinBaseQueryCodeTight_clamp_queryW)
open Computational.Proofs.WordRAM.Session.SessCoinQueryClamp (compReq_reSampAsm_clamp_eq
  compileComp_reSampAsm_clamp_eq compileRedB_reSampAsm_clamp_eq liftSessCoinBaseRed_queriesIn_small)
open Computational.Proofs.WordRAM.Session.SpkCompile (compileSessCoinBase)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SessStaticOK (compileSessCoinBase_spk_eq
  dynEpoch0Red_size_le_tight epoch0_desLen_rIn_le spkCoin_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC preReSampAtomicSampCode
  reSampEC_sessCoinBase_eq v1SessionRedsHaltedClamped_epoch0Red
  v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (dynEpoch0Red_capOps
  dynUniformStartRed_capOps)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessGameCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (mkSpkSessCoinParamsTight
  sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessPcCaps (spkSess_nativeRC_pcCaps)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_le_size spkSessDst spkSessFB
  spkSessHB spkSessTD spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.SpkWidthCapOps (spkCapOpB)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astExprM astCompM)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1CoinCap Red1RelocCap
  SessRelocBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (ExtCodeCLBy ExtOpLen
  asmExtCodeC_extCodeCLBy compLen_le_tightCompLen compOpW_liftC_le compOpW_mono compOpW_renameM
  compileRedB_tight_cap liftCompLen liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpWTight
  sessOpLenTight sessOpWTight sessSpqrSplit_extOpLen sessSpqrSplit_extWOp_tight tightCompLen
  tightCompLen_liftC_le tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (liftCompLen_renameM macroCompLen
  macroCompLen_mono macroExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (sessTbl_postLen6 sessTbl_postOpW0)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (relocTightPolicy
  sessRelocBudget_tight33)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (compOpW_elimDynComp_le_sharp_instDyn
  liftCompLen_elimDynComp_le_sharp_instDyn sessGrpTagLenSharp sessOpWTight_le_sharp
  sessSpqrTagLenSharp sessSymTagLenSharp sharpCW sharpEW sharpEW_sOpCurve sharpEW_sOpGrp
  sharpEW_sOpPtDec sharpEW_sOpPtEnc sharpEW_sOpPure sharpEW_sOpSpqr sharpEW_sOpSym
  sharpEW_sessCurveOp sharpEW_sessGroupOp sharpEW_sessPtDecOp sharpEW_sessPtEncOp
  sharpEW_sessPureOp sharpEW_sessSpqrKemOp sharpEW_sessSymOp sharpOpMacroLDyn sharpOpWCap
  sharpPureOpMacroLDyn sharpPureOpWCap sharpSampM)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesCore (codecCodeNoQHM_sessGameCodecCode
  compOpW_reSampC_eq compileRedB_sites_gen extNoQHM_sessSpqrExtCode noQHM_atomicSpqrStateSplitTbl
  noQHM_finishPCN noQHM_handlePCN noQHM_initPCN red1RelocCap_relocTight_of_static_and_lenRatio
  sampNoQHM_preReSampAtomicSampCode sessCoinBaseQueryCodeTight_qhLe)
open Computational.Proofs.WordRAM.Session.TightAdviceAstBridge (astCompM_liftCompCoins
  astCompM_renComp astCompM_wk1Comp astExprM_liftExpr astExprM_renExpr astExprM_wk1Expr
  cWeightForm_eq_ast liftE2ESpec)
open Computational.Proofs.WordRAM.Session.TightAdviceSpkSharp (liftOpMacroL_sessCoin_sharp_le
  liftSampMacroL_ptStblCoin_sharp_le sessCoinBaseQueryCodeTight_clamp_queryLBy_sharp
  sessCoinTagLenSharp)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight cWeight_anyM cWeight_bind
  cWeight_caseOpt cWeight_caseSum cWeight_consumeFirstM cWeight_eq_hide cWeight_findM cWeight_foldM
  cWeight_ite cWeight_iter cWeight_mapM cWeight_query cWeight_renComp cWeight_ret cWeight_sample
  cWeight_wk1Comp cwHide cwHide_def eWeight eWeight_add eWeight_and eWeight_anyB eWeight_appendL
  eWeight_bool eWeight_caseOpt eWeight_caseSum eWeight_cons eWeight_divK eWeight_eqN
  eWeight_eq_hide eWeight_findB eWeight_foldrB eWeight_fst eWeight_inl eWeight_inr eWeight_ite
  eWeight_len eWeight_letE eWeight_lt eWeight_mapB eWeight_modK eWeight_mulK eWeight_nat eWeight_nil
  eWeight_none eWeight_not eWeight_op eWeight_pair eWeight_renExpr eWeight_snd eWeight_some
  eWeight_sub eWeight_take eWeight_tconst eWeight_tget eWeight_tset eWeight_unit eWeight_var
  eWeight_wk1Expr ewHide ewHide_def ew_e2eAcceptE_le ew_e2eAfterCorrAllowedE_le
  ew_e2eChallContainsE_le ew_e2eCorrAllowedE_le ew_e2eEpMgmtE_le ew_e2eGsSetWin_le
  ew_e2eInWindowE_le ew_e2eRecordE_le ew_e2eSafeChE_le ew_e2eSafeInjE_le ew_e2eSendOKE_le
  ew_e2eTrivialE_le liftCompLen_le_macroCompLen liftOpMacroL liftQueryMacroL liftSampMacroL)

/-! ## §1. Generic Sharp Coin Closer (`spkCoin_sharp_of`) & Transfer Helpers -/

section GenericCoinSharp

private theorem tightCompLen_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (opL : O.Op → ℕ) (sL : ℕ) (qL : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      tightCompLen (I := reSampI I f) opL sL qL (reSampC f c) =
        tightCompLen (I := I) opL sL qL c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, tightCompLen]
      rw [tightCompLen_reSampC_eq f opL sL qL c, tightCompLen_reSampC_eq f opL sL qL k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, tightCompLen]
      have ih := tightCompLen_reSampC_eq f opL sL qL b
      omega

private theorem tightCompLen_dropSamplePtC_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opL : O.Op → ℕ) (sL : ℕ) (qL : J.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.LiftCompileSessPt.noSamp
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.isSamplePt c = true),
      tightCompLen opL sL (I := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withBaseSmp J)
          qL (dropSamplePtC c h) =
        tightCompLen opL sL (I := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J)
          qL c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s e, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      dsimp only [dropSamplePtC, tightCompLen]
      rw [tightCompLen_dropSamplePtC_eq opL sL qL c (Bool.and_eq_true_iff.mp h).1,
        tightCompLen_dropSamplePtC_eq opL sL qL k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      dsimp only [dropSamplePtC, tightCompLen]
      have ih := tightCompLen_dropSamplePtC_eq opL sL qL b h
      omega

private theorem compOpW_dropSamplePtC_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.withAtomicSmp J) Γ t)
      (h : Computational.Proofs.WordRAM.Session.LiftCompileSessPt.noSamp
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.isSamplePt c = true),
      compOpW opW (dropSamplePtC c h) = compOpW opW c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s e, h => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      dsimp only [dropSamplePtC, compOpW]
      rw [compOpW_dropSamplePtC_eq opW c (Bool.and_eq_true_iff.mp h).1,
        compOpW_dropSamplePtC_eq opW k (Bool.and_eq_true_iff.mp h).2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      dsimp only [dropSamplePtC, compOpW]
      have ih := compOpW_dropSamplePtC_eq opW b h
      omega

private theorem dynPatchInitOnlyRed_coinSharpWeight_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (qL : (withOpQ (coinOnlyIface ℓ Pt)
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)).Tag → ℕ)
    (hqOp : ∀ o, liftOpMacroL (sessTblC ℓ Pt C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => qL (.inl g)) o ≤ sharpOpMacroLDyn o)
    (hsW : ∀ s, liftSampMacroL (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
        75 (fun s' => qL (.inr (.inl s'))) s ≤ sharpSampM s)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
      G Cd rIn aIn aOut out)
    (hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init) :
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    let E := Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt)
    let tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam
    let stbl := Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt
    434 * (liftCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL R.init +
        liftCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL R.handle +
        liftCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤
      sharpCW sharpSampM Empty.elim R₀.init + sharpCW sharpSampM Empty.elim R₀.handle +
        sharpCW sharpSampM Empty.elim R₀.finish + 20000 := by
  intro R E tbl stbl
  have hqW : ∀ g, liftQueryMacroL (I := coinOnlyIface ℓ Pt)
      (fun g' => qL (.inr (.inr g'))) g ≤ Empty.elim g := fun g => Empty.elim g
  have hLI : liftCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL R.init ≤
      macroCompLen sharpOpMacroLDyn sharpSampM Empty.elim R₀.init + 42 := by
    dsimp only [R, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, liftCompLen]
    rw [liftCompLen_renameM]
    have hq1 : qFree tbl
        (Expr.fst (.v0 : Expr _ [Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy rIn] _)) = true := rfl
    have hq2 : qFree tbl
        (Expr.snd (.v1 : Expr _ [Computational.Proofs.WordRAM.Session.DynIdBase.IdsT ℓ Pt,
          Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy rIn] _)) = true := rfl
    rw [liftExprLen_of_qFree _ _ _ _ hq1, liftExprLen_of_qFree _ _ _ _ hq2]
    have hElim : liftCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL
        (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (patchIdsInComp R₀.init)) ≤
        macroCompLen sharpOpMacroLDyn sharpSampM Empty.elim R₀.init := by
      have h0 := liftCompLen_elimDynComp_le_sharp_instDyn (coinOnlyIface ℓ Pt) E
        (Computational.Proofs.ReductionDsl.OpQueryPad.primEmbR (sessPrimSpec ℓ Pt)) stbl 75
        qL sharpSampM Empty.elim hqOp hsW hqW
        defaultIdKey defaultIdKey (patchIdsInComp R₀.init)
      rw [hInst] at h0
      exact h0
    change tightExprLen sessOpLenTight (.fst .v0) +
        (tightExprLen sessOpLenTight (.snd .v1) +
          liftCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL
            (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (patchIdsInComp R₀.init)) + 6) + 6 ≤ _
    dsimp only [tightExprLen, Expr.v0, Expr.v1]
    omega
  have hLS : liftCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL R.handle ≤
      macroCompLen sharpOpMacroLDyn sharpSampM Empty.elim R₀.handle :=
    (liftCompLen_le_macroCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL R₀.handle).trans
      (macroCompLen_mono hqOp hsW hqW R₀.handle)
  have hLF : liftCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL R.finish ≤
      macroCompLen sharpOpMacroLDyn sharpSampM Empty.elim R₀.finish :=
    (liftCompLen_le_macroCompLen (coinOnlyIface ℓ Pt) E tbl stbl sessOpLenTight 75 qL R₀.finish).trans
      (macroCompLen_mono hqOp hsW hqW R₀.finish)
  have hWI : compOpW (sessOpWTight ℓ) R.init ≤ compOpW sharpOpWCap R₀.init := by
    refine (compOpW_mono (sessOpWTight_le_sharp hℓ) R.init).trans ?_
    dsimp only [R, dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, compOpW, exprOpW,
      Expr.v0, Expr.v1]
    rw [compOpW_renameM]
    have hElim := compOpW_elimDynComp_le_sharp_instDyn (I := coinOnlyIface ℓ Pt) defaultIdKey
      defaultIdKey (patchIdsInComp R₀.init)
    rw [hInst] at hElim
    omega
  have hWS : compOpW (sessOpWTight ℓ) R.handle ≤ compOpW sharpOpWCap R₀.handle :=
    compOpW_mono (sessOpWTight_le_sharp hℓ) R₀.handle
  have hWF : compOpW (sessOpWTight ℓ) R.finish ≤ compOpW sharpOpWCap R₀.finish :=
    compOpW_mono (sessOpWTight_le_sharp hℓ) R₀.finish
  dsimp only [sharpCW, cWeight]
  omega

private theorem spkCoin_sharp_of {ℓ w n q capB capL M : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hn : n < 2 ^ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRO : RedOps (fun o => spkCapOpB o = true) R)
    (hSz : R.size ≤ 7758016)
    (hrIn : (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn ≤
      1500)
    (hM : 434 * (liftCompLen (coinOnlyIface ℓ Pt)
          (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
          sessOpLenTight 75 sessCoinTagLenSharp R.init +
        liftCompLen (coinOnlyIface ℓ Pt)
          (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
          sessOpLenTight 75 sessCoinTagLenSharp R.handle +
        liftCompLen (coinOnlyIface ℓ Pt)
          (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
          sessOpLenTight 75 sessCoinTagLenSharp R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤ M)
    (hCapL : 4803 + M / 434 ≤ capL)
    (hCapB : 2085708 + M + 93096192 ≤ capB)
    (hMN : M ≤ 10 ^ 12) :
    Red1StaticCap capB capL (compileSessCoinBase w
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hP192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hwN : w ≤ 2 ^ 192 + 2 ^ 37 := by have : w < 2 ^ w := Nat.lt_two_pow_self; omega
  have hcap : wordCap w ≤ 2 ^ 192 + 2 ^ 37 := by unfold wordCap; omega
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let qc := sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0
  let sc := preReSampAtomicSampCode (J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) rfl w hw0
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let ECc := reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
    (asmExtCodeC sc (clampQueryCode coinSmallTag qc) concreteCompMapCfmCode)
  let Rl := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
  have hb := liftSessCoinBaseRed_queriesIn_small (redOps_sessSmallHmacOpB_of_spkCapOpB hRO)
  have hU : RedQueriesIn (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      (fun g => coinSmallTag g = true) Rl :=
    ⟨(queriesIn_reSampC f _ _).mpr hb.init, (queriesIn_reSampC f _ _).mpr hb.handle,
      (queriesIn_reSampC f _ _).mpr hb.finish⟩
  have hQW := sessCoinBaseQueryCodeTight_clamp_queryW (ℓ := ℓ) (Pt := Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hw0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hECW : ExtWC (2 ^ 192 + 2 ^ 37) ECc := by
    dsimp only [ECc]
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtWC _ _ _ (by omega) (atomicSampCodeR_W hw0 (by omega) hcap (by omega))
      ⟨hQW.primW⟩ (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtCodeCLBy (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      75 sessCoinTagLenSharp ECc := by
    dsimp only [ECc]
    rw [reSampEC_sessCoinBase_eq w hw0 (clampQueryCode coinSmallTag qc)]
    exact asmExtCodeC_extCodeCLBy _ _ (atomicSampCodeR_L (by omega) le_rfl)
      ((sessCoinBaseQueryCodeTight_clamp_queryLBy_sharp hw0).reSampQC f)
  have hEL : ExtOpLen sessOpLenTight E :=
    sessSpqrSplit_extOpLen C K Dh encPt encT decT lam hw64
  have hEW : ExtWOp (2 ^ 192 + 2 ^ 37) (sessOpWTight ℓ) E :=
    sessSpqrSplit_extWOp_tight C K Dh encPt encT decT lam hw64 (by omega) hwN
  have hPostL := sessTbl_postLen6 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)
    (Computational.Proofs.ReductionDsl.OpQueryPad.primEmbR (sessPrimSpec ℓ Pt)) sessOpLenTight
  have hPostW := sessTbl_postOpW0 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam)
    (Computational.Proofs.ReductionDsl.OpQueryPad.primEmbR (sessPrimSpec ℓ Pt)) (sessOpWTight ℓ)
  have hLI : compLen E ECc Rl.init ≤
      liftCompLen (coinOnlyIface ℓ Pt)
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
        sessOpLenTight 75 sessCoinTagLenSharp R.init := by
    refine (compLen_le_tightCompLen hEL hECL Rl.init).trans ?_
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (coinOnlyIface ℓ Pt)
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt))
      sessOpLenTight 75 sessCoinTagLenSharp _ _)
      (tightCompLen_liftC_le _
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        _ _ _ _ _ hPostL R.init)
  have hLS : compLen E ECc Rl.handle ≤
      liftCompLen (coinOnlyIface ℓ Pt)
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
        sessOpLenTight 75 sessCoinTagLenSharp R.handle := by
    refine (compLen_le_tightCompLen hEL hECL Rl.handle).trans ?_
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (coinOnlyIface ℓ Pt)
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt))
      sessOpLenTight 75 sessCoinTagLenSharp _ _)
      (tightCompLen_liftC_le _
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        _ _ _ _ _ hPostL R.handle)
  have hLF : compLen E ECc Rl.finish ≤
      liftCompLen (coinOnlyIface ℓ Pt)
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt)
        sessOpLenTight 75 sessCoinTagLenSharp R.finish := by
    refine (compLen_le_tightCompLen hEL hECL Rl.finish).trans ?_
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [tightCompLen_reSampC_eq]
    exact le_of_eq_of_le (tightCompLen_dropSamplePtC_eq
      (J := withOpQ (coinOnlyIface ℓ Pt)
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.ptStblC ℓ Pt))
      sessOpLenTight 75 sessCoinTagLenSharp _ _)
      (tightCompLen_liftC_le _
        (Computational.Proofs.ReductionDsl.OpQueryPad.coinEmb (sessPrimSpec ℓ Pt))
        _ _ _ _ _ hPostL R.finish)
  have hWI : compOpW (sessOpWTight ℓ) Rl.init ≤ compOpW (sessOpWTight ℓ) R.init := by
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.init
  have hWS : compOpW (sessOpWTight ℓ) Rl.handle ≤ compOpW (sessOpWTight ℓ) R.handle := by
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.handle
  have hWF : compOpW (sessOpWTight ℓ) Rl.finish ≤ compOpW (sessOpWTight ℓ) R.finish := by
    dsimp only [Rl, reSampR, liftSessCoinBaseRed, liftRed]
    rw [compOpW_reSampC_eq]; erw [compOpW_dropSamplePtC_eq]
    exact compOpW_liftC_le _ _ _ _ _ hPostW R.finish
  have hSzE : R.size = R.init.size + R.handle.size + R.finish.size := rfl
  have lI : compNodes Rl.init ≤ 32 * compNodes R.init := compNodes_liftSessCoinBase_init_le f R
  have lS : compNodes Rl.handle ≤ 32 * compNodes R.handle := compNodes_liftSessCoinBase_handle_le f R
  have lF : compNodes Rl.finish ≤ 32 * compNodes R.finish := compNodes_liftSessCoinBase_finish_le f R
  have sI := compNodes_le_size R.init
  have sS := compNodes_le_size R.handle
  have sF := compNodes_le_size R.finish
  have wI : compLitW Rl.init ≤ 3 * compLitW R.init := compLitW_liftSessCoinBase_init_le f R
  have wS : compLitW Rl.handle ≤ 3 * compLitW R.handle := compLitW_liftSessCoinBase_handle_le f R
  have wF : compLitW Rl.finish ≤ 3 * compLitW R.finish := compLitW_liftSessCoinBase_finish_le f R
  have zI := compLitW_le_four_size R.init
  have zS := compLitW_le_four_size R.handle
  have zF := compLitW_le_four_size R.finish
  have hLit : compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish ≤ 93096192 := by omega
  have cI := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Rl.init hU.init).1
  have cS := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Rl.handle hU.handle).1
  have cF := (compileComp_reSampAsm_clamp_eq w f coinSmallTag sc qc concreteCompMapCfmCode E
    Rl.finish hU.finish).1
  have hpc := spkSess_nativeRC_pcCaps (N := 2 ^ 192 + 2 ^ 37) (HB := spkSessHB n)
    (dst := spkSessDst) (xI := spkSessXI ℓ q n) (xS := spkSessXS ℓ q n) (xF := spkSessXF ℓ q n)
    hw0 (by omega) hwN (by omega) (by omega) (by omega)
    (by unfold spkSessFB; omega) (by unfold spkSessHB; omega) (by unfold spkSessDst; omega)
    E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl hrIn
    (by rw [cI]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cS]; change compLen E ECc _ + 1600 ≤ _; omega)
    (by rw [cF]; change compLen E ECc _ + 1600 ≤ _; omega)
  have qI : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl.init ≤
      16 * compNodes Rl.init :=
    spkCoin_compReq_le_nodes hw64 hw0 (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).init
  have qS : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl.handle ≤
      16 * compNodes Rl.handle :=
    spkCoin_compReq_le_nodes hw64 hw0 (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).handle
  have qF : compReq E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl.finish ≤
      16 * compNodes Rl.finish :=
    spkCoin_compReq_le_nodes hw64 hw0 (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).finish
  rw [compileSessCoinBase_spk_eq hw0 R]
  rw [compileRedB_reSampAsm_clamp_eq 35 w f coinSmallTag sc qc concreteCompMapCfmCode E Rl _ hU]
  have hReq :
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).init.dst +
        compReq E ECc Rl.init ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).step.dst +
        compReq E ECc Rl.handle ≤ 2 ^ 192 + 2 ^ 37 ∧
      (nativeRC E (reSampEC f (asmExtCodeC sc qc concreteCompMapCfmCode)) Rl
          (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).fin.dst +
        compReq E ECc Rl.finish ≤ 2 ^ 192 + 2 ^ 37 := by
    refine ⟨?_, ?_, ?_⟩
    · have hq : compReq E ECc Rl.init ≤ 16 * compNodes Rl.init := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qI
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]
      unfold spkSessDst; omega
    · have hq : compReq E ECc Rl.handle ≤ 16 * compNodes Rl.handle := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qS
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]
      unfold spkSessDst; omega
    · have hq : compReq E ECc Rl.finish ≤ 16 * compNodes Rl.finish := by
        dsimp only [ECc]; rw [← compReq_reSampAsm_clamp_eq]; exact qF
      dsimp only [nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
        Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN]
      unfold spkSessDst; omega
  refine compileRedB_tight_cap (N := 2 ^ 192 + 2 ^ 37) (cP := 1600)
    (Lbody := compLen E ECc Rl.init + compLen E ECc Rl.handle + compLen E ECc Rl.finish)
    (Wtot := (compLitW Rl.init + compLitW Rl.handle + compLitW Rl.finish) +
      (compOpW (sessOpWTight ℓ) Rl.init + compOpW (sessOpWTight ℓ) Rl.handle +
        compOpW (sessOpWTight ℓ) Rl.finish))
    (opW := sessOpWTight ℓ) E ECc Rl _
    (by omega) (by omega) hwN hEW hECW hpc hReq le_rfl le_rfl
    (by omega) (by omega) (by omega)

end GenericCoinSharp

/-! ## §2. Automated Sharp Weight Bounds for `epoch0Red` & `uniformStartRed` (`auto_ast`) -/

section SharpEpoch0Weights

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem instDynComp_patch_initEpoch0GsTrackC (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsTrackC
          (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) defaultIdKey defaultIdKey)) =
      Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB := by
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsTrackC,
    Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsWithPqrE2EC,
    liftCompCoins, initFixedSpkGsE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    idKeyPairLitE, idKeyLitE, liftExpr, patchIdsInComp, patchIdsInExpr, patchIdPairExpr,
    patchIdPairFst, patchIdPairBound, instDynComp, instDynExpr, dynIdKeyE]
  repeat rw [instDynExpr_liftStaticE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
  rfl

private theorem epoch0Init_sharp_cw_le (idA idB : IdentityKey) :
    sharpCW sharpSampM Empty.elim
      (Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB) ≤ 14000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  let sp := TightAdviceAstBridge.cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn
    sharpOpWCap sharpSampM Empty.elim
  let spE := liftE2ESpec (coinOnlyIface ℓ Pt) rfl sp
  have hLE := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem epoch0Handle_sharp_cw_le (q Δ qep : ℕ) :
    sharpCW sharpSampM Empty.elim
      (epoch0OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q Δ qep
        (Γ := [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.epoch0HaltedStTy ℓ Pt,
          liftTy (Pt := Pt) smQT]) .v0 .v1) ≤ 245000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  let sp := TightAdviceAstBridge.cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn
    sharpOpWCap sharpSampM Empty.elim
  let spE := liftE2ESpec (coinOnlyIface ℓ Pt) rfl sp
  have hLE := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  have hWEE := astExprM_wk1Expr spE
  have hWCE := astCompM_wk1Comp spE
  auto_ast

private theorem instDynComp_patch_unifInitEpoch0GsTrackC (idA idB : IdentityKey) :
    instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
      (patchIdsInComp
        (Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC
          (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) defaultIdKey defaultIdKey)) =
      Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB := by
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC,
    Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsWithPqrE2EC,
    liftCompCoins, initFixedSpkGsE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    idKeyPairLitE, idKeyLitE, liftExpr, patchIdsInComp, patchIdsInExpr, patchIdPairExpr,
    patchIdPairFst, patchIdPairBound, instDynComp, instDynExpr, dynIdKeyE]
  repeat rw [instDynExpr_liftStaticE]
  rw [instDynExpr_patchIdsInExpr_of_noIdPairLet _ idA idB _ rfl]
  rfl


private theorem unifInit_sharp_cw_le (idA idB : IdentityKey) :
    sharpCW sharpSampM Empty.elim
      (Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.initEpoch0GsTrackC
        (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB) ≤ 14000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  let sp := TightAdviceAstBridge.cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn
    sharpOpWCap sharpSampM Empty.elim
  let spE := liftE2ESpec (coinOnlyIface ℓ Pt) rfl sp
  have hLE := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  auto_ast

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem unifHandle_sharp_cw_le (q Δ qep : ℕ) :
    sharpCW sharpSampM Empty.elim
      (r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q Δ qep) ≤ 200000000 := by
  dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]
  let sp := TightAdviceAstBridge.cWeightSpec (O := AOps) (coinOnlyIface ℓ Pt) sharpOpMacroLDyn
    sharpOpWCap sharpSampM Empty.elim
  let spE := liftE2ESpec (coinOnlyIface ℓ Pt) rfl sp
  have hLE := astExprM_liftExpr (I' := coinOnlyIface ℓ Pt) rfl sp
  have hLC := astCompM_liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl sp
  have hWE := astExprM_wk1Expr sp
  have hWC := astCompM_wk1Comp sp
  have hRE := astExprM_renExpr sp
  have hRC := astCompM_renComp sp
  have hREE := astExprM_renExpr spE
  have hRCE := astCompM_renComp spE
  have hWEE := astExprM_wk1Expr spE
  have hWCE := astCompM_wk1Comp spE
  auto_ast

end SharpEpoch0Weights

/-! ## §5. Exported `2 ^ 33` (`1 GiB`) Caps for `epoch0Red` & `uniformStartRed` -/

section ExportedEpoch0

private theorem coin1_reloc33_of_nativeRC {ℓ w n q b l : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hSt : Red1StaticCap b l (compileSessCoinBase w
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R))
    (hbCap : b ≤ sessRelocBudget_tight33.tierM1_B)
    (hFit : b + 443 * l + 4929 * (l / 114) + 1409 * (l / 114 + 3) + 243518 ≤
      sessRelocBudget_tight33.tierM1_I) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (compileSessCoinBase w
        (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) := by
  dsimp only [compileSessCoinBase, mkSpkSessCoinParamsTight] at hSt ⊢
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    concreteCompMapCfmCode
  let Rl := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  have hcc := codecCodeNoQHM_sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  have hSites := compileRedB_sites_gen 35 w
    (extNoQHM_sessSpqrExtCode ℓ Pt C K Dh encPt encT decT lam w (noQHM_atomicSpqrStateSplitTbl ℓ Pt w))
    (sampNoQHM_preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight_qhLe ℓ Pt C K Dh encPt encT decT lam w hw0)
    Rl (nativeRC E EC Rl cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n)
      (spkSessXF ℓ q n))
    (noQHM_initPCN hcc _ _ _ _ _ _ _ _)
    (noQHM_handlePCN hcc _ _ _ _ _ _ _)
    (noQHM_finishPCN hcc _ _ _ _ _ _ _)
  exact red1RelocCap_relocTight_of_static_and_lenRatio hSt (by decide) hSites.2.2 hSites.2.1 hbCap hFit

/-- **Sharp raw static cap** (`360M` bits, `610k` instrs) for `epoch0Red` on
`dynOuterCoinCompiledTight` (defeq to `(dynSessionRAMRedsTight ...).epoch0Red`). -/
theorem epoch0Red_raw_cap {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1StaticCap 360000000 610000
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  dsimp only [dynOuterCoinCompiledTight, dynOuterCoinParamsTight]
  refine spkCoin_sharp_of (M := 262000000) hWin hn hℓ hPt hw0 _
    (dynEpoch0Red_capOps C K Dh encPt encT decT lam qep q)
    (dynEpoch0Red_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam)
    (epoch0_desLen_rIn_le hw0) ?_ (by decide) (by decide) (by decide)
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).epoch0Red
  have hEqR : R₀ = epoch0DistinguisherProgHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) := by
    dsimp only [R₀]
    rw [v1SessionRedsHaltedClamped_epoch0Red]
    unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]
  have hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [hEqR]
    exact instDynComp_patch_initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      defaultIdKey defaultIdKey
  have hB := dynPatchInitOnlyRed_coinSharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hℓ sessCoinTagLenSharp
    liftOpMacroL_sessCoin_sharp_le liftSampMacroL_ptStblCoin_sharp_le R₀ hInst
  have hFin : sharpCW (I := coinOnlyIface ℓ Pt) sharpSampM Empty.elim
      (.ret (epoch0HaltedFinishE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q) :
        Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
          [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step.epoch0HaltedStTy ℓ Pt, .bool] .bool) ≤
      1000000 := by
    dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
  have hI := epoch0Init_sharp_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
  have hH := epoch0Handle_sharp_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1)
    (Computational.Proofs.SessionCostedHalt.qepClamp qep q)
  refine hB.trans ?_
  rw [hEqR]
  dsimp only [epoch0DistinguisherProgHaltedReal]
  omega

/-- **Epoch0 1/2 (`epoch0Red`):** `Red1CoinCap tierM1_B coin1_M1_I`
(`b ≤ 360M ≤ 900M`, `l ≤ 610k` → `coinBits ≤ 6,460M ≤ 8,500M`). -/
theorem epoch0Red_coin33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1CoinCap sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.coin1_M1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red := by
  have hSt := epoch0Red_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
  have h1 := hSt.1
  have h2 := hSt.2
  dsimp only [Red1CoinCap, sessRelocBudget_tight33, SessRelocBudget.mkTight33]
  exact ⟨by omega, by omega⟩

/-- **Epoch0 1/2 bonus (`epoch0Red`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`
(`L_min = 114` → `qSites ≤ 5,350`, `hSites ≤ 5,353`, `relocBits ≤ 664.39M ≤ 1,620M`). -/
theorem epoch0Red_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).epoch0Red := by
  have hSt := epoch0Red_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
  dsimp only [dynOuterCoinCompiledTight, dynOuterCoinParamsTight] at hSt ⊢
  exact coin1_reloc33_of_nativeRC hw0 _ hSt (by decide) (by decide)

/-- **Sharp raw static cap** (`315M` bits, `505k` instrs) for `uniformStartRed` on
`dynOuterCoinCompiledTight` (defeq to `(dynSessionRAMRedsTight ...).uniformStartRed`). -/
theorem uniformStartRed_raw_cap {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1StaticCap 315000000 505000
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed := by
  have hn : n < 2 ^ 192 :=
    (wire_lt_two_pow_of_ramWidthOK hW).trans_le (Nat.pow_le_pow_right (by decide) hWin.2)
  dsimp only [dynOuterCoinCompiledTight, dynOuterCoinParamsTight]
  refine spkCoin_sharp_of (M := 216000000) hWin hn hℓ hPt hw0 _
    (dynUniformStartRed_capOps C K Dh encPt encT decT lam qep q)
    ((dynUniformStartRed_size_le_tight hWin hW hℓ C K Dh encPt encT decT lam).trans (by decide))
    (epoch0_desLen_rIn_le hw0) ?_ (by decide) (by decide) (by decide)
  let R₀ := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).uniformStartRed
  have hEqR : R₀ = uniformStartRedHaltedReal (Pt := Pt) C K Dh encPt encT decT
      defaultIdKey defaultIdKey lam ℓ q (Computational.Proofs.SessionCostedHalt.qepClamp qep q) := by
    dsimp only [R₀]
    rw [v1SessionRedsHaltedClamped_uniformStartRed]
    unfold uniformStartRedHalted; simp only [hℓ, ↓reduceIte]
  have hInst : instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
      defaultIdKey defaultIdKey (patchIdsInComp R₀.init) = R₀.init := by
    rw [hEqR]
    exact instDynComp_patch_unifInitEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      defaultIdKey defaultIdKey
  have hB := dynPatchInitOnlyRed_coinSharpWeight_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hℓ sessCoinTagLenSharp
    liftOpMacroL_sessCoin_sharp_le liftSampMacroL_ptStblCoin_sharp_le R₀ hInst
  have hFin : sharpCW (I := coinOnlyIface ℓ Pt) sharpSampM Empty.elim
      (.ret (uniformStartHaltedFinishE C K Dh encPt encT decT lam ℓ) :
        Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
          [Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.sessionHaltedStTy ℓ Pt, .bool] .bool) ≤
      500000 := by
    dsimp only [sharpCW, cWeight]; rw [cWeightForm_eq_ast]; auto_ast
  have hI := unifInit_sharp_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) defaultIdKey defaultIdKey
  have hH := unifHandle_sharp_cw_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1)
    (Computational.Proofs.SessionCostedHalt.qepClamp qep q)
  refine hB.trans ?_
  rw [hEqR]
  dsimp only [uniformStartRedHaltedReal]
  omega

/-- **Epoch0 2/2 (`uniformStartRed`):** `Red1CoinCap tierM1_B coin1_M1_I`
(`b ≤ 315M ≤ 900M`, `l ≤ 505k` → `coinBits ≤ 5,365M ≤ 8,500M`). -/
theorem uniformStartRed_coin33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1CoinCap sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.coin1_M1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed := by
  have hSt := uniformStartRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
  have h1 := hSt.1
  have h2 := hSt.2
  dsimp only [Red1CoinCap, sessRelocBudget_tight33, SessRelocBudget.mkTight33]
  exact ⟨by omega, by omega⟩

/-- **Epoch0 2/2 bonus (`uniformStartRed`):** `Red1RelocCap relocTightPolicy tierM1_B tierM1_I`
(`L_min = 114` → `qSites ≤ 4,429`, `hSites ≤ 4,432`, `relocBits ≤ 567.04M ≤ 1,620M`). -/
theorem uniformStartRed_reloc33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (dynOuterCoinCompiledTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).uniformStartRed := by
  have hSt := uniformStartRed_raw_cap hWin hW hℓ hPt C K Dh encPt encT decT lam hw0
  dsimp only [dynOuterCoinCompiledTight, dynOuterCoinParamsTight] at hSt ⊢
  exact coin1_reloc33_of_nativeRC hw0 _ hSt (by decide) (by decide)

/-- Combined `2 ^ 33` (`1 GiB`) `Red1CoinCap` + bonus `Red1RelocCap` bundle for both outer-coin
fields (`epoch0Red`, `uniformStartRed`) of `dynSessionRAMRedsTight`. -/
theorem dynOuterCoinReds_tight33 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
    let B := sessRelocBudget_tight33
    Red1CoinCap B.tierM1_B B.coin1_M1_I D.epoch0Red ∧
      Red1CoinCap B.tierM1_B B.coin1_M1_I D.uniformStartRed ∧
      Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.epoch0Red ∧
      Red1RelocCap relocTightPolicy B.tierM1_B B.tierM1_I D.uniformStartRed :=
  ⟨epoch0Red_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
    uniformStartRed_coin33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
    epoch0Red_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0,
    uniformStartRed_reloc33 hWin hW hℓ hPt C K Dh encPt encT decT lam hw0⟩

end ExportedEpoch0

end Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseEpoch0
