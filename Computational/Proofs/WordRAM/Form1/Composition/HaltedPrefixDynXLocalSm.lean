/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChStageKCOKDrSend
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCrArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmCloseKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOKProof
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPostKemKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindQencFits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvGlueMain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageArm
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageCall
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWitnessPremises
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXLocalSmAux
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Decoupled Local-`SM` `dynX` Bounds (`HaltedPrefixDynXLocalSm`, #67)

Untrusted, proofs only (`Computational/Proofs/`, standard Lean kernel foundations `std3`, zero
option raises). Proves `dynX_haltedStepLocalSmC_le`, `dynX_haltedStepLocalSmC_reach1_le`, and
`dynX_haltedStepLocalSmC_reach2_le` (`≤ 22000 * max R_orig.handlePre.cost R_orig.handlePost.cost +
485 * (nIO + 1)`) across all `w ∈ [64, 192]` via decoupled `(epMax := u, k_sh := 2 * u,
k_gs := 4 * u + 4)` step-fuel assembly, together with closed `0`-binder `X25519Pt` Regime A
(`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`) witnesses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXLocalSm

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow natToBits ramTime)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit bhE2ECostBudgetByKindN e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG bhGame modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (B BV512 Env Expr Iface Ops Sig Ty Var atomicBaseSamplers atomicE2EOps
  atomicPureOps atomicSig e2eKeyIndTargetIface smQT smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted
  redsHalted)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eInTransitE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (chArgAtomicTy prepLocalSmE2EE
  trArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (dlCoreUnlifted e2eDlArgT e2eR1T
  e2eR2T e2eR3T e2eTTop gsAtomicTy haltedDrCrArmC haltedDrDlArmC haltedDrIjArmC haltedDrRecvTailC
  ijCoreUnlifted runLiftedDlCore runLiftedIjCore smRecvTailTy wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drTrSendStageC
  e2eChInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (drvHaltedTy)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed kemTrackT
  nextKemCandC stepKemFailSendC stepKemFailSendPairC stepPostKemSendE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (liftC)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat aExpr sat_mono
  valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpSer_bits
  sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep (sat_shpOf shpOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose (postKem17_le_postKemB17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChStageKCOKDrSend
  (chStage_kcok_of_drSend)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCrArmKCOK (runLiftedCrCore_kcok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmCloseKCOK (dlPostB_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmFullKCOK (dlArmB dlArmB_eq
  dlCBw_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlArmKCOK (dlCtx dlEps5 get_wk5Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostKEOK (dlTripT findRev_min_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDlPostTrKEOK (dlBraidW dlPostB
  kemOnDeliverPost_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK (BqBraid17
  drReceiveBudget17 drReceiveKCOK_xq17 spqrQryOK_braidRecv_xq17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvKCOK (DrReceiveKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK (DrSendKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOKProof (drSendBds
  drSendKCOK_17_true)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.renComp KCOK.ret KCOK.sample_bv256 KEOK.conseq KEOK.renExpr
  isPure_liftE2E liftPureAtomicExpr pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendKCOKProof (finB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishSendSlots (NextCandKCOK
  PostKemKEOK candT trInT trShpLoose)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert (KEOK.post_and_ksupp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK (filterB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK (prepB prepFuel
  prepOuterB prepOuterB_le_1000_prepCost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm (GsAllWF RecvTailCtPre asmB
  gsTrans_of_stepArmPre)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (FinFuel GlueHyps InlFuel
  PrepFuel StepPre TopFuel TrackFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA (inlFuel topFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin (finFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst (dlArmBudget17
  negInitBudget17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (RecvTailCtLe stepQepC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack (trackFuel trackK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK (ijCtx ijEps6 ijRefCtx
  ijRk_keok keok_orE rk_isSome)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjLeavesKEOK (dlAcc_keok
  ijAcc_keok_gen ijLeafCtx ijTriv_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (DlGateOK DlRecOK
  blobEq_rec_le blobEq_rec_le_w dlCB dlCBw dlGateOK_of_fits ghostSnap_pGet inTransit_mem
  keok_liftPure_aExpr_dyn loopX_le_of_mem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (env_eta_cons kSupp_of_nf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPostKemKEOK (postKemB postKem_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindQencFits (fits_of_ramWidthOK
  smQenc_valFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore (haltedStepCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindReachSem kindReachShp
  kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre (recvTailCtPre_holds)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK (BqRk17 crArmBudget17
  ijArmBudget17 ijArmBudget17_eq recvTailBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose (postKemB17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmKCOK (chArmKCOK_of_stage
  sendArmKCOK_of_stage trArmKCOK_of_stage)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendStageLeaves (epMgmt_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC rkPureOpW rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.caseOpt KEOK.pair caps_kindUniformShp compKindQueryCode17 ghostSnapWFW_mono
  kindSessHShp_le kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness (spqrQryOK_negInit_xq17_sharp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvGlueMain (spqrRecvKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (gsTransWF_cost_regimeA)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue (SessArmOK trackE_shp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh (trShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (StepArmPre armCtx prepE
  stOps stepArmPre_cons stepCtx tagE topE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose (trArm_candB_le
  trArm_hBraid17 trArm_nextCand17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmKCOKProof (TrStgPost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageArm (TrQs trQs_none trQs_some
  trRs_guard trεR trεT)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageCall (trStage_kcok_of_ep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWalkC (pureE? pureE?_spec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp (xq17_io_op_cap_le
  xqOpK_checkRatchetKeyOnCurve)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (PrefixTrackAInv
  tightLiftSiteD0)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXLocalSmAux (cspec_haltedStepLocalSmGenC_of_kind_dynX
  redsHalted_prefixRed_min_handle_cost_ge_dl_prep scrubDrvForKind)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (PrefixReach1Inv
  PrefixReach2Inv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalPreInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixStateSem
  prefixReach1_iff prefixReach2_iff prefixReachShp prefixUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (exprFitsW_of_isWireOnly
  exprWork_of_noOpExpr isWireOnly noOpExpr)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

/-! ## §1. Shape, Semantics, & `EnvFitsW` Bridge on `scrubDrvForKind` -/

private theorem sat_kindUniform_of_prefixUniform {S₀ : Sig}
    (enc : (b : S₀.Base) → S₀.den b → List Bool)
    {w₁ w₂ b₁ b₂ l₁ l₂ n₁ n₂ : ℕ}
    (hw : w₁ ≤ w₂) (hb : b₁ ≤ b₂) (hl : l₁ ≤ l₂) (hn : n₁ ≤ n₂) :
    ∀ (t : Ty S₀) (x : t.denote),
      Sat enc t (prefixUniformShp w₁ b₁ l₁ n₁ t) x →
      Sat enc t (kindUniformShp w₂ b₂ l₂ n₂ t) x
  | .base _, _, hx => ⟨hx.1.trans hw, hx.2.trans hb⟩
  | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, hx => hx.trans hn
  | .opt _, none, _ => trivial
  | .opt t, some v, hx => sat_kindUniform_of_prefixUniform enc hw hb hl hn t v hx
  | .prod t u, (x, y), hx =>
      ⟨sat_kindUniform_of_prefixUniform enc hw hb hl hn t x hx.1,
       sat_kindUniform_of_prefixUniform enc hw hb hl hn u y hx.2⟩
  | .sum t _, .inl x, hx => sat_kindUniform_of_prefixUniform enc hw hb hl hn t x hx
  | .sum _ u, .inr y, hy => sat_kindUniform_of_prefixUniform enc hw hb hl hn u y hy
  | .list t, _, hx =>
      ⟨hx.1.trans hl,
       fun v hv => sat_kindUniform_of_prefixUniform enc hw hb hl hn t v (hx.2 v hv)⟩
  | .tbl t, m, hx => fun i => sat_kindUniform_of_prefixUniform enc hw hb hl hn t (m i) (hx i)

private theorem sat_empty_list_kindUniform {S₀ : Sig}
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (t : Ty S₀) :
    Sat enc (.list t) (kindUniformShp 500 (2 ^ 17) 0 0 (.list t)) [] :=
  ⟨le_rfl, fun _ h => nomatch h⟩

private theorem sat_kindReachShp_scrub {S : Setup} {ℓ nIO u : ℕ} {Pt : Type} [BitCodec Pt]
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s) :
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (4 * u + 4)) (scrubDrvForKind S ℓ Pt s) := by
  let K := 4 * u + 4
  have huK : u ≤ K := by omega
  have h2uK : 2 * u ≤ K := by omega
  have h2u32 : 2 * u + 2 ^ 32 ≤ K + 2 ^ 32 := by omega
  have hsm := fun (t : Ty (atomicSig ℓ Pt)) (x : t.denote) hx =>
    sat_kindUniform_of_prefixUniform (aEnc ℓ Pt) (le_refl 500) (le_refl (2 ^ 17)) h2uK
      (le_refl (2 ^ 32)) t x hx
  have hgs := fun (t : Ty (atomicSig ℓ Pt)) (x : t.denote) hx =>
    sat_kindUniform_of_prefixUniform (aEnc ℓ Pt) (le_refl (2 * ℓ + 2 ^ 21))
      (le_refl (18 * ℓ + 2 ^ 25)) h2uK (le_refl (K + 2 ^ 32)) t x hx
  have hkt := fun (t : Ty (atomicSig ℓ Pt)) (x : t.denote) hx =>
    sat_kindUniform_of_prefixUniform (aEnc ℓ Pt) (le_refl (2 * ℓ + 130000))
      (le_refl (18 * ℓ + 2 ^ 21)) h2uK h2u32 t x hx
  obtain ⟨⟨⟨hP, hB, hO, _⟩, hC, hA, hI, hM, _, _⟩, hS⟩ := hShp
  refine ⟨⟨⟨⟨hP.1.trans h2uK, fun x hx => hsm _ x (hP.2 x hx)⟩,
            ⟨hB.1.trans h2uK, fun x hx => hsm _ x (hB.2 x hx)⟩,
            ⟨hO.1.trans h2uK, fun x hx => hsm _ x (hO.2 x hx)⟩,
            ⟨Nat.zero_le K, fun _ h => nomatch h⟩⟩,
          ⟨hC.1.trans h2uK, fun x hx => hsm _ x (hC.2 x hx)⟩,
          ⟨⟨hA.1.1.trans h2uK, fun x hx => hsm _ x (hA.1.2 x hx)⟩,
           ⟨hA.2.1.trans h2uK, fun x hx => hsm _ x (hA.2.2 x hx)⟩⟩,
          ⟨hI.1.trans huK, fun d hd => by
            have hd0 := hI.2 d hd
            exact ⟨hsm _ _ hd0.1, hsm _ _ hd0.2.1, hsm _ _ hd0.2.2.1,
              hsm _ _ hd0.2.2.2.1, hsm _ _ hd0.2.2.2.2.1, hgs _ _ hd0.2.2.2.2.2⟩⟩,
          ⟨hM.1.trans huK, fun x hx => hsm _ x (hM.2 x hx)⟩,
          ⟨trivial, sat_empty_list_kindUniform _ _, sat_empty_list_kindUniform _ _,
            sat_empty_list_kindUniform _ _, sat_empty_list_kindUniform _ _,
            sat_empty_list_kindUniform _ _, sat_empty_list_kindUniform _ _,
            sat_empty_list_kindUniform _ _, sat_empty_list_kindUniform _ _,
            sat_empty_list_kindUniform _ _, sat_empty_list_kindUniform _ _⟩,
          ⟨trivial, trivial⟩⟩,
        ⟨hS.1.trans huK, fun sh hsh => by
          have hsh0 := hS.2 sh hsh
          exact ⟨hkt _ _ hsh0.1, hsh0.2.1.trans h2uK, hsh0.2.2⟩⟩⟩

private theorem sessArmOK_2u_of_prefix {S : Setup} {ℓ nIO u : ℕ} {b : QueryBudget} {qStart : ℕ}
    {Pt : Type} [BitCodec Pt] {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s)
    (hSem : PrefixStateSem S ℓ b qStart u s) :
    ∀ sh ∈ s.2, SessArmOK ℓ (2 * u) sh := by
  intro sh hsh
  have hsh0 := hShp.2.2 sh hsh
  refine ⟨⟨sat_kindUniform_of_prefixUniform (aEnc ℓ Pt) le_rfl le_rfl le_rfl le_rfl _ _ hsh0.1,
    hsh0.2.1, hsh0.2.2⟩, hSem.2.2.2 sh hsh⟩

private theorem caps_kindReachShp_of_fits (S : Setup) (ℓ nIO w K : ℕ) (hWin : RAMWordWindow w)
    (hFK : Fits w (K + 2 ^ 34))
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23))) {Pt : Type} :
    Caps w (Ty.prod (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt)
      (.list (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.sessHTy ℓ Pt)))
      (kindReachShp S ℓ nIO K) := by
  have hw64 : 64 ≤ w := hWin.1
  have h16w : 1024 ≤ 16 * w := by omega
  have hBound : ∀ x, x ≤ 1024 * (nIO + 4 * ℓ + 8388608) → Fits w x := fun x hx =>
    fits_mono hFw (hx.trans (by
      have e23 : (2 : ℕ) ^ 23 = 8388608 := by decide
      rw [e23]
      exact Nat.mul_le_mul_right _ h16w))
  have hfK : Fits w K := fits_mono hFK (by omega)
  have hf32 : Fits w (2 ^ 32) := fits_mono hFK (by omega)
  have hfK32 : Fits w (K + 2 ^ 32) := fits_mono hFK (by omega)
  have hf0 : Fits w 0 := fits_mono hFK (Nat.zero_le _)
  have hf17 : Fits w (2 ^ 17) := hBound _ (by omega)
  have hfn17 : Fits w (nIO + 2 ^ 17) := hBound _ (by omega)
  have hf25 : Fits w (18 * ℓ + 2 ^ 25) := hBound _ (by omega)
  have hf21 : Fits w (18 * ℓ + 2 ^ 21) := hBound _ (by omega)
  have hfhw : Fits w (9 * (2 * ℓ + 130000) + 1) := hBound _ (by omega)
  have hsm := fun (t : Ty (atomicSig ℓ Pt)) =>
    caps_kindUniformShp (szCap := 500) hf17 hfK hf32 t
  refine ⟨⟨⟨⟨hfK, hsm _⟩, ⟨hfK, hsm _⟩, ⟨hfK, hsm _⟩,
            ⟨hfK, hsm _, caps_kindUniformShp (szCap := nIO + 500) hfn17 hfK hf32 _, hsm _⟩⟩,
          ⟨hfK, hsm _⟩, ⟨⟨hfK, hsm _⟩, ⟨hfK, hsm _⟩⟩,
          ⟨hfK, hsm _, hsm _, hsm _, hsm _, hsm _,
            caps_kindUniformShp (szCap := 2 * ℓ + 2 ^ 21) hf25 hfK hfK32 _⟩,
          ⟨hfK, hsm _⟩,
          caps_kindUniformShp (szCap := 500) hf17 hf0 hf0 _,
          ⟨trivial, trivial⟩⟩,
        ⟨hfK, caps_kindUniformShp (szCap := 2 * ℓ + 130000) hf21 hfK hfK32 _,
          hfK, hfhw, trivial⟩⟩

/-! ## §2. `natToBits` Monotonicity & Saturating Query Witness -/

private theorem natToBits_length_mono : ∀ {a b : ℕ}, a ≤ b →
    (natToBits a).length ≤ (natToBits b).length := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b hab
      cases a with
      | zero => simp [natToBits]
      | succ k =>
          cases b with
          | zero => omega
          | succ m =>
              unfold natToBits
              simp only [List.length_cons]
              exact Nat.succ_le_succ (ih ((k + 1) / 2)
                (Nat.div_lt_self (Nat.succ_pos k) (by decide))
                (Nat.div_le_div_right hab))

private theorem flatMap_pair_length (xs : List Bool) :
    (xs.flatMap fun b => [true, b]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
      change (true :: _ :: tl.flatMap fun b => [true, b]).length = 2 * (tl.length + 1)
      simp only [List.length_cons, ih]
      omega

private theorem encode_nat_length_mono {a b : ℕ} (h : a ≤ b) :
    (BitCodec.encode a).length ≤ (BitCodec.encode b).length := by
  change (((natToBits a).flatMap fun x => [true, x]) ++ [false, false]).length ≤
    (((natToBits b).flatMap fun x => [true, x]) ++ [false, false]).length
  simp only [List.length_append, flatMap_pair_length]
  have hm := natToBits_length_mono h
  omega

private theorem sm_query_clamped_witness {S : Setup} {ℓ nIO w i u : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hWin : RAMWordWindow w) (hFitIO : Fits w nIO)
    (sq : (SessG ℓ).Domain)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO) :
    let i_c := min i (2 ^ (w - 2))
    let ix := min i_c (u + 1)
    (∃ t' : (BhG S ℓ).Domain,
      (BitCodec.encode t').length ≤ nIO ∧
        (e2eTargetGameCodecSat S ℓ Pt w).qenc t' = .inr (ix, smQenc sq)) ∧
      ValFitsW w (aEnc ℓ Pt) (.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))) (ix, smQenc sq) := by
  intro i_c ix
  have hix_ic : ix ≤ i_c := Nat.min_le_left _ _
  have hic_i : i_c ≤ i := Nat.min_le_left _ _
  have hic_pow : i_c ≤ 2 ^ (w - 2) := Nat.min_le_right _ _
  have hix_i : ix ≤ i := hix_ic.trans hic_i
  have hix_pow : ix ≤ 2 ^ (w - 2) := hix_ic.trans hic_pow
  have henc_in : ∀ j, (BitCodec.encode (.inr (j, sq) : (BhG S ℓ).Domain)).length =
      1 + ((BitCodec.encode j).length + (BitCodec.encode sq).length) := by
    intro j
    have hb : (bhGame S ℓ).encQ (.inr (j, sq)) =
        true :: (BitCodec.encode j ++ BitCodec.encode sq) := rfl
    change ((bhGame S ℓ).encQ (.inr (j, sq))).length = _
    rw [hb, List.length_cons, List.length_append]
    omega
  have ht' : (BitCodec.encode (.inr (ix, sq) : (BhG S ℓ).Domain)).length ≤ nIO := by
    rw [henc_in ix]
    have ht0 := ht
    rw [henc_in i] at ht0
    have hj := encode_nat_length_mono hix_i
    omega
  have hsq_le : (BitCodec.encode sq).length ≤ nIO := by
    have ht0 := ht
    rw [henc_in i] at ht0
    omega
  have hqenc : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr (ix, sq)) = .inr (ix, smQenc sq) := by
    change Sum.inr (min ix (2 ^ (w - 2)), smQenc sq) = .inr (ix, smQenc sq)
    rw [Nat.min_eq_left hix_pow]
  have hw64 : 64 ≤ w := hWin.1
  have hFitIx : Fits w ix := by
    unfold Fits
    exact lt_of_le_of_lt hix_pow (Nat.pow_lt_pow_right (by decide) (by omega))
  exact ⟨⟨.inr (ix, sq), ht', hqenc⟩, hFitIx, smQenc_valFitsW sq (fits_mono hFitIO hsq_le)⟩

/-! ## §3. Padded `QueryBudget` Side Conditions & Tight `22000 * M_min + 485 * (nIO + 1)` Budget Closer -/

private def padQueryBudget (b : QueryBudget) (K : ℕ) : QueryBudget :=
  { q_ro := b.q_ro
    q_roRoot := b.q_roRoot
    q_total := b.q_total + (K + 1)
    q_on := min b.q_on b.q_total }

private theorem padQueryBudget_q_total (b : QueryBudget) (K : ℕ) :
    (padQueryBudget b K).q_total = b.q_total + (K + 1) := rfl

private theorem padQueryBudget_q_on (b : QueryBudget) (K : ℕ) :
    (padQueryBudget b K).q_on = min b.q_on b.q_total := rfl

private theorem onlineClampedBudget_padQueryBudget_q_total (b : QueryBudget) (K : ℕ) :
    (onlineClampedBudget (padQueryBudget b K)).q_total = (onlineClampedBudget b).q_total := by
  dsimp only [onlineClampedBudget]
  rw [padQueryBudget_q_total, padQueryBudget_q_on]
  omega

private theorem min_q_on_q_total_padQueryBudget (b : QueryBudget) (K : ℕ) :
    min (padQueryBudget b K).q_on (padQueryBudget b K).q_total = min b.q_on b.q_total := by
  rw [padQueryBudget_q_total, padQueryBudget_q_on]
  omega

private theorem kindQTot_padQueryBudget_eq (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (K : ℕ) :
    kindQTot (padQueryBudget b K) qStart qs = kindQTot b qStart qs + (K + 1) := by
  unfold kindQTot
  rw [padQueryBudget_q_total]
  omega

private theorem prepB_padQueryBudget_eq (b : QueryBudget) (K nIO : ℕ) :
    prepB (padQueryBudget b K) nIO = prepB b nIO := by
  unfold prepB prepOuterB
  rw [onlineClampedBudget_padQueryBudget_q_total]

private theorem haltedStepLocalSmGenC_congr_q_total (S : Setup) {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt)
    {b₁ b₂ : QueryBudget} (hb : b₁.q_total = b₂.q_total)
    (qStart qInst qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (PrefixExecSigmaTy S ℓ Pt))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (smQT (ℓ := ℓ) (Pt := Pt))) :
    haltedStepLocalSmGenC ops I₀ hsmp b₁ qStart qInst qep σHE idxE sqE =
      haltedStepLocalSmGenC ops I₀ hsmp b₂ qStart qInst qep σHE idxE sqE := by
  unfold haltedStepLocalSmGenC
  rw [hb]

private theorem ha_lt_of_ramWidthOK {w T m : ℕ} (h : RAMWidthOK w T m) :
    (T + m + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at h
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _)
    (Nat.pow_le_pow_right (by decide) h)

private theorem modelRAMTime_lb (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) :
    2 ^ 16 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
      ((Finset.range qStart).sup qs) qep ℓ +
      1024 * ((kindQTot b qStart qs + 1) * (sessionIOBound ℓ qep n + 1)) ≤
    modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
  dsimp only [modelRAMTime, kindQTot, ramTime, ramTimeK, ramQueryIOK, ramTime0]
  exact Nat.le_add_right _ _

private theorem modelRAMTimeByKind_lb (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) :
    2 ^ 16 * bhE2ECostBudgetByKindN S b qStart (∑ i ∈ Finset.range qStart, qs i)
      ((Finset.range qStart).sup qs) qep ℓ +
      1024 * ((kindQTot b qStart qs + 1) * (sessionIOBound ℓ qep n + 1)) ≤
    modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
  dsimp only [modelRAMTimeByKind, kindQTot, ramTime, ramTimeK, ramQueryIOK, ramTime0]
  exact Nat.le_add_right _ _

private theorem four_qTot_arith_split {qTot M K nIO w : ℕ}
    (hM : 3639045260288 * qTot ≤ M)
    (hK : 283467842560 * qTot ≤ K)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hlt : (2 * (M + K) + nIO + 1) * (w + 1) < 2 ^ w) :
    4 * qTot + 10 ≤ 2 ^ 144 := by
  have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
  rw [e144]
  by_cases hw190 : w ≤ 190
  · have hp : 2 ^ w ≤ 2 ^ 190 := Nat.pow_le_pow_right (by decide) hw190
    have e190 : (2 : ℕ) ^ 190 =
        1569275433846670190958947355801916604025588861116008628224 := by norm_num
    rw [e190] at hp
    have h65 : (2 * (M + K)) * 65 ≤ (2 * (M + K) + nIO + 1) * (w + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · by_cases hw191 : w = 191
    · subst hw191
      have e191 : (2 : ℕ) ^ 191 =
          3138550867693340381917894711603833208051177722232017256448 := by norm_num
      rw [e191] at hlt
      omega
    · have hwEq : w = 192 := by omega
      subst hwEq
      have e192 : (2 : ℕ) ^ 192 =
          6277101735386680763835789423207666416102355444464034512896 := by norm_num
      rw [e192] at hlt
      omega

private theorem four_qTot_arith_unsplit {qTot b_tot Q_on M K nIO w : ℕ}
    (hb : b_tot < 2 ^ 129)
    (hQon : qTot ≤ b_tot + Q_on)
    (hM : 1961256551424 * qTot ≤ M)
    (hK : 1677788708864 * Q_on + 283467842560 * qTot ≤ K)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hlt : (2 * (M + K) + nIO + 1) * (w + 1) < 2 ^ w) :
    4 * qTot + 10 ≤ 2 ^ 144 := by
  have e129 : (2 : ℕ) ^ 129 = 680564733841876926926749214863536422912 := by norm_num
  have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
  rw [e129] at hb
  rw [e144]
  by_cases hw190 : w ≤ 190
  · have hp : 2 ^ w ≤ 2 ^ 190 := Nat.pow_le_pow_right (by decide) hw190
    have e190 : (2 : ℕ) ^ 190 =
        1569275433846670190958947355801916604025588861116008628224 := by norm_num
    rw [e190] at hp
    have h65 : (2 * (M + K)) * 65 ≤ (2 * (M + K) + nIO + 1) * (w + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · by_cases hw191 : w = 191
    · subst hw191
      have e191 : (2 : ℕ) ^ 191 =
          3138550867693340381917894711603833208051177722232017256448 := by norm_num
      rw [e191] at hlt
      omega
    · have hwEq : w = 192 := by omega
      subst hwEq
      have e192 : (2 : ℕ) ^ 192 =
          6277101735386680763835789423207666416102355444464034512896 := by norm_num
      rw [e192] at hlt
      omega

private theorem bhE2ECostBudget_lb_btot (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    2 ^ 10 * (b.q_total + qStart + qDR + 1) * b.q_total ≤
      bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
  dsimp only [bhE2ECostBudget]
  have h1 : b.q_total ≤ b.q_total + min b.q_total S.N_opk_tot +
      min qStart (min b.q_total S.N_send_tot) + qInst + Nat.log 2 qep +
      10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
        min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) + maxForwardJumps + ℓ + 1 := by
    generalize Nat.log 2 qep = lg; generalize maxForwardJumps = mfj; omega
  exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)

private theorem bhE2ECostBudget_lb_mfj (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    2 ^ 10 * (b.q_total + qStart + qDR + 1) * 25001 ≤
      bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
  have hmfj : maxForwardJumps = 25000 := rfl
  dsimp only [bhE2ECostBudget]
  rw [hmfj]
  have h1 : 25001 ≤ b.q_total + min b.q_total S.N_opk_tot + min qStart (min b.q_total S.N_send_tot) +
      qInst + Nat.log 2 qep +
      10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
        min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) + 25000 + ℓ + 1 := by
    generalize Nat.log 2 qep = lg; omega
  exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)

private theorem bhE2ECostBudgetByKindN_lb_mfj (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) :
    2 ^ 10 * (min b.q_on b.q_total + qStart + qDR + 1) * 25001 ≤
      bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  have hmfj : maxForwardJumps = 25000 := rfl
  dsimp only [bhE2ECostBudgetByKindN]
  rw [hmfj]
  let M_on := min b.q_on b.q_total
  have h1 : 25001 ≤ M_on + min M_on S.N_opk_tot + min qStart (min M_on S.N_send_tot) +
      qInst + Nat.log 2 qep +
      10 * (min M_on S.N_id + min M_on S.N_spk_tot +
        min M_on S.N_send_tot + min M_on S.N_recv_tot) + 25000 + ℓ + 1 := by
    generalize Nat.log 2 qep = lg; omega
  exact le_trans (Nat.mul_le_mul_left _ h1) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem bhE2ECostBudgetSplit_lb_mfj (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    2 ^ 11 * (b.q_total + qStart + qDR + 1) * 25001 ≤
      bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ := by
  have hmfj : maxForwardJumps = 25000 := rfl
  dsimp only [bhE2ECostBudgetSplit]
  rw [hmfj]
  let M_on := min b.q_on b.q_total
  have h1 : 25001 ≤ M_on + min M_on S.N_opk_tot + min qStart (min M_on S.N_send_tot) +
      qInst + Nat.log 2 qep +
      10 * (min M_on S.N_id + min M_on S.N_spk_tot +
        min M_on S.N_send_tot + min M_on S.N_recv_tot) + 25000 + ℓ + 1 := by
    generalize Nat.log 2 qep = lg; omega
  exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)

private theorem bhE2ECostBudgetMin_lb_qInst (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) :
    2 ^ 10 * (b.q_total + qStart + qDR + 1) * (qInst + ℓ + 1) ≤
      bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · dsimp only [bhE2ECostBudget]
    have h1 : qInst + ℓ + 1 ≤ b.q_total + min b.q_total S.N_opk_tot +
        min qStart (min b.q_total S.N_send_tot) + qInst + Nat.log 2 qep +
        10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
          min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) + maxForwardJumps + ℓ + 1 := by
      generalize Nat.log 2 qep = lg; generalize maxForwardJumps = mfj; omega
    exact le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_add_right _ _)
  · dsimp only [bhE2ECostBudgetSplit]
    let M_on := min b.q_on b.q_total
    have h1 : qInst + ℓ + 1 ≤ M_on + min M_on S.N_opk_tot +
        min qStart (min M_on S.N_send_tot) + qInst + Nat.log 2 qep +
        10 * (min M_on S.N_id + min M_on S.N_spk_tot +
          min M_on S.N_send_tot + min M_on S.N_recv_tot) + maxForwardJumps + ℓ + 1 := by
      generalize Nat.log 2 qep = lg; generalize maxForwardJumps = mfj; omega
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) h1) (Nat.le_add_right _ _)

private theorem bhE2ECostBudgetMin_lb_sq (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) (hSup : qInst ≤ qDR) :
    2 ^ 10 * (qInst + 1) * (qInst + 1) ≤ bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · dsimp only [bhE2ECostBudget]
    have h1 : qInst + 1 ≤ b.q_total + qStart + qDR + 1 := by omega
    have h2 : qInst + 1 ≤ b.q_total + min b.q_total S.N_opk_tot +
        min qStart (min b.q_total S.N_send_tot) + qInst + Nat.log 2 qep +
        10 * (min b.q_total S.N_id + min b.q_total S.N_spk_tot +
          min b.q_total S.N_send_tot + min b.q_total S.N_recv_tot) + maxForwardJumps + ℓ + 1 := by
      generalize Nat.log 2 qep = lg; generalize maxForwardJumps = mfj; omega
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) (Nat.le_add_right _ _)
  · dsimp only [bhE2ECostBudgetSplit]
    let M_on := min b.q_on b.q_total
    have h1 : 2 ^ 10 * (qInst + 1) ≤ 2 ^ 11 * (b.q_total + qStart + qDR + 1) := by
      have h1a : qInst + 1 ≤ b.q_total + qStart + qDR + 1 := by omega
      exact Nat.mul_le_mul (by decide) h1a
    have h2 : qInst + 1 ≤ M_on + min M_on S.N_opk_tot +
        min qStart (min M_on S.N_send_tot) + qInst + Nat.log 2 qep +
        10 * (min M_on S.N_id + min M_on S.N_spk_tot +
          min M_on S.N_send_tot + min M_on S.N_recv_tot) + maxForwardJumps + ℓ + 1 := by
      generalize Nat.log 2 qep = lg; generalize maxForwardJumps = mfj; omega
    exact le_trans (Nat.mul_le_mul h1 h2) (Nat.le_add_right _ _)

private theorem bhE2ECostBudgetByKindN_lb_sq (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) (hSup : qInst ≤ qDR) :
    2 ^ 10 * (qInst + 1) * (qInst + 1) ≤ bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  dsimp only [bhE2ECostBudgetByKindN]
  let M_on := min b.q_on b.q_total
  have h1 : qInst + 1 ≤ M_on + qStart + qDR + 1 := by omega
  have h2 : qInst + 1 ≤ M_on + min M_on S.N_opk_tot +
      min qStart (min M_on S.N_send_tot) + qInst + Nat.log 2 qep +
      10 * (min M_on S.N_id + min M_on S.N_spk_tot +
        min M_on S.N_send_tot + min M_on S.N_recv_tot) + maxForwardJumps + ℓ + 1 := by
    generalize Nat.log 2 qep = lg; generalize maxForwardJumps = mfj; omega
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2)
    (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private theorem contra_btot_129 {qTot b_tot M K nIO w : ℕ}
    (hbBig : 2 ^ 129 ≤ b_tot) (hGe130 : 2 ^ 130 ≤ qTot)
    (hM : 2 ^ 16 * (2 ^ 10 * (qTot + 1) * b_tot) ≤ M)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hlt : (2 * (M + K) + nIO + 1) * (w + 1) < 2 ^ w) : False := by
  have hPow : (2 : ℕ) ^ 16 * (2 ^ 10 * (2 ^ 130 + 1) * 2 ^ 129) ≤
      2 ^ 16 * (2 ^ 10 * (qTot + 1) * b_tot) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hbBig)
  have hM2 : (2 : ℕ) ^ 16 * (2 ^ 10 * (2 ^ 130 + 1) * 2 ^ 129) ≤ M := le_trans hPow hM
  have hwPow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have h65 : (2 * (2 ^ 16 * (2 ^ 10 * (2 ^ 130 + 1) * 2 ^ 129))) * 65 ≤
      (2 * (M + K) + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hBig : (2 : ℕ) ^ 192 ≤ (2 * (2 ^ 16 * (2 ^ 10 * (2 ^ 130 + 1) * 2 ^ 129))) * 65 := by
    norm_num
  omega

private theorem four_kindQTot_add_ten_le_144 (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    4 * kindQTot b qStart qs + 10 ≤ 2 ^ 144 := by
  have hn28 : 276824064 ≤ sessionIOBound ℓ qep n := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by decide
    rw [e28] at h; exact h
  have hMlb := modelRAMTime_lb S ℓ qep n b qStart qs
  have hKlb := modelRAMTimeByKind_lb S ℓ qep n b qStart qs
  have hlt := ha_lt_of_ramWidthOK hW
  clear hW
  have hqTotEq : kindQTot b qStart qs = b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i := rfl
  rcases le_total
      (bhE2ECostBudget S b qStart (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ)
      (bhE2ECostBudgetSplit S b qStart (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ)
      with hMin | hMin
  · have hMinEq : bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        ((Finset.range qStart).sup qs) qep ℓ =
        bhE2ECostBudget S b qStart (∑ i ∈ Finset.range qStart, qs i)
          ((Finset.range qStart).sup qs) qep ℓ := Nat.min_eq_left hMin
    rw [hMinEq] at hMlb
    have hC1_0 := bhE2ECostBudget_lb_btot S b qStart
      (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ
    have hCM_0 := bhE2ECostBudget_lb_mfj S b qStart
      (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ
    have hCK_0 := bhE2ECostBudgetByKindN_lb_mfj S b qStart
      (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ
    rw [← hqTotEq] at hC1_0 hCM_0
    generalize ∑ i ∈ Finset.range qStart, qs i = qDR at hMlb hKlb hC1_0 hCM_0 hCK_0 hqTotEq
    generalize (Finset.range qStart).sup qs = qInst at hMlb hKlb hC1_0 hCM_0 hCK_0
    generalize kindQTot b qStart qs = qTot at hMlb hKlb hlt hC1_0 hCM_0 hqTotEq ⊢
    generalize modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) = M at hMlb hlt
    generalize modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) = K at hKlb hlt
    generalize sessionIOBound ℓ qep n = nIO at hn28 hMlb hKlb hlt
    generalize bhE2ECostBudget S b qStart qDR qInst qep ℓ = CM at hMlb hC1_0 hCM_0
    generalize bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ = CK at hKlb hCK_0
    by_cases hbBig : 2 ^ 129 ≤ b.q_total
    · by_cases hSmall : qTot < 2 ^ 130
      · have e130 : (2 : ℕ) ^ 130 = 1361129467683753853853498429727072845824 := by norm_num
        have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
        omega
      · exfalso
        have hGe130 : 2 ^ 130 ≤ qTot := Nat.le_of_not_lt hSmall
        have hM1 : 2 ^ 16 * (2 ^ 10 * (qTot + 1) * b.q_total) ≤ M :=
          le_trans (Nat.mul_le_mul_left _ hC1_0) (le_trans (Nat.le_add_right _ _) hMlb)
        exact contra_btot_129 hbBig hGe130 hM1 hWin.1 hWin.2 hlt
    · have hbLt : b.q_total < 2 ^ 129 := Nat.lt_of_not_le hbBig
      let Q_on := min b.q_on b.q_total + qStart + qDR
      have hQon : qTot ≤ b.q_total + Q_on := by dsimp only [Q_on]; omega
      have hCK' : 2 ^ 10 * (Q_on + 1) * 25001 ≤ CK := hCK_0
      have hIO : 283467842560 * qTot ≤ 1024 * ((qTot + 1) * (nIO + 1)) := by
        have h1 : (qTot + 1) * 276824065 ≤ (qTot + 1) * (nIO + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_succ hn28)
        have h2 := Nat.mul_le_mul_left 1024 h1
        omega
      have hM_num : 1961256551424 * qTot ≤ M := by
        have h1 := Nat.mul_le_mul_left (2 ^ 16) hCM_0
        have e1 : (2 : ℕ) ^ 16 * (2 ^ 10 * (qTot + 1) * 25001) =
            1677788708864 * (qTot + 1) := by ring
        rw [e1] at h1
        omega
      have hK_num : 1677788708864 * Q_on + 283467842560 * qTot ≤ K := by
        have h1 := Nat.mul_le_mul_left (2 ^ 16) hCK'
        have e1 : (2 : ℕ) ^ 16 * (2 ^ 10 * (Q_on + 1) * 25001) =
            1677788708864 * (Q_on + 1) := by ring
        rw [e1] at h1
        omega
      exact four_qTot_arith_unsplit hbLt hQon hM_num hK_num hWin.1 hWin.2 hlt
  · have hMinEq : bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        ((Finset.range qStart).sup qs) qep ℓ =
        bhE2ECostBudgetSplit S b qStart (∑ i ∈ Finset.range qStart, qs i)
          ((Finset.range qStart).sup qs) qep ℓ := Nat.min_eq_right hMin
    rw [hMinEq] at hMlb
    have hCM_0 := bhE2ECostBudgetSplit_lb_mfj S b qStart
      (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ
    rw [← hqTotEq] at hCM_0
    generalize ∑ i ∈ Finset.range qStart, qs i = qDR at hMlb hKlb hCM_0 hqTotEq
    generalize (Finset.range qStart).sup qs = qInst at hMlb hKlb hCM_0
    generalize kindQTot b qStart qs = qTot at hMlb hKlb hlt hCM_0 hqTotEq ⊢
    generalize modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) = M at hMlb hlt
    generalize modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) = K at hKlb hlt
    generalize sessionIOBound ℓ qep n = nIO at hn28 hMlb hKlb hlt
    generalize bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ = CM at hMlb hCM_0
    have hIO : 283467842560 * qTot ≤ 1024 * ((qTot + 1) * (nIO + 1)) := by
      have h1 : (qTot + 1) * 276824065 ≤ (qTot + 1) * (nIO + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ hn28)
      have h2 := Nat.mul_le_mul_left 1024 h1
      omega
    have hM_num : 3639045260288 * qTot ≤ M := by
      have h1 := Nat.mul_le_mul_left (2 ^ 16) hCM_0
      have e1 : (2 : ℕ) ^ 16 * (2 ^ 11 * (qTot + 1) * 25001) =
          3355577417728 * (qTot + 1) := by ring
      rw [e1] at h1
      omega
    have hK_num : 283467842560 * qTot ≤ K := by omega
    exact four_qTot_arith_split hM_num hK_num hWin.1 hWin.2 hlt

private theorem ha_arith_pad {w P X M K nIO Q Qpad qS qI sq ℓ : ℕ}
    (hX : X = 2 * (M + K) + nIO + 1)
    (hXP : X * (w + 1) < P) (hn28 : 276824064 ≤ nIO)
    (hM : 67108864 * (qI + ℓ + 1) + 1024 * ((Q + 1) * (nIO + 1)) ≤ M)
    (hqS : qS ≤ Q + 1) (hPad : Qpad ≤ 13 * (Q + 1)) (hSt : sq ≤ qI + 4) :
    qS + Qpad + 8589934592 < P ∧ 16 * w * (nIO + 4 * ℓ + 8388608) < P ∧
      ∀ k ≤ Qpad, qI + sq + k + 17179869184 < P := by
  have hQn : (Q + 1) * 276824064 ≤ (Q + 1) * (nIO + 1) :=
    Nat.mul_le_mul_left (Q + 1) (by linarith)
  have hn1 : nIO + 1 ≤ (Q + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)
  generalize (Q + 1) * (nIO + 1) = R at hM hQn hn1
  have h16 : 16 * (nIO + 4 * ℓ + 8388608) ≤ X := by clear hXP; linarith
  have hw16 : 16 * w * (nIO + 4 * ℓ + 8388608) ≤ (w + 1) * (16 * (nIO + 4 * ℓ + 8388608)) := by
    rw [Nat.mul_comm 16 w, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ w)
  have hY : 16 * w * (nIO + 4 * ℓ + 8388608) ≤ X * (w + 1) :=
    le_trans hw16 (by rw [Nat.mul_comm X]; exact Nat.mul_le_mul_left _ h16)
  have hXw : X ≤ X * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  generalize X * (w + 1) = Y at hXP hXw hY
  generalize 16 * w * (nIO + 4 * ℓ + 8388608) = Z at hY ⊢
  clear hw16 h16
  subst hX
  exact ⟨by linarith, by linarith, fun k hk => by linarith⟩

private theorem stepFuelNumH_pad {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ qep w n : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (K : ℕ)
    (hK : K ≤ 8 * kindQTot b qStart qs + 12)
    (hℓ : ℓ < 10 ^ 6)
    (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    GlueHyps (Pt := Pt) ℓ qep w n (padQueryBudget b K) qStart qs ∧
      ∀ k ≤ kindQTot (padQueryBudget b K) qStart qs,
        Fits w ((Finset.range qStart).sup qs + stepQepC ((Finset.range qStart).sup qs) qep + k +
          2 ^ 34) := by
  have hcost0 := bhE2ECostBudgetMin_lb_qInst S b qStart
    (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ
  have hcost : 2 ^ 10 * ((Finset.range qStart).sup qs + ℓ + 1) ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        ((Finset.range qStart).sup qs) qep ℓ :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hcost0
  have hM := modelRAMTime_lb S ℓ qep n b qStart qs
  have hM' : 67108864 * ((Finset.range qStart).sup qs + ℓ + 1) +
      1024 * ((kindQTot b qStart qs + 1) * (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    refine le_trans ?_ hM
    have e : 67108864 * ((Finset.range qStart).sup qs + ℓ + 1) =
        2 ^ 16 * (2 ^ 10 * ((Finset.range qStart).sup qs + ℓ + 1)) := by ring
    rw [e]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcost) _
  have hqS : qStart ≤ kindQTot b qStart qs + 1 := by
    unfold kindQTot
    generalize ∑ i ∈ Finset.range qStart, qs i = qDR
    omega
  have hPad : kindQTot (padQueryBudget b K) qStart qs ≤ 13 * (kindQTot b qStart qs + 1) := by
    rw [kindQTot_padQueryBudget_eq]
    generalize kindQTot b qStart qs = qTot at hK ⊢
    omega
  have hSt : stepQepC ((Finset.range qStart).sup qs) qep ≤ (Finset.range qStart).sup qs + 4 :=
    Nat.min_le_right _ _
  have hn28 : 276824064 ≤ sessionIOBound ℓ qep n := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    norm_num at h
    exact h
  obtain ⟨hA, hB, hC⟩ := ha_arith_pad rfl (ha_lt_of_ramWidthOK hW) hn28 hM' hqS hPad hSt
  have e23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have e33 : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
  have e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  replace hA : Fits w (qStart + kindQTot (padQueryBudget b K) qStart qs + 2 ^ 33) := by
    unfold Fits; rw [e33]; exact hA
  replace hB : Fits w (16 * w * (sessionIOBound ℓ qep n + 4 * ℓ + 2 ^ 23)) := by
    unfold Fits; rw [e23]; exact hB
  replace hC : ∀ k ≤ kindQTot (padQueryBudget b K) qStart qs,
      Fits w ((Finset.range qStart).sup qs + stepQepC ((Finset.range qStart).sup qs) qep + k +
        2 ^ 34) := fun k hk => by unfold Fits; rw [e34]; exact hC k hk
  refine ⟨⟨fun p => ?_, hℓ, hA, hB⟩, hC⟩
  obtain ⟨kw, hkw, hp⟩ := hPtW
  rw [hp p]
  exact le_trans hkw (by norm_num)

private theorem qInst_46000_contra {M K s w P : ℕ}
    (hM : 142008530306596864 ≤ M)
    (hK : 142008530306596864 ≤ K)
    (hw64 : 64 ≤ w)
    (hP : P ≤ 36893488147419103232)
    (hlt : (2 * (M + K) + s + 1) * (w + 1) < P) : False := by
  have h1 : (2 * (M + K) + s + 1) * 65 ≤ (2 * (M + K) + s + 1) * (w + 1) :=
    Nat.mul_le_mul_left _ (by linarith)
  linarith

private theorem qInst_lt_46000_of_w_le_65 (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (hWin : RAMWordWindow w) (hw65 : w ≤ 65)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    (Finset.range qStart).sup qs < 46000 := by
  have hSupLeSum : (Finset.range qStart).sup qs ≤ ∑ i ∈ Finset.range qStart, qs i :=
    Finset.sup_le fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  by_contra hNotLt
  have hGe : 46000 ≤ (Finset.range qStart).sup qs := Nat.le_of_not_lt hNotLt
  have hlt := ha_lt_of_ramWidthOK hW
  clear hW
  have hMlb := modelRAMTime_lb S ℓ qep n b qStart qs
  have hKlb := modelRAMTimeByKind_lb S ℓ qep n b qStart qs
  have hSq1 := bhE2ECostBudgetMin_lb_sq S b qStart
    (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ hSupLeSum
  have hSq2 := bhE2ECostBudgetByKindN_lb_sq S b qStart
    (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ hSupLeSum
  clear hSupLeSum hNotLt
  generalize (Finset.range qStart).sup qs = qInst at hGe hSq1 hSq2 hMlb hKlb
  generalize ∑ i ∈ Finset.range qStart, qs i = qDR at hSq1 hSq2 hMlb hKlb
  generalize modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) = M at hMlb hlt
  generalize modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) = K at hKlb hlt
  generalize sessionIOBound ℓ qep n = nIO at hMlb hKlb hlt
  generalize bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ = CM at hSq1 hMlb
  generalize bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ = CK at hSq2 hKlb
  generalize kindQTot b qStart qs = qTot at hMlb hKlb
  have hwPow : 2 ^ w ≤ 36893488147419103232 := by
    have hp : 2 ^ w ≤ 2 ^ 65 := Nat.pow_le_pow_right (by decide) hw65
    have e65 : (2 : ℕ) ^ 65 = 36893488147419103232 := by norm_num
    rw [e65] at hp; exact hp
  have hSq : 2166878209024 ≤ 2 ^ 10 * (qInst + 1) * (qInst + 1) := by
    have h0 : (2 : ℕ) ^ 10 * 46001 * 46001 = 2166878209024 := by decide
    rw [← h0]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hGe)) (Nat.succ_le_succ hGe)
  have eMul : (2 : ℕ) ^ 16 * 2166878209024 = 142008530306596864 := by decide
  have hM : 142008530306596864 ≤ M := by
    rw [← eMul]
    exact le_trans (Nat.mul_le_mul_left _ (le_trans hSq hSq1)) (le_trans (Nat.le_add_right _ _) hMlb)
  have hK : 142008530306596864 ≤ K := by
    rw [← eMul]
    exact le_trans (Nat.mul_le_mul_left _ (le_trans hSq hSq2)) (le_trans (Nat.le_add_right _ _) hKlb)
  exact qInst_46000_contra hM hK hWin.1 hwPow hlt

private theorem dlArmBudget17_tight_le {w ℓ q Wc : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ ≤ 999999)
    (hq65 : w ≤ 65 → q < 46000) :
    dlArmBudget17 w ℓ ℓ q Wc ≤ 7612000 * q + 201 * Wc + 177159176931 := by
  unfold dlArmBudget17
  rw [dlArmB_eq]
  have hBdr : drReceiveBudget17 ℓ Wc ≤ 201 * Wc + 146433155060 := by
    unfold drReceiveBudget17; omega
  have hBq : BqBraid17 ℓ (dlBraidW ℓ) ≤ 14974213015 := by
    unfold BqBraid17 dlBraidW; omega
  have hPost : dlPostB ℓ q (BqBraid17 ℓ (dlBraidW ℓ)) ≤ 7658284800 + BqBraid17 ℓ (dlBraidW ℓ) :=
    dlPostB_le (q := q) (Bq := BqBraid17 ℓ (dlBraidW ℓ)) hℓ
  have hMono := dlCBw_mono w (show 2 * ℓ + 130000 ≤ 2 * 999999 + 130000 by omega)
  by_cases hw66 : 66 ≤ w
  · have hDiv : (9 * (2 * 999999 + 130000) + 1) / w ≤ (9 * (2 * 999999 + 130000) + 1) / 66 :=
      Nat.div_le_div_left hw66 (by norm_num)
    have hDivVal : (9 * (2 * 999999 + 130000) + 1) / 66 = 290454 := by norm_num
    have hPerQ : 2 * dlCBw w (2 * ℓ + 130000) + 100 ≤ 7612000 := by
      unfold dlCBw at hMono ⊢; omega
    have hMul : q * (2 * dlCBw w (2 * ℓ + 130000) + 100) ≤ 7612000 * q := by
      rw [Nat.mul_comm 7612000 q]; exact Nat.mul_le_mul_left q hPerQ
    omega
  · have hw65 : w ≤ 65 := by omega
    have hw64 : 64 ≤ w := hWin.1
    have hqLt : q < 46000 := hq65 hw65
    have hDiv : (9 * (2 * 999999 + 130000) + 1) / w ≤ (9 * (2 * 999999 + 130000) + 1) / 64 :=
      Nat.div_le_div_left hw64 (by norm_num)
    have hDivVal : (9 * (2 * 999999 + 130000) + 1) / 64 = 299530 := by norm_num
    have hPerQ : 2 * dlCBw w (2 * ℓ + 130000) + 100 ≤ 7787950 := by
      unfold dlCBw at hMono ⊢; omega
    have hMul : q * (2 * dlCBw w (2 * ℓ + 130000) + 100) ≤ q * 7787950 :=
      Nat.mul_le_mul_left q hPerQ
    omega

private theorem asmB_abstract_le_22000 {Bprep Btrk BTr BCh BDl BIj BCr Cprep M_min qInst nIO : ℕ}
    (hn28 : 276824064 ≤ nIO)
    (hPrep : Bprep ≤ 1000 * Cprep + 24 * nIO + 3000000)
    (hTrk : Btrk = 1208388608)
    (hBTr : BTr ≤ 114724348818)
    (hBCh : BCh ≤ 114724348818)
    (hBDl : BDl ≤ 7612000 * qInst + 201 * nIO + 177159176931)
    (hBIj : BIj ≤ 4182000 * qInst + 255 * nIO + 149845507395)
    (hBCr : BCr = 2040000 * qInst + 27200000)
    (hMinGe : Cprep + (346 * qInst + 4870000) ≤ M_min) :
    asmB 0 Bprep 0 Btrk 0 BTr BCh (max BDl (max BIj BCr)) ≤
      22000 * M_min + 485 * (nIO + 1) := by
  unfold asmB
  omega

private theorem sendFinBound_le {nC pK ℓ : ℕ} (hℓ9 : ℓ ≤ 999999)
    (hCand : nC ≤ 4000 * ℓ + 35000000000)
    (hPost : pK ≤ 321 * (18 * ℓ + 4194304) + 12000000000 + (4000 * ℓ + 600000000)) :
    (6 + drSendBds ℓ) + (nC + pK) ≤ 114724348818 := by
  unfold drSendBds
  omega

private theorem prepB_le_of_prepOuter {b : QueryBudget} {nIO Cprep : ℕ}
    (hPrepLe : prepOuterB b ≤ 1000 * Cprep) :
    prepB b nIO ≤ 1000 * Cprep + 24 * nIO + 3000000 := by
  unfold prepB filterB
  generalize prepOuterB b = pOut at hPrepLe ⊢
  omega

private theorem ijArmBudget17_tight_le {ℓ qInst sqep nIO : ℕ} (hℓ : ℓ < 10 ^ 6) :
    ijArmBudget17 ℓ qInst sqep nIO ≤ 4182000 * qInst + 255 * nIO + 149845507395 := by
  rw [ijArmBudget17_eq]
  have hcb : dlCB (2 * ℓ + 130000) ≤ 4182000 := by
    have h0 : dlCB (2 * ℓ + 130000) ≤ 51000 * 82 := gsTransWF_cost_regimeA ℓ hℓ
    linarith
  have hq : qInst * dlCB (2 * ℓ + 130000) ≤ 4182000 * qInst := by
    rw [Nat.mul_comm 4182000 qInst]; exact Nat.mul_le_mul_left qInst hcb
  generalize qInst * dlCB (2 * ℓ + 130000) = qcb at hq ⊢
  omega

private theorem asmB_localSm_le_22000 (ℓ qep w n : ℕ) (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qInst : ℕ)
    {Cprep M_min : ℕ}
    (hPrepLe : prepOuterB b ≤ 1000 * Cprep)
    (hMinGe : Cprep + (346 * qInst + 4870000) ≤ M_min)
    (hq65 : w ≤ 65 → qInst < 46000) :
    let sqep := stepQepC qInst qep
    let nIO := sessionIOBound ℓ qep n
    let BRt := recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ qInst sqep nIO
    asmB 0 (prepB b nIO) 0 (2 * negInitBudget17 + trackK) 0 114724348818 114724348818 BRt ≤
      22000 * M_min + 485 * (nIO + 1) := by
  intro sqep nIO BRt
  have hℓ9 : ℓ ≤ 999999 := by omega
  have hn28 : 276824064 ≤ nIO := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by decide
    rw [e28] at h; exact h
  have hPrep := prepB_le_of_prepOuter (nIO := nIO) hPrepLe
  have hTrk : 2 * negInitBudget17 + trackK = 1208388608 := by decide
  have hBDl : dlArmBudget17 w ℓ ℓ qInst nIO ≤ 7612000 * qInst + 201 * nIO + 177159176931 :=
    dlArmBudget17_tight_le (Wc := nIO) hWin hℓ9 hq65
  have hBIj := ijArmBudget17_tight_le (qInst := qInst) (sqep := sqep) (nIO := nIO) hℓ
  have hBCr : crArmBudget17 ℓ qInst = 2040000 * qInst + 27200000 := by
    unfold crArmBudget17; ring
  exact asmB_abstract_le_22000 hn28 hPrep hTrk le_rfl le_rfl hBDl hBIj hBCr hMinGe

/-! ## §4. Decoupled `(epMax := u, k_sh := 2 * u, k_gs := 4 * u + 4)` Arm & Step Fuel Assembly -/

section DecoupledStepFuel

section FinishSendSh

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private theorem keok_noOp_loc {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (e' : Expr (atomicPureOps ℓ Pt) Γ t) (he : pureE? e = some e') (hn : noOpExpr e' = true)
    {Q : Env Γ → t.denote → Prop} (B : ℕ)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e' ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  obtain ⟨hp, rfl⟩ := pureE?_spec e e' he
  exact Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure e hp hfits hq
    (fun ρ _ _ => by rw [exprWork_of_noOpExpr _ _ hn ρ]; exact Nat.zero_le _)

private theorem keok_wire_loc {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (e' : Expr (atomicPureOps ℓ Pt) Γ t) (he : pureE? e = some e') (hw : isWireOnly e' = true)
    (hn : noOpExpr e' = true)
    {Q : Env Γ → t.denote → Prop} (B : ℕ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  keok_noOp_loc e e' he hn B (fun ρ _ _ => exprFitsW_of_isWireOnly w _ e' hw ρ) hq

private theorem eval_v1_env_loc {S' : Sig} {O' : Ops S'} {Γ : List (Ty S')} {a b : Ty S'}
    (ρ : Env (a :: b :: Γ)) :
    (Expr.v1 (O := O')).eval ρ = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

private theorem get2_env_loc {S' : Sig} {Γ : List (Ty S')} {a b c : Ty S'}
    (ρ : Env (a :: b :: c :: Γ)) :
    ρ.get (.succ (.succ .zero)) = envHd (envTl (envTl ρ)) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl

private theorem sendC_sh_kcok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (q k_sh : ℕ)
    (trE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (kemTrackT ℓ Pt))
    (qBE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (rqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ BV512)
    {BC BP : ℕ}
    (hTrE : KEOK S ℓ w cap MP hWin qc Q_dom P trE
      (fun _ v => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k_sh) v) 0)
    (hQB : KEOK S ℓ w cap MP hWin qc Q_dom P qBE (fun _ _ => True) 0)
    (hRQ : KEOK S ℓ w cap MP hWin qc Q_dom P rqE (fun _ _ => True) 0)
    (hC : ∀ P' : Env (trInT ℓ Pt :: Γ) → Prop,
      (∀ ρ, P' ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k_sh) (envHd ρ).1) →
      KCOK S ℓ w cap MP hWin qc Q_dom P'
        (nextKemCandC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (I := e2eKeyIndTargetIface S ℓ Pt) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
        (fun _ _ => True) BC)
    (hPo : ∀ P' : Env (candT ℓ Pt :: trInT ℓ Pt :: Γ) → Prop,
      (∀ ρ, P' ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k_sh) (envHd (envTl ρ)).1) →
      KEOK S ℓ w cap MP hWin qc Q_dom P'
        (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
          (.fst .v1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0)
        (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k_sh) y.1 ∧
          Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k_sh) y.2) BP) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (stepKemFailSendC (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
        (I := e2eKeyIndTargetIface S ℓ Pt) trE qBE rqE)
      (fun _ y => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k_sh) y.2) (((0 + (0 + 0)) + (BC + BP)) + 0) := by
  unfold stepKemFailSendC stepKemFailSendPairC
  refine KCOK.bind (Qa := fun _ (y : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt) :
      Ty (atomicSig ℓ Pt)).denote) => Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k_sh) y.1 ∧
    Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k_sh) y.2) ?_ ?_
  · refine KCOK.bind (Qa := fun _ (x : (trInT ℓ Pt).denote) =>
        Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k_sh) x.1 ∧ (True ∧ True))
      (KCOK.ret (KEOK.pair hTrE (KEOK.pair hQB hRQ))) ?_
    refine KCOK.bind (Qa := fun _ _ => True) (hC _ (fun _ h => h.2.1)) ?_
    exact KCOK.ret (hPo _ (fun _ h => h.1.2.1))
  · refine KCOK.ret (keok_wire_loc _ _ rfl rfl rfl 0 ?_)
    intro ρ hρ _
    rcases ρ with _ | ⟨_, _⟩
    obtain ⟨_, h1, h2⟩ := hρ
    dsimp only [Expr.eval]
    split
    · exact h2
    · exact h1

private theorem finishSend_sh_kcok [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost)
    (k_sh q W : ℕ) (hcap : cap ≤ 2 ^ 17) (hk_sh : k_sh + 1 ≤ 2 ^ 144)
    (hq_sh : Fits w (q + k_sh + 2 ^ 33))
    (Δ : List (Ty (atomicSig ℓ Pt))) (P : Env (sendJoinedTy ℓ Pt :: Δ) → Prop)
    (hP : ∀ ρ, P ρ → SessArmOK ℓ k_sh (envHd ρ).2.2.1) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δ))
      (fun _ _ => True) (finB BCand BPost ℓ q W) := by
  have hTr : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k_sh) (envHd ρ).2.2.1.1 :=
    fun ρ h => (hP ρ h).1.1
  refine KCOK.conseq (B := 0 + (((0 + (BCand ℓ q + BPost ℓ q)) + 0) + (0 + 0))) ?_
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold finB; omega)
  unfold finishHaltedSendBodyC
  refine KCOK.caseOpt (Qe := fun _ _ => True) (Be := 0)
    (keok_wire_loc _ _ rfl rfl rfl 0 (fun _ _ _ => trivial))
    (KCOK.ret (keok_wire_loc _ _ rfl rfl rfl _ (fun _ _ _ => trivial))) ?_
  refine KCOK.bind (Qa := fun _ (y : (Ty.prod .bool (kemTrackT ℓ Pt) : Ty (atomicSig ℓ Pt)).denote) =>
    Sat (aEnc ℓ Pt) _ (trShpLoose ℓ Pt k_sh) y.2) ?_ ?_
  · refine sendC_sh_kcok q k_sh _ _ _ ?_ ?_ ?_
      (hCand k_sh q hℓ hcap hk_sh hq_sh _) (hPost k_sh q hℓ hcap hk_sh hq_sh _)
    · refine keok_wire_loc _ (.fst (.fst (.snd (.snd .v1)))) ?_ rfl rfl 0 ?_
      · simp only [Expr.v1, pureE?, Option.map_some]
      · intro ρ hρ _
        simp only [Expr.eval, eval_v1_env_loc]
        exact hTr _ hρ.1
    · refine keok_wire_loc _ (.snd (.snd (.snd .v1))) ?_ rfl rfl 0 (fun _ _ _ => trivial)
      simp only [Expr.v1, pureE?, Option.map_some]
    · refine keok_wire_loc _ (.fst .v0) ?_ rfl rfl 0 (fun _ _ _ => trivial)
      simp only [Expr.v0, pureE?, Option.map_some]
  · refine KCOK.ite (Qb := fun _ _ => True) (Bb := 0) (Bbody := 0)
      (keok_wire_loc _ _ rfl rfl rfl 0 (fun _ _ _ => trivial))
      (KCOK.ret (keok_wire_loc _ _ rfl rfl rfl 0 (fun _ _ _ => trivial)))
      (KCOK.ret (keok_noOp_loc _ _ rfl rfl 0 ?_ (fun _ _ _ => trivial)))
    intro ρ hρ _
    have hl : (envHd (envTl (envTl ρ))).2.2.1.2.length ≤ k_sh := (hP _ hρ.1.1.1).1.2.1
    simp only [exprFitsW, Expr.eval, get2_env_loc, true_and, and_true]
    exact lt_of_le_of_lt ((Nat.succ_le_succ hl).trans (by omega : k_sh + 1 ≤ q + k_sh + 2 ^ 33)) hq_sh

private theorem trArm_decoupled_kcok [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
    (K u k_sh q qep : ℕ)
    (huK : u ≤ K) (hcap : cap ≤ 2 ^ 17) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + K + 2 ^ 34))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hk_sh144 : k_sh + 1 ≤ 2 ^ 144) (hq_sh : Fits w (q + k_sh + 2 ^ 33))
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost)
    (hBnd : (6 + Bds ℓ) + (BCand ℓ q + BPost ℓ q) ≤ 114724348818)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sessHTy ℓ Pt))
    (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (trArgAtomicTy ℓ Pt))
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1) ∧
        SessArmOK ℓ k_sh x.2.1) 0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ _ => True)
      (0 + 114724348818) := by
  have hF33 : Fits w (K + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hF : Fits w (q + (2 + 1) + K + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hFe : Fits w (qep + (2 + 1) + K + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  let Rs : Env (liftCtx (Pt := Pt) (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrStageKCOK.trC0 ℓ)) → Prop :=
    fun ρ => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd ρ).1 ∧ GsWFW u (envHd ρ).1
  have hStg : KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep))
      (TrQs (Wct ℓ)) (6 + 0 + Bds ℓ + 0) :=
    trStage_kcok_of_ep K 0 q (2 + 1) qep hPt hF33 hF hFe hSend hFu1 hu144 trεR trεT
      (fun ρ h => trRs_guard K ρ ⟨h.1, ghostSnapWFW_mono huK h.2.1, ghostSnapWFW_mono huK h.2.2⟩)
      (fun ρ h => by split; exact h.2.2; exact h.2.1)
      (fun ρ _ => trQs_none (Wct ℓ) ρ)
      (fun ρ g h => trQs_some (MP := MP) u (Wct ℓ) ρ g h)
  let T0 := Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (trArgAtomicTy ℓ Pt))
  refine KCOK.conseq (trArmKCOK_of_stage q (2 + 1) qep
    (sendArmKCOK_of_stage (Ba := 0) (Bs := 6 + Bds ℓ) (B2 := 0)
      (Γ := Γ) (t0 := T0)
      (R0 := fun ρ : Env (T0 :: Γ) =>
        (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd ρ).1 ∧ GsWFW u (envHd ρ).1) ∧
        SessArmOK ℓ k_sh (envHd ρ).2.1)
      (Qa := fun ρ x => x.1 = (envHd ρ).1)
      (Rs := Rs)
      (R2 := fun ρ => SessArmOK ℓ k_sh (envHd (envTl ρ)).2.1 ∧ TrStgPost ℓ Pt (Wct ℓ) (envHd ρ))
      (Q2 := fun ρ y => y.2.2.1 = (envHd (envTl ρ)).2.1)
      (FP := fun y => SessArmOK ℓ k_sh y.2.2.1)
      hin (fun _ _ _ hx => hx)
      (keok_wire_loc _ _ rfl rfl rfl 0 fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl)
      (fun ρ x hR hx => by
        show Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1
        rw [hx]; exact hR.1)
      (KCOK.conseq hStg (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega))
      (fun _ _ _ hR _ hQs => ⟨hR.2, hQs⟩)
      (keok_wire_loc _ _ rfl rfl rfl 0 fun ρ _ _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
      (fun _ y hR2 hy => by rw [hy]; exact hR2.1)
      (fun R hR => finishSend_sh_kcok hℓ hCand hPost k_sh q (Wct ℓ) hcap hk_sh144 hq_sh _ R hR)))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold finB; omega)

private theorem chArm_decoupled_kcok [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
    (K u k_sh q qep : ℕ)
    (hcap : cap ≤ 2 ^ 17) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + K + 2 ^ 34))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hk_sh144 : k_sh + 1 ≤ 2 ^ 144) (hq_sh : Fits w (q + k_sh + 2 ^ 33))
    {Bds Wct : ℕ → ℕ} (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {BCand BPost : ℕ → ℕ → ℕ}
    (hCand : NextCandKCOK S ℓ Pt MP w hWin cap qc Q_dom BCand)
    (hPost : PostKemKEOK S ℓ Pt MP w hWin cap qc Q_dom BPost)
    (hBnd : (6 + Bds ℓ) + (BCand ℓ q + BPost ℓ q) ≤ 114724348818)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sessHTy ℓ Pt))
    (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (chArgAtomicTy ℓ Pt))
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1) ∧
        SessArmOK ℓ k_sh x.2.1) 0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ _ => True)
      (0 + 114724348818) := by
  have hF1 : Fits w (q + (2 + 1) + K + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  have hF2 : Fits w (qep + (2 + 1) + K + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  let Rs : Env [liftTy (Pt := Pt) (e2eChInTy ℓ)] → Prop :=
    fun ρ => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd ρ).1 ∧ GsWFW u (envHd ρ).1
  have hStg : KCOK S ℓ w cap MP hWin qc Q_dom Rs
      (liftE2ECoinComp (Pt := Pt) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep))
      (fun _ y => ∀ v, y = some v → (aEnc ℓ Pt (.bytes 32) v.2.1).length ≤ Wct ℓ)
      (6 + 0 + Bds ℓ) := by
    refine chStage_kcok_of_drSend hSend hFu1 hu144 K 0 q (2 + 1) qep hPt hF1
      (fun ρ => shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (fun _ => .nil) (Rs := Rs)
      (fun ρ h => ⟨h.1, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
        by generalize envTl ρ = e; cases e; trivial⟩)
      (epMgmt_keok (MP := MP) _ rfl K (2 + 1) qep hPt hF2 fun ρ h => h.1.1)
      (fun _ s _ h => (h s rfl).1.1) (fun _ s h hq => ?_)
    obtain ⟨_, hs1⟩ := hq s rfl
    rw [hs1]
    obtain ⟨hA, hB⟩ := h.1.2
    split
    · exact hB
    · exact hA
  let T0 := Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (chArgAtomicTy ℓ Pt))
  refine KCOK.conseq (chArmKCOK_of_stage q (2 + 1) qep
    (sendArmKCOK_of_stage (Ba := 0) (B2 := 0)
      (Γ := Γ) (t0 := T0)
      (R0 := fun ρ : Env (T0 :: Γ) =>
        (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd ρ).1 ∧ GsWFW u (envHd ρ).1) ∧
        SessArmOK ℓ k_sh (envHd ρ).2.1)
      (Qa := fun ρ x => x.1 = (envHd ρ).1)
      (Rs := Rs)
      (R2 := fun ρ => SessArmOK ℓ k_sh (envHd (envTl ρ)).2.1)
      (Q2 := fun ρ y => y.2.2.1 = (envHd (envTl ρ)).2.1)
      (FP := fun y => SessArmOK ℓ k_sh y.2.2.1)
      hin (fun _ _ _ hx => hx)
      (keok_wire_loc _ _ rfl rfl rfl 0 fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl)
      (fun ρ x hR hx => by
        show Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1
        rw [hx]; exact hR.1)
      hStg
      (fun _ _ _ hR _ _ => hR.2)
      (keok_wire_loc _ _ rfl rfl rfl 0 fun ρ _ _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
      (fun _ y hR2 hy => by rw [hy]; exact hR2)
      (fun R hR => finishSend_sh_kcok hℓ hCand hPost k_sh q (Wct ℓ) hcap hk_sh144 hq_sh _ R hR)))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by unfold finB; omega)

end FinishSendSh

section RecvTailDecoupled

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

private def DlCorePreDec (K u Wc R : ℕ) (ρ5 : Env (dlCtx ℓ Pt)) : Prop :=
  (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd (envTl (envTl (envTl ρ5)))).1 ∧
    GsWFW u (envHd (envTl (envTl (envTl ρ5)))).1 ∧ bLen ℓ Pt (envHd ρ5).2 ≤ Wc ∧
    DlRecOK R (envHd (envTl (envTl (envTl ρ5)))).1) ∧
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd (envTl (envTl (envTl (envTl ρ5))))).1

omit [DecidableEq Pt] [Zero Pt] in
private theorem envSat_dlEps5_dec (K u Wc R : ℕ) (ρ5 : Env (dlCtx ℓ Pt))
    (h : DlCorePreDec K u Wc R ρ5) :
    EnvSat (aEnc ℓ Pt) (dlEps5 K ρ5) ρ5 := by
  match ρ5, h with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))), ⟨⟨h3, _, _⟩, h4⟩ =>
    exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
      sat_shpOf (aEnc ℓ Pt) _ _ rfl, ⟨h3, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩,
      ⟨h4, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩

private theorem dlCore_decoupled_kcok (K u q Wc L R : ℕ) (Bdr : ℕ → ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + K + 2 ^ 33))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 64)))
    (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr) :
    KCOK S ℓ w cap MP hWin qc Q_dom (DlCorePreDec K u Wc R)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ _ => True) (q * dlCBw w R + Bdr Wc + 6) := by
  simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine KCOK.conseq (KCOK.bind (Bc := 0) (Qb := fun _ _ => True)
      (Qa := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧
          bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1)
      (KCOK.ret (KEOK.struct _ rfl fun ρ h => by
        match ρ, h with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))), ⟨⟨h3, hW, hc⟩, _⟩ =>
          exact ⟨h3, hW, hc⟩))
      (KCOK.ite (Bb := 0) (Qb := fun _ _ => True) (Q := fun _ _ => True)
        (KEOK.struct _ rfl fun _ _ => trivial)
        (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
        (KCOK.caseOpt (Q := fun _ _ => True) (Be := q * dlCBw w R)
          (Qe := fun _ (o : Option (liftTy (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ)).denote) =>
            ∀ r, o = some r → r.1.2.1 ≤ K + 2 ^ 32 ∧ r.1.2.2 ≤ K + 2 ^ 32)
          ?intr
          (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
          (KCOK.bind (KCOK.sample_bv256 hWin)
            (KCOK.bind (Bc := Bdr Wc)
              (Qa := fun _ (y : Option (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
                (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)))).denote) =>
                ∀ v, y = some v → GhostSnapWFW (u + 1) v.1 ∧ v.2.1 ≤ u + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
              ?drc
              (KCOK.caseOpt (Q := fun _ _ => True)
                (Qe := fun _ (y : Option (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
                  (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)))).denote) =>
                  ∀ v, y = some v → GhostSnapWFW (u + 1) v.1 ∧ v.2.1 ≤ u + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
                (KEOK.struct (B := 0) _ rfl fun ρ hp => ?dlv)
                (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
                (KCOK.ret (B := 0) ?acc)))))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)
  case intr =>
    refine keok_liftPure_aExpr_dyn L 0 3839 0
      (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
      (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
      (Γ := [.prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (fun ρ => .cons (gsShpK ℓ Pt K, shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (dlEps5 K (envTl ρ)))
      (e2eInTransitE q (.fst .v0) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0)))
      ?hpI ?ein ?okin ?dynin ?postin
    case hpI =>
      simp only [ExprOps, IsInlE2EOp, CryptoGames.SM.boolEq, CryptoGames.SM.otherE,
        CryptoGames.SM.posSender, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, e2eInTransitE,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
        Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, and_self]
    case ein =>
      intro ρ hp _
      match ρ, hp with
      | .cons _ ρ5, ⟨⟨h, hg, _⟩, _⟩ =>
        exact ⟨⟨hg, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, envSat_dlEps5_dec K u Wc R ρ5 h⟩
    case okin =>
      intro ρ hp _
      dsimp only [CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.posSender,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, e2eInTransitE,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
        Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
      dsimp only [liftPureAtomicExpr,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
      dsimp only [aExpr, AEnv.get, dlEps5, gsShpK, kindUniformShp, liftVar, liftTy]
      refine ⟨⟨trivial, trivial, trivial⟩, by simp only [Fits] at hFq ⊢; omega, trivial,
        ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ?_⟩
      simp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks]
      match ρ, hp with
      | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨⟨_, _, _, hc, _⟩, _⟩ =>
        simp only [AEnv.get_zero, AEnv.get_succ]
        dsimp only [envHd, envTl, shpOf]
        exact hgate _ hc
    case dynin =>
      intro ρ hp _
      match ρ, hp with
      | .cons x ρ5, ⟨⟨_, _, _, _, hR⟩, _⟩ =>
        dsimp only [CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.posSender,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, e2eInTransitE,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
          Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
        dsimp only [liftPureAtomicExpr,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
        simp only [exprWork, Nat.zero_add, Nat.add_zero]
        dsimp only [Expr.eval, liftVar, Env.get]
        refine loopX_le_of_mem q (dlCBw w R) _ _ fun r hr => ?_
        have hb := blobEq_rec_le_w (w := w) R r.2.2.1 x.2.2 (hR r hr)
        dsimp only [rkPureOpW]
        rw [max_self, Nat.zero_add]
        exact hb
    case postin =>
      intro ρ hp _ _ r hr
      rw [env_eta_cons ρ] at hr
      have hmem := inTransit_mem
        (Γ := [.prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
        q (.fst .v0) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0)) _ hr
      have hrec := hp.1.2.1.2.2.2.2.2.2.1.2 r hmem
      exact ⟨hrec.1.2.1, hrec.1.2.2⟩
  case acc =>
    refine dlAcc_keok K q hPt hFq fun ρ hp => ?_
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), ⟨⟨⟨⟨⟨⟨_, hg, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ =>
      exact hg
  case dlv =>
    intro v h
    rw [env_eta_cons ρ] at h
    exact hp.2 v h
  case drc =>
    refine KCOK.conseq (hDr u Wc hFu1 hu144 hFc
      [CryptoVerification.E2E.Costed.BV256,
        Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecTy ℓ,
        .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ] _
      (.pair (CryptoGames.SM.pGet (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt
          (.fst .v2)) (.fst (.snd .v2))) (.pair (.snd (.snd .v2)) .v0)) 0
      (KEOK.struct _ rfl fun ρ hp => ?darg)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
    match ρ, hp with
    | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨_, _, hW, hc, _⟩, _⟩, _⟩, _⟩ =>
      exact ⟨ghostSnap_pGet _ _ hW, hc⟩

private theorem runLiftedDlCore_decoupled_kcok (K u q Wc L R : ℕ) (Bdr : ℕ → ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + K + 2 ^ 33))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 64)))
    (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt)}
    {dlArgE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod .bool (B 32))} {B0 : ℕ}
    (hgs : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE dlArgE)
      (fun _ x => Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧
        bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1) B0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (runLiftedDlCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE dlArgE)
      (fun _ _ => True) (B0 + (q * dlCBw w R + Bdr Wc + 6)) := by
  unfold runLiftedDlCore
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧
        bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1)
    (KCOK.ret hgs) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.le_refl _)
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ DlRecOK R x.1)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ DlRecOK R x.1)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod .bool (B 32)).denote) => bLen ℓ Pt x.2 ≤ Wc)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), ⟨⟨⟨⟨⟨_, ho⟩, _⟩, _⟩, _⟩, _⟩ =>
      exact ho.2.2.1
  refine KCOK.renComp wk5Ren
    (dlCore_decoupled_kcok K u q Wc L R Bdr hPt hFq hFu1 hu144 hFc hgate hDr) fun ρ' h hf => ?_
  match ρ', h, hf with
  | .cons b (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _))))),
      ⟨⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, _⟩, _⟩, hb⟩, hf =>
    refine ⟨.cons b (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil)))),
      ⟨⟨h2.1, h2.2.1, hb, h2.2.2⟩, h1.1⟩, ?_, get_wk5Ren b r2 r1 a2 a1 _, fun _ hy => hy⟩
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, trivial⟩

private def ren1_loc {t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    ∀ {u0}, Var [t] u0 → Var (t :: Γ) u0
  | _, .zero => .zero
  | _, .succ v => nomatch v

private theorem dlArm_decoupled_kcok [Inhabited Pt] (K u k_sh q Wc : ℕ)
    (hk_sh_le : k_sh ≤ K) (hcap : cap ≤ 2 ^ 17) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + K + 2 ^ 33))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hF : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)))
    (Bdr : ℕ → ℕ) (Bq : ℕ)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    (hQry : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK.SpqrQryOK
      S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (dlBraidW ℓ + 2 ^ 21) Bq)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sessHTy ℓ Pt))
    (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod .bool (B 32)))
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ((Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1) ∧
        SessArmOK ℓ k_sh x.2.1) ∧
        (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧ GsTransWF ℓ x.1) 0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ _ => True)
      (0 + dlArmB w Bdr (fun q' => dlPostB ℓ q' Bq) ℓ q Wc) := by
  have hFc : Fits w (16 * w * (Wc + 64)) := by
    unfold Fits at hF ⊢
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hF
  unfold haltedDrDlArmC
  refine KCOK.conseq (KCOK.bind (KCOK.ret hin) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (B := 0 + (q * (dlCBw w (2 * ℓ + 130000) + 100) +
      ((0 + (q * dlCBw w (2 * ℓ + 130000) + Bdr Wc + 6)) +
        (0 + (0 + ((0 + dlPostB ℓ q Bq) + 0))))))
    (by unfold dlArmB; dsimp only; omega)
  have hfr := findRev_min_keok (S := S) (MP := MP) (hWin := hWin) (cap := cap) (qc := qc)
    (Q_dom := Q_dom) K q Wc hPt hFq hF
  refine KCOK.bind (Qa := fun _ _ => True) (KCOK.ret ?_) ?_
  · exact KEOK.renExpr (Γ := [dlTripT ℓ Pt]) (Δ := dlTripT ℓ Pt :: Γ)
      (fun v => ren1_loc v) hfr
      (P' := fun ρ' => P (envTl ρ') ∧
        (((Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd ρ').1 ∧ GsWFW u (envHd ρ').1) ∧
          SessArmOK ℓ k_sh (envHd ρ').2.1) ∧
          (aEnc ℓ Pt (.bytes 32) (envHd ρ').2.2.2).length ≤ Wc ∧ GsTransWF ℓ (envHd ρ').1))
      (Q' := fun _ _ => True) (fun ρ' hp' hρ' => by
        match ρ', hp', hρ' with
        | .cons x _, ⟨_, ⟨⟨hgs, _⟩, ⟨hsh, hwf⟩⟩, hc, _⟩, hρ' =>
          have hshK := sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ hk_sh_le) hsh
          refine ⟨.cons x .nil, ⟨hgs, hshK, hwf, hc⟩, ⟨hρ'.1, trivial⟩, ?_, fun _ _ => trivial⟩
          intro _ v; cases v with | zero => rfl | succ v => exact nomatch v)
  refine KCOK.bind (Qa := fun _ _ => True)
    (runLiftedDlCore_decoupled_kcok K u q Wc (2 * ℓ + 2 ^ 22) (2 * ℓ + 130000) Bdr hPt hFq
      hFu1 hu144 hFc (dlGateOK_of_fits w Wc hF) hDr (B0 := 0)
      (KEOK.struct _ rfl fun ρ h => ?_)) ?_
  · match ρ, h with
    | .cons _ (.cons _ _), ⟨⟨_, ⟨⟨hgs, hwfw⟩, _⟩, hc, hT⟩, _⟩ =>
      exact ⟨hgs, hwfw, hc, hT⟩
  refine KCOK.conseq (KCOK.ret (KEOK.pair (KEOK.struct (Q := fun _ _ => True) _ rfl
      fun _ _ => trivial)
    (KEOK.pair (KEOK.struct (Q := fun _ _ => True) _ rfl fun _ _ => trivial)
      (KEOK.pair (kemOnDeliverPost_keok Bq hPt hℓ hQry K q hcap hFq _ _ _ _ _ _ 0
        (KEOK.struct _ rfl fun ρ h => ?_))
        (KEOK.struct (Q := fun _ _ => True) _ rfl fun _ _ => trivial)))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (Nat.le_refl _)
  match ρ, h with
  | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, ⟨_, ⟨hsh, _⟩⟩, _, _⟩, _⟩, _⟩ =>
    exact (sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ hk_sh_le) hsh).1

private def IjCorePreDec (K u Wc R : ℕ) (ρ6 : Env (ijCtx ℓ Pt)) : Prop :=
  (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧
    GsWFW u (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧ bLen ℓ Pt (envHd ρ6).2 ≤ Wc ∧
    DlRecOK R (envHd (envTl (envTl (envTl (envTl ρ6))))).1) ∧
  Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1

omit [DecidableEq Pt] [Zero Pt] in
private theorem envSat_ijEps6_dec (K u Wc R : ℕ) (ρ6 : Env (ijCtx ℓ Pt))
    (h : IjCorePreDec K u Wc R ρ6) :
    EnvSat (aEnc ℓ Pt) (ijEps6 K ρ6) ρ6 := by
  match ρ6, h with
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨⟨h4, _, _⟩, h5⟩ =>
    exact ⟨sat_shpOf (aEnc ℓ Pt) _ _ rfl, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
      sat_shpOf (aEnc ℓ Pt) _ _ rfl, sat_shpOf (aEnc ℓ Pt) _ _ rfl,
      ⟨h4, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, ⟨h5, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, trivial⟩

omit [DecidableEq Pt] [Zero Pt] in
private theorem keok_pure_lift_loc {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ t) (hp : ExprOps IsInlE2EOp e)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (liftPureAtomicExpr (Pt := Pt) e hp) ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprWork (rkPureOpW ℓ Pt w) (liftPureAtomicExpr (Pt := Pt) e hp) ρ ≤ B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q B := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  exact Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure _ hp'
    (fun ρ h0 hρ => by rw [heq]; exact hfits ρ h0 hρ) hq
    (fun ρ h0 hρ => by rw [heq]; exact hdyn ρ h0 hρ)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem opt_elim_zero_loc {α : Type} (o : Option α) : o.elim (0 : ℕ) (fun _ => 0) = 0 := by
  cases o <;> rfl

private theorem ijCore_decoupled_kcok (K u q qep Wc L R : ℕ) (Bdr : ℕ → ℕ) (BRk : ℕ)
    (huK : u ≤ K) (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hqRk : ∀ x : (B 32).denote, (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + K + 2 ^ 33))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 2 * ℓ + 2 ^ 23)))
    (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr) :
    KCOK S ℓ w cap MP hWin qc Q_dom (IjCorePreDec K u Wc R)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ _ => True) (q * dlCB R + BRk + 6 + Bdr Wc) := by
  have hw64 : 64 ≤ w := hWin.1
  have hFc64 : Fits w (16 * w * (Wc + 64)) := by
    simp only [Fits] at hFc ⊢
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hFc
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KCOK.conseq (KCOK.bind (Bc := 0) (Qb := fun _ _ => True)
      (Qa := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (e2eDlArgT ℓ))).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧
          bLen ℓ Pt x.2.2 ≤ Wc ∧ DlRecOK R x.1)
      (KCOK.ret (KEOK.struct _ rfl fun ρ h => by
        match ρ, h with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), ⟨⟨h4, hW, hc, hR⟩, _⟩ =>
          exact ⟨h4, hW, hc, hR⟩))
      (KCOK.ite (Bb := 0 + (q * dlCB R + 0 + (0 + (0 + BRk + 0))))
        (Qb := fun _ _ => True) (Q := fun _ _ => True)
        ?rfc
        (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
        (KCOK.bind (KCOK.sample_bv256 hWin)
          (KCOK.bind (Bc := Bdr Wc)
            (Qa := fun _ (y : Option (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
              (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)))).denote) =>
              ∀ v, y = some v → GhostSnapWFW (u + 1) v.1 ∧ v.2.1 ≤ u + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
            ?drc
            (KCOK.caseOpt (Q := fun _ _ => True)
              (Qe := fun _ (y : Option (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
                (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)))).denote) =>
                ∀ v, y = some v → GhostSnapWFW (u + 1) v.1 ∧ v.2.1 ≤ u + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
              (KEOK.struct (B := 0) _ rfl fun ρ hp => ?dlv)
              (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
              (KCOK.ite (Bb := 0) (Qb := fun _ _ => True) (Q := fun _ _ => True)
                ?ltc
                (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial))
                (KCOK.ite (Bb := 0) (Qb := fun _ _ => True) (Q := fun _ _ => True)
                  ?triv
                  (KCOK.ret (B := 0) ?acc)
                  (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)))))))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)
  case dlv =>
    intro v h
    rw [env_eta_cons ρ] at h
    exact hp.2 v h
  case drc =>
    refine KCOK.conseq (hDr u Wc hFu1 hu144 hFc64
      [CryptoVerification.E2E.Costed.BV256,
        .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
        e2eTTop ℓ] _
      (.pair (CryptoGames.SM.pGet (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsSt
          (.fst .v1)) (.fst (.snd .v1))) (.pair (.snd (.snd .v1)) .v0)) 0
      (KEOK.struct _ rfl fun ρ hp => ?darg)) (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
    match ρ, hp with
    | .cons _ (.cons _ _), ⟨⟨⟨_, _, hW, hc, _⟩, _⟩, _⟩ =>
      exact ⟨ghostSnap_pGet _ _ hW, hc⟩
  case rfc =>
    have hF33 : Fits w (K + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
    refine keok_orE (Pt := Pt) (Γ := ijRefCtx ℓ) (Qa := fun _ _ => True)
      (Qb := fun _ _ => True) (Ba := 0) _ _ (KEOK.struct _ rfl fun _ _ => trivial)
      (keok_orE (Pt := Pt) (Γ := ijRefCtx ℓ) (Qa := fun _ _ => True)
        (Qb := fun _ _ => True) _ _ ?intr
        (keok_orE (Pt := Pt) (Γ := ijRefCtx ℓ) (Qa := fun _ _ => True)
          (Qb := fun _ _ => True) _ _ ?sinj ?rkc))
    case sinj =>
      refine Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd.KEOK.not
        (Qa := fun _ _ => True) (Q := fun _ _ => True) ?_ fun _ _ _ _ => trivial
      refine keok_liftPure_aExpr_dyn (Q := fun _ _ => True) (B := 0) L 0 3839 0
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
        (Γ := ijRefCtx ℓ)
        (fun ρ => .cons (gsShpK ℓ Pt K, shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (ijEps6 K (envTl ρ)))
        (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeInjE (2 + 1) (.fst .v0))
        ?hpS ?eS ?okS ?dynS (fun _ _ _ _ => trivial)
      case hpS =>
        simp only [ExprOps, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeInjE,
          CryptoGames.SM.healedByE, CryptoGames.SM.minN, CryptoGames.SM.leN,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Expr.v0, Expr.v1,
          and_self]
      case eS =>
        intro ρ hp _
        match ρ, hp with
        | .cons _ ρ6, ⟨h, hg, _⟩ =>
          exact ⟨⟨hg, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, envSat_ijEps6_dec K u Wc R ρ6 h⟩
      case okS =>
        intro ρ _ _
        dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeInjE,
          CryptoGames.SM.healedByE, CryptoGames.SM.minN, CryptoGames.SM.leN,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Expr.v0, Expr.v1]
        dsimp only [liftPureAtomicExpr,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
        dsimp only [aExpr, AEnv.get, ijEps6, gsShpK, kindUniformShp, liftVar, liftTy]
        simp only [AEnv.get_zero]
        simp only [Fits] at hF33 ⊢
        and_intros <;> first | trivial | omega
      case dynS =>
        intro ρ _ _
        dsimp only [Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeInjE,
          CryptoGames.SM.healedByE, CryptoGames.SM.minN, CryptoGames.SM.leN,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTL,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEpoch, Expr.v0, Expr.v1]
        dsimp only [liftPureAtomicExpr,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
        simp only [exprWork, Nat.add_zero, max_self, opt_elim_zero_loc, le_refl]
    case rkc =>
      refine Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd.KEOK.not
        (Qa := fun _ _ => True) (Q := fun _ _ => True) ?_ fun _ _ _ _ => trivial
      refine ijRk_keok (Γ := ijRefCtx ℓ) hℓ hcap Wc BRk hqRk _
        (KEOK.struct (Γ := liftCtx (Pt := Pt) (ijRefCtx ℓ)) _ rfl fun ρ h => ?_)
      match ρ, h with
      | .cons _ _, h => exact h.2.2.2.1
    case intr =>
      simp only [CryptoGames.SM.isSomeE, liftE2EExpr]
      refine KEOK.caseOpt (Qe := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0) ?inT
        (KEOK.struct _ rfl fun _ _ => trivial) (KEOK.struct _ rfl fun _ _ => trivial)
      refine keok_liftPure_aExpr_dyn L 0 3839 0
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
        (Γ := ijRefCtx ℓ)
        (fun ρ => .cons (gsShpK ℓ Pt K, shpOf (aEnc ℓ Pt) _ (envHd ρ).2) (ijEps6 K (envTl ρ)))
        (e2eInTransitE q (.fst .v0) (CryptoGames.SM.otherE (.fst (.snd .v0))) (.snd (.snd .v0)))
        ?hpI ?ein ?okin ?dynin (fun _ _ _ _ => trivial)
      case hpI =>
        simp only [ExprOps, IsInlE2EOp, CryptoGames.SM.boolEq, CryptoGames.SM.otherE,
          CryptoGames.SM.posSender, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, e2eInTransitE,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
          Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, and_self]
      case ein =>
        intro ρ hp _
        match ρ, hp with
        | .cons _ ρ6, ⟨h, hg, _⟩ =>
          exact ⟨⟨hg, sat_shpOf (aEnc ℓ Pt) _ _ rfl⟩, envSat_ijEps6_dec K u Wc R ρ6 h⟩
      case okin =>
        intro ρ hp _
        dsimp only [CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.posSender,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, e2eInTransitE,
          Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
          Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
        dsimp only [liftPureAtomicExpr,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
        dsimp only [aExpr, AEnv.get, ijEps6, gsShpK, kindUniformShp, liftVar, liftTy]
        refine ⟨⟨trivial, trivial, trivial⟩, by simp only [Fits] at hFq ⊢; omega, trivial,
          ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ?_⟩
        simp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureGateHooks]
        match ρ, hp with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))),
            ⟨_, _, _, hc, _⟩ =>
          simp only [AEnv.get_zero, AEnv.get_succ]
          dsimp only [envHd, envTl, shpOf]
          exact hgate _ hc
      case dynin =>
        intro ρ hp _
        match ρ, hp with
        | .cons x _, ⟨_, _, _, _, hR⟩ =>
          dsimp only [CryptoGames.SM.boolEq, CryptoGames.SM.otherE, CryptoGames.SM.posSender,
            Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecPos,
            Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eRecCt,
            Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTrans, e2eInTransitE,
            Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.bytesEqE, Expr.v0, Expr.v1,
            Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
          dsimp only [liftPureAtomicExpr,
            Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.liftPureAtomicOp,
            Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.mkPureOp]
          simp only [exprWork, Nat.zero_add, Nat.add_zero]
          dsimp only [Expr.eval, liftVar, Env.get]
          refine loopX_le_of_mem q (dlCB R) _ _ fun r hr => ?_
          have hb := blobEq_rec_le R hw64 r.2.2.1 x.2.2 (hR r hr)
          dsimp only [rkPureOpW]
          rw [max_self, Nat.zero_add]
          exact hb
  case ltc =>
    refine keok_pure_lift_loc (Q := fun _ _ => True) (B := 0)
      (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT
          (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)),
        .opt (.prod CryptoVerification.E2E.Costed.GhostStT
          (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))),
        CryptoVerification.E2E.Costed.BV256,
        .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
        e2eTTop ℓ]) _ (by simp only [ExprOps, Expr.v0, and_self]) ?_ (fun _ _ _ => trivial) ?_
    · intro ρ _ _
      simp only [liftPureAtomicExpr, Expr.v0, exprFitsW]
      refine ⟨?_, trivial⟩
      simp only [Fits] at hFq ⊢; omega
    · intro ρ _ _
      simp only [liftPureAtomicExpr, Expr.v0, exprWork]
      omega
  case triv =>
    refine ijTriv_keok K q qep hPt hFq fun ρ h => ?_
    have hs := h.1.1.1.1.1.2.1
    have h0 := h.1.2
    exact ⟨hs, (h0 _ rfl).2.1.trans (Nat.succ_le_succ huK), (h0 _ rfl).2.2⟩
  case acc =>
    have hFq' : Fits w (q + K + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
    refine ijAcc_keok_gen (Γ := ijLeafCtx ℓ) K q hPt hFq' .zero (.succ (.succ (.succ .zero)))
      fun ρ hp => ?_
    have hs := hp.1.1.1.1.1.1.2.1
    match ρ, hs with
    | .cons _ (.cons _ (.cons _ (.cons _ _))), hs => exact hs

private theorem runLiftedIjCore_decoupled_kcok (K u q qep Wc L R : ℕ) (Bdr : ℕ → ℕ) (BRk : ℕ)
    (huK : u ≤ K) (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hqRk : ∀ x : (B 32).denote, (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + K + 2 ^ 33))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 2 * ℓ + 2 ^ 23)))
    (hgate : DlGateOK ℓ Pt w L Wc)
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt)}
    {ijArgE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod .bool (B 32))} {B0 : ℕ}
    (hgs : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE ijArgE)
      (fun _ x => (Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧
        DlRecOK R x.1) ∧ bLen ℓ Pt x.2.2 ≤ Wc) B0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (runLiftedIjCore (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE ijArgE)
      (fun _ _ => True) (B0 + (q * dlCB R + BRk + 6 + Bdr Wc)) := by
  unfold runLiftedIjCore
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      (Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧
        DlRecOK R x.1) ∧ bLen ℓ Pt x.2.2 ≤ Wc)
    (KCOK.ret hgs) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.le_refl _)
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ DlRecOK R x.1)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx.1
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1 ∧ DlRecOK R x.1)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ _, ⟨_, hx⟩ => exact hx
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True)
    (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  refine KCOK.conseq (KCOK.bind
    (Qa := fun _ (x : (Ty.prod .bool (B 32)).denote) => bLen ℓ Pt x.2 ≤ Wc)
    (KCOK.ret (KEOK.struct _ rfl fun ρ h => ?_)) ?_) (fun _ h _ => h) (fun _ _ _ _ h => h)
    (Nat.le_of_eq (Nat.zero_add _))
  · match ρ, h with
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))),
        ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => exact hx.2
  refine KCOK.renComp wk6Ren (ijCore_decoupled_kcok K u q qep Wc L R Bdr BRk huK hℓ hcap hqRk hPt
    hFq hFu1 hu144 hFc hgate hDr) fun ρ' h hf => ?_
  match ρ', h, hf with
  | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
      ⟨⟨⟨⟨⟨⟨⟨_, _⟩, h2⟩, h3⟩, _⟩, _⟩, _⟩, hb⟩, hf =>
    refine ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))),
      ⟨⟨h3.1, h3.2.1, hb, h3.2.2⟩, h2.1⟩, ?_,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem.get_wk6Ren b r3 r2 r1
        a2 a1 _,
      fun _ hy => hy⟩
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, trivial⟩

private theorem ijArm_decoupled_kcok (K u k_sh q qep Wc : ℕ)
    (huK : u ≤ K) (hcap : cap ≤ 2 ^ 17) (hℓ : ℓ < 10 ^ 6)
    (Bdr BRk : ℕ → ℕ)
    (hqRk : ∀ Wc' (x : (B 32).denote), (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc' →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk Wc' ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + K + 2 ^ 33))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)))
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sessHTy ℓ Pt))
    (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod .bool (B 32)))
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => ((Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1) ∧
        SessArmOK ℓ k_sh x.2.1) ∧
        (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧ GsTransWF ℓ x.1) 0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ _ => True)
      (0 + (q * dlCB (2 * ℓ + 130000) + BRk Wc + 6 + Bdr Wc)) := by
  have hFc2 : Fits w (16 * w * (Wc + 2 * ℓ + 2 ^ 23)) := by
    simp only [Fits] at hFc ⊢
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hFc
  unfold haltedDrIjArmC
  refine KCOK.conseq (KCOK.bind (Qb := fun _ _ => True)
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (B 32)))).denote) =>
      ((Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1) ∧ SessArmOK ℓ k_sh x.2.1) ∧
      (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Wc ∧ GsTransWF ℓ x.1)
    (KCOK.ret hin)
    (KCOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (runLiftedIjCore_decoupled_kcok K u q qep Wc (2 * ℓ + 2 ^ 22) (2 * ℓ + 130000) Bdr (BRk Wc)
        huK hℓ (by omega) (hqRk Wc) hPt hFq hFu1 hu144 hFc2
        (dlGateOK_of_fits (ℓ := ℓ) (Pt := Pt) w Wc hFc) hDr (B0 := 0)
        (KEOK.struct _ rfl fun ρ h => ?_))
      (KCOK.ret (KEOK.struct (B := 0) _ rfl fun _ _ => trivial))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)
  match ρ, h with
  | .cons _ _, ⟨_, hx⟩ => exact ⟨⟨hx.1.1.1, hx.1.1.2, hx.2.2⟩, hx.2.1⟩

private theorem crArm_decoupled_kcok (K u k_sh q : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + K + 2 ^ 33))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sessHTy ℓ Pt))
    (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair gsE (.pair shE argE))
      (fun _ x => (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1) ∧
        SessArmOK ℓ k_sh x.2.1) 0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ _ => True) (0 + crArmBudget17 ℓ q) := by
  unfold haltedDrCrArmC
  refine KCOK.conseq (KCOK.bind (Qb := fun _ _ => True)
    (Qa := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) .bool)).denote) =>
      (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1) ∧ SessArmOK ℓ k_sh x.2.1)
    (KCOK.ret hin)
    (KCOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (runLiftedCrCore_kcok K q hPt hFq (B0 := 0) (KEOK.struct _ rfl fun ρ h => ?_))
      (KCOK.ret (KEOK.struct (B := 0) _ rfl fun _ _ => trivial))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by unfold crArmBudget17; omega)
  match ρ, h with
  | .cons _ _, ⟨_, hx⟩ => exact hx.1.1

private theorem recvTail_decoupled_kcok [Inhabited Pt]
    (K u k_sh q qep Wc : ℕ)
    (huK : u ≤ K) (hk_sh_le : k_sh ≤ K) (hcap : cap ≤ 2 ^ 17) (hℓ : ℓ < 10 ^ 6)
    (Bdr BRk : ℕ → ℕ) (Bq BR : ℕ)
    (hqRk : ∀ Wc' (x : (B 32).denote), (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc' →
      qc.XQ (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x + 6 ≤ BRk Wc' ∧
        Q_dom (.inl (.inl ⟨_, rk_isSome (S := S) MP⟩)) x)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + K + 2 ^ 33))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)))
    (hDr : DrReceiveKCOK S ℓ w cap Pt MP hWin qc Q_dom Bdr)
    (hBraid : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK.SpqrQryOK
      S ℓ w Pt MP hWin qc Q_dom .spqrBraidRecv (dlBraidW ℓ + 2 ^ 21) Bq)
    (hDlLe : 0 + dlArmB w Bdr (fun q' => dlPostB ℓ q' Bq) ℓ q Wc ≤ BR)
    (hIjLe : 0 + (q * dlCB (2 * ℓ + 130000) + BRk Wc + 6 + Bdr Wc) ≤ BR)
    (hCrLe : 0 + crArmBudget17 ℓ q ≤ BR)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sessHTy ℓ Pt))
    (tailE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (smRecvTailTy ℓ Pt))
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair (.pair gsE shE) tailE)
      (fun _ x => ((Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1.1 ∧ GsWFW u x.1.1) ∧
        SessArmOK ℓ k_sh x.1.2) ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2) 0) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ _ => True) (0 + BR) := by
  have hFq_dl : Fits w (q + K + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  unfold haltedDrRecvTailC
  refine KCOK.conseq
    (KCOK.bind
      (Qa := fun _ (x : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
        (smRecvTailTy ℓ Pt)).denote) =>
        ((Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1.1 ∧ GsWFW u x.1.1) ∧ SessArmOK ℓ k_sh x.1.2) ∧
          GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2)
      (Qb := fun _ _ => True)
      (Bc := 0) (Bk := 0 + BR)
      (KCOK.ret hin) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  have hp1 : ExprOps IsPureE2EOp
      (Expr.snd .v0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt) :: Γ)
        (smRecvTailTy ℓ Pt)) := by
    simp [ExprOps, Expr.v0]
  refine KCOK.caseSum_pure hp1
    (Qe := fun _ (s1 : (smRecvTailTy ℓ Pt).denote) => RecvTailCtLe ℓ Pt Wc s1)
    (Q := fun _ _ => True) (Be := 0) (Bbody := BR)
    (KEOK.struct (B := 0) _ rfl fun ρ1 h => by
      rcases ρ1 with _ | ⟨_, _⟩
      dsimp only [Expr.v0, Expr.eval, Env.get]
      exact h.2.2.2)
    ?_ ?_
  · refine KCOK.conseq
      (dlArm_decoupled_kcok K u k_sh q Wc hk_sh_le hcap hℓ hPt hFq_dl hFu1 hu144 hFc
        Bdr Bq hDr hBraid (.fst (.fst .v1)) (.snd (.fst .v1)) .v0
        (KEOK.struct _ rfl fun ρ2 h => by
          rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
          dsimp only [Expr.v0, Expr.v1, Expr.eval, Env.get]
          exact ⟨h.1.2.1, h.2, h.1.2.2.1⟩))
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) hDlLe
  · have hp2 : ExprOps IsPureE2EOp
        (Expr.v0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Ty.sum (.prod .bool (B 32)) .bool ::
            Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt) :: Γ)
          (Ty.sum (.prod .bool (B 32)) .bool)) := by
      simp [ExprOps, Expr.v0]
    refine KCOK.conseq
      (KCOK.caseSum_pure hp2
        (Qe := fun _ (s2 : (Ty.sum (.prod .bool (B (ℓ := ℓ) (Pt := Pt) 32)) .bool).denote) =>
          RecvTailCtLe ℓ Pt Wc (.inr s2))
        (Q := fun _ _ => True) (Be := 0) (Bbody := BR)
        (KEOK.struct (B := 0) _ rfl fun ρ2 h => by
          rcases ρ2 with _ | ⟨_, _⟩
          dsimp only [Expr.v0, Expr.eval, Env.get]
          exact h.2)
        ?_ ?_)
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)
    · refine KCOK.conseq
        (ijArm_decoupled_kcok K u k_sh q qep Wc huK hcap hℓ Bdr BRk hqRk hPt hFq hFu1 hu144 hFc hDr
          (.fst (.fst .v2)) (.snd (.fst .v2)) .v0
          (KEOK.struct _ rfl fun ρ3 h => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
            dsimp only [Expr.v0, Expr.v2, Expr.eval, Env.get]
            exact ⟨h.1.1.2.1, h.2, h.1.1.2.2.1⟩))
        (fun _ h _ => h) (fun _ _ _ _ _ => trivial) hIjLe
    · refine KCOK.conseq
        (crArm_decoupled_kcok K u k_sh q hPt hFq_dl (.fst (.fst .v2)) (.snd (.fst .v2)) .v0
          (KEOK.struct _ rfl fun ρ3 h => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
            dsimp only [Expr.v0, Expr.v2, Expr.eval, Env.get]
            exact h.1.1.2.1))
        (fun _ h _ => h) (fun _ _ _ _ _ => trivial) hCrLe

end RecvTailDecoupled

private abbrev rkAOpLoc (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  Sum.inl (Sum.inr _root_.ReductionDsl.AtomicCurveCheckOp.checkRatchetKeyOnCurve)

private abbrev rkKTagLoc (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) :
    (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag :=
  .inl (.inl ⟨rkAOpLoc ℓ MP, rk_isSome (S := S) MP⟩)

private theorem toQ_checkRatchetKeyOnCurve_le_loc (S : Setup) (ℓ w Wc : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hx : (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (rkKTagLoc S ℓ Pt MP w hWin) x)).length ≤ Wc + 64 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (rkAOpLoc ℓ MP) (rk_isSome (S := S) MP) rfl x)
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
    (rkKTagLoc S ℓ Pt MP w hWin) x)).length ≤ Wc + 64
  refine (le_of_eq hb.symm).trans ?_
  refine (le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.curve .checkRatchetKeyOnCurve))
    (sessDomTy ℓ Pt (.curve .checkRatchetKeyOnCurve)) rfl x))).trans ?_
  rw [List.length_append]
  have hpre : (([false, true] ++ sessOpTagBits (.curve .checkRatchetKeyOnCurve))).length ≤ 22 := by
    have ht := sessOpTagBits_len_le (.curve .checkRatchetKeyOnCurve) rfl
    rw [List.length_append]; show 2 + _ ≤ 22; omega
  have hdom : (((sessDomTy ℓ Pt (.curve .checkRatchetKeyOnCurve)).bitCodec
      (sessDom_noTbl (.curve .checkRatchetKeyOnCurve))).encode x).length =
      (aEnc ℓ Pt (.bytes 32) x).length := rfl
  rw [hdom]
  omega

private theorem recvTail_decoupled_xq17 {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (K u k_sh q qep Wc : ℕ)
    (huK : u ≤ K) (hk_sh_le : k_sh ≤ K) (hℓ : ℓ ≤ 999999)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFq : Fits w (q + qep + K + 2 ^ 33))
    (hFu1 : Fits w (u + 1)) (hu144 : u + 1 ≤ 2 ^ 144)
    (hFc : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sessHTy ℓ Pt))
    (tailE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (smRecvTailTy ℓ Pt))
    (hin : KEOK S ℓ w (2 ^ 17) MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      P (.pair (.pair gsE shE) tailE)
      (fun _ x => ((Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1.1 ∧ GsWFW u x.1.1) ∧
        SessArmOK ℓ k_sh x.1.2) ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2) 0) :
    KCOK S ℓ w (2 ^ 17) MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ _ => True)
      (0 + recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ q qep Wc) := by
  have hℓ6 : ℓ < 10 ^ 6 := by omega
  have hqRk : ∀ Wc' (x : (B (ℓ := ℓ) (Pt := Pt) 32).denote),
      (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc' →
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (rkKTagLoc S ℓ Pt MP w hWin) x + 6 ≤ BqRk17 ℓ Wc' ∧
        (fun _ _ => True) (rkKTagLoc S ℓ Pt MP w hWin) x := by
    intro Wc' x hx
    refine ⟨?_, trivial⟩
    have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin (rkAOpLoc ℓ MP) (rk_isSome (S := S) MP) rfl x
    rw [xqOpK_checkRatchetKeyOnCurve] at h1
    have hlen := toQ_checkRatchetKeyOnCurve_le_loc S ℓ w Wc' Pt MP hWin x hx
    dsimp only [rkKTagLoc] at hlen ⊢
    have hm := Nat.mul_le_mul_left 54 hlen
    unfold BqRk17; omega
  exact recvTail_decoupled_kcok K u k_sh q qep Wc huK hk_sh_le le_rfl hℓ6
    (drReceiveBudget17 ℓ) (BqRk17 ℓ) (BqBraid17 ℓ (dlBraidW ℓ))
    (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ q qep Wc)
    hqRk hPt hFq hFu1 hu144 hFc
    (drReceiveKCOK_xq17 S ℓ w (2 ^ 17) Pt MP hWin hℓ (by decide) hPt
      (spqrRecvKCOK S ℓ w (2 ^ 17) Pt MP hWin _ (fun _ _ => True)))
    (spqrQryOK_braidRecv_xq17 S ℓ w Pt MP hWin (dlBraidW ℓ))
    (by unfold recvTailBudget dlArmBudget17; omega)
    (by unfold recvTailBudget ijArmBudget17; omega)
    (by unfold recvTailBudget; omega)
    gsE shE tailE hin

private def DecStateInv (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (K u k_sh : ℕ)
    (s : (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt).denote ×
      List (sessHTy ℓ Pt).denote) : Prop :=
  GsAllWF S ℓ s ∧
    (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) gs ∧ GsWFW u gs) ∧
    (∀ sh ∈ s.2, SessArmOK ℓ k_sh sh)

private theorem act_gs_dec_of_prep {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (b : QueryBudget) (qSt K u k_sh : ℕ)
    (ρ : Env (stepCtx S ℓ Pt Γ')) top po act
    (htop : top = (topE (MP := MP) Γ').eval ρ)
    (hpo : po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ)) (hinr : po = .inr act)
    (hD : DecStateInv S ℓ Pt K u k_sh (envHd (envTl ρ))) :
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) act.1 ∧ GsWFW u act.1 := by
  have h := hpo.symm.trans hinr
  obtain ⟨hmem, hg⟩ :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem.appLiftPrep_inr_mem
      (stOps ℓ MP) _ _ _ _ _ act h
  subst htop
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
  exact hD.2.1 _ hmem act.1 hg

private theorem armIn_dec_of_stepArmPre {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (b : QueryBudget) (qSt K u k_sh : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → DecStateInv S ℓ Pt K u k_sh (envHd (envTl ρ)))
    (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h : StepArmPre (MP := MP) P (fun _ sh => SessArmOK ℓ k_sh sh) b qSt ρ4) :
    (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) (envHd (envTl ρ4)).1 ∧ GsWFW u (envHd (envTl ρ4)).1) ∧
      SessArmOK ℓ k_sh (envHd ρ4) := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, hpo, hinr, hsh⟩ := (stepArmPre_cons P _ b qSt sh act po top ρ).1 h
  exact ⟨act_gs_dec_of_prep b qSt K u k_sh ρ top po act htop hpo hinr (hP ρ hPρ), hsh⟩

private theorem haltedStepFuel_decoupled_of_parts {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MPb : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b_pad : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MPb) w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MPb) w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt (mpArgsOfBundle MPb) w (hwPos hWin)).dom g).denote → Prop)
    (K u k_sh m_pad : ℕ)
    {Btop Bprep Binl Btrk Bfin BTr BCh BRt B_out : ℕ}
    (hTop : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue.TopFuel
      S ℓ MPb qep w n hWin b_pad qStart qs qc Q_dom (DecStateInv S ℓ Pt K u k_sh) Btop)
    (hPrep : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue.PrepFuel
      S ℓ MPb qep w n hWin b_pad qStart qs qc Q_dom (DecStateInv S ℓ Pt K u k_sh) Bprep)
    (hInl : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue.InlFuel
      S ℓ MPb qep w n hWin b_pad qStart qs qc Q_dom (DecStateInv S ℓ Pt K u k_sh) Binl)
    (hTrk : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue.TrackFuel
      S ℓ MPb qep w n hWin b_pad qStart qs qc Q_dom (DecStateInv S ℓ Pt K u k_sh) Btrk)
    (hFin : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue.FinFuel
      S ℓ MPb qep w n hWin b_pad qStart qs qc Q_dom (DecStateInv S ℓ Pt K u k_sh) Bfin)
    (hTrA : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
      (gsE : Expr (atomicE2EOps ℓ (mpArgsOfBundle MPb).P (mpArgsOfBundle MPb).sp.C
        (mpArgsOfBundle MPb).sp.K (mpArgsOfBundle MPb).sp.decT (mpArgsOfBundle MPb).sp.encT)
        Γ (gsAtomicTy ℓ Pt))
      (shE : Expr _ Γ (sessHTy ℓ Pt))
      (argE : Expr _ Γ (trArgAtomicTy ℓ Pt)),
      KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MPb) hWin qc Q_dom P (.pair gsE (.pair shE argE))
        (fun _ x => (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1) ∧
          SessArmOK ℓ k_sh x.2.1) 0 →
      KCOK S ℓ w (2 ^ 17) (mpArgsOfBundle MPb) hWin qc Q_dom P
        (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl ((Finset.range qStart).sup qs) (2 + 1)
          (stepQepC ((Finset.range qStart).sup qs) qep) gsE shE argE)
        (fun _ _ => True) (0 + BTr))
    (hChA : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
      (gsE : Expr (atomicE2EOps ℓ (mpArgsOfBundle MPb).P (mpArgsOfBundle MPb).sp.C
        (mpArgsOfBundle MPb).sp.K (mpArgsOfBundle MPb).sp.decT (mpArgsOfBundle MPb).sp.encT)
        Γ (gsAtomicTy ℓ Pt))
      (shE : Expr _ Γ (sessHTy ℓ Pt))
      (argE : Expr _ Γ (chArgAtomicTy ℓ Pt)),
      KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MPb) hWin qc Q_dom P (.pair gsE (.pair shE argE))
        (fun _ x => (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1 ∧ GsWFW u x.1) ∧
          SessArmOK ℓ k_sh x.2.1) 0 →
      KCOK S ℓ w (2 ^ 17) (mpArgsOfBundle MPb) hWin qc Q_dom P
        (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl ((Finset.range qStart).sup qs) (2 + 1)
          (stepQepC ((Finset.range qStart).sup qs) qep) gsE shE argE)
        (fun _ _ => True) (0 + BCh))
    (hRtA : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
      (gsE : Expr (atomicE2EOps ℓ (mpArgsOfBundle MPb).P (mpArgsOfBundle MPb).sp.C
        (mpArgsOfBundle MPb).sp.K (mpArgsOfBundle MPb).sp.decT (mpArgsOfBundle MPb).sp.encT)
        Γ (gsAtomicTy ℓ Pt))
      (shE : Expr _ Γ (sessHTy ℓ Pt))
      (tailE : Expr _ Γ (smRecvTailTy ℓ Pt)),
      KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MPb) hWin qc Q_dom P (.pair (.pair gsE shE) tailE)
        (fun _ x => ((Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) x.1.1 ∧ GsWFW u x.1.1) ∧
          SessArmOK ℓ k_sh x.1.2) ∧ GsTransWF ℓ x.1.1 ∧
          RecvTailCtLe ℓ Pt (sessionIOBound ℓ qep n) x.2) 0 →
      KCOK S ℓ w (2 ^ 17) (mpArgsOfBundle MPb) hWin qc Q_dom P
        (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl ((Finset.range qStart).sup qs)
          (stepQepC ((Finset.range qStart).sup qs) qep) gsE shE tailE)
        (fun _ _ => True) (0 + BRt))
    (hH : GlueHyps (Pt := Pt) ℓ qep w n b_pad qStart qs)
    (hCt : RecvTailCtPre S ℓ MPb qep w n b_pad qStart qs (DecStateInv S ℓ Pt K u k_sh))
    (hB : asmB Btop Bprep Binl Btrk Bfin BTr BCh BRt ≤ B_out) :
    KCOK S ℓ w (2 ^ 17) (mpArgsOfBundle MPb) hWin qc Q_dom
      (StepPre S ℓ qep w n b_pad qStart qs (DecStateInv S ℓ Pt K u k_sh) m_pad)
      (haltedStepLocalSmGenC
        (haltedDrStepOps (Pt := Pt) ℓ (mpArgsOfBundle MPb).P (mpArgsOfBundle MPb).sp.C
          (mpArgsOfBundle MPb).sp.K (mpArgsOfBundle MPb).sp.decT (mpArgsOfBundle MPb).sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b_pad) qStart
        ((Finset.range qStart).sup qs) qep (Γ := stepCtx S ℓ Pt []) .v1 (.fst .v0) (.snd .v0))
      (fun _ _ => True) B_out := by
  let G := DecStateInv S ℓ Pt K u k_sh
  have hDecP : ∀ ρ : Env (stepCtx S ℓ Pt []),
      StepPre S ℓ qep w n b_pad qStart qs G m_pad ρ →
      DecStateInv S ℓ Pt K u k_sh (envHd (envTl ρ)) := by
    intro ρ hp; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2
  have hGsP : ∀ ρ : Env (stepCtx S ℓ Pt []),
      StepPre S ℓ qep w n b_pad qStart qs G m_pad ρ →
      GsAllWF S ℓ (envHd (envTl ρ)) := fun ρ hp => (hDecP ρ hp).1
  refine KCOK.conseq ?_ (fun _ h _ => h) (fun _ _ _ _ h => h) hB
  refine KCOK.bind (Qa := fun ρ y => y = (topE (MP := mpArgsOfBundle MPb) []).eval ρ)
    (KCOK.ret (KEOK.conseq (hTop hH m_pad []) (fun _ h _ => h) (fun _ _ _ _ h => h) le_rfl)) ?_
  refine KCOK.bind
    (Qa := fun ρ y => y = (prepE (MP := mpArgsOfBundle MPb) [] (onlineClampedBudget b_pad) qStart).eval ρ)
    (KCOK.ret (KEOK.conseq (hPrep hH m_pad []) (fun _ h _ => h) (fun _ _ _ _ h => h) le_rfl)) ?_
  refine KCOK.caseSum_pure (by trivial) (Qe := fun ρ y => envHd ρ = y) (Be := 0)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure _ (by trivial)
      (fun _ _ _ => by trivial) (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl)
      (fun _ _ _ => Nat.le_refl _)) ?_ ?_
  · exact KCOK.ret (KEOK.conseq (hInl hH m_pad []) (fun _ h _ => h) (fun _ _ _ _ h => h)
      (le_max_left _ _))
  refine KCOK.conseq (KCOK.bind (Qa := fun _ sh => SessArmOK ℓ k_sh sh) (KCOK.ret ?_) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_right _ _)
  · have hTrkShp := trackE_shp (S := S) (MP := mpArgsOfBundle MPb) (cap := 2 ^ 17) hWin (Γ' := [])
      (onlineClampedBudget b_pad) qStart k_sh
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue.TrkPre
        S ℓ MPb qep w n b_pad qStart qs G m_pad)
      (fun ρ3 h => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨top, ρ⟩⟩⟩
        obtain ⟨⟨⟨hPρ, htop⟩, -⟩, -⟩ := h
        change top = (topE (MP := mpArgsOfBundle MPb) []).eval ρ at htop
        subst htop
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
        exact (hDecP _ hPρ).2.2)
    have hT := KEOK.post_and_ksupp (hTrk hH m_pad []) (kSupp_of_nf hTrkShp)
    exact KEOK.conseq hT (fun _ h _ => h) (fun _ _ _ _ h => h.2) le_rfl
  refine KCOK.conseq (KCOK.bind (Qa := fun _ _ => True) ?_
    (KCOK.ret (KEOK.conseq (hFin hH m_pad [])
      (fun _ h _ => And.intro (And.left (And.left h)) trivial)
      (fun _ _ _ _ _ => trivial) le_rfl)))
    (fun _ h _ => h) (fun _ _ _ _ h => h) le_rfl
  refine KCOK.caseSum_pure (by trivial)
    (Qe := fun ρ y => (tagE (MP := mpArgsOfBundle MPb) []).eval ρ = y) (Be := 0)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure _ (by trivial)
      (fun _ _ _ => by trivial) (fun _ _ _ => rfl) (fun _ _ _ => Nat.le_refl _)) ?_ ?_
  · refine KCOK.conseq
      (hTrA (.fst .v2) .v1 .v0
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure _ (by trivial)
          (fun _ _ _ => by trivial)
          (fun ρ h _ => by
            rcases ρ with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ3⟩⟩⟩
            exact armIn_dec_of_stepArmPre (onlineClampedBudget b_pad) qStart K u k_sh _ hDecP
              (.cons sh (.cons act ρ3)) h.1)
          (fun _ _ _ => Nat.le_refl _)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by rw [Nat.zero_add]; exact le_max_left _ _)
  refine KCOK.conseq (KCOK.caseSum_pure (by trivial) (Qe := fun ρ y => envHd ρ = y) (Be := 0)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure _ (by trivial)
      (fun _ _ _ => by trivial) (fun ρ _ _ => by rcases ρ with _ | ⟨_, _⟩; rfl)
      (fun _ _ _ => Nat.le_refl _)) ?_ ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (le_max_right _ _)
  · refine KCOK.conseq
      (hChA (.fst .v3) .v2 .v0
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure _ (by trivial)
          (fun _ _ _ => by trivial)
          (fun ρ h _ => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ3⟩⟩⟩⟩
            exact armIn_dec_of_stepArmPre (onlineClampedBudget b_pad) qStart K u k_sh _ hDecP
              (.cons sh (.cons act ρ3)) h.1.1)
          (fun _ _ _ => Nat.le_refl _)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by rw [Nat.zero_add]; exact le_max_left _ _)
  · refine KCOK.conseq
      (hRtA (.fst .v3) .v2 .v0
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pure _ (by trivial)
          (fun _ _ _ => by trivial)
          (fun ρ h _ => by
            rcases ρ with _ | ⟨tl, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ3⟩⟩⟩⟩
            obtain ⟨⟨hA, htag⟩, htl⟩ := h
            have h1 := armIn_dec_of_stepArmPre (onlineClampedBudget b_pad) qStart K u k_sh _ hDecP
              (.cons sh (.cons act ρ3)) hA
            have h2 := gsTrans_of_stepArmPre (MP := mpArgsOfBundle MPb) (onlineClampedBudget b_pad)
              qStart _ (fun _ sh0 => SessArmOK ℓ k_sh sh0) hGsP (.cons sh (.cons act ρ3)) hA
            have h3 := hCt m_pad [] (.cons sh (.cons act ρ3)) (And.intro (And.left hA) trivial) tl
              (htag.trans (congrArg Sum.inr htl))
            exact ⟨h1, h2, h3⟩)
          (fun _ _ _ => Nat.le_refl _)))
      (fun _ h _ => h) (fun _ _ _ _ h => h) (by rw [Nat.zero_add]; exact le_max_right _ _)

private theorem fits_u1_of_fqK {w a b K u : ℕ} (hu : u ≤ K) (h : Fits w (a + b + K + 2 ^ 34)) :
    Fits w (u + 1) := by
  simp only [Fits] at h ⊢; omega

private theorem fits_q_sh_of_fqK {w a b K k_sh : ℕ} (hk : k_sh ≤ K)
    (h : Fits w (a + b + K + 2 ^ 34)) :
    Fits w (a + k_sh + 2 ^ 33) := by
  simp only [Fits] at h ⊢; omega

private theorem fits_rt_of_fqK {w a b K : ℕ} (h : Fits w (a + b + K + 2 ^ 34)) :
    Fits w (a + b + K + 2 ^ 33) := by
  simp only [Fits] at h ⊢; omega

private theorem fits_K34_of_fqK {w a b K : ℕ} (h : Fits w (a + b + K + 2 ^ 34)) :
    Fits w (K + 2 ^ 34) := by
  simp only [Fits] at h ⊢; omega

private theorem haltedStepFuel_decoupled_xq17 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MPb : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (K u k_sh m_pad : ℕ) (huK : u ≤ K) (hk_sh_le : k_sh ≤ K)
    (hH : GlueHyps (Pt := Pt) ℓ qep w n (padQueryBudget b K) qStart qs)
    (hFqK : Fits w ((Finset.range qStart).sup qs +
      stepQepC ((Finset.range qStart).sup qs) qep + K + 2 ^ 34))
    (hu144 : u + 1 ≤ 2 ^ 144) (hk_sh144 : k_sh + 1 ≤ 2 ^ 144)
    {Cprep M_min : ℕ}
    (hPrepLe : prepOuterB b ≤ 1000 * Cprep)
    (hMinGe : Cprep + (346 * (Finset.range qStart).sup qs + 4870000) ≤ M_min)
    (hq65 : w ≤ 65 → (Finset.range qStart).sup qs < 46000) :
    KCOK S ℓ w (2 ^ 17) (mpArgsOfBundle MPb) hWin
      (compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MPb) w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)
      (StepPre S ℓ qep w n (padQueryBudget b K) qStart qs (DecStateInv S ℓ Pt K u k_sh) m_pad)
      (haltedStepLocalSmGenC
        (haltedDrStepOps (Pt := Pt) ℓ (mpArgsOfBundle MPb).P (mpArgsOfBundle MPb).sp.C
          (mpArgsOfBundle MPb).sp.K (mpArgsOfBundle MPb).sp.decT (mpArgsOfBundle MPb).sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget (padQueryBudget b K)) qStart
        ((Finset.range qStart).sup qs) qep (Γ := stepCtx S ℓ Pt []) .v1 (.fst .v0) (.snd .v0))
      (fun _ _ => True)
      (22000 * M_min + 485 * (sessionIOBound ℓ qep n + 1)) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := hH.1
  have hℓ9 : ℓ ≤ 999999 := Nat.le_pred_of_lt hℓ
  have hFu1 : Fits w (u + 1) := fits_u1_of_fqK huK hFqK
  have hq_sh : Fits w ((Finset.range qStart).sup qs + k_sh + 2 ^ 33) :=
    fits_q_sh_of_fqK hk_sh_le hFqK
  have hFqRt : Fits w ((Finset.range qStart).sup qs +
      stepQepC ((Finset.range qStart).sup qs) qep + K + 2 ^ 33) := fits_rt_of_fqK hFqK
  have hPostLe : postKemB (321 * (18 * ℓ + 2 ^ 22) + 12000000000) ℓ
      ((Finset.range qStart).sup qs) ≤
      321 * (18 * ℓ + 4194304) + 12000000000 + (4000 * ℓ + 600000000) := by
    have hp := postKem17_le_postKemB17 ℓ ((Finset.range qStart).sup qs)
    unfold postKemB17
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose.bqBraidSend17 at hp
    have e22 : (2 : ℕ) ^ 22 = 4194304 := by decide
    exact hp.trans (by rw [e22])
  have hSendBnd := sendFinBound_le hℓ9
    (trArm_candB_le ℓ Pt (mpArgsOfBundle MPb) ((Finset.range qStart).sup qs)) hPostLe
  have hB : asmB 0 (prepB (padQueryBudget b K) (sessionIOBound ℓ qep n)) 0
      (2 * negInitBudget17 + trackK) 0 114724348818 114724348818
      (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ
        ((Finset.range qStart).sup qs) (stepQepC ((Finset.range qStart).sup qs) qep)
        (sessionIOBound ℓ qep n)) ≤
      22000 * M_min + 485 * (sessionIOBound ℓ qep n + 1) := by
    rw [prepB_padQueryBudget_eq]
    exact asmB_localSm_le_22000 ℓ qep w n hWin hℓ b ((Finset.range qStart).sup qs)
      hPrepLe hMinGe hq65
  exact haltedStepFuel_decoupled_of_parts S ℓ MPb qep w n hWin (padQueryBudget b K) qStart qs
    (compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MPb) w (hwPos hWin) (hwFour hWin))
    (fun _ _ => True) K u k_sh m_pad
    (topFuel S ℓ MPb qep w n hWin (padQueryBudget b K) qStart qs _ _ _)
    (prepFuel S ℓ MPb qep w n hWin (padQueryBudget b K) qStart qs _ _ _ hS)
    (inlFuel S ℓ MPb qep w n hWin (padQueryBudget b K) qStart qs _ _ _)
    (trackFuel S ℓ MPb qep w n hWin (padQueryBudget b K) qStart qs _ _ _ negInitBudget17
      (spqrQryOK_negInit_xq17_sharp S ℓ w Pt (mpArgsOfBundle MPb) hWin))
    (finFuel S ℓ MPb qep w n hWin (padQueryBudget b K) qStart qs _ _ _)
    (fun gsE shE argE hin => trArm_decoupled_kcok K u k_sh ((Finset.range qStart).sup qs)
      (stepQepC ((Finset.range qStart).sup qs) qep) huK le_rfl hℓ hPt768 hFqK hFu1 hu144 hk_sh144
      hq_sh
      (drSendKCOK_17_true (S := S) (ℓ := ℓ) (w := w) (cap := 2 ^ 17) (Pt := Pt)
        (MP := mpArgsOfBundle MPb) hWin hℓ (by decide) hPt768)
      (trArm_nextCand17 S ℓ Pt (mpArgsOfBundle MPb) w hWin (2 ^ 17) hPt768)
      (postKem_keok S ℓ Pt (mpArgsOfBundle MPb) w hWin (2 ^ 17) _ _ _ hPt768
        (trArm_hBraid17 S ℓ w Pt (mpArgsOfBundle MPb) hWin))
      hSendBnd gsE shE argE hin)
    (fun gsE shE argE hin => chArm_decoupled_kcok K u k_sh ((Finset.range qStart).sup qs)
      (stepQepC ((Finset.range qStart).sup qs) qep) le_rfl hℓ hPt768 hFqK hFu1 hu144 hk_sh144
      hq_sh
      (drSendKCOK_17_true (S := S) (ℓ := ℓ) (w := w) (cap := 2 ^ 17) (Pt := Pt)
        (MP := mpArgsOfBundle MPb) hWin hℓ (by decide) hPt768)
      (trArm_nextCand17 S ℓ Pt (mpArgsOfBundle MPb) w hWin (2 ^ 17) hPt768)
      (postKem_keok S ℓ Pt (mpArgsOfBundle MPb) w hWin (2 ^ 17) _ _ _ hPt768
        (trArm_hBraid17 S ℓ w Pt (mpArgsOfBundle MPb) hWin))
      hSendBnd gsE shE argE hin)
    (fun gsE shE tailE hin => recvTail_decoupled_xq17 S ℓ (mpArgsOfBundle MPb) w hWin K u k_sh
      ((Finset.range qStart).sup qs) (stepQepC ((Finset.range qStart).sup qs) qep)
      (sessionIOBound ℓ qep n) huK hk_sh_le hℓ9 hPt768 hFqRt hFu1 hu144 hH.2.2.2 gsE shE tailE hin)
    hH (recvTailCtPre_holds S ℓ MPb qep w n (padQueryBudget b K) qStart qs _) hB

end DecoupledStepFuel

/-! ## §5. Core Kind `dynX` Step Bound & `CSpec` / Stage-1 / Stage-2 Specializations -/

private theorem kind_dynX_stepLocalSm_scrub_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k u : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hCostLB :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := (Finset.range qStart).sup qs
      (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT)
          (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
          (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total).cost +
        (346 * qInst + 4870000) ≤
      min ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePre.cost
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k).handlePost.cost)
    (hu : u ≤ 2 * kindQTot b qStart qs + 2)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n) u) s)
    (hSem : PrefixStateSem S ℓ b qStart u s)
    (hGs : GsAllWF S ℓ s)
    (i : ℕ) (sq : (SessG ℓ).Domain)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := (Finset.range qStart).sup qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let i_c := min i (2 ^ (w - 2))
    dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
      (rkSiteD S ℓ Pt MP w (hwPos hWin)
        (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
      (lowerKindC S ℓ MP w (hwPos hWin)
        (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
          (onlineClampedBudget b) qStart qInst qep (Γ := haltedStepCtx S ℓ Pt [])
          .v1 (.fst .v0) (.snd .v0)))
      (.cons (min i_c (u + 1), smQenc sq) (.cons (scrubDrvForKind S ℓ Pt s) .nil)) ≤
      22000 * min R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  rcases MP with ⟨P0, ⟨C0, K0, Dh0, encPt0, encT0, decT0, lam0⟩⟩
  let MP : ModelPrimArgs ℓ Pt := ⟨P0, ⟨C0, K0, Dh0, encPt0, encT0, decT0, lam0⟩⟩
  let MPb : ModelPrimBundle ℓ Pt := ⟨P0, ⟨C0, K0, Dh0, encPt0, encT0, decT0, lam0⟩⟩
  intro nIO qDR qInst R_orig i_c
  let K := 4 * u + 4
  let k_sh := 2 * u
  let b_pad := padQueryBudget b K
  have hK : K ≤ 8 * kindQTot b qStart qs + 12 := by
    dsimp only [K]; generalize kindQTot b qStart qs = qT at hu ⊢; omega
  obtain ⟨hH, hFq⟩ := stepFuelNumH_pad S ℓ qep w n b qStart qs K hK hℓ hPtW hW
  have h4q144 := four_kindQTot_add_ten_le_144 S ℓ qep w n b qStart qs hWin hW
  have huK : u ≤ K := by dsimp only [K]; omega
  have hk_sh_le : k_sh ≤ K := by dsimp only [k_sh, K]; omega
  have hu144 : u + 1 ≤ 2 ^ 144 := by
    generalize kindQTot b qStart qs = qT at hu h4q144; omega
  have hk_sh144 : k_sh + 1 ≤ 2 ^ 144 := by
    dsimp only [k_sh]; generalize kindQTot b qStart qs = qT at hu h4q144; omega
  let Qpad := kindQTot b_pad qStart qs
  have hQpadEq : Qpad = kindQTot b qStart qs + (K + 1) :=
    kindQTot_padQueryBudget_eq b qStart qs K
  let m_pad := Qpad - (K + 1)
  have hmLt : m_pad < Qpad := by
    dsimp only [m_pad]; generalize kindQTot b qStart qs = qT at hQpadEq; omega
  have hSubEq : Qpad - (m_pad + 1) = K := by
    dsimp only [m_pad]; generalize kindQTot b qStart qs = qT at hQpadEq; omega
  have hK_le_Qpad : K ≤ kindQTot (padQueryBudget b K) qStart qs :=
    (Nat.le_succ K).trans ((Nat.le_add_left (K + 1) _).trans
      (kindQTot_padQueryBudget_eq b qStart qs K).symm.le)
  have hFqK : Fits w (qInst + stepQepC qInst qep + K + 2 ^ 34) := hFq K hK_le_Qpad
  have hPrep1000 := prepOuterB_le_1000_prepCost (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b
    (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
  have hStep := haltedStepFuel_decoupled_xq17 S ℓ MPb qep w n hWin hS hℓ b qStart qs K u k_sh m_pad
    huK hk_sh_le hH hFqK hu144 hk_sh144 hPrep1000 hCostLB
    (fun hw65 => qInst_lt_46000_of_w_le_65 S ℓ qep w n b qStart qs hWin hw65 hW)
  let ρ0 : Env (haltedStepCtx S ℓ Pt []) :=
    .cons (min i_c (u + 1), smQenc sq) (.cons (scrubDrvForKind S ℓ Pt s) .nil)
  have hSatScrub : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO K) (scrubDrvForKind S ℓ Pt s) :=
    sat_kindReachShp_scrub hShp
  have hSemScrub : KindReachSem S ℓ b_pad qStart Qpad (m_pad + 1) (scrubDrvForKind S ℓ Pt s) := by
    refine ⟨Nat.succ_le_of_lt hmLt, ?_, ?_, hSem.2.2.2⟩
    · intro d hd gs hgs0
      have hd0 := hSem.2.1 d hd gs hgs0
      rw [hSubEq]
      exact ⟨ghostSnapWFW_mono huK hd0.1, ghostSnapWFW_mono huK hd0.2⟩
    · dsimp only [b_pad]
      rw [min_q_on_q_total_padQueryBudget]
      exact hSem.2.2.1
  have hKR : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KindReach
      S ℓ nIO b_pad qStart Qpad (m_pad + 1) (scrubDrvForKind S ℓ Pt s) := by
    refine (kindReach_iff S ℓ nIO b_pad qStart Qpad (m_pad + 1) (scrubDrvForKind S ℓ Pt s)).2
      ⟨?_, hSemScrub⟩
    rw [hSubEq]
    exact hSatScrub
  have hFitIO : Fits w nIO := fits_of_ramWidthOK hW
  obtain ⟨hQwit, hFitQ⟩ := sm_query_clamped_witness (Pt := Pt) hWin hFitIO (u := u) sq ht
  have hCaps : Caps w _ (kindReachShp (Pt := Pt) S ℓ nIO K) :=
    caps_kindReachShp_of_fits S ℓ nIO w K hWin (fits_K34_of_fqK hFqK) hH.2.2.2 (Pt := Pt)
  have hFitSt : ValFitsW w (aEnc ℓ Pt) _ (scrubDrvForKind S ℓ Pt s) :=
    valFitsW_of_sat (aEnc ℓ Pt) w _ (kindReachShp (Pt := Pt) S ℓ nIO K)
      (scrubDrvForKind S ℓ Pt s) hCaps hSatScrub
  have hEnvFits : EnvFitsW w (aEnc ℓ Pt) ρ0 := ⟨hFitQ, hFitSt, trivial⟩
  have hDecScrub : DecStateInv S ℓ Pt K u k_sh (scrubDrvForKind S ℓ Pt s) := by
    refine ⟨hGs, ?_, show ∀ sh ∈ s.2, SessArmOK ℓ k_sh sh from sessArmOK_2u_of_prefix hShp hSem⟩
    intro d hd gs hgs0
    have hd' := (hSatScrub.1.2.2.2.1.2 d hd).2.2.2.2.2
    have hg0 := hSem.2.1 d hd gs hgs0
    rw [Option.mem_def] at hgs0
    rw [hgs0] at hd'
    exact ⟨hd', hg0⟩
  have hPre : StepPre S ℓ qep w n b_pad qStart qs (DecStateInv S ℓ Pt K u k_sh) m_pad ρ0 :=
    ⟨⟨hmLt, hKR, hQwit⟩, hDecScrub⟩
  have hDyn :
      dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (rkSiteD S ℓ Pt MP w (hwPos hWin)
          (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
        (lowerKindC S ℓ MP w (hwPos hWin)
          (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
            (onlineClampedBudget b_pad) qStart qInst qep (Γ := haltedStepCtx S ℓ Pt [])
            .v1 (.fst .v0) (.snd .v0))) ρ0 ≤
      22000 * min R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) :=
    hStep.sok.dyn ρ0 hPre hEnvFits
  have hCompEq :=
    haltedStepLocalSmGenC_congr_q_total S (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
      (onlineClampedBudget_padQueryBudget_q_total b K) qStart qInst qep
      (Γ := haltedStepCtx S ℓ Pt []) .v1 (.fst .v0) (.snd .v0)
  have hDynEq :=
    congrArg
      (fun c0 =>
        dynX (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
          (rkSiteD S ℓ Pt MP w (hwPos hWin)
            (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)))
          (lowerKindC S ℓ MP w (hwPos hWin) c0) ρ0)
      hCompEq
  exact hDynEq.symm.le.trans hDyn

/-- **Local-`SM` `dynX` bound (`≤ 22000 * max R_orig.handlePre.cost R_orig.handlePost.cost +
485 * (nIO + 1)`)** for `subs0.haltedStepLocalSmC` at any step bound `u ≤ 2 * qTot + 2`. -/
theorem dynX_haltedStepLocalSmC_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k u : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n) u) s)
    (hSem : PrefixStateSem S ℓ b qStart u s)
    (hGs : GsAllWF S ℓ s)
    (i : ℕ) (sq : (SessG ℓ).Domain)
    (ht : (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ sessionIOBound ℓ qep n) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onlineClampedBudget b
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let i_c := min i (2 ^ (w - 2))
    let ρ_sm : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0,
        (e2eTargetGameCodec S ℓ Pt).Q] :=
      .cons (i_c, smQenc sq) (.cons s (.cons (.inr (i_c, smQenc sq)) .nil))
    dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
          (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)))) ρ_sm ≤
      22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qcs b_on subs0 R_orig i_c ρ_sm
  have hsLen : s.1.2.2.2.1.length ≤ u := hShp.1.2.2.2.1.1
  have hCostLB := redsHalted_prefixRed_min_handle_cost_ge_dl_prep (Pt := Pt) S ℓ MP.P MP.sp.C
    MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k
  have hKind := kind_dynX_stepLocalSm_scrub_le S ℓ MP qep w n hWin hPtW hS hℓ b qStart qs k u hW
    hCostLB hu s hShp hSem hGs i sq ht
  have hMinMax : 22000 * min R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) ≤
      22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) :=
    Nat.add_le_add_right
      (Nat.mul_le_mul_left 22000 ((Nat.min_le_left _ _).trans (Nat.le_max_left _ _))) _
  exact (cspec_haltedStepLocalSmGenC_of_kind_dynX S ℓ qep w n MP hWin hLaw hPtW hP hSpqr b_on
    qStart qInst u _ s hsLen sq .v1 (.fst .v0) (.snd .v0) ρ_sm
    rfl rfl rfl rfl rfl rfl rfl rfl (hKind.trans hMinMax)).2

private theorem u1_le_two_qTot_add_two (qTot m : ℕ) : qTot - (m + 1) ≤ 2 * qTot + 2 := by
  omega

private theorem u2_le_two_qTot_add_two (qTot m : ℕ) : qTot + 1 + (qTot - (m + 1)) ≤ 2 * qTot + 2 := by
  omega

/-- **Stage-1 `PrefixReach1Inv` local-`SM` `dynX` closer** (exact `hLocalSm` premise for
`HaltedPrefixDynXOnline.prefix_XS1_online_trackA_of_localSm`). -/
theorem dynX_haltedStepLocalSmC_reach1_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onlineClampedBudget b
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    ∀ m i (sq : (SessG ℓ).Domain) s,
      (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO →
      m < qTot →
      PrefixReach1Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart)
        (PrefixCanonicalPreInv S ℓ b qStart k) (m + 1) s →
      let i_c := min i (2 ^ (w - 2))
      let ρ_sm : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0,
          (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons (i_c, smQenc sq) (.cons s (.cons (.inr (i_c, smQenc sq)) .nil))
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
            (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)))) ρ_sm ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qTot qcs b_on subs0 R_orig m i sq s ht _ hs
  obtain ⟨hShp, _, hSem⟩ := (prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) s).1 hs.1
  exact dynX_haltedStepLocalSmC_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k
    (qTot - (m + 1)) hW (u1_le_two_qTot_add_two qTot m) s hShp hSem hs.2.1.1.1 i sq ht

/-- **Stage-2 `PrefixReach2Inv` local-`SM` `dynX` closer** (exact `hLocalSm` premise for
`HaltedPrefixDynXOnline.prefix_XS2_online_trackA_of_localSm`). -/
theorem dynX_haltedStepLocalSmC_reach2_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let hw0 := hwPos hWin
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let b_on := onlineClampedBudget b
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT qStart
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    ∀ m i (sq : (SessG ℓ).Domain) s,
      (BitCodec.encode (.inr (i, sq) : (BhG S ℓ).Domain)).length ≤ nIO →
      m < qTot →
      PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) (m + 1) s →
      let i_c := min i (2 ^ (w - 2))
      let ρ_sm : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), drvHaltedTy subs0,
          (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons (i_c, smQenc sq) (.cons s (.cons (.inr (i_c, smQenc sq)) .nil))
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
            (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)))) ρ_sm ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 485 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qTot qcs b_on subs0 R_orig m i sq s ht _ hs
  obtain ⟨hShp, _, hSem⟩ := (prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 hs.1
  exact dynX_haltedStepLocalSmC_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k
    (qTot + 1 + (qTot - (m + 1))) hW (u2_le_two_qTot_add_two qTot m) s hShp hSem hs.2.1.1 i sq ht

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXLocalSm
