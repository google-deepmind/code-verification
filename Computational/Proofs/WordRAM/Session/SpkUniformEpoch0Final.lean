/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0Final  -- proof-setup: allow-public-import bv256_pt768, window64/192 and Regime premises appear in the public #26 witnesses
public import Computational.Proofs.WordRAM.Session.SpkEpoch0Assemble  -- proof-setup: allow-public-import E0SendArmCert, E0KemDeliverPostSpec, SessCoinTightRuntimeBounds appear in the public #26 statement
public import Computational.Proofs.WordRAM.Session.SpkEpoch0Side  -- proof-setup: allow-public-import regime leaf-premise witnesses used in the public Regime A/B defs
import Computational.Proofs.MainSecurity.BitCodecProofs
public import Computational.Proofs.WordRAM.Session.SpkUniformEpoch0Step  -- proof-setup: allow-public-import uniformStartRed_tightRuntime_of_kemCerts is used in the public #26 def body
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SendKem  -- proof-setup: allow-public-import ok_stepKemFailSendAtomicC is used in the public #26 def body
public import Computational.Proofs.WordRAM.Session.SpkEpoch0KemDlMain  -- proof-setup: allow-public-import e0_kemOnDeliverPost is used in the public #26 def body
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin

/-!
# `#26` final assembly: `SessCoinTightRuntimeBounds` on `v1SessionRedsHaltedClamped.uniformStartRed`

Plugs HLAY's `uniformStartRed_tightRuntime_of_kemCerts` with SC3's `ok_stepKemFailSendAtomicC`
(`E0KemSendStepSpec`) and `e0_kemOnDeliverPost` (`E0KemDeliverPostSpec`); the leaf takes exactly
the ledger premises. Regime A/B witnesses at `Pt = BitVec 256`.
-/

public section

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey currentVersion)
open CryptoGames.SM (sendsInE)
open CryptoVerification.E2E (Bytes serializedPartyAddresses toU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSort AtomicUnifBase B BV128 BV256 BV512 Comp Env Expr
  GhostStT IdKey Iface Ops PB PK PU32 PlainT PtT Sig Ty U32 U64 U8 UniformSamplerTag Var
  atomicPureOps atomicSamplers atomicSessionOps atomicSig bits drRecvChainT drSenderChainT
  extractPtPrfBaseIface extractPtPrfIface ghostJoinEval ghostPartsT ghostSplitEval liftRen
  signalHdrT signalParsedT spqrChainT spqrDirT spqrEpochLinkT spqrJoinEval spqrParamsT
  spqrPrevEntryT spqrSplitEval spqrStatePartsT spqrVnT)
open SessionPrim (SessOp)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC chainAdvAccT drop1BE
  expectedAddrsE findChainWithIdx5E getDZero5E gpCEps gpEp gpIsB gpLocId gpMk gpPend gpPqSt
  gpPrevCtr gpRcs gpRemId gpRk gpSc gpVer optBytes32LitE pushEvict5E replaceFirstChain5E
  sendAddrsE sessionVersionEffE takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drReceiveC
  drRecvAfterAdvE drRecvChainSetupE drRecvConsumeC drRecvConsumeOutT drRecvDhStepE drRecvFinishE
  drRecvMsgT drRecvOutT drRecvPreE drRecvPreT drRecvSetupOutT drRecvTakeSkippedE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendPostE drSendPreE drSendPreT)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext eCaseOpt eLet v)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkAliceE initFixedSpkBobE)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNext clearLinkSendNextExpr
  linksClearSendPrefixExpr listDropExpr listGetExpr listSetExpr spqrAddEpochOptComp spqrBraidRecvC
  spqrBraidSendC spqrChainAddEpochC spqrChainFromVnC spqrChainNextKeyC spqrChainSendKeyComp
  spqrEpochIdxExpr spqrNegotiateInitC spqrResolveChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrCatchAccT spqrChainRecvKeyComp spqrDirKeyComp
  spqrDirKeyFwdComp spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr
  spqrPrevGcExpr spqrPrevGcFuelExpr spqrPrevGetExpr spqrPrevGetFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrPreambleT spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRunRecvChainComp spqrRecvV1BodyComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  drReceiveAtomicC drRecvAtomicOutT drSendAtomicC emptyE2EIface liftCompCoins liftCompEmpty
  liftCtx liftExpr liftTy sessCurveOp sessGroupOp sessPtDecOp sessPureOp sessSpqrKemOp sessSymOp
  spqrRecvAtomicC spqrSendAtomicC wk1Comp zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (idKeyLitE idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (prepRecvB0StateAtomicE
  receiveSpkAtomicC sCurveOp sGroupOp sPtDecOp sPureOp sSymOp senderKeyPtAtomicE spkInitAliceE2EE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX_le_length_mul)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Session.SpkEpoch0KemDlMain (e0_kemOnDeliverPost)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessPureOpSz_le_ioW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
 withAtomicSmp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (outerPureHooks_sound
  spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx
  dropSamplePtC_renameM_eq ghostJoinEval_wfW_and_fits ghostJoinPartsShpW ghostSnapPartsShpW
  ghostSnapWFW_ioW_split ghostSnapWFW_sat_parts ghostSnapWFW_valFitsW_parts noPtEqE
  noSamp_liftC_local noSamp_liftE_local noSamp_renameM_local reSampC_renameM_eq spkCod_adm
  spkOpCapTight spkOpDomSlope spkOpQConst spkPtPrfLiftCtx spkPtPrfLiftCtx_ok_ptPrfQuery
  spkPureOnlyE spkSessOpOf)

open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW envHd_cons
  envTl_cons env_get_succ env_get_succ_eq env_get_zero env_get_zero_eq exprNoOp_liftExpr
  exprTrivFits exprTrivFits_liftExpr exprWork_sessPureOp_le fitsW_of_lt64 fw_scalarPureOp
  ite_bool_prop ok_bind ok_caseOpt ok_caseOptE ok_consE ok_fstE ok_ghostStateJoin_tight
  ok_ghostStateSplit_tight ok_ite ok_iteE ok_iter_pure ok_letE ok_monoB ok_noOpE ok_noneE ok_pairE
  ok_postQ ok_pureE ok_pureOp ok_scalarOp ok_signalMsgParse ok_someE ok_trivE ok_unitE)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (E2ECompLift emptyE2ECompLift
  ok_spqrRecvComp)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_idKeyPairLitE ok_initFixedSpkAliceE
  ok_initFixedSpkBobE)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (ok_caseSum ok_op_sat ok_sndE capShp
  exprFitsW_of_trivFits)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (drRcShp drScShp fw_findChainWithIdx5E
  fw_getDZero5E fw_pushEvict5E fw_replaceFirstChain5E fw_sessionVersionEffE fw_takeSkippedFromListE
  lExprDr ok_aes256CbcDec ok_chainStep ok_decEncCheck ok_deriveMsgKeys ok_expectedAddrsE ok_ptDecPk
  ok_ptDh ok_ptIsZero ok_rootExpandPrg ok_sessionKeyPairGen ok_sessionRootCreateChain
  ok_signalMsgVerifyMac ok_spqrV1InitOp sat_bv256_any sat_drRc_of_len sat_drSc_any sat_idKey_any
  sat_optIdKey_any sat_u32_any)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eRecTy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (epoch0HaltedStTy
  kemSessionTrackT smRATy dlArmTrackC liftGsArmTrackC sendOrChallTrackC epoch0OracleStepTrackC
  epoch0HaltedFinishE)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (initEpoch0GsTrackC
  epoch0DistinguisherProgHaltedReal)
open ReductionDsl (CostedReduction coinOnlyIface e2eSessionCodec)
open CryptoVerification.E2E.RAM (SessG)
open CryptoVerification.E2E.Costed (smQT smRT)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXI spkSessXS
 spkSessXF)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessCoinTightRuntimeBounds
  sessCoinTightRuntimeBounds_of_sessOK spkCoinLiftCtx)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemSentEntryT)
open CryptoVerification.E2E (v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open MainSecurity (RAMWidthOK)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0DistinguisherProgHalted)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_epoch0Red)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
  (v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (smQT_natLeavesFit
  smQenc_layEnc_len_le valFitsW_of_natLeavesFit)

open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (call1C sendReqATy)
open Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg (epoch0IjArmC
  epoch0CrArmC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2ESamplers)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0KemDeliverPostSpec E0InitCert E0GsFit E0TrackFit E0StFit
  E0RespFit E0Reach E0GsArmCert E0DlArmCert E0StepCert e0Ctx e0Cap e0Grow e0DlEnvT)

open Computational.Proofs.WordRAM.Session.SpkEpoch0Step (E0SendArmCert e0IjA e0CrA
  e0GsArmCert_mono e0DlArmCert_mono epoch0Red_tightRuntime_of_arms)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjArm (e0IjArm_cert e0IjElseB)
open Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm (e0DlB e0DlArmCert e0DlB_le_XS)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (e0IjRefuseB e0IjScanB e0IjScanB_le)

open Computational.Proofs.WordRAM.Session.SpkEpoch0Assemble (epoch0Red_tightRuntime_of_sendKem)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (e0_capFit)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Session.SpkUniformEpoch0Step
  (uniformStartRed_tightRuntime_of_kemCerts)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SendKem (ok_stepKemFailSendAtomicC)

open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)

namespace Computational.Proofs.WordRAM.Session.SpkUniformEpoch0Final

section Final26

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- **`#26`**: tight coin-RAM runtime bounds for `v1SessionRedsHaltedClamped.uniformStartRed`,
under exactly the ledger premises. -/
def uniformStartRed_tightRuntime (idA idB : IdentityKey) {n qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
        ).uniformStartRed :=
  uniformStartRed_tightRuntime_of_kemCerts ℓ w Pt hLaw hWin hPt768 C K Dh encPt encT decT lam
    idA idB hℓ hq32 hW
    (ok_stepKemFailSendAtomicC ℓ w Pt hLaw hWin hPt768 _ C K Dh encPt encT decT lam)
    (e0_kemOnDeliverPost ℓ w Pt hLaw hWin hPt768 _ C K Dh encPt encT decT lam)

end Final26

section Regimes26

variable (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) (BitVec 256))
  (encPt : BitVec 256 → Bytes) (encT : BitVec 256 → PublicKey)
  (decT : PublicKey → Option (BitVec 256)) (lam : BitVec 256) (idA idB : IdentityKey)

end Regimes26

end Computational.Proofs.WordRAM.Session.SpkUniformEpoch0Final
