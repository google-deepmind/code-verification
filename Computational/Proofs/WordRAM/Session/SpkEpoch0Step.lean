/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0StFit, E0GsArmCert, E0DlArmCert, E0StepCert, e0Ctx appear in public SessOK statements here
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.SessionCostedHalt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkEpoch0Step`

**Not trusted.** S2 step dispatcher for ledger leaf #25 (`epoch0Red`): reduces `E0StepCert` to the
per-arm certificates (send/chall `E0SendArmCert`, deliver `E0DlArmCert`, inject/corrupt
`E0GsArmCert`), plus the generic `call1C` / `liftGsArmTrackC` CtxOK bridges.
-/

public section

set_option autoImplicit false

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
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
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
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0GsFit E0TrackFit E0StFit
  E0RespFit E0Reach E0GsArmCert E0DlArmCert E0StepCert e0Ctx e0Cap e0Grow e0DlEnvT)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0Step

/-! ## Generic `call1C` bridge -/

section Generic

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `call1C c arg`: evaluate the argument, then run the closed 1-variable `c` on it. -/
theorem e0_ok_call1C (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ outT : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) [t₀] outT)
    (arg : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t₀)
    {P : Env Γ → Prop} {Pa : t₀.denote → Prop} {Qc : t₀.denote → outT.denote → Prop}
    {Q : Env Γ → outT.denote → Prop} {Ba Bc : ℕ}
    (ha : CtxOK ctx P (.ret arg) (fun _ v => Pa v) Ba)
    (hc : CtxOK ctx (fun ρ₀ => Pa (envHd ρ₀)) c (fun ρ₀ y => Qc (envHd ρ₀) y) Bc)
    (hQ : ∀ ρ a y, P ρ → Pa a → Qc a y → Q ρ y) :
    CtxOK ctx P (call1C c arg) Q (Ba + Bc) := by
  unfold call1C
  refine ok_bind ctx (Qa := fun _ v => Pa v) (Qb := Q) (Bk := Bc) ha ?_ le_rfl
  rw [renComp_eq_renameM]
  exact ctx.ok_renameM _ hc fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hp'.2, ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | v'; rfl; exact nomatch v'),
      fun y hy => hQ ρ x y hp'.1 hp'.2 hy⟩

end Generic

/-! ## Query payload length bounds -/

section Qenc

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem e0_qenc_tr (t : (SessG ℓ).Domain) {a : (Ty.prod .bool (.prod PlainT (.opt BV512)) : Ty (atomicSig ℓ Pt)).denote}
    (h : (e2eSessionCodec ℓ Pt).qenc t = .inl a) :
    (aEnc ℓ Pt .plain a.2.1).length ≤ (BitCodec.encode t).length := by
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> cases h
  show (BitCodec.encode m).length ≤ (false :: false :: false :: false ::
    (BitCodec.encode p ++ (BitCodec.encode m ++ BitCodec.encode r))).length
  simp only [List.length_cons, List.length_append]; omega

theorem e0_qenc_ch (t : (SessG ℓ).Domain) {a : (Ty.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))) :
      Ty (atomicSig ℓ Pt)).denote}
    (h : (e2eSessionCodec ℓ Pt).qenc t = .inr (.inl a)) :
    (aEnc ℓ Pt .plain a.2.1).length ≤ (BitCodec.encode t).length ∧
      (aEnc ℓ Pt .plain a.2.2.1).length ≤ (BitCodec.encode t).length := by
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> cases h
  show (BitCodec.encode m0).length ≤ (false :: false :: false :: true ::
      (BitCodec.encode p ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)))).length ∧
    (BitCodec.encode m1).length ≤ (false :: false :: false :: true ::
      (BitCodec.encode p ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)))).length
  simp only [List.length_cons, List.length_append]; omega

theorem e0_qenc_dl (t : (SessG ℓ).Domain) {a : (Ty.prod .bool (B 32) : Ty (atomicSig ℓ Pt)).denote}
    (h : (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl a))) :
    (aEnc ℓ Pt (.bytes 32) a.2).length ≤ (BitCodec.encode t).length := by
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> cases h
  show (BitCodec.encode c).length ≤ (false :: false :: true ::
    (BitCodec.encode p ++ BitCodec.encode c)).length
  simp only [List.length_cons, List.length_append]; omega

theorem e0_qenc_ij (t : (SessG ℓ).Domain) {a : (Ty.prod .bool (B 32) : Ty (atomicSig ℓ Pt)).denote}
    (h : (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl a)))) :
    (aEnc ℓ Pt (.bytes 32) a.2).length ≤ (BitCodec.encode t).length := by
  rcases t with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) <;> cases h
  show (BitCodec.encode c).length ≤ (false :: true ::
    (BitCodec.encode p ++ BitCodec.encode c)).length
  simp only [List.length_cons, List.length_append]; omega

end Qenc

/-! ## Arm contracts and the S2 dispatcher -/

section Certs

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-- Send/challenge request fit: both plaintexts encode within the query-length cap `n`. -/
@[expose] def E0ReqOK (n : ℕ) (r : (sendReqATy ℓ Pt).denote) : Prop :=
  (aEnc ℓ Pt .plain r.2.1).length ≤ n ∧ (aEnc ℓ Pt .plain r.2.2.1).length ≤ n

/-- **S2 send/chall contract** (`sendOrChallTrackC`, context-generic over trivially-fitting
state/request expressions): from a state fitting `E0StFit e N` (`N < 2^40`) and a request whose
plaintexts encode within `n`, the arm returns a fitting response and a state fitting
`E0StFit (e+1) (N+e0Grow)`, within budget `B`. Purely structural. -/
@[expose] def E0SendArmCert (n q qep B : ℕ) : Prop :=
  ∀ e N, N < 2 ^ 40 → e ≤ N → ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop)
    (stE : Expr AOps Γ (epoch0HaltedStTy ℓ Pt)) (reqE : Expr AOps Γ (sendReqATy ℓ Pt)),
    exprTrivFits stE = true → exprTrivFits reqE = true →
    (∀ ρ, P ρ → E0StFit ℓ Pt w e N (stE.eval ρ) ∧ E0ReqOK ℓ Pt n (reqE.eval ρ)) →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (sendOrChallTrackC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q (2 + 1) qep stE reqE)
      (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2) B

/-- The lifted inject-arm payload exactly as it occurs in `epoch0OracleStepTrackC`. -/
noncomputable abbrev e0IjA (q qep : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt)
      [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (epoch0IjArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
      q (2 + 1) qep
      (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
      (.fst .v0) (.snd .v0))

/-- The lifted corrupt-arm payload exactly as it occurs in `epoch0OracleStepTrackC`. -/
noncomputable abbrev e0CrA (q : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (epoch0CrArmC (C := C) (K := K) (decT := decT) (encT := encT)
      (I := coinE2EIface (coinOnlyIface ℓ Pt)) q
      (Γ := [.prod (e2eGsTy ℓ) .bool]) (.fst .v0) (.snd .v0))

/-- **S4 bridge**: an `E0GsArmCert` payload lifted by `liftGsArmTrackC` maps `E0StFit e N` to
`E0StFit (e+1) (N+e0Grow)` (the tracker is passed through unchanged), at the arm's budget. -/
theorem e0_ok_liftGsArm {argT : Ty (atomicSig ℓ Pt)}
    (cArm : Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))))
    (ArgOK : argT.denote → Prop) (B : ℕ)
    (hcert : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam cArm ArgOK B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (stE : Expr AOps Γ (epoch0HaltedStTy ℓ Pt)) (argE : Expr AOps Γ argT)
    {e N : ℕ} (hN : N < 2 ^ 40) (he : e ≤ N)
    (hst : exprTrivFits stE = true) (harg : exprTrivFits argE = true)
    (hP : ∀ ρ, P ρ → E0StFit ℓ Pt w e N (stE.eval ρ) ∧ ArgOK (argE.eval ρ)) :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (liftGsArmTrackC cArm stE argE)
      (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2) B := by
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam with hctx
  have hpair : exprTrivFits (Expr.pair stE argE) = true := by
    show (exprTrivFits stE && exprTrivFits argE) = true
    rw [hst, harg]; rfl
  unfold liftGsArmTrackC
  refine ok_bind ctx (Qa := fun _ (v : (ReductionDsl.Ty.prod (epoch0HaltedStTy ℓ Pt) argT).denote) =>
      E0StFit ℓ Pt w e N v.1 ∧ ArgOK v.2) (Bc := 0) (Bk := B)
    (ok_trivE ctx _ hpair fun ρ hp _ => hP ρ hp) ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
    (Bc := 0 + B) (Bk := 0) ?_ ?_ (by omega)
  · exact e0_ok_call1C ctx cArm _ (Pa := fun (v : (ReductionDsl.Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT).denote) =>
        E0GsFit ℓ Pt e N v.1 ∧ ArgOK v.2)
      (Qc := fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
      (ok_trivE ctx _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨v, ρ⟩
        exact ⟨hp.2.1.1, hp.2.2⟩) (hcert e N hN he)
      (fun _ _ _ _ _ h => h)
  · refine ok_trivE ctx _ rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨y, _ | ⟨v, ρ⟩⟩
    exact ⟨hp.2.1, hp.2.2, hp.1.2.1.2.mono (Nat.le_add_right _ _)⟩

/-- **S2 dispatcher**: `E0StepCert` from the four arm certificates at a common budget
`Barm ≤ spkSessXS`. -/
theorem e0StepCert_of_arms {n q qep Barm : ℕ} (hq : q < 2 ^ 31)
    (hSend : E0SendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Barm)
    (hDl : E0DlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Barm)
    (hIj : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0IjA ℓ Pt C K Dh encPt encT decT lam q qep)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) Barm)
    (hCr : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0CrA ℓ Pt C K Dh encPt encT decT lam q) (fun _ => True) Barm)
    (hB : Barm ≤ spkSessXS ℓ q n) :
    E0StepCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep := by
  intro x k t hk ht
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam with hctx
  have hN : e0Cap (q - (k + 1)) < 2 ^ 40 := by
    show 8 + 4 * (q - (k + 1)) < 2 ^ 40
    omega
  have he : q - (k + 1) ≤ e0Cap (q - (k + 1)) := by
    show q - (k + 1) ≤ 8 + 4 * (q - (k + 1))
    omega
  have hpost : ∀ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote),
      E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (q - (k + 1) + 1) (e0Cap (q - (k + 1)) + e0Grow) y.2 →
      (smRBits t y.1).length ≤ spkSessRespCap ℓ ∧ E0Reach ℓ Pt w q x k y.2 := by
    intro y h
    have h1 : q - (k + 1) + 1 = q - k := by omega
    have h2 : e0Cap (q - (k + 1)) + e0Grow = e0Cap (q - k) := by
      show 8 + 4 * (q - (k + 1)) + 4 = 8 + 4 * (q - k)
      omega
    rw [h1, h2] at h
    exact ⟨h.1 t, by omega, h.2⟩
  dsimp only [epoch0OracleStepTrackC]
  refine ok_bind ctx
    (Qa := fun _ (v : (ReductionDsl.Ty.prod (epoch0HaltedStTy ℓ Pt) (liftTy (Pt := Pt) smQT)).denote) =>
      E0StFit ℓ Pt w (q - (k + 1)) (e0Cap (q - (k + 1))) v.1 ∧
      v.2 = (e2eSessionCodec ℓ Pt).qenc t)
    (Bc := 0) (Bk := Barm) (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨s, _ | ⟨qq, ρ⟩⟩
      exact ⟨hp.1.2, hp.2⟩) ?_ (by omega)
  refine ok_caseSum ctx _ _ _
    (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inl a)
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr b) (Be := 0) (Bbody := Barm)
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨s, a | b⟩, ρ⟩
      · exact hp.2.2.symm
      · exact hp.2.2.symm) ?_ ?_ (by omega)
  · -- `.tr`
    refine ok_postQ ctx (hSend _ _ hN he _ _ _ rfl rfl fun ρ hp => ?_)
      (fun _ y _ h => hpost y h) le_rfl
    rcases ρ with _ | ⟨a, _ | ⟨v, ρ⟩⟩
    have h := e0_qenc_tr t hp.2
    exact ⟨hp.1.2.1, h.trans ht, h.trans ht⟩
  refine ok_caseSum ctx _ _ _
    (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inl a))
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr b)) (Be := 0) (Bbody := Barm)
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨a | b, ρ⟩
      · exact hp.2
      · exact hp.2) ?_ ?_ (by omega)
  · -- `.ch`
    refine ok_postQ ctx (hSend _ _ hN he _ _ _ rfl rfl fun ρ hp => ?_)
      (fun _ y _ h => hpost y h) le_rfl
    rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨v, ρ⟩⟩⟩
    have h := e0_qenc_ch t hp.2
    exact ⟨hp.1.1.2.1, h.1.trans ht, h.2.trans ht⟩
  refine ok_caseSum ctx _ _ _
    (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl a)))
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr b))) (Be := 0)
    (Bbody := Barm)
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨a | b, ρ⟩
      · exact hp.2
      · exact hp.2) ?_ ?_
    (by omega)
  · -- `.dl`
    exact SessOK.conseq (hDl _ _ hN he)
      (fun ρ hp => by
        rcases ρ with _ | ⟨c, _ | ⟨b2, _ | ⟨b1, _ | ⟨v, ρ⟩⟩⟩⟩
        exact ⟨hp.1.1.1.2.1, (e0_qenc_dl t hp.2).trans ht⟩)
      (fun _ y _ h => hpost y h) le_rfl
  refine ok_caseSum ctx _ _ _
    (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl a))))
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inr b)))) (Be := 0)
    (Bbody := Barm)
    (ok_trivE ctx _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨a | b, ρ⟩
      · exact hp.2
      · exact hp.2)
    ?_ ?_ (by omega)
  · -- `.ij`
    exact ok_postQ ctx
      (e0_ok_liftGsArm ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam _ _ _ hIj
        _ _ hN he rfl rfl fun ρ hp => by
          rcases ρ with _ | ⟨d, _ | ⟨b3, _ | ⟨b2, _ | ⟨b1, _ | ⟨v, ρ⟩⟩⟩⟩⟩
          exact ⟨hp.1.1.1.1.2.1, (e0_qenc_ij t hp.2).trans ht⟩)
      (fun _ y _ h => hpost y h) le_rfl
  · -- `.cr`
    exact ok_postQ ctx
      (e0_ok_liftGsArm ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam _ _ _ hCr
        _ _ hN he rfl rfl fun ρ hp => by
          rcases ρ with _ | ⟨d, _ | ⟨b3, _ | ⟨b2, _ | ⟨b1, _ | ⟨v, ρ⟩⟩⟩⟩⟩
          exact ⟨hp.1.1.1.1.2.1, trivial⟩)
      (fun _ y _ h => hpost y h) le_rfl

theorem E0SendArmCert.mono {n q qep B B' : ℕ}
    (h : E0SendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep B)
    (hB : B ≤ B') :
    E0SendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep B' :=
  fun e N hN he _ P stE reqE hs hr hP => ok_monoB _ (h e N hN he P stE reqE hs hr hP) hB

theorem e0DlArmCert_mono {n q B B' : ℕ}
    (h : E0DlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q B)
    (hB : B ≤ B') :
    E0DlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q B' :=
  fun e N hN he => ok_monoB _ (h e N hN he) hB

theorem e0GsArmCert_mono {argT : Ty (atomicSig ℓ Pt)}
    {cArm : Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ)))}
    {ArgOK : argT.denote → Prop} {B B' : ℕ}
    (h : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam cArm ArgOK B)
    (hB : B ≤ B') :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam cArm ArgOK B' :=
  fun e N hN he => ok_monoB _ (h e N hN he) hB

/-- **S2 from per-arm budgets**: each arm budget is `≤ spkSessXS` once `1 ≤ q` (the `q = 0`
step contract is vacuous). -/
theorem e0StepCert_of_armBudgets {n q qep Bs Bd Bi Bc : ℕ} (hq : q < 2 ^ 31)
    (hSend : E0SendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep Bs)
    (hDl : E0DlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Bd)
    (hIj : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0IjA ℓ Pt C K Dh encPt encT decT lam q qep)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) Bi)
    (hCr : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0CrA ℓ Pt C K Dh encPt encT decT lam q) (fun _ => True) Bc)
    (hB : 1 ≤ q → Bs ≤ spkSessXS ℓ q n ∧ Bd ≤ spkSessXS ℓ q n ∧ Bi ≤ spkSessXS ℓ q n ∧
      Bc ≤ spkSessXS ℓ q n) :
    E0StepCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q qep := by
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · intro x k t hk
    exact absurd hk (Nat.not_lt_zero _)
  · obtain ⟨h1, h2, h3, h4⟩ := hB hq1
    exact e0StepCert_of_arms ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq
      (hSend.mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam h1)
      (e0DlArmCert_mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hDl h2)
      (e0GsArmCert_mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hIj h3)
      (e0GsArmCert_mono ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hCr h4)
      le_rfl

/-- **`#25` from the arm certificates**: `SessCoinTightRuntimeBounds` on `epoch0Red`, given the
four S2 arm certificates (at the effective `qep = min qep (q+4)`) with budgets `≤ spkSessXS`. -/
def epoch0Red_tightRuntime_of_arms (idA idB : IdentityKey) {n qep q Bs Bd Bi Bc : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hSend : E0SendArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q
      (min qep (q + 4)) Bs)
    (hDl : E0DlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q Bd)
    (hIj : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0IjA ℓ Pt C K Dh encPt encT decT lam q (min qep (q + 4)))
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) Bi)
    (hCr : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0CrA ℓ Pt C K Dh encPt encT decT lam q) (fun _ => True) Bc)
    (hB : 1 ≤ q → Bs ≤ spkSessXS ℓ q n ∧ Bd ≤ spkSessXS ℓ q n ∧ Bi ≤ spkSessXS ℓ q n ∧
      Bc ≤ spkSessXS ℓ q n) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).epoch0Red :=
  Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.epoch0Red_tightRuntime_of_certs
    ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB hℓ hq32 hW
    (Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.e0InitCert
      ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB)
    (e0StepCert_of_armBudgets ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (by omega) hSend hDl hIj hCr hB)
    (Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.e0FinCert
      ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega))

end Certs

end Computational.Proofs.WordRAM.Session.SpkEpoch0Step
