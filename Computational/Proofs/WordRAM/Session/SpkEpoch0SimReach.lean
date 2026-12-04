/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog  -- proof-setup: allow-public-import epoch0DistinguisherProgHaltedReal, initEpoch0GsTrackC, epoch0OracleStepTrackC, and epoch0HaltedFinishE appear in public SessOK statements here

public import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv  -- proof-setup: allow-public-import ok_drReceiveC, GhostSnapTightW, and the CtxOK combinator kit appear in public SessOK theorems here
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping  -- proof-setup: allow-public-import e2eGsTy, e2eRecTy, e2eInTransitE, e2eAcceptE appear in public SessOK theorems here
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import liftExpr, liftCompEmpty, liftCompCoins, spqrSendAtomicC, spqrRecvAtomicC, drSendAtomicC, and drReceiveAtomicC appear in public SessOK theorems
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs  -- proof-setup: allow-public-import senderKeyPtAtomicE, prepRecvB0StateAtomicE, and receiveSpkAtomicC appear in public SessOK theorems
public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in the exported S5 assembly theorem
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SpkLiftCtx, GhostSnapWFW, Sat, Shp, and spkOpCapTight appear in public SessOK theorems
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
# `Session/SpkEpoch0SimReach`

**Not trusted.** S1 interface for ledger leaf #25 (`epoch0Red`): the structural Reach invariant
`E0Reach` over `epoch0HaltedStTy`, the shared fit predicates (`E0GsFit`, `E0TrackFit`, `E0StFit`,
`E0RespFit`), the per-arm certificate contracts the S3/S4 helpers prove (`E0DlArmCert`,
`E0GsArmCert`), the S1/S2 init/step/finish contracts, and the S5 assembly
`epoch0Real_tightRuntime_of_certs` into `SessCoinTightRuntimeBounds`.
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
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (ok_op_sat ok_sndE capShp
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

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach

/-! ## Structural state invariants (shared with S3/S4 helpers) -/

section Fit

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Fixed blob cap (bits) for plaintexts / ciphertexts / honest wires stored in the state. It is
independent of the step count: blobs come from `drSendC` on `ℓ`-bounded plaintexts. -/
abbrev e0Blob (ℓ : ℕ) : ℕ := 64 * ℓ + 2 ^ 25

/-- Record-level fit: position nats `≤ N`; plaintext and ciphertext blobs `≤ e0Blob ℓ` bits. -/
@[expose] def E0RecFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (N : ℕ)
    (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) : Prop :=
  r.1.2.1 ≤ N ∧ r.1.2.2 ≤ N ∧
    (aEnc ℓ Pt .plain r.2.1).length ≤ e0Blob ℓ ∧
    (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ e0Blob ℓ

/-- Shared gs-value fit predicate for the epoch-0 halted leaves (`liftTy e2eGsTy`):
both party ghost states are `GhostSnapTightW epMax`; epochs, indices, `tL`, every `maxAcc`
entry `≤ N + 2^32` (accepted message indices come from the 32-bit wire counter), list lengths,
record positions, leaks, and corruption epochs are `≤ N`. -/
@[expose] def E0GsFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (epMax N : ℕ)
    (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) : Prop :=
  GhostSnapTightW ℓ Pt epMax g.1.1 ∧ GhostSnapTightW ℓ Pt epMax g.1.2 ∧
  g.2.2.2.1.1 ≤ N ∧ g.2.2.2.1.2 ≤ N ∧
  g.2.2.2.2.1.1 ≤ N ∧ g.2.2.2.2.1.2 ≤ N ∧
  (∀ t, g.2.2.2.2.2.1 = some t → t ≤ N) ∧
  g.2.2.2.2.2.2.1.length ≤ N ∧ (∀ r ∈ g.2.2.2.2.2.2.1, E0RecFit ℓ Pt N r) ∧
  g.2.2.2.2.2.2.2.1.length ≤ N ∧
    (∀ p ∈ g.2.2.2.2.2.2.2.1, p.2.1 ≤ N ∧ p.2.2 ≤ N) ∧
  g.2.2.2.2.2.2.2.2.1.length ≤ N ∧
    (∀ p ∈ g.2.2.2.2.2.2.2.2.1, p.2.1 ≤ N ∧ p.2.2 ≤ N) ∧
  (∀ i, g.2.2.2.2.2.2.2.2.2.1.1 i ≤ N + 2 ^ 32) ∧ (∀ i, g.2.2.2.2.2.2.2.2.2.1.2 i ≤ N + 2 ^ 32) ∧
  g.2.2.2.2.2.2.2.2.2.2.1.length ≤ N ∧ (∀ n ∈ g.2.2.2.2.2.2.2.2.2.2.1, n ≤ N) ∧
  g.2.2.2.2.2.2.2.2.2.2.2.length ≤ N ∧ (∀ pe ∈ g.2.2.2.2.2.2.2.2.2.2.2, pe.2 ≤ N)

theorem E0GsFit.mono {epMax₁ epMax₂ N₁ N₂ : ℕ} (hep : epMax₁ ≤ epMax₂) (hN : N₁ ≤ N₂)
    {g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote} (h : E0GsFit ℓ Pt epMax₁ N₁ g) :
    E0GsFit ℓ Pt epMax₂ N₂ g := by
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine ⟨hA.mono hep, hB.mono hep, h1.trans hN, h2.trans hN, h3.trans hN, h4.trans hN,
    fun t ht => (h5 t ht).trans hN, h6.trans hN,
    fun r hr => ?_, h8.trans hN, fun p hp => ⟨(h9 p hp).1.trans hN, (h9 p hp).2.trans hN⟩,
    h10.trans hN, fun p hp => ⟨(h11 p hp).1.trans hN, (h11 p hp).2.trans hN⟩,
    fun i => (h12 i).trans (Nat.add_le_add_right hN _),
    fun i => (h13 i).trans (Nat.add_le_add_right hN _), h14.trans hN,
    fun n hn => (h15 n hn).trans hN, h16.trans hN, fun pe hpe => (h17 pe hpe).trans hN⟩
  obtain ⟨r1, r2, r3, r4⟩ := h7 r hr
  exact ⟨r1.trans hN, r2.trans hN, r3, r4⟩

/-- KemFail session-tracker fit: the whole tracker value fits the word width; the sent list and
the honest-wire list have length `≤ N`; the two V1 braid states and every sent-entry suffix are
`≤ 2^20` bits (`capShp 2^20` outputs of braidSend/braidRecv); honest wires are `≤ e0Blob ℓ` bits. -/
@[expose] def E0TrackFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w N : ℕ)
    (tr : (kemSessionTrackT ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (kemSessionTrackT ℓ Pt) tr ∧
    tr.1.2.2.2.1.length ≤ N ∧ tr.2.length ≤ N ∧
    (aEnc ℓ Pt (.bytes 32) tr.1.2.2.1.1).length ≤ 2 ^ 20 ∧
    (aEnc ℓ Pt (.bytes 32) tr.1.2.2.1.2).length ≤ 2 ^ 20 ∧
    (∀ e ∈ tr.1.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
    (∀ x ∈ tr.2, (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ) ∧
    (∀ i, tr.1.2.2.2.2.1.1 i ≤ N) ∧ (∀ i, tr.1.2.2.2.2.1.2 i ≤ N)

theorem E0TrackFit.mono {w N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {tr : (kemSessionTrackT ℓ Pt).denote}
    (h : E0TrackFit ℓ Pt w N₁ tr) : E0TrackFit ℓ Pt w N₂ tr :=
  let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨h0, h1.trans hN, h2.trans hN, h3, h4, h5, h6, fun i => (h7 i).trans hN, fun i => (h8 i).trans hN⟩

/-- Full halted-state fit at ghost-epoch cap `e` and size cap `N`. -/
@[expose] def E0StFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w e N : ℕ)
    (s : (epoch0HaltedStTy ℓ Pt).denote) : Prop :=
  E0GsFit ℓ Pt e N s.1 ∧ E0TrackFit ℓ Pt w N s.2

theorem E0StFit.mono {w e₁ e₂ N₁ N₂ : ℕ} (he : e₁ ≤ e₂) (hN : N₁ ≤ N₂)
    {s : (epoch0HaltedStTy ℓ Pt).denote} (h : E0StFit ℓ Pt w e₁ N₁ s) :
    E0StFit ℓ Pt w e₂ N₂ s :=
  ⟨h.1.mono he hN, h.2.mono hN⟩

/-- Response fit: the oracle answer encodes within `spkSessRespCap ℓ` bits for every query tag. -/
@[expose] def E0RespFit (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (r : (smRATy ℓ Pt).denote) : Prop :=
  ∀ t : (SessG ℓ).Domain, (smRBits (Pt := Pt) t r).length ≤ spkSessRespCap ℓ

/-- Per-step growth of the size cap `N` (every list/value grows by at most this per oracle step). -/
abbrev e0Grow : ℕ := 4

/-- Base size cap at `init`. -/
abbrev e0Base : ℕ := 8

/-- Size cap after `j` oracle steps. -/
abbrev e0Cap (j : ℕ) : ℕ := e0Base + e0Grow * j

/-- **Reach invariant** for `epoch0DistinguisherProgHaltedReal`. The index `k` counts *remaining*
queries (init establishes `k = q`, each step goes `k + 1 ↦ k`), so `q - k` steps have run. -/
@[expose] def E0Reach (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w q : ℕ) {α : Type} (_x : α) (k : ℕ)
    (s : (epoch0HaltedStTy ℓ Pt).denote) : Prop :=
  k ≤ q ∧ E0StFit ℓ Pt w (q - k) (e0Cap (q - k)) s

end Fit

/-! ## Certificate contracts over the coin lift context -/

section Certs

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-- The coin lift context all epoch-0 certificates are stated over. -/
noncomputable abbrev e0Ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  spkCoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

/-- **S4 contract** (inject / corrupt arms, `liftGsArmTrackC` payload): from any gs fitting
`E0GsFit e N` with `N < 2^40`, the arm returns a fitting response and a gs fitting
`E0GsFit (e+1) (N+e0Grow)`, within budget `B`. `ArgOK` constrains the arm argument (e.g. the
inject ciphertext has `aEnc` length `≤ n`, the query-length cap). Purely structural (no spec link). -/
@[expose] def E0GsArmCert {argT : Ty (atomicSig ℓ Pt)}
    (cArm : Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))))
    (ArgOK : argT.denote → Prop) (B : ℕ) : Prop :=
  ∀ e N, N < 2 ^ 40 → e ≤ N →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1 ∧ ArgOK (envHd ρ).2) cArm
      (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) B

/-- Handler context after the top `.bind (.ret (.pair stE qryE))` of `epoch0OracleStepTrackC`
(on the reduction's `[σ, query]` environment). -/
abbrev e0TopT : Ty (atomicSig ℓ Pt) := .prod (epoch0HaltedStTy ℓ Pt) (liftTy (Pt := Pt) smQT)

abbrev e0R1T : Ty (atomicSig ℓ Pt) := .sum (.prod .bool (.prod (PlainT (ℓ := ℓ) (Pt := Pt))
    (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (.opt BV512))))
  (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool))
abbrev e0R2T : Ty (atomicSig ℓ Pt) := .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool)

/-- Environment of the deliver branch inside `epoch0OracleStepTrackC`. -/
abbrev e0DlEnvT : List (Ty (atomicSig ℓ Pt)) :=
  [.prod .bool (B 32), e0R2T ℓ Pt, e0R1T ℓ Pt, e0TopT ℓ Pt,
    epoch0HaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]

/-- **S3 contract** (deliver arm, exactly as it occurs in `epoch0OracleStepTrackC`): from a state
fitting `E0StFit e N` (`N < 2^40`) and a delivered ciphertext of `aEnc` length `≤ n` (the query
length cap), the arm returns a fitting response and a state fitting
`E0StFit (e+1) (N+e0Grow)`, within budget `B`. Purely structural. -/
@[expose] def E0DlArmCert (n q B : ℕ) : Prop :=
  ∀ e N, N < 2 ^ 40 → e ≤ N →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (Γ := e0DlEnvT ℓ Pt)
      (fun (ρ : Env (e0DlEnvT ℓ Pt)) => E0StFit ℓ Pt w e N (envHd (envTl (envTl (envTl ρ)))).1 ∧
        (aEnc ℓ Pt (.bytes 32) (envHd ρ).2).length ≤ n)
      (dlArmTrackC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q (.fst .v3) .v0)
      (fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2) B

/-- **S1 init contract** (ctx form of `hInit` of `sessCoinTightRuntimeBounds_of_sessOK`). -/
@[expose] def E0InitCert (idA idB : IdentityKey) (n q : ℕ) : Prop :=
  ∀ x : (ReductionDsl.Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote,
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => ρ.get .zero = x)
      (initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) idA idB)
      (fun _ (v : (ReductionDsl.Ty.prod .unit (epoch0HaltedStTy ℓ Pt)).denote) =>
        E0Reach ℓ Pt w q x q v.2) (spkSessXI ℓ q n)

/-- **S2 step contract** (ctx form of `hStep`). -/
@[expose] def E0StepCert (n q qep : ℕ) : Prop :=
  ∀ (x : (ReductionDsl.Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote)
    (k : ℕ) (t : (SessG ℓ).Domain), k < q → (BitCodec.encode t).length ≤ n →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => E0Reach ℓ Pt w q x (k + 1) (ρ.get .zero) ∧
        ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
      (epoch0OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep
        (Γ := [epoch0HaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]) .v0 .v1)
      (fun _ (v : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote) =>
        (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ E0Reach ℓ Pt w q x k v.2)
      (spkSessXS ℓ q n)

/-- **S1 finish contract** (ctx form of `hFin`). -/
@[expose] def E0FinCert (n q : ℕ) : Prop :=
  ∀ (x : (ReductionDsl.Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote)
    (k : ℕ) (b : Bool), k ≤ q →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun ρ => E0Reach ℓ Pt w q x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      (.ret (epoch0HaltedFinishE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q))
      (fun _ _ => True) (spkSessXF ℓ q n)

/-! ## S5 assembly: certificates ⇒ `SessCoinTightRuntimeBounds` on `epoch0Red` -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- **Reach ⇒ state word fit.** `E0StFit` at any size cap `N` with `N + 2^32 < 2^64` gives
`ValFitsW` of the whole halted state (`64 ≤ w`; blobs via `hCapFit`). -/
theorem e0StFit_valFitsW {e N : ℕ} (hCF : Fits w (64 * ℓ + 2 ^ 26)) (hw64 : 64 ≤ w)
    (hN : N + 2 ^ 32 < 2 ^ 64)
    {s : (epoch0HaltedStTy ℓ Pt).denote} (h : E0StFit ℓ Pt w e N s) :
    ValFitsW w (aEnc ℓ Pt) (epoch0HaltedStTy ℓ Pt) s := by
  have h2 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hfN : ∀ m, m ≤ N + 2 ^ 32 → Fits w m := fun m hm => by
    show m < 2 ^ w
    omega
  have hfN' : ∀ m, m ≤ N → Fits w m := fun m hm => hfN m (by omega)
  have hblob : ∀ m, m ≤ e0Blob ℓ → Fits w m := fun m hm => by
    have hc : 64 * ℓ + 2 ^ 26 < 2 ^ w := hCF
    show m < 2 ^ w
    simp only [e0Blob] at hm
    omega
  have hgh : ∀ g, GhostSnapTightW ℓ Pt e g →
      ValFitsW w (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) g := fun g hg => by
    change Fits w (BitCodec.encode g).length
    have hl := hg.1.2.2.2.2
    exact hfN _ (by omega)
  rcases s with ⟨⟨⟨gA, gB⟩, b1, b2, ⟨n1, n2⟩, ⟨n3, n4⟩, ot, recs, ps1, ps2, ⟨m1, m2⟩, ns, pes⟩,
    tr⟩
  obtain ⟨⟨hA, hB, h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩,
    hT⟩ := h
  refine ⟨⟨⟨hgh _ hA, hgh _ hB⟩, trivial, trivial, ⟨hfN' _ h1, hfN' _ h2'⟩,
    ⟨hfN' _ h3, hfN' _ h4⟩, ?_, ⟨hfN' _ h6, fun r hr => ?_⟩, ⟨hfN' _ h8, fun p hp => ?_⟩,
    ⟨hfN' _ h10, fun p hp => ?_⟩, ⟨fun i _ => hfN _ (h12 i), fun i _ => hfN _ (h13 i)⟩,
    ⟨hfN' _ h14, fun m hm => hfN' _ (h15 m hm)⟩,
    ⟨hfN' _ h16, fun pe hpe => ⟨trivial, hfN' _ (h17 pe hpe)⟩⟩⟩, hT.1⟩
  · cases ot with
    | none => trivial
    | some t => exact hfN' _ (h5 t rfl)
  · obtain ⟨r1, r2, r3, r4⟩ := h7 r hr
    exact ⟨⟨trivial, hfN' _ r1, hfN' _ r2⟩, hblob _ r3, hblob _ r4, trivial⟩
  · exact ⟨trivial, hfN' _ (h9 p hp).1, hfN' _ (h9 p hp).2⟩
  · exact ⟨trivial, hfN' _ (h11 p hp).1, hfN' _ (h11 p hp).2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- `E0Reach` ⇒ state word fit, for `q < 2^31` (`e0Cap q + 2^32 < 2^64`). -/
theorem e0Reach_valFitsW {q : ℕ} (hCF : Fits w (64 * ℓ + 2 ^ 26)) (hw64 : 64 ≤ w) (hq : q < 2 ^ 31) {α : Type} (x : α) (k : ℕ)
    {s : (epoch0HaltedStTy ℓ Pt).denote} (h : E0Reach ℓ Pt w q x k s) :
    ValFitsW w (aEnc ℓ Pt) (epoch0HaltedStTy ℓ Pt) s :=
  e0StFit_valFitsW ℓ w Pt hCF hw64
    (by have hc : e0Cap (q - k) = 8 + 4 * (q - k) := rfl
        omega) h.2

omit [DecidableEq Pt] [SampleableType Pt] in
/-- Query word fit from the leaf's `RAMWidthOK` (no new cap: `n + 4 < 2^w` is implied). -/
theorem e0_qenc_valFitsW {n qep q : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (SessG ℓ).Domain) (ht : (BitCodec.encode t).length ≤ n) :
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) := by
  have hH := sessionRAMTimeMax_fits_headroom64 hw64 hW
  have hn4 : (BitCodec.encode t).length + 4 < 2 ^ w := by
    have : n + 4 ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
      have h1 : 1 ≤ 2048 * (w + 1) * (q + 3) := Nat.succ_le_of_lt (by positivity)
      nlinarith
    omega
  exact valFitsW_of_natLeavesFit _ (adm_noTbl _ rfl) _
    (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _)
    (lt_of_le_of_lt (smQenc_layEnc_len_le t) hn4)

/-- `hCapFit` is implied by `64 ≤ w` and `ℓ < 10^6` (used by the leaf wrapper). -/
theorem e0_capFit (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) : Fits w (64 * ℓ + 2 ^ 26) := by
  have h2 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  show 64 * ℓ + 2 ^ 26 < 2 ^ w
  omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem e0_bv256_fit (hw64 : 64 ≤ w) (v : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) (BV256 (ℓ := ℓ) (Pt := Pt)) v := by
  show (BitCodec.encode v).length < 2 ^ w
  rw [encode_bitVec_length]
  exact lt_of_lt_of_le (by norm_num : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem exprTrivFits_renExpr_aops {S : Sig} {O : Ops S} {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    exprTrivFits (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr
      f e) = exprTrivFits e := by
  induction e generalizing Γ₂ <;>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      exprTrivFits, *]

omit [BitCodec Pt] [SampleableType Pt] in
/-- The finish expression is a trivially-fitting op-free expression once the corruption-scan
bound `q` is a 64-bit literal. -/
theorem exprTrivFits_epoch0HaltedFinishE {q : ℕ} (hq : q < 2 ^ 64) :
    exprTrivFits (epoch0HaltedFinishE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q) = true := by
  unfold epoch0HaltedFinishE
  rw [exprTrivFits, exprTrivFits_renExpr_aops]
  refine Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩
  apply exprTrivFits_liftExpr
  unfold Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg.epoch0FinishE
    CryptoGames.SM.orE
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsMaxAcc
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsWin
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsCorrs
  simp only [exprTrivFits, decide_eq_true hq, Bool.and_true, Bool.true_and]
  rfl

/-- **S1 finish certificate.** The finish expression is op-free, so it costs zero work; the
post-condition is `True`. Needs only `q < 2^64` (implied by the leaf's 32-bit `q` guard). -/
theorem e0FinCert {n q : ℕ} (hq : q < 2 ^ 64) :
    E0FinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q :=
  fun _ _ _ _ => ok_trivE _ _ (exprTrivFits_epoch0HaltedFinishE ℓ Pt C K Dh encPt encT decT lam hq)
    fun _ _ _ => trivial

/-- A trivially-fitting expression returns its own value, which fits the word width (cost `0`). -/
theorem e0_ok_trivFit (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (h : exprTrivFits e = true) :
    CtxOK ctx P (.ret e) (fun ρ v => v = e.eval ρ ∧ ValFitsW w (aEnc ℓ Pt) t v) 0 :=
  ok_trivE ctx e h fun ρ _ hρ =>
    ⟨rfl, exprFitsW_val w (aEnc ℓ Pt) e ρ hρ (exprFitsW_of_trivFits ctx.hw64 (aEnc ℓ Pt) e h ρ)⟩

/-- Initial V1 braid state (`spqrNegotiateInit` + two `bytesLit 32 []` fallbacks): fits the word
width and encodes within `2^20` bits, within `2^35`. -/
theorem e0_ok_initBraid (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (isAlice : Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (pqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256)
    (hpq : exprTrivFits pqE = true) :
    CtxOK ctx P
      (.ret (Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.initV1BraidStAtomicE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        isAlice pqE))
      (fun _ v => ValFitsW w (aEnc ℓ Pt) (B 32) v ∧ (aEnc ℓ Pt (.bytes 32) v).length ≤ 2 ^ 20)
      (2 ^ 35) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hw192 := ctx.hw192
  have hfin : ∀ v : (B (ℓ := ℓ) (Pt := Pt) 32).denote,
      Sat (aEnc ℓ Pt) (B 32) (capShp ℓ Pt (2 ^ 20) (B 32)) v →
      ValFitsW w (aEnc ℓ Pt) (B 32) v ∧ (aEnc ℓ Pt (.bytes 32) v).length ≤ 2 ^ 20 := fun v hv =>
    ⟨lt_of_le_of_lt hv.2 (lt_of_lt_of_le (show (2 : ℕ) ^ 20 < 2 ^ 64 by norm_num) h2pow), hv.2⟩
  have hlit : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {P' : Env Γ' → Prop},
      CtxOK ctx P' (.ret (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.bytesLit 32 []) .unit))
        (fun _ v => ValFitsW w (aEnc ℓ Pt) (B 32) v ∧ (aEnc ℓ Pt (.bytes 32) v).length ≤ 2 ^ 20)
        (2 ^ 20) := fun {Γ' P'} =>
    ok_monoB ctx (ok_scalarOp ctx (.bytesLit 32 []) rfl .unit (ok_unitE ctx) fun _ _ _ _ => by
      have hl : (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt (.bytesLit 32 []) ())).length = 1 := by
        rw [aEnc_bytes_length]; rfl
      refine ⟨?_, ?_⟩
      · show (aEnc ℓ Pt (.bytes 32) _).length < 2 ^ w
        rw [hl]
        exact lt_of_lt_of_le (by norm_num) h2pow
      · rw [hl]
        norm_num) (by norm_num)
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.initV1BraidStAtomicE,
    sessSpqrKemOp]
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ v => Sat (aEnc ℓ Pt) (.opt (B 32)) (capShp ℓ Pt (2 ^ 20) (.opt (B 32))) v)
    (Be := 2 ^ 21 + 2 ^ 34) (Bbody := 2 ^ 20) ?_ hlit ?_) (by norm_num)
  · refine ok_sndE ctx _ (ok_postQ ctx (ok_op_sat ctx (.inr .spqrNegotiateInit)
      (.spqr .spqrNegotiateInit) (fun h => nomatch h) rfl rfl ((1, 8), ((1, 32), (2, 577))) _
      (Ba := 2 ^ 21) (Bq := 2 ^ 34) ?_ ?_ (fun _ _ _ _ hsat => hsat)) ?_ le_rfl)
    · refine ok_postQ ctx (ok_pairE ctx _ _
        (ok_scalarOp ctx (.u8Lit 1#8) rfl .unit (ok_unitE ctx)
          (Q := fun _ v => Sat (aEnc ℓ Pt) U8 (1, 8) v) fun _ _ _ _ =>
            ⟨le_rfl, by change (BitCodec.encode (1#8)).length ≤ 8; rw [encode_bv_length]⟩)
        (ok_pairE ctx _ _
          (ok_scalarOp ctx (.u32Lit (if isAlice then 0#32 else 1#32)) rfl .unit (ok_unitE ctx)
            (Q := fun _ v => Sat (aEnc ℓ Pt) U32 (1, 32) v) fun _ _ _ _ =>
              ⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩)
          (ok_pureOp ctx .bv256ToBytes32 pqE (Bp := 2 ^ 16) (Ba := 0)
            (Q := fun _ v => Sat (aEnc ℓ Pt) (B 32) (2, 577) v)
            (ok_trivE ctx pqE hpq (Q := fun _ _ => True) fun _ _ _ => trivial)
            fun _ x _ _ _ => ?_)))
        (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩) ?_
      rotate_left
      · norm_num
      have hlen : (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length = 32 := by
        change (CryptoGames.HMAC.keyToBytes32 x).length = 32
        simp [CryptoGames.HMAC.keyToBytes32]
      have hio : (atomicPureOps ℓ Pt).ioW .bv256ToBytes32 x = 3 := by
        change 1 + (((AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length + 31) / 32 + 1) = 3
        rw [hlen]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hio]
        show 16 * w * (3 + 1) < 2 ^ w
        exact lt_of_le_of_lt (by omega : 16 * w * (3 + 1) ≤ 16 * 192 * 4)
          (lt_of_lt_of_le (by norm_num) h2pow)
      · show (aEnc ℓ Pt (.bytes 32) _).length < 2 ^ w
        rw [aEnc_bytes_length, hlen]
        exact lt_of_lt_of_le (by norm_num) h2pow
      · rw [hio]
        show 1600 * 32 + 1600 * 3 ≤ 2 ^ 16
        norm_num
      · refine ⟨?_, ?_⟩
        · dsimp only [atomicSig, ReductionDsl.AtomicSort.blocks]
          rw [hlen]
          decide
        · show (aEnc ℓ Pt (.bytes 32) _).length ≤ 577
          rw [aEnc_bytes_length, hlen]
          norm_num
    · dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
        ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim,
        spkOpDomSlope, spkOpQConst, Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.shpEncCap,
        B, U8, U32]
      omega
    · intro _ y _ hsat
      rcases y with ⟨_, _ | v⟩
      · exact trivial
      · exact hsat.2
  · refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
      (Qa := fun _ v => Sat (aEnc ℓ Pt) (B 32) (capShp ℓ Pt (2 ^ 20) (B 32)) v)
      (Be := 0) (Bbody := 2 ^ 20)
      (ok_trivE ctx _ rfl fun ρ hp _ => ?_) hlit
      (ok_trivE ctx _ rfl fun ρ hp _ => ?_)) (by norm_num)
    · rcases ρ with _ | ⟨v, _⟩
      cases v with
      | none => exact trivial
      | some a => exact hp.2
    · rcases ρ with _ | ⟨v, _⟩
      exact hfin _ hp.2

/-- Initial KemFail tracker (`initKemTrackAtomicE`): fits the word width, `sentB = []`, both V1
braid states `≤ 2^20` bits, within `2^37`. -/
theorem e0_ok_initTrack (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (pqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256)
    (hpq : exprTrivFits pqE = true) :
    CtxOK ctx P
      (.ret (Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.initKemTrackAtomicE
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        pqE))
      (fun _ t => ValFitsW w (aEnc ℓ Pt)
          (Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.kemTrackT ℓ Pt) t ∧
        t.2.2.2.1 = [] ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
        (∀ i, t.2.2.2.2.1.1 i = 0) ∧ (∀ i, t.2.2.2.2.1.2 i = 0))
      (2 ^ 37) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit.initKemTrackAtomicE,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8State.eLet]
  refine ok_letE ctx _ _ (Qa := fun _ _ => True) (Ba := 0) (Bb := 2 ^ 37)
    (ok_trivE ctx _ hpq fun _ _ _ => trivial) ?_
  refine ok_postQ ctx (ok_pairE ctx _ _
      (ok_scalarOp ctx (.u64Lit 1#64) rfl .unit (ok_unitE ctx)
        (Q := fun _ v => ValFitsW w (aEnc ℓ Pt) U64 v) fun _ _ _ _ =>
          lt_of_lt_of_le (by show (BitCodec.encode (1#64)).length < 2 ^ 64
                             rw [encode_bv_length]; norm_num) h2pow)
      (ok_pairE ctx _ _ (e0_ok_trivFit (ctx := ctx) (e := _) (h := rfl))
        (ok_pairE ctx _ _
          (ok_pairE ctx _ _ (e0_ok_initBraid (ctx := ctx) (isAlice := true) (pqE := _) (hpq := rfl))
            (e0_ok_initBraid (ctx := ctx) (isAlice := false) (pqE := _) (hpq := rfl)))
          (e0_ok_trivFit (ctx := ctx) (e := _) (h := rfl)))))
    (fun _ y _ h => ?_) ?_
  · refine ⟨⟨h.1, h.2.1.2, ⟨h.2.2.1.1.1, h.2.2.1.2.1⟩, h.2.2.2.2⟩, ?_, h.2.2.1.1.2, h.2.2.1.2.2,
      fun _ => ?_, fun _ => ?_⟩ <;>
    · rw [h.2.2.2.1]
      rfl
  · norm_num

/-- Initial gs (`initFixedSpkGsE` on literal ids and trivially-fitting coin vars) fits
`E0GsFit 0 8` within `2^36 + 2^35 + 2^23`. -/
theorem e0_ok_initGs (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (idA idB : IdentityKey)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (argE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)) .bool)))
    (harg : exprTrivFits argE = true) :
    CtxOK ctx P
      (.ret (lExprDr (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE
        (idKeyPairLitE (C := C) (K := K) (decT := decT) (encT := encT) idA idB) argE)))
      (fun _ g => E0GsFit ℓ Pt 0 8 g) (2 ^ 36 + 2 ^ 35 + 2 ^ 23) := by
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSmAux.initFixedSpkGsE, eLet, lExprDr,
    liftExpr]
  refine ok_letE ctx _ _ (Qa := fun _ _ => True) (Ba := 2 ^ 21) (Bb := 2 ^ 36 + 2 ^ 35 + 2 ^ 22)
    ?_ ?_ (by omega)
  · exact ok_postQ ctx (ok_pairE ctx _ _ (ok_idKeyPairLitE ctx idA idB)
      (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ (exprTrivFits_liftExpr _ harg)
        fun _ _ _ => trivial))
      (fun _ _ _ _ => trivial) (by omega)
  · refine ok_postQ ctx (ok_pairE ctx _ _
      (ok_pairE ctx _ _
        (ok_initFixedSpkAliceE (epMax := 0) (Γ := _ :: Γ) ctx (by decide) _ _
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial))
        (ok_initFixedSpkBobE (epMax := 0) (Γ := _ :: Γ) ctx (by decide) _ _
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)
          (ok_trivE (B := 0) (Q := fun _ _ => True) ctx _ rfl fun _ _ _ => trivial)))
      (ok_trivE (B := 0) (Q := fun _ r => ∀ gA gB, GhostSnapTightW ℓ Pt 0 gA → GhostSnapTightW ℓ Pt 0 gB →
          E0GsFit ℓ Pt 0 8 ((gA, gB), r)) ctx _ rfl fun ρ _ _ gA gB hA hB => ?_))
      (fun _ y _ h => h.2 y.1.1 y.1.2 h.1.1 h.1.2) ?_
    · refine ⟨hA, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | exact Nat.zero_le _
        | (intro _ hx; cases hx)
        | (intro _; exact Nat.zero_le _)
    · omega

/-- **S1 init certificate.** -/
theorem e0InitCert (idA idB : IdentityKey) {n q : ℕ} :
    E0InitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q := by
  intro x
  refine ok_bind (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
    (Qa := fun _ (v : (ReductionDsl.Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
      (BV256 (ℓ := ℓ) (Pt := Pt))).denote) => E0GsFit ℓ Pt 0 8 v.1)
    (Bc := 2 ^ 37) (Bk := 2 ^ 37) ?_ ?_ (by unfold spkSessXI; omega)
  · dsimp only [Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog.initEpoch0GsWithPqrE2EC,
      liftCompCoins]
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 24 + (2 ^ 36 + 2 ^ 35 + 2 ^ 23))
      (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).ok_drawBool ?_
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 18 + (2 ^ 36 + 2 ^ 35 + 2 ^ 23))
      (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).ok_draw256 ?_
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 12 + (2 ^ 36 + 2 ^ 35 + 2 ^ 23))
      (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).ok_draw256 ?_
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 6 + (2 ^ 36 + 2 ^ 35 + 2 ^ 23))
      (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).ok_draw256 ?_
    refine ok_bind _ (Qa := fun _ _ => True) (Bc := 6) (Bk := 2 ^ 36 + 2 ^ 35 + 2 ^ 23)
      (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).ok_draw256 ?_
    refine ok_postQ _ (ok_pairE _ _ _
      (e0_ok_initGs (ctx := _) (idA := idA) (idB := idB)
        (Γ := [CryptoVerification.E2E.Costed.BV256, CryptoVerification.E2E.Costed.BV256,
          CryptoVerification.E2E.Costed.BV256, CryptoVerification.E2E.Costed.BV256, .bool,
          .prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256])
        (argE := _) (harg := rfl))
      (ok_trivE (B := 0) (Q := fun _ _ => True) _ _ rfl fun _ _ _ => trivial))
      (fun _ _ _ h => h.1) ?_
    omega
  · refine ok_postQ _ (ok_pairE _ _ _ (ok_unitE _)
      (ok_pairE _ _ _
        (ok_trivE (B := 0) (Q := fun _ g => E0GsFit ℓ Pt 0 8 g) _ _ rfl fun ρ hp _ => by
          rcases ρ with _ | ⟨v, _⟩; exact hp.2)
        (ok_pairE _ _ _ (e0_ok_initTrack (ctx := _) (pqE := _) (hpq := rfl))
          (e0_ok_trivFit (ctx := _) (e := _) (h := rfl)))))
      (fun _ y _ h => ?_) ?_
    · refine ⟨le_rfl, ?_⟩
      rw [Nat.sub_self]
      obtain ⟨_, hg, ⟨hv, hs, hA, hB, hz1, hz2⟩, hh, hhv⟩ := h
      refine ⟨hg, ⟨hv, hhv⟩, ?_, ?_, hA, hB, ?_, ?_, fun i => ?_, fun i => ?_⟩
      · rw [hs]; exact Nat.zero_le _
      · rw [hh]; exact Nat.zero_le _
      · intro e he
        rw [hs] at he
        cases he
      · intro z hz
        rw [hh] at hz
        cases hz
      · rw [hz1]; exact Nat.zero_le _
      · rw [hz2]; exact Nat.zero_le _
    · norm_num

/-- **S5 assembly (`#25`, tight runtime of `epoch0Red`).** From the S1/S2 certificates over the
coin lift context, `SessCoinTightRuntimeBounds` on `v1SessionRedsHaltedClamped.epoch0Red`. The
side conditions are exactly those of the ledger leaf (`ℓ < 10^6`, the 32-bit `q` guard,
`RAMWidthOK`); no new caps. -/
def epoch0Red_tightRuntime_of_certs (idA idB : IdentityKey) {n qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hInit : E0InitCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam idA idB n q)
    (hStep : E0StepCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q
      (min qep (q + 4)))
    (hFin : E0FinCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).epoch0Red
    := by
  have hOps := v1SessionRedsHaltedClamped_epoch0Red_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep q
  rw [v1SessionRedsHaltedClamped_epoch0Red] at hOps ⊢
  unfold epoch0DistinguisherProgHalted at hOps ⊢
  simp only [hℓ, ↓reduceIte] at hOps ⊢
  unfold qepClamp at hOps ⊢
  have hq : q < 2 ^ 31 := by omega
  have hIn : ∀ x : (ReductionDsl.Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt))
      (BV256 (ℓ := ℓ) (Pt := Pt))).denote,
      ValFitsW w (aEnc ℓ Pt) (ReductionDsl.Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt))
        (BV256 (ℓ := ℓ) (Pt := Pt))) x :=
    fun x => ⟨e0_bv256_fit ℓ w Pt hWin.1 x.1, e0_bv256_fit ℓ w Pt hWin.1 x.2⟩
  exact sessCoinTightRuntimeBounds_of_sessOK hLaw hWin hIn
    (fun t ht => e0_qenc_valFitsW ℓ w Pt hWin.1 hW t ht)
    _ hOps (E0Reach ℓ Pt w q)
    (fun x k _ _ hR => e0Reach_valFitsW ℓ w Pt hCapFit hWin.1 hq x k hR)
    hInit hStep hFin

/-- KemFail tracker (`kemTrackT`) fit used by the deliver arm: whole value fits the word width,
`sentB` has length `≤ N`, both V1 braid states and every sent suffix are `≤ 2^20` bits. -/
@[expose] def E0KemTrFit (N : ℕ)
    (t : (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT
      ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt)
      (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT ℓ Pt) t ∧
    t.2.2.2.1.length ≤ N ∧
    (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
    (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
    (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
    (∀ i, t.2.2.2.2.1.1 i ≤ N) ∧ (∀ i, t.2.2.2.2.1.2 i ≤ N)

/-- Fixed (n-free, q-free) per-call budget for the deliver tracker update (piece (3) of the S3
deliver arm). Value pinned here; the proof `e0_kemOnDeliverPost` may tighten but not raise it. -/
abbrev e0KemDlB : ℕ := 2 ^ 36

/-- **Piece (3) interface (S3 deliver arm).** `kemOnDeliverPostAtomicE` preserves `E0KemTrFit N`
(same `N`: `sentB` is unchanged, braid states are replaced by `capShp 2^20` braidRecv outputs) within
`Bq + Bj + Br + Bt + e0KemDlB`, for any context `Γ` and precondition `P`, given `CtxOK` of the four
sub-expressions. `L` is the `listNthOptB` fold bound (unrelated to `N`). Stated as a `Prop`
so S3 helpers can code against it; it is discharged by `e0_kemOnDeliverPost` (SC4R). -/
@[expose] def E0KemDeliverPostSpec : Prop :=
  ∀ (L N : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (qBE : Expr AOps Γ .bool) (jOptE : Expr AOps Γ (.opt .nat))
    (rrOptE : Expr AOps Γ (.opt (ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ
      (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemTrackT ℓ Pt))
    {Bq Bj Br Bt : ℕ},
    L < 2 ^ 40 → N < 2 ^ 40 →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret qBE)
      (fun _ _ => True) Bq →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret jOptE)
      (fun _ _ => True) Bj →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret rrOptE)
      (fun _ _ => True) Br →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P (.ret trE)
      (fun _ t => E0KemTrFit ℓ w Pt N t) Bt →
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) P
      (.ret (Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub.kemOnDeliverPostAtomicE
        L qBE jOptE rrOptE trE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bq + Bj + Br + Bt + e0KemDlB)

end Certs

end Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach
