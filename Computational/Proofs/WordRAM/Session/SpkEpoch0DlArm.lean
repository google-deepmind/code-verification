/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping  -- proof-setup: allow-public-import E0StFit, E0DlArmCert, e0Ctx, and the GsBookkeeping fit lemmas appear in public SessOK theorems here
import Computational.Proofs.MainSecurity.BitCodecProofs
public import Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse  -- proof-setup: allow-public-import e0IjScanB appears in the public budget abbrev e0DlInB
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkEpoch0DlArm`

**Not trusted.** S3 helper for ledger leaf #25 (`epoch0Red`): the honest-wire reverse index scan
`findRevHonestWiresIdxE` (n-free work via the `bytesEq` min-length charge), and the deliver-arm
certificate `E0DlArmCert` for `dlArmTrackC`.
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

open Computational.Proofs.ReductionDsl.CostAlg.Work (foldrX)

open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eChallContainsE e2eGsSt e2eGsTrans e2eGsWin e2eInTransitE e2eRecPos recvResultAccE recvResultRejE smRRecvE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2ESamplers)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_drReceiveC)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (coinE2ECompLift)
open Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping (fw_e2eAcceptE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (e0IjRefuseBranch_ok exprConstMax exprFitsW_of_shapeOK fw_inTransitScan)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0DlArmCert E0GsArmCert E0GsFit E0KemDeliverPostSpec E0KemTrFit E0RecFit E0RespFit E0StFit E0TrackFit e0Blob e0Ctx e0Grow e0KemDlB)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (smRBits_length_le_spkSessRespCap)
open CryptoGames.SM (boolEq otherE pGet posSender)
open MainSecurity.RAMBound (RAMWordWindow)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm

open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (exprWork_le_zero_of_noOp exprNoOp
  exprFitsW_of_trivFits exprNoOp_of_trivFits fw_foldrB)

open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (findRevHonestWiresIdxE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpSz)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)

/-! ## Membership-aware `foldrB` combinator -/

section FoldMem

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

theorem foldrX_le_mem {α β : Type} (f : α → β → β) {g : α → β → ℕ} (Qx : α → Prop) (c : ℕ)
    (hg : ∀ x, Qx x → ∀ acc, g x acc ≤ c) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, Qx x) → foldrX f g xs z ≤ xs.length * c
  | [], _, _ => Nat.zero_le _
  | x :: xs, z, h => by
      have ih := foldrX_le_mem f Qx c hg xs z (fun y hy => h y (List.mem_cons_of_mem x hy))
      have hx := hg x (h x List.mem_cons_self) (xs.foldr f z)
      simp only [foldrX, List.length_cons, Nat.succ_mul]; omega

theorem foldr_inv_suffix' {α β : Type} (F : α → β → β) {Qx : α → Prop}
    {Inv : ℕ → β → Prop} {Kc : ℕ} (z : β) (hz : Inv 0 z)
    (hstep : ∀ m < Kc, ∀ x, Qx x → ∀ acc, Inv m acc → Inv (m + 1) (F x acc)) :
    ∀ (ys : List α), ys.length ≤ Kc → (∀ x ∈ ys, Qx x) → Inv ys.length (ys.foldr F z)
  | [], _, _ => hz
  | y :: ys, hlen, hqx =>
      hstep ys.length (by simp only [List.length_cons] at hlen; omega) y
        (hqx y List.mem_cons_self)
        (ys.foldr F z)
        (foldr_inv_suffix' F z hz hstep ys
          (by simp only [List.length_cons] at hlen; omega)
          (fun u hu => hqx u (List.mem_cons_of_mem y hu)))

/-- `fw_foldrB` with a per-step work bound that may use the element predicate `Qx`. -/
theorem fw_foldrB_mem (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (K_cap : ℕ) (hK : K_cap < 2 ^ 64)
    (l : Expr AOps Γ (.list a)) (z : Expr AOps Γ u) (fn : Expr AOps (a :: u :: Γ) u)
    (ρ : Env Γ) (Qx : a.denote → Prop) (Inv : ℕ → u.denote → Prop)
    {Bl Bz Bf : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) l ρ ∧ exprWork ctx.W.f l ρ ≤ Bl ∧
      ∀ x ∈ (l.eval ρ).take K_cap, Qx x)
    (hz : exprFitsW w (aEnc ℓ Pt) z ρ ∧ exprWork ctx.W.f z ρ ≤ Bz ∧ Inv 0 (z.eval ρ))
    (hfn_work : ∀ x, Qx x → ∀ acc, exprWork ctx.W.f fn (.cons x (.cons acc ρ)) ≤ Bf)
    (hfn_step : ∀ m < K_cap, ∀ x, Qx x → ∀ acc, Inv m acc →
      exprFitsW w (aEnc ℓ Pt) fn (.cons x (.cons acc ρ)) ∧
      Inv (m + 1) (fn.eval (.cons x (.cons acc ρ)))) :
    exprFitsW w (aEnc ℓ Pt) (.foldrB K_cap l z fn) ρ ∧
      exprWork ctx.W.f (.foldrB K_cap l z fn) ρ ≤ Bl + Bz + K_cap * Bf ∧
      Inv ((l.eval ρ).take K_cap).length ((ReductionDsl.Expr.foldrB K_cap l z fn).eval ρ) := by
  have hKFit := fitsW_of_lt64 ctx.hw64 hK
  let ys := (l.eval ρ).take K_cap
  have hys_len : ys.length ≤ K_cap := List.length_take_le K_cap _
  refine ⟨⟨hKFit, hl.1, hz.1, fun j x hj => ?_⟩, ?_, ?_⟩
  · have hj_lt : j < ys.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj
      cases hj
    have hx_mem : x ∈ ys := List.mem_of_getElem? hj
    have hdrop_len : (ys.drop (j + 1)).length < K_cap := by
      rw [List.length_drop]; omega
    have hacc_inv : Inv (ys.drop (j + 1)).length
        ((ys.drop (j + 1)).foldr (fun y acc => fn.eval (.cons y (.cons acc ρ))) (z.eval ρ)) :=
      foldr_inv_suffix' (fun y acc => fn.eval (.cons y (.cons acc ρ))) (z.eval ρ) hz.2.2
        (fun m hm y hy acc hacc => (hfn_step m hm y hy acc hacc).2)
        (ys.drop (j + 1)) (Nat.le_of_lt hdrop_len)
        (fun u hu => hl.2.2 u (List.mem_of_mem_drop hu))
    exact (hfn_step (ys.drop (j + 1)).length hdrop_len x (hl.2.2 x hx_mem) _ hacc_inv).1
  · dsimp only [exprWork]
    have hfx := foldrX_le_mem
      (fun y acc => fn.eval (.cons y (.cons acc ρ))) Qx Bf hfn_work ys (z.eval ρ) hl.2.2
    have hmul := Nat.mul_le_mul_right Bf hys_len
    exact Nat.add_le_add (Nat.add_le_add hl.2.1 hz.2.1) (hfx.trans hmul)
  · exact foldr_inv_suffix' (fun y acc => fn.eval (.cons y (.cons acc ρ))) (z.eval ρ) hz.2.2
      (fun m hm y hy acc hacc => (hfn_step m hm y hy acc hacc).2)
      ys hys_len hl.2.2

end FoldMem

section FindRev

open _root_.CryptoGames.SM (boolEq otherE)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-- Per-wire work charge of the honest-wire scan: one `bytesEq 32 32` against a stored wire of
`aEnc` length `≤ e0Blob ℓ` (min-length charge, independent of the delivered ciphertext). -/
abbrev e0FindStepB (ℓ : ℕ) : ℕ := 1600 * 64 + 1600 * (e0Blob ℓ + 1)

theorem e0_bytesEq32_wf (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (x : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
      (.inl (.inl (.inl (.inl (.bytesEq 32 32)))))).denote)
    (hx : (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ) :
    ctx.W.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x ≤ e0FindStepB ℓ := by
  have h := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (by intro h; nomatch h) x
  have hc : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost
      (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) = 64 := rfl
  have hs : sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x =
      min x.1.length x.2.length / w + 1 := rfl
  rw [hc, hs] at h
  have hl := aEnc_bytes_length ℓ Pt 32 x.1
  have h1 : min x.1.length x.2.length / w ≤ x.1.length :=
    (Nat.div_le_self _ _).trans (min_le_left _ _)
  have hlen : x.1.length ≤ e0Blob ℓ := by
    generalize (aEnc ℓ Pt (.bytes 32) x.1).length = A at hl hx
    generalize x.1.length = L at hl ⊢
    omega
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1600
    (Nat.succ_le_succ (h1.trans hlen))) _)

/-- Fold body of `findRevHonestWiresIdxE` (verbatim). -/
@[expose] def findRevBodyE {Γ : List (Ty (atomicSig ℓ Pt))} :
    Expr AOps (.prod (B 32) .bool :: .prod .nat (.opt .nat) :: .prod .bool (B 32) :: Γ)
      (.prod .nat (.opt .nat)) :=
  let elem := ReductionDsl.Expr.v0
  let acc := ReductionDsl.Expr.v1
  let qw := ReductionDsl.Expr.v2
  let curIdx := ReductionDsl.Expr.fst acc
  let foundOpt := ReductionDsl.Expr.snd acc
  let isMatch :=
    ReductionDsl.Expr.and
      (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.bytesEq 32 32) (.pair (.fst elem) (.snd qw)))
      (boolEq (.snd elem) (otherE (.fst qw)))
  .pair (.add curIdx (.nat 1))
    (.caseOpt foundOpt
      (.ite isMatch (.some curIdx) .none)
      (.some .v0))

omit [BitCodec Pt] [SampleableType Pt] in
theorem findRevHonestWiresIdxE_eq (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool))) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) :
    findRevHonestWiresIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q wiresE qBE wE =
      .letE (.pair qBE wE) (.snd (.foldrB q (renExpr ReductionDsl.Var.succ wiresE) (.pair (.nat 0) .none)
        (findRevBodyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam)))) := rfl

/-- Fold-step invariant of the honest-wire scan: the counter is the number of processed wires and a
found index is below it. -/
@[expose] def e0FindInv (m : ℕ) (acc : ℕ × Option ℕ) : Prop :=
  acc.1 = m ∧ ∀ j, acc.2 = some j → j < m

theorem e0_bytesEq32_ioFit (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) {n : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (x : ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom
      (.inl (.inl (.inl (.inl (.bytesEq 32 32)))))).denote)
    (hx1 : (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (hx2 : (aEnc ℓ Pt (.bytes 32) x.2).length ≤ n) :
    Fits w (opFitsK * w *
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW
        (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x + 1)) := by
  have hw := ctx.hw64
  have hw192 := ctx.hw192
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hl1 := aEnc_bytes_length ℓ Pt 32 x.1
  have hl2 := aEnc_bytes_length ℓ Pt 32 x.2
  have hio : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW
      (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) x =
      1 + ((x.1.length + 31) / 32 + 1) + ((x.2.length + 31) / 32 + 1) + 1 := rfl
  rw [hio]
  generalize (aEnc ℓ Pt (.bytes 32) x.1).length = A1 at hl1 hx1
  generalize (aEnc ℓ Pt (.bytes 32) x.2).length = A2 at hl2 hx2
  generalize x.1.length = L1 at hl1 ⊢
  generalize x.2.length = L2 at hl2 ⊢
  have hb : 32 * (1 + ((L1 + 31) / 32 + 1) + ((L2 + 31) / 32 + 1) + 1 + 1) ≤ n + 10 ^ 8 := by
    dsimp only [e0Blob] at hx1; omega
  generalize 1 + ((L1 + 31) / 32 + 1) + ((L2 + 31) / 32 + 1) + 1 = io at hb ⊢
  have hm : 32 * (16 * w * (io + 1)) ≤ 16 * w * (n + 2 ^ 20) + 2 ^ 39 := by
    nlinarith [Nat.mul_le_mul_left (16 * w) hb]
  show 16 * w * (io + 1) < 2 ^ w
  have hY : 16 * w * (n + 2 ^ 20) < 2 ^ w := hnW
  generalize 16 * w * (io + 1) = X at hm ⊢
  generalize 16 * w * (n + 2 ^ 20) = Y at hm hY
  generalize 2 ^ w = P at hY h2pow ⊢
  omega

omit [BitCodec Pt] [SampleableType Pt] [DecidableEq Pt] [Zero Pt] in
theorem e0_iteTT {c : Prop} [Decidable c] : if c then True else True := by
  split <;> trivial

omit [BitCodec Pt] [SampleableType Pt] [DecidableEq Pt] [Zero Pt] in
theorem e0_iteSome_lt {c : Prop} [Decidable c] {m j : ℕ}
    (h : (if c then some m else none) = some j) : j < m + 1 := by
  split at h
  · cases h; omega
  · cases h

/-- Per-call `exprFitsW` + n-free `exprWork` + result range for `findRevHonestWiresIdxE`:
`q` steps, each one `bytesEq 32 32` against a stored wire of `aEnc` length `≤ e0Blob ℓ`. -/
theorem fw_findRevHonestWiresIdxE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {q n : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool))) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (ρ : Env Γ) {Bl Bq Bw : ℕ}
    (hl : exprFitsW w (aEnc ℓ Pt) (renExpr ReductionDsl.Var.succ wiresE)
        (ReductionDsl.Env.cons ((ReductionDsl.Expr.pair qBE wE).eval ρ) ρ) ∧
      exprWork ctx.W.f (renExpr ReductionDsl.Var.succ wiresE) (ReductionDsl.Env.cons ((ReductionDsl.Expr.pair qBE wE).eval ρ) ρ) ≤ Bl ∧
      ∀ x ∈ (renExpr ReductionDsl.Var.succ wiresE).eval (ReductionDsl.Env.cons ((ReductionDsl.Expr.pair qBE wE).eval ρ) ρ),
        (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ)
    (hqB : exprFitsW w (aEnc ℓ Pt) qBE ρ ∧ exprWork ctx.W.f qBE ρ ≤ Bq)
    (hwE : exprFitsW w (aEnc ℓ Pt) wE ρ ∧ exprWork ctx.W.f wE ρ ≤ Bw ∧
      (aEnc ℓ Pt (.bytes 32) (wE.eval ρ)).length ≤ n) :
    exprFitsW w (aEnc ℓ Pt) (findRevHonestWiresIdxE (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q wiresE qBE wE) ρ ∧
    exprWork ctx.W.f (findRevHonestWiresIdxE (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q wiresE qBE wE) ρ ≤
      Bq + Bw + (Bl + q * e0FindStepB ℓ) ∧
    ∀ j, (findRevHonestWiresIdxE (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q wiresE qBE wE).eval ρ =
        some j → j < q := by
  have hw := ctx.hw64
  obtain ⟨hlF, hlW, hlQ⟩ := hl
  rw [findRevHonestWiresIdxE_eq]
  have H := fw_foldrB_mem ctx q (by omega) (renExpr ReductionDsl.Var.succ wiresE) (.pair (.nat 0) .none)
    (findRevBodyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam))
    (ReductionDsl.Env.cons ((ReductionDsl.Expr.pair qBE wE).eval ρ) ρ)
    (fun x => (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ) e0FindInv
    (Bz := 0) (Bf := e0FindStepB ℓ)
    ⟨hlF, hlW, fun x hx => hlQ x (List.mem_of_mem_take hx)⟩
    ⟨⟨fitsW_of_lt64 hw (by decide), trivial⟩, le_refl _, rfl, fun j hj => nomatch hj⟩
    (by
      rintro x hx ⟨m, o⟩
      rcases o with _ | j
      · simp only [findRevBodyE, exprWork, ReductionDsl.Expr.eval, Option.elim, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2, env_get_zero, env_get_succ,
          sessPureOp, boolEq, otherE, Nat.zero_add, Nat.add_zero, max_self]
        exact e0_bytesEq32_wf ctx _ hx
      · simp only [findRevBodyE, exprWork, ReductionDsl.Expr.eval, Option.elim, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2, env_get_zero, env_get_succ]
        omega)
    (by
      rintro k hk x hx ⟨m, o⟩ ⟨hm, ho⟩
      dsimp only at hm ho
      subst hm
      refine ⟨?_, ?_⟩
      · rcases o with _ | j
        · simp only [findRevBodyE, exprFitsW, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2, env_get_zero, env_get_succ, sessPureOp,
            boolEq, otherE]
          refine ⟨⟨trivial, fitsW_of_lt64 hw (by decide), fitsW_of_lt64 hw (by omega)⟩, trivial,
            ⟨⟨⟨trivial, trivial⟩, trivial, e0_bytesEq32_ioFit ctx hℓ hnW _ hx hwE.2.2⟩, ?_⟩, ?_⟩
          all_goals (try simp only [true_and])
          all_goals exact e0_iteTT
        · simp only [findRevBodyE, exprFitsW, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2, env_get_zero, env_get_succ]
          exact ⟨⟨trivial, fitsW_of_lt64 hw (by decide), fitsW_of_lt64 hw (by omega)⟩, trivial,
            trivial⟩
      · rcases o with _ | j
        · refine ⟨rfl, fun j hj => ?_⟩
          simp only [findRevBodyE, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2, env_get_zero, env_get_succ] at hj
          exact e0_iteSome_lt hj
        · refine ⟨rfl, fun j' hj' => ?_⟩
          simp only [findRevBodyE, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2, env_get_zero, env_get_succ,
            Option.some.injEq] at hj'
          cases hj'
          exact Nat.lt_succ_of_lt (ho _ rfl))
  refine ⟨⟨⟨hqB.1, hwE.1⟩, H.1⟩, ?_, fun j hj => lt_of_lt_of_le (H.2.2.2 j hj)
    (List.length_take_le _ _)⟩
  exact Nat.add_le_add (Nat.add_le_add hqB.2 hwE.2.1) (H.2.1.trans (by omega))

end FindRev

/-! ## Lifted deliver arm `drDlArmC` (gs-level, `E0GsArmCert` form) -/

section DlInner

open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2ESamplers)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (coinE2ECompLift)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_drReceiveC)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping (fw_e2eAcceptE)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (exprShapeOK exprConstMax
  exprFitsW_of_shapeOK e0IjScanB e0IjScanB_le fw_inTransitScan e0IjRefuseBranch_ok)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eInTransitE e2eGsWin e2eGsSt
  e2eGsTrans e2eRecPos e2eRecCt bytesEqE smRRecvE recvResultRejE recvResultAccE e2eAcceptE
  e2eChallContainsE)
open _root_.CryptoGames.SM (boolEq otherE posSender pGet)

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (MainSecurity.BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT

private theorem fits_le40' {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

/-- Closes `exprConstMax (liftExpr e) ≤ 2^40` for the op-free pieces of the deliver arm. -/
local macro "e0_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2, ReductionDsl.Expr.v3, ReductionDsl.Expr.v4, smRRecvE,
    e2eGsWin, e2eGsSt, e2eGsTrans, boolEq, posSender, otherE, e2eRecPos, pGet,
    recvResultRejE, recvResultAccE, e2eChallContainsE,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsChall, _root_.CryptoGames.SM.posEq,
    _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx, max_le_iff, Nat.zero_le, true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

/-- E2E type of the deliver-arm argument env entry `(gs, (party, ct))`. -/
abbrev e0XT : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))

/-- E2E context of the `drReceiveC` call inside the accept path of the deliver arm. -/
abbrev e0DlRecvG : List (Ty ESig) :=
  [CryptoVerification.E2E.Costed.BV256, e2eRecTy ℓ, e0XT ℓ, e0XT ℓ]

/-- E2E context of the accept continuation (after `drReceiveC` returned `some v`). -/
abbrev e0DlAccG : List (Ty ESig) :=
  .prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)) ::
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvOutT ℓ :: e0DlRecvG ℓ

variable (q : ℕ)

/-- The lifted deliver arm `cDlA` of `dlArmTrackC` (arm env `[(gs, (party, ct))]`). -/
noncomputable abbrev e0DlArmA :
    Comp AOps (coinOnlyIface ℓ Pt)
      [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (drDlArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)) q
      (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
      (.fst .v0) (.snd .v0))

/-- Per-call budget of the lifted deliver arm: the in-transit scan (n-free), one 256-bit coin,
and one `drReceiveC` on a `≤ n`-bit ciphertext. -/
abbrev e0DlInB (n q : ℕ) : ℕ := e0IjScanB ℓ q + (6 + (330 * n + 8192 * ℓ + 8 * 2 ^ 36))

omit [BitCodec Pt] [SampleableType Pt] in
variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- A record found by the lifted in-transit scan is a member of the gs transcript. -/
theorem e0_inTransit_mem {Γ : List (Ty ESig)} (gsE : Expr EOps Γ (e2eGsTy ℓ))
    (pE : Expr EOps Γ .bool) (cE : Expr EOps Γ (CryptoVerification.E2E.Costed.B 32))
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote)
    (h : (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (e2eInTransitE q gsE pE cE)).eval ρ = some r) :
    r ∈ ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) gsE).eval ρ).2.2.2.2.2.2.1 := by
  simp only [e2eInTransitE, e2eGsTrans, liftExpr, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0] at h
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some h)

variable {ℓ Pt C K Dh encPt encT decT lam} in
/-- Accept continuation of the lifted deliver arm (after `drReceiveC` returned `some v`):
the accept response fits and `e2eAcceptE` keeps the gs at ghost-epoch cap `e + 1`. -/
theorem e0DlAccept_ok (hq : q < 2 ^ 40) (e N : ℕ) {n : ℕ} :
    CtxOK (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam)
      (fun (ρ' : Env (liftCtx (Pt := Pt) (e0DlAccG ℓ))) =>
        ((((((E0GsFit ℓ Pt e N (envHd (envTl (envTl (envTl (envTl (envTl ρ')))))).1 ∧
          (aEnc ℓ Pt (ReductionDsl.AtomicSort.bytes 32) (envHd (envTl (envTl (envTl (envTl (envTl ρ')))))).2.2).length ≤ n) ∧
          E0GsFit ℓ Pt e N (envHd (envTl (envTl (envTl (envTl ρ'))))).1 ∧
          (aEnc ℓ Pt (ReductionDsl.AtomicSort.bytes 32) (envHd (envTl (envTl (envTl (envTl ρ'))))).2.2).length ≤ n) ∧
          True) ∧ E0RecFit ℓ Pt N (envHd (envTl (envTl (envTl ρ'))))) ∧ True) ∧
          ∀ (v : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
              (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)))).denote),
            envHd (envTl ρ') = some v →
              GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32) ∧
        GhostSnapTightW ℓ Pt (e + 1) (envHd ρ').1 ∧ (envHd ρ').2.1 ≤ e + 1 ∧
          (envHd ρ').2.2.1 ≤ 2 ^ 32)
      (.ret (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (.pair (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
          (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
            (.ite (e2eChallContainsE q (.fst .v4) (e2eRecPos .v3)) .none
              (.some (.snd (.snd (.snd .v0))))))))
          (e2eAcceptE q (.fst .v4) (.fst (.snd .v4)) (.fst .v0) (e2eRecPos .v3))
          : Expr EOps (e0DlAccG ℓ) _)))
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) 0 := by
  have hw64 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw64
  have hw192 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw192
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam with hctx
  refine ok_noOpE ctx _ rfl fun ρ hP hρ => ?_
  rcases ρ with _ | ⟨v, _ | ⟨y, _ | ⟨coin, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩⟩
  obtain ⟨⟨⟨⟨⟨⟨-, hG, -⟩, -⟩, hR⟩, -⟩, -⟩, hv⟩ := hP
  have hfr := exprFitsW_of_shapeOK (w := w) (aEnc ℓ Pt)
    (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)
      (smRRecvE (stT := CryptoVerification.E2E.Costed.GhostStT)
        (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.ite (e2eChallContainsE q (.fst .v4) (e2eRecPos .v3)) .none
            (.some (.snd (.snd (.snd .v0)))))))
        : Expr EOps (e0DlAccG ℓ) _))
    rfl (fits_le40' hw64 (by e0_cmax))
    (ReductionDsl.Env.cons v (ReductionDsl.Env.cons y (ReductionDsl.Env.cons coin (ReductionDsl.Env.cons r (ReductionDsl.Env.cons (g, p, c) ρ0)))))
  have hacc := fw_e2eAcceptE ctx (Γ := e0DlAccG ℓ) q (by omega) (.fst .v4) (.fst (.snd .v4)) (.fst .v0)
    (e2eRecPos .v3)
    (ReductionDsl.Env.cons v (ReductionDsl.Env.cons y (ReductionDsl.Env.cons coin (ReductionDsl.Env.cons r (ReductionDsl.Env.cons (g, p, c) ρ0)))))
    (exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _)
    (exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _)
    (exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _)
    (exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _)
    (e := e) (e' := e + 1) (N := N) (Nat.le_succ e) hG hv.1 hR.1
    (hR.2.1.trans (Nat.le_add_right _ _))
  exact ⟨⟨hfr, hacc.1⟩,
    fun t => smRBits_length_le_spkSessRespCap hw192 t _
      (exprFitsW_val w (aEnc ℓ Pt) _ _ hρ hfr)
      (by intro _ h; cases h) (by intro _ h; cases h),
    Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.E0GsFit.mono le_rfl (by omega) hacc.2⟩

variable {ℓ Pt C K Dh encPt encT decT lam} in
theorem e0DlArm_inner {n : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0DlArmA ℓ Pt C K Dh encPt encT decT lam q)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) (e0DlInB ℓ n q) := by
  intro e N hN he
  have hw64 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw64
  have hw192 := (e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).hw192
  set ctx := e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam with hctx
  dsimp only [e0DlArmA, drDlArmC, liftCompCoins]
  refine ok_bind ctx
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ)
      (.prod .bool (CryptoVerification.E2E.Costed.B 32)))).denote) =>
      E0GsFit ℓ Pt e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
    (Bc := 0) (Bk := e0DlInB ℓ n q) ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩, ?_⟩
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    exact hP
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := e0DlInB ℓ n q) ?_ ?_ ?_ (by omega)
  · exact ok_noOpE ctx _ rfl fun _ _ _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _, by split <;> trivial⟩
  · refine ok_monoB ctx (e0IjRefuseBranch_ok ctx (e := e) (N := N)
      (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))]) ?_)
      (Nat.zero_le _)
    intro ρ hP
    exact hP.1.2.1
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) => E0RecFit ℓ Pt N r)
    (Be := e0IjScanB ℓ q) (Bbody := 6 + (330 * n + 8192 * ℓ + 8 * 2 ^ 36)) ?_ ?_ ?_
    (by simp only [e0DlInB]; omega)
  · refine ok_pureE ctx _ rfl rfl fun ρ hP _ => ?_
    obtain ⟨⟨_, hG, hcl⟩, -⟩ := hP
    rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    have hs := fw_inTransitScan ctx hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0)
      (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32)), .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
      (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (ReductionDsl.Env.cons (g, p, c) ρ0)
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _,
        exprWork_le_zero_of_noOp _ _ rfl _⟩
      (fun r hr => (hG.2.2.2.2.2.2.2.2.1 r hr).2.2.2) hcl
    refine ⟨hs.1, hs.2.trans (by omega), ?_⟩
    split
    · trivial
    · rename_i r hr
      exact hG.2.2.2.2.2.2.2.2.1 r (e0_inTransit_mem q
        (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32)), .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))])
        (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (ReductionDsl.Env.cons (g, p, c) ρ0) r hr)
  · refine ok_monoB ctx (e0IjRefuseBranch_ok ctx (e := e) (N := N)
      (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))]) ?_)
      (Nat.zero_le _)
    intro ρ hP
    exact hP.1.1.2.1
  -- accept branch: one 256-bit coin, one `drReceiveC`, then reject / accept bookkeeping
  have hep1 : Fits w (e + 1) := fits_le40' hw64 (by omega)
  have hep144 : e + 1 ≤ 2 ^ 144 := by
    have : (2 : ℕ) ^ 40 ≤ 2 ^ 144 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  have hWFit : Fits w (16 * w * (n + 64)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6)
    (Bk := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) ctx.ok_draw256 ?_ (by omega)
  refine ok_bind ctx
    (Qa := fun _ (y : (liftTy (Pt := Pt) (.opt (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT))))).denote) =>
      ∀ v, y = some v →
        GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Bc := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) (Bk := 0) ?_ ?_ (by omega)
  · refine ok_drReceiveC ctx (epMax := e) (W_c := n) hep1 hep144 hWFit
      (coinE2ECompLift _ rfl) (Γ := e0DlRecvG ℓ)
      (.pair (pGet (e2eGsSt (.fst .v2)) (.fst (.snd .v2))) (.pair (.snd (.snd .v2)) .v0))
      (Be := 0) ?_
    refine ok_noOpE ctx _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨coin, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩
    obtain ⟨⟨⟨⟨-, hG, hcl⟩, -⟩, -⟩, -⟩ := hP
    refine ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _, ?_, hcl⟩
    rcases p with _ | _
    · exact hG.1
    · exact hG.2.1
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)))).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0) ?_ ?_ ?_ (by omega)
  · refine ok_noOpE ctx _ rfl fun ρ hP _ =>
      ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _, ?_⟩
    rcases ρ with _ | ⟨y, ρ1⟩
    obtain ⟨-, hy⟩ := hP
    cases y with
    | none => trivial
    | some v => exact hy v rfl
  · -- `drReceive` rejected: `(smRRecvE (some rej), gs)`
    refine ok_noOpE ctx _ rfl fun ρ hP _ => ?_
    rcases ρ with _ | ⟨y, _ | ⟨coin, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    obtain ⟨⟨⟨⟨⟨⟨-, hG, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hP
    exact ⟨exprFitsW_of_shapeOK _ _ rfl (fits_le40' hw64 (by e0_cmax)) _,
      fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h),
      Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach.E0GsFit.mono (by omega) (by omega) hG⟩
  · -- `drReceive` accepted: accept response and `e2eAcceptE` bookkeeping
    exact e0DlAccept_ok w hLaw hWin hPt768 hCapFit q hq e N

end DlInner

/-! ## Full deliver-arm certificate `E0DlArmCert` -/

section DlFit

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

/-- Honest-wire blob bound out of `E0TrackFit`. -/
theorem e0TrackFit_blob {N : ℕ} {tr : (kemSessionTrackT ℓ Pt).denote}
    (h : E0TrackFit ℓ Pt w N tr) : ∀ x ∈ tr.2, (aEnc ℓ Pt (.bytes 32) x.1).length ≤ e0Blob ℓ := by
  obtain ⟨-, -, -, -, -, -, h6, -, -⟩ := h
  exact h6

/-- The KemFail-tracker part of `E0TrackFit`. -/
theorem e0KemTrFit_of_trackFit {N : ℕ} {tr : (kemSessionTrackT ℓ Pt).denote}
    (h : E0TrackFit ℓ Pt w N tr) : E0KemTrFit ℓ w Pt N tr.1 := by
  obtain ⟨hv, h1, -, h3, h4, h5, -, h7, h8⟩ := h
  exact ⟨hv.1, h1, h3, h4, h5, h7, h8⟩

/-- Replacing the KemFail tracker by one fitting `E0KemTrFit N` (honest wires unchanged)
preserves `E0TrackFit N`. -/
theorem e0TrackFit_post {N : ℕ} {tr tr' : (kemSessionTrackT ℓ Pt).denote}
    (h : E0TrackFit ℓ Pt w N tr) (hk : E0KemTrFit ℓ w Pt N tr'.1) (hw : tr'.2 = tr.2) :
    E0TrackFit ℓ Pt w N tr' := by
  obtain ⟨hv, -, h2, -, -, -, h6, -, -⟩ := h
  obtain ⟨hkv, hk1, hk2, hk3, hk4, hk5, hk6⟩ := hk
  refine ⟨⟨hkv, ?_⟩, hk1, ?_, hk2, hk3, hk4, ?_, hk5, hk6⟩ <;> rw [hw]
  · exact hv.2
  · exact h2
  · exact h6

end DlFit

section DlOuter

open Computational.Proofs.WordRAM.Session.SpkEpoch0Step (e0_ok_call1C)
open Computational.Proofs.WordRAM.Session.SpkEpoch0InjRefuse (e0IjScanB e0IjScanB_le)

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (MainSecurity.BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ctx0" => e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

/-- Total per-call budget of the deliver arm `dlArmTrackC`: the honest-wire scan, the lifted
deliver payload, and the KemFail tracker update. n-coefficient 330. -/
abbrev e0DlB (n q : ℕ) : ℕ := q * e0FindStepB ℓ + e0DlInB ℓ n q + e0KemDlB

/-- Deliver-arm budget is within the common step budget `spkSessXS` once `1 ≤ q`
(`hBd` of `e0StepCert_of_armBudgets`). -/
theorem e0DlB_le_XS {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    e0DlB ℓ n q ≤ spkSessXS ℓ q n := by
  have hs := e0IjScanB_le ℓ (q := q) hℓ
  have hf : q * e0FindStepB ℓ ≤ q * 2 ^ 38 :=
    Nat.mul_le_mul_left q (by simp only [e0FindStepB, e0Blob]; omega)
  calc e0DlB ℓ n q
      ≤ q * 2 ^ 38 + (2 ^ 29 * q + (6 + (330 * n + 8192 * ℓ + 8 * 2 ^ 36))) + e0KemDlB :=
        Nat.add_le_add_right (Nat.add_le_add hf (Nat.add_le_add_right hs _)) _
    _ ≤ spkSessXS ℓ q n := by clear hf hs; unfold e0KemDlB spkSessXS; omega

variable (q : ℕ)

/-- **S3 deliver-arm certificate** for leaf #25, given the KemFail tracker-update interface
`E0KemDeliverPostSpec` (piece (3), discharged by SC4R). -/
theorem e0DlArmCert {n : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (hKem : E0KemDeliverPostSpec ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam) :
    E0DlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q
      (e0DlB ℓ n q) := by
  intro e N hN he
  have hw64 := (ctx0).hw64
  dsimp only [dlArmTrackC]
  refine ok_bind ctx0
    (Qa := fun _ (v : (ReductionDsl.Ty.prod (epoch0HaltedStTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      E0StFit ℓ Pt w e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
    (Bc := 0) (Bk := e0DlB ℓ n q) (ok_trivE ctx0 _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ρ0⟩⟩⟩⟩
      exact hp) ?_ (by omega)
  refine ok_bind ctx0
    (Qa := fun _ (j : Option ℕ) => ∀ i, j = some i → i < q)
    (Bc := 0 + 0 + (0 + q * e0FindStepB ℓ)) (Bk := e0DlInB ℓ n q + e0KemDlB) ?_ ?_
    (by simp only [e0DlB]; omega)
  · refine ok_pureE ctx0 _ rfl rfl fun ρ hp _ => ?_
    rcases ρ with _ | ⟨v, ρ0⟩
    obtain ⟨-, hst, hn⟩ := hp
    exact fw_findRevHonestWiresIdxE ctx0 (q := q) (n := n) hq hℓ hnW
      (Bl := 0) (Bq := 0) (Bw := 0)
      (.snd (.snd (.fst .v0))) (.fst (.snd .v0)) (.snd (.snd .v0)) (ReductionDsl.Env.cons v ρ0)
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _,
        e0TrackFit_blob hst.2⟩
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _, hn⟩
  refine ok_bind ctx0
    (Qa := fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
    (Bc := 0 + e0DlInB ℓ n q) (Bk := e0KemDlB) ?_ ?_ (by omega)
  · exact e0_ok_call1C ctx0 (e0DlArmA ℓ Pt C K Dh encPt encT decT lam q) _
      (Pa := fun (v : (ReductionDsl.Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
        (.prod .bool (B 32))).denote) =>
        E0GsFit ℓ Pt e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
      (Qc := fun _ (y : (ReductionDsl.Ty.prod (smRATy ℓ Pt)
        (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
      (ok_trivE ctx0 _ rfl fun ρ hp _ => by
        rcases ρ with _ | ⟨j, _ | ⟨v, ρ0⟩⟩
        exact ⟨hp.1.2.1.1, hp.1.2.2⟩)
      (e0DlArm_inner (ℓ := ℓ) (w := w) (Pt := Pt) (hLaw := hLaw) (hWin := hWin)
        (hPt768 := hPt768) (hCapFit := hCapFit) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (q := q) hq hℓ hnW e N hN he)
      (fun _ _ _ _ _ h => h)
  refine ok_postQ ctx0
    (ok_pairE ctx0 _ _ (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ x => E0RespFit ℓ Pt x) ?_)
      (ok_pairE ctx0 _ _
        (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ x => E0GsFit ℓ Pt (e + 1) (N + e0Grow) x) ?_)
        (ok_pairE ctx0 _ _
          (hKem q N _ _ _ _ hq hN
            (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ _ => True) ?_)
            (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ _ => True) ?_)
            (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ _ => True) ?_)
            (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ t => E0KemTrFit ℓ w Pt N t) ?_))
          (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ ws => ∃ tr : (kemSessionTrackT ℓ Pt).denote,
            E0TrackFit ℓ Pt w N tr ∧ ws = tr.2) ?_))))
    ?_ (by omega)
  · intro ρ hp _
    rcases ρ with _ | ⟨y, _ | ⟨j, _ | ⟨v, ρ0⟩⟩⟩
    exact hp.2.1
  · intro ρ hp _
    rcases ρ with _ | ⟨y, _ | ⟨j, _ | ⟨v, ρ0⟩⟩⟩
    exact hp.2.2
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intro ρ hp _
    rcases ρ with _ | ⟨y, _ | ⟨j, _ | ⟨v, ρ0⟩⟩⟩
    exact e0KemTrFit_of_trackFit hp.1.1.2.1.2
  · intro ρ hp _
    rcases ρ with _ | ⟨y, _ | ⟨j, _ | ⟨v, ρ0⟩⟩⟩
    exact ⟨_, hp.1.1.2.1.2, rfl⟩
  · intro ρ y _ hy
    obtain ⟨hr, hg, hk, tr, htr, hws⟩ := hy
    exact ⟨hr, hg, (e0TrackFit_post htr hk hws).mono (by omega)⟩

end DlOuter

end Computational.Proofs.WordRAM.Session.SpkEpoch0DlArm
