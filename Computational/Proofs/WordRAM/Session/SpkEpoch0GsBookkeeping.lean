/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0GsFit, E0StFit, E0DlArmCert, e0Ctx appear in public SessOK theorems here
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkEpoch0GsBookkeeping`

**Not trusted.** S3 helper for ledger leaf #25 (`epoch0Red`): op-free `e2eGsTy` bookkeeping
certificates (`e2eDeleteE`, `e2eAcceptE`, `e2eChallContainsE`), the `e2eInTransitE` lookup, and the
deliver-arm certificate `E0DlArmCert` for `dlArmTrackC`.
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
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (e0Ctx E0DlArmCert E0GsFit E0RecFit
  E0StFit)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping

open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (exprWork_le_zero_of_noOp exprNoOp
  exprFitsW_of_trivFits exprNoOp_of_trivFits fw_foldrB)

/-! ## Generic filter-`foldrB` fit lemma -/

section FilterFold

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

/-- Fit + shape lemma for the filter fold `foldrB K l [] (if ¬c then x :: acc else acc)` with a
trivially-fitting predicate `c`: it fits, it is no longer than `l`, and every element satisfies any
property `R` that holds on the (truncated) input. -/
theorem fw_filterFoldr (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (Kc : ℕ) (hK : Kc < 2 ^ 64)
    (l : Expr AOps Γ (.list a)) (c : Expr AOps (a :: .list a :: Γ) .bool)
    (ρ : Env Γ) (hl : exprFitsW w (aEnc ℓ Pt) l ρ) (hc : exprTrivFits c = true)
    (R : a.denote → Prop) (hR : ∀ x ∈ (l.eval ρ).take Kc, R x) :
    exprFitsW w (aEnc ℓ Pt) (.foldrB Kc l .nil (.ite (.not c) (.cons .v0 .v1) .v1)) ρ ∧
      ((Expr.foldrB Kc l .nil (.ite (.not c) (.cons .v0 .v1) .v1)).eval ρ).length ≤
        (l.eval ρ).length ∧
      ∀ y ∈ (Expr.foldrB Kc l .nil (.ite (.not c) (.cons .v0 .v1) .v1)).eval ρ, R y := by
  have hw := ctx.hw64
  have hnoF : exprNoOp (Expr.ite (.not c) (.cons (Expr.v0 (O := AOps)) .v1) .v1) = true := by
    simp only [exprNoOp, exprNoOp_of_trivFits c hc, Bool.and_eq_true, true_and]
    and_intros <;> rfl
  obtain ⟨hf, -, hinv⟩ := fw_foldrB ctx Kc hK l .nil (.ite (.not c) (.cons .v0 .v1) .v1) ρ R
    (fun m (acc : (Ty.list a).denote) => acc.length ≤ m ∧ ∀ y ∈ acc, R y)
    (Bl := exprWork ctx.W.f l ρ) (Bz := 0) (Bf := 0) ⟨hl, le_rfl, hR⟩
    ⟨trivial, le_rfl, by simp [Expr.eval]⟩
    (fun x acc => exprWork_le_zero_of_noOp ctx.W.f _ hnoF _)
    (fun m hm x hx acc hacc => by
      have hcf := exprFitsW_of_trivFits hw (aEnc ℓ Pt) c hc (.cons x (.cons acc ρ))
      have hfit : Fits w (acc.length + 1) := fitsW_of_lt64 hw (by omega)
      cases hcv : c.eval (.cons x (.cons acc ρ)) with
      | false =>
        refine ⟨⟨hcf, ?_⟩, ?_⟩
        · simp only [Expr.eval, hcv, Bool.not_false, ite_true]
          exact ⟨trivial, trivial, hfit⟩
        · simp only [Expr.eval, hcv, Bool.not_false, ite_true, Expr.v0, Expr.v1, Env.get,
            List.length_cons, List.mem_cons]
          refine ⟨by omega, ?_⟩
          rintro y (rfl | hy)
          · exact hx
          · exact hacc.2 y hy
      | true =>
        refine ⟨⟨hcf, ?_⟩, ?_⟩
        · simp only [Expr.eval, hcv, Bool.not_true, Bool.false_eq_true, ite_false]
          trivial
        · simp only [Expr.eval, hcv, Bool.not_true, Bool.false_eq_true, ite_false, Expr.v1,
            Env.get]
          exact ⟨by omega, hacc.2⟩)
  exact ⟨hf, hinv.1.trans (List.length_take_le' _ _), hinv.2⟩

end FilterFold

/-! ## `e2eDeleteE` / `e2eAcceptE` / `e2eChallContainsE` (lifted, op-free) -/

section GsOps

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eDeleteE e2eAcceptE
  e2eChallContainsE e2eGsTrans e2eGsChall e2eGsComp e2eRecPos e2eRecTy e2eGsMk e2eGsSt e2eGsB
  e2eGsWin e2eGsEpoch e2eGsIdx e2eGsTL e2eGsMaxAcc e2eGsLeaks e2eGsCorrs)
open _root_.CryptoGames.SM (posTy posEq)

/-- Fits + `E0GsFit` preservation for the lifted `e2eDeleteE` (three filter folds). -/
theorem fw_e2eDeleteE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} (q : ℕ) (hq : q < 2 ^ 64)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (pos : Expr EOps Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ)
    {e N : ℕ} (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eDeleteE q s pos)) ρ ∧
      E0GsFit ℓ Pt e N ((LE (e2eDeleteE q s pos)).eval ρ) := by
  have hw := ctx.hw64
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hg
  have hT := fw_filterFoldr ctx q hq
    (LE (e2eGsTrans (.fst .v0) : Expr EOps (.prod (e2eGsTy ℓ) posTy :: Γ) _))
    (LE (posEq (e2eRecPos .v0) (.snd .v2) :
      Expr EOps (e2eRecTy ℓ :: .list (e2eRecTy ℓ) :: .prod (e2eGsTy ℓ) posTy :: Γ) .bool))
      (Env.cons ((LE s).eval ρ, (LE pos).eval ρ) ρ)
    (exprFitsW_of_trivFits hw _ _ (exprTrivFits_liftExpr _ rfl) _)
    (exprTrivFits_liftExpr _ rfl) (E0RecFit ℓ Pt N) (fun x hx => h7 x (List.mem_of_mem_take hx))
  have hC := fw_filterFoldr ctx q hq
    (LE (e2eGsChall (.fst .v0) : Expr EOps (.prod (e2eGsTy ℓ) posTy :: Γ) _))
    (LE (posEq .v0 (.snd .v2) :
      Expr EOps (posTy :: .list posTy :: .prod (e2eGsTy ℓ) posTy :: Γ) .bool))
      (Env.cons ((LE s).eval ρ, (LE pos).eval ρ) ρ)
    (exprFitsW_of_trivFits hw _ _ (exprTrivFits_liftExpr _ rfl) _)
    (exprTrivFits_liftExpr _ rfl) (fun p => p.2.1 ≤ N ∧ p.2.2 ≤ N)
    (fun x hx => h9 x (List.mem_of_mem_take hx))
  have hCm := fw_filterFoldr ctx q hq
    (LE (e2eGsComp (.fst .v0) : Expr EOps (.prod (e2eGsTy ℓ) posTy :: Γ) _))
    (LE (posEq .v0 (.snd .v2) :
      Expr EOps (posTy :: .list posTy :: .prod (e2eGsTy ℓ) posTy :: Γ) .bool))
      (Env.cons ((LE s).eval ρ, (LE pos).eval ρ) ρ)
    (exprFitsW_of_trivFits hw _ _ (exprTrivFits_liftExpr _ rfl) _)
    (exprTrivFits_liftExpr _ rfl) (fun p => p.2.1 ≤ N ∧ p.2.2 ≤ N)
    (fun x hx => h11 x (List.mem_of_mem_take hx))
  refine ⟨?_, ?_⟩
  · exact And.intro (And.intro hs hpos)
      (And.intro trivial (And.intro trivial (And.intro trivial (And.intro trivial
        (And.intro trivial (And.intro trivial (And.intro hT.1 (And.intro hC.1
          (And.intro hCm.1 (And.intro trivial (And.intro trivial trivial)))))))))))
  · simp only [Expr.eval] at hT hC hCm
    simp only [e2eDeleteE, liftExpr, Expr.eval, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
      e2eGsIdx, e2eGsTL, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Env.get]
    exact ⟨hA, hB, h1, h2, h3, h4, h5, le_trans hT.2.1 h6, hT.2.2, le_trans hC.2.1 h8, hC.2.2,
      le_trans hCm.2.1 h10, hCm.2.2, h12, h13, h14, h15, h16, h17⟩

/-- Bound for a one-entry update of a `Bool`-selected table pair. -/
theorem e0_tblUpd_le {c b : Prop} [Decidable c] [Decidable b] {f g : ℕ → ℕ} {M a v j : ℕ}
    (hf : ∀ i, f i ≤ M) (hg : ∀ i, g i ≤ M) (hv : v ≤ M) :
    (if j = a then (if b then v else (if c then f else g) a) else (if c then f else g) j) ≤ M := by
  split_ifs <;> first | exact hv | exact hf _ | exact hg _

/-- Fits + `E0GsFit` preservation for the lifted `e2eAcceptE` (delete, then set the party's
state, epoch, and `maxAcc` entry from the accepted position). -/
theorem fw_e2eAcceptE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} (q : ℕ) (hq : q < 2 ^ 64)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool) (st' : Expr EOps Γ CryptoVerification.E2E.Costed.GhostStT)
    (pos : Expr EOps Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (hst : exprFitsW w (aEnc ℓ Pt) (LE st') ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ)
    {e e' N : ℕ} (hee : e ≤ e') (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ))
    (hstv : GhostSnapTightW ℓ Pt e' ((LE st').eval ρ))
    (hpe : ((LE pos).eval ρ).2.1 ≤ N) (hpi : ((LE pos).eval ρ).2.2 ≤ N + 2 ^ 32) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eAcceptE q s p st' pos)) ρ ∧
      E0GsFit ℓ Pt e' N ((LE (e2eAcceptE q s p st' pos)).eval ρ) := by
  have hw := ctx.hw64
  obtain ⟨hdF, hdG⟩ := fw_e2eDeleteE ctx q hq s pos ρ hs hpos hg
  refine ⟨?_, ?_⟩
  · exact And.intro (And.intro hdF (And.intro hp (And.intro hst hpos)))
      (exprFitsW_of_trivFits hw _ _ (exprTrivFits_liftExpr _ rfl) _)
  · unfold e2eAcceptE
    simp only [liftExpr, Expr.eval]
    generalize (LE (e2eDeleteE q s pos)).eval ρ = D at hdG ⊢
    generalize (LE st').eval ρ = sv at hstv ⊢
    generalize (LE pos).eval ρ = ps at hpe hpi ⊢
    generalize hpv : (LE p).eval ρ = pv
    simp only [_root_.CryptoGames.SM.pSet, _root_.CryptoGames.SM.pGet,
      _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.maxAccSet,
      _root_.CryptoGames.SM.maxAccGet, _root_.CryptoGames.SM.posEpoch,
      _root_.CryptoGames.SM.posIdx, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
      e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Env.get,
      liftExpr, Expr.eval]
    obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      hdG
    have hA' := hA.mono hee
    have hB' := hB.mono hee
    cases pv
    case true =>
      simp only [env_get_zero, ite_true]
      have h13' := h13 ps.2.1
      refine ⟨hA', hstv, h1, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, h14, h15, h16,
        h17⟩
      · (try dsimp only); split <;> omega
      · intro j
        exact e0_tblUpd_le h13 h12 hpi
    case false =>
      simp only [env_get_zero, Bool.false_eq_true, ite_false]
      have h12' := h12 ps.2.1
      refine ⟨hstv, hB', ?_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14, h15, h16,
        h17⟩
      · (try dsimp only); split <;> omega
      · intro j
        exact e0_tblUpd_le h13 h12 hpi

/-- Fits for the lifted `e2eChallContainsE` (an op-free `anyB` over the challenge list). -/
theorem fw_e2eChallContainsE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} (q : ℕ) (hq : q < 2 ^ 64)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (pos : Expr EOps Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eChallContainsE q s pos)) ρ := by
  have hw := ctx.hw64
  have hbody : exprTrivFits (LE (Expr.anyB (O := EOps) (Γ := .prod (e2eGsTy ℓ) posTy :: Γ) q
      (e2eGsChall (.fst .v0)) (posEq .v0 (.snd .v1)))) = true :=
    exprTrivFits_liftExpr _ (by
      simp only [exprTrivFits, e2eGsChall, posEq, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hq, by and_intros <;> rfl⟩)
  exact And.intro (And.intro hs hpos) (exprFitsW_of_trivFits hw _ _ hbody _)

end GsOps

end Computational.Proofs.WordRAM.Session.SpkEpoch0GsBookkeeping
