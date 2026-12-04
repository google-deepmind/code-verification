/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import RAMWordWindow, RAMWidthOK, sessionRAMTimeMax, Fits appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import DFReach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC appears in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Form1.LeafAllWalk
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv
import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import dfChalAnsA_opCap and sessOpAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fig8DFAnsCap and sessQueryMaxF8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij -- proof-setup: allow-public-import fig8SmDFWireBij appears in exported signatures
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend -- proof-setup: allow-public-import dfSendStepHaltedC, dfHaltedT, dfSendArgTH appear in exported signatures

/-!
# [H6] `compQFit` for the DF halted send `tr`/`ch` arm (`dfSendStepHaltedC`)

The only challenger queries in `dfSendStepHaltedC` are the final `.tr`/`.ch` queries; every other
sub-computation is query-free. `compFitsW` (from `dfStepHaltedC_send_sessOK.fits`) is threaded down
the walk, and the `lpubT` shape of the queried public key is the `WireSnapMkPubDFSessOK`
postcondition instantiated at the singleton env predicate.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (RecvResult boolEq isSomeE orE otherE pGet senderOfE sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp B BV256 BV512
  Comp Env Expr GhostStT Iface Ops PK PlainT PtT SMTag Sig Ty U32 U64 Var atomicCurveCheckOps
  atomicPureOps atomicSessionOps atomicSig bits e2eSessionCodec fig8CtT fig8SmIface lctT lpubT
  partyToBool recvResultDec recvResultT smQT smQenc smRT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (b64Take48ToB32E
  findRevHonestIdxE kemCoinsT kemOnDeliverPostAtomicE kemSentEntryT kemTrackDeliverAtomicE
  kemTrackT listNthOptB)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (injOKAtomicE isZeroPtOptAtomicE
  lctSaltEqOfLctAtomicE parseOutT parseRecvAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (extractHaltedRecvOptE
  isHaltedSendOrChallE simFig8HaltedRawStepC simHaltedStepDispatchC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT
  sentEntryT simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (anyChainKeyNoneE eLet eMapOpt
  findChainIdxE mEpoch mInTransitE mInWinE mSafeInjE mWin sOpPure sOpSpqr scBase scKept scMk
  scSent scSetBase scSnaps ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssSetAmb ssStopped
  ssUnackA)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C fwdHookInpT
  honestLookupE mkCAtomicE noneOutE recvHookInpT recvHookOfBranchesC recvNewEvictedE
  recvNewInpT recvNewOfFwdC recvNewRangeBadE recvNewSCAmbE recvNewSaltEqE recvOutT recvRefuseE
  recvSameInpT rejOutE wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (recvSameBranchAtomicC
  semFwdHookAtomicC)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8TightChalWeight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length valFitsW_bv256
  valFitsW_bytes_of_le valFitsW_u32 valFitsW_u64)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerSessTS)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  f8CryptoQuerySuite_opCap parseRecvAtomicC_pw_sessOK pq_len_le_3600000_of_sat_pqShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap outerSessXS primAnsShp
  simBaseShp simFullShp simMirShp skCap smRTFitsTS_none spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (isFixedShpTy kemTrackReachShp
  liftSessReE_caseOpt_sessOK liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK
  liftSessReE_pair_sessOK liftSessReE_snd_sessOK liftSessReE_some_sessOK smRTFitsTS_of_arms_lt1M)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_renameM liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8QuerySuite F8Reach f8ReachShp f8ReachShp_mono f8SessQueryCodeAll_opCap_suite liftSessReE_grpOp_f8_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (bytesEq_honest_ioFits
  bytesEq_honest_work_le encode_opt_recvResult_len_le findChainIdxE_sessOK fits_of_le_outerSessXS
  fits_outerSessXS honestFindE_sessOK knownSeedBudget lctSaltEqOfLctAtomicE_sessOK
  len_le_of_sat_bytes32 liftSessReC_caseOpt_sessOK liftSessReC_ite_sessOK liftSessReE_and_sessOK
  liftSessReE_anyB_sessOK liftSessReE_caseSum_sessOK liftSessReE_inl_sessOK liftSessReE_not_sessOK
  liftSessReE_orE_sessOK liftSessReE_pureOp_sessOK listCap_mono mInTransitE_sessOK mSafeInjE_sessOK
  mkCE_pred_sessOK natCap_mono noGrowE noGrow_sessOK noOpE qFree_of_noOpE
  recvSameBranchAtomicC_sessOK sat_bv256 sat_bytes32_of_len_le sat_optPt sat_plain sat_pt768
  sat_simFullShpAmb_of_simFullShp sat_simFullShp_succ_of_simFullShpAmb sat_u32 sat_u64
  semFwdHookAtomicC_sessOK simBaseShpAmb simFullShpAmb wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap
  sessOpAnsCap)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_inj)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fig8ChalAnsA_opCap dfChalAnsA_opCap
  sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedStepSendC
  stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT dfStepHaltedC
  dfRecvArgTH dfSendArgTH dfSendStepHaltedC)
open _root_.MainSecurity (RAMWordWindow)
open _root_.CryptoVerification.E2E.RAM (Fig8DFG)
open _root_.ReductionDsl (fig8SmIfaceDF)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeF8)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (liftCoinToFig8C)
open Computational.Proofs.WordRAM.Compile.CanonQueries (compQFit_of_queriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (compOps_true)
open Computational.Proofs.WordRAM.Form1.LeafAllWalk (compQFit_mono)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp withAtomicSmp
  withBaseSmp ptStbl)
open _root_.ReductionDsl (coinOnlyIface)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono)

open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalSer fig8SmChalSer_bits_inr
  fig8SmChalPrefix fig8SmDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (layEnc_len_le_tyDomBits)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8ToQ)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (simSendQueryC)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC_bind
  liftSessReE_of_qFree liftSessReC_caseOpt_qFree liftSessReC_query_qFree)

open Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift (compQFit_liftSessReC_of_queriesIn
  qfitW_bind qfitW_caseOpt qfitW_ite queriesIn_liftCompEmpty)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfSendCorrStateT)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmDFChalSer fig8SmDFChalSer_bits_inr
  fig8SmDFChalPrefix fig8SmDFDom_tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8DFToQ)
open _root_.CryptoVerification.E2E.RAM (Fig8DFG)
open _root_.ReductionDsl (fig8SmIfaceDF SMTagDF)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)

/-- Wire-length bound for a `fig8SmIfaceDF` challenger query: `encode (fig8DFToQ g₀ x)` is at most
`24 + tyDomBits` of any shape `x` satisfies. -/
private theorem fig8DFToQ_encode_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (g₀ : SMTagDF) (sh : Shp ((fig8SmIfaceDF ℓ Pt).dom g₀))
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (hx : Sat (aEnc ℓ Pt) _ sh x) :
    (BitCodec.encode (fig8DFToQ ℓ Pt g₀ x)).length ≤ 24 + tyDomBits _ sh := by
  have hlay := layEnc_len_le_tyDomBits ((fig8SmIfaceDF ℓ Pt).dom g₀)
    (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀)) sh x hx
  have hb := fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x
  have hl : ((fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x).length ≤
      24 + (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).dom g₀)
          (tyFlat_noTbl _ (fig8SmDFDom_tyFlat g₀))) x).length := by
    rw [fig8SmDFChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
    have htag : ([true] ++ fig8SmDFChalPrefix g₀).length ≤ 24 := by
      cases g₀ <;> decide
    exact Nat.add_le_add_right htag _
  have hsum : (BitCodec.encode (.inr (fig8DFToQ ℓ Pt g₀ x) :
      (_root_.SessionPrim.sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length =
      (BitCodec.encode (fig8DFToQ ℓ Pt g₀ x)).length + 1 := rfl
  rw [hb, hsum] at hl
  omega


open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (spqrSendAtomicC wk1Comp
  emptyE2EIface liftCompEmpty)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC_ite_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (dfCryptoQuerySuite_opCap
  wireSnapMkPubAtomicC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (dfSessQueryCodeAll_tight_XQ_le_of_sat)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite sessOpAnsCapLocal
  sessOpOfBaseTagLocal optBytesLitE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend (WireSnapMkPubDFSessOK
  dfStepHaltedC_send_sessOK bytes_len_le_of_sat)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfSessQueryCodeAll_opCap
  sessAnsPred_opCap sessOpAnsCap_le_primCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCodeAll_tight)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (serializedPartyAddresses_len_le_36)
open CryptoVerification.E2E (paramsV1)
open SessionPrim (SessOp)

/-! ## Local copy of the (private) `DFQuerySuite` inhabitation from `OuterDFSimDFSOK` -/

private theorem sessOpAnsCapLocal_eq' (ℓ : ℕ) (o : SessOp) : sessOpAnsCapLocal ℓ o = sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o <;> rfl
  all_goals rfl

private theorem sessOpOfBaseTagLocal_eq' {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    sessOpOfBaseTagLocal g = sessOpOfBaseTag g := by
  rcases g with ⟨(((_ | (⟨⟩ | _)) | _) | (⟨⟩ | _)) | _, h⟩ | (⟨s, h⟩ | _)
  · exact nomatch h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · rfl
  · rfl

private theorem dfQuerySuite_opCap' {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ) :
    DFQuerySuite (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 capTag
      (dfChalAnsA_opCap (ℓ := ℓ) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_at g _ _ hy := by
    rcases g with g₁ | (_ | _)
    · dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap] at hy
      cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
      | none =>
          rw [h] at hy
          exact le_trans hy (Nat.zero_le _)
      | some o =>
          rw [h] at hy
          exact le_trans hy (sessOpAnsCap_le_primCap ℓ o)
    · exact le_trans hy (sessOpAnsCap_le_primCap ℓ .samplePt)
    · exact hy
  xq_le g sh x hx := by
    have hcapEq : (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) =
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0) := by
      rw [sessOpOfBaseTagLocal_eq' g]
      cases sessOpOfBaseTag g with
      | none => rfl
      | some o => exact (sessOpAnsCapLocal_eq' ℓ o).symm
    have hxqEq : (dfSessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag
          fig8CapNat).XQ g x =
        (dfSessQueryCodeAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          capTag fig8CapNat).XQ g x := by
      change (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight w hw0 capTag fig8CapNat)).XQ g x =
        (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift.dfChalQC_tight w hw0
            capTag fig8CapNat)).XQ g x
      rw [hcapEq]
      rfl
    rw [hxqEq]
    exact dfSessQueryCodeAll_tight_XQ_le_of_sat hw0 hw192 capTag g sh x hx

/-! ## Generic `compQFit` walk steps (threading `compFitsW`) -/


private theorem queriesIn_mkPubAtomicDF {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T) (U : I'.Tag → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32)))))) :
    QueriesIn U
      (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC I' inpE) := by
  refine ⟨trivial, ⟨⟨trivial, ?_⟩, trivial⟩⟩
  dsimp only [wk1Comp]
  rw [renComp_eq_renameM]
  exact (queriesIn_renameM _ _).mpr (queriesIn_liftCompEmpty _ _)

/-- Closes `QueriesIn (fun _ => False) c` side goals for query-free `c`. -/
local macro "noq_tac" : tactic =>
  `(tactic| first | trivial | ((dsimp only [QueriesIn]) <;> trivial))


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] [SampleableType Pt] in
private theorem queriesIn_stepKemFailSendPolyC {q : ℕ}
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {ι : Type} {T : OracleSpec ι} {I' : Iface (sSig) T} (U : I'.Tag → Prop)
 {Γ : List (Ty (sSig))}
 (trE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (kemTrackT ℓ Pt))
 (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
 (rqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV512) :
    QueriesIn U
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.stepKemFailSendPolyC
        q (I := I') trE qBE rqE) := by
  noq_tac

/-! ## The `.tr` / `.ch` query leaf (generic budget `N`) -/

private theorem dfQ_tr_le {N : ℕ}
 (hN : 16 * ℓ + 3750 ≤ N)
 (x : ((fig8SmIfaceDF ℓ Pt).dom SMTagDF.tr).denote)
 (hpub : SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) x.2.1.1) :
    (BitCodec.encode (fig8DFToQ ℓ Pt .tr x)).length ≤ N := by
  rcases x with ⟨qb, ⟨pub, m0⟩, rc⟩
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  let shTr : Shp ((fig8SmIfaceDF ℓ Pt).dom .tr) := ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)))
  have hsat : SatE ((fig8SmIfaceDF ℓ Pt).dom .tr) shTr (qb, ((pub, m0), rc)) := by
    refine ⟨trivial, ⟨hpub, sat_plain m0⟩, ?_⟩
    rcases rc with _ | r
    · trivial
    · exact sat_bv256 r
  have htb : tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .tr) shTr =
      1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256)) := rfl
  have hl := fig8DFToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) .tr shTr _ hsat
  rw [htb] at hl
  omega

private theorem dfQ_ch_le {N : ℕ}
 (hN : 16 * ℓ + 3750 ≤ N)
 (x : ((fig8SmIfaceDF ℓ Pt).dom SMTagDF.ch).denote)
 (hpub0 : SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) x.2.1.1)
 (hpub1 : SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) x.2.2.1.1) :
    (BitCodec.encode (fig8DFToQ ℓ Pt .ch x)).length ≤ N := by
  rcases x with ⟨qb, ⟨pub0, m0⟩, ⟨pub1, m1⟩, rc⟩
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  let shCh : Shp ((fig8SmIfaceDF ℓ Pt).dom .ch) :=
    ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))))
  have hsat : SatE ((fig8SmIfaceDF ℓ Pt).dom .ch) shCh (qb, ((pub0, m0), ((pub1, m1), rc))) := by
    refine ⟨trivial, ⟨hpub0, sat_plain m0⟩, ⟨hpub1, sat_plain m1⟩, ?_⟩
    rcases rc with _ | r
    · trivial
    · exact sat_bv256 r
  have htb : tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .ch) shCh = 1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) +
        (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256))) := rfl
  have hl := fig8DFToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) .ch shCh _ hsat
  rw [htb] at hl
  omega

/-! ## `mkPub` bind step -/

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ}

local notation "WD16" => spqrSiteD1600 (w := w)

/-- `compQFit` step for `.bind (mkPubAtomicC inpE) k`: `mkPubAtomicC` is query-free, and its
`WireSnapMkPubDFSessOK` postcondition (at the singleton env predicate) is handed to `k`. -/
private theorem qfit_mkPubDF_bind {N : ℕ} {Pt : Type} [BitCodec Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w hw0 A qc)
 {Γ' : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
 (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ'
 (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))))
 (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
 (.opt (.prod (B 32) lpubT) :: Γ') t)
 (ρ' : Env Γ') (hE : EnvFitsW w (aEnc ℓ Pt) ρ')
 (hF : compFitsW w (aEnc ℓ Pt) A (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
 (.bind (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC
 (fig8SmIfaceDF ℓ Pt) inpE) k)) ρ')
 {Be : ℕ}
 (hin : SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ')
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 inpE)
 (fun _ p => p.1.length ≤ 3000000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be)
 (hk : ∀ y, (∀ out, y = some out → Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
 Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2) →
 ValFitsW w (aEnc ℓ Pt) (.opt (.prod (B 32) lpubT)) y →
 compFitsW w (aEnc ℓ Pt) A
 (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 k) (.cons y ρ') →
 compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
 (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) N)
 (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 k) (.cons y ρ')) :
    compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) N)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (.bind (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC
          (fig8SmIfaceDF ℓ Pt) inpE) k)) ρ' := by
  rw [liftSessReC_bind] at hF ⊢
  refine qfitW_bind hF
    (compQFit_liftSessReC_of_queriesIn C K Dh encPt encT decT lam hw0 (fig8SmDFWireBij ℓ Pt) N A
      (fun _ => False) (fun _ h => h.elim) _ (queriesIn_mkPubAtomicDF _ _ _) ρ')
    (fun y hy hvy hF' => hk y ?_ hvy hF')
  exact (hMkPub (P := fun ρ'' => ρ'' = ρ') inpE hin).post ρ' rfl hE y hy

/-! ## `mkPub` input precondition & walk (generic budget `N`) -/

private theorem mkPubDF_inp_sessOK {q k : ℕ} {Pt : Type} [BitCodec Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 {Γ₀ : List (Ty (atomicSig ℓ Pt))}
 (st : (dfHaltedT ℓ Pt).denote) (hR : DFReach ℓ q k st)
 (qB : Bool) (m0 : Plain ℓ) (chal : Option (Plain ℓ)) (rOpt : Option (BitVec 512))
 (ρ_in : Env Γ₀)
 (mep : (simMirT ℓ Pt).denote) (r : BitVec 512)
 (kout : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote)
 (rc : Option (BitVec 256)) (pn : BitVec 32) :
    let Γ₅ : List (Ty (atomicSig ℓ Pt)) :=
      U32 (ℓ := ℓ) (Pt := Pt) :: .opt (BV256 (ℓ := ℓ) (Pt := Pt)) ::
      .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt) :: BV512 (ℓ := ℓ) (Pt := Pt) :: simMirT ℓ Pt ::
      Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendHaltedInpT ℓ Pt ::
      Γ₀
    let ρ₅ : Env Γ₅ :=
      Env.cons (t := U32 (ℓ := ℓ) (Pt := Pt)) pn
        (Env.cons (t := .opt (BV256 (ℓ := ℓ) (Pt := Pt))) rc
          (Env.cons (t := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) kout
            (Env.cons (t := BV512 (ℓ := ℓ) (Pt := Pt)) r (Env.cons (t := simMirT ℓ Pt) mep (Env.cons
                  (t := Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendHaltedInpT ℓ Pt)
                  (st, (qB, (m0, (chal, rOpt)))) ρ_in)))))
    let inp5 : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ₅
      (Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendHaltedInpT ℓ Pt) :=
      .var (.succ (.succ (.succ (.succ (.succ .zero)))))
    let base5 := scBase (.fst (.fst (.fst inp5)))
    let q5 := Expr.fst (.snd inp5)
    let addr5 :=
      Expr.ite (.and (.not q5) (ssUnackA base5))
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE (paramsV1 C K idA idB).addrAB)
        .none
    SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (.pair (pGet (ssPq base5) q5) (.pair .v3 (.pair .v0 addr5))))
      (fun _ p => p.1.length ≤ 3000000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64)
      (0 + (0 + (0 + (0 + 2 ^ 20)))) := by
  intro Γ₅ ρ₅ inp5 base5 q5 addr5
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
    dsimp only [outerPrimCap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
  have hPq : SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (pGet (ssPq base5) q5))
      (fun _ pq => pq.length ≤ 3000000) 0 :=
    AutoSessOuterdfSimPolyBase.sessOK_liftSessReE_noOpArithCons A _ (pGet (ssPq base5) q5) h10
      (by trivial) fun _ h _ => by
        subst h
        cases qB
        · exact (bytes_len_le_of_sat (m := 32) hR.1.1.1.1.2.1.1).trans
            ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num))
        · exact (bytes_len_le_of_sat (m := 32) hR.1.1.1.1.2.1.2).trans
            ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num))
  have hRq : SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 .v3)
      (fun _ _ => True) 0 :=
    AutoSessOuterdfSimPolyBase.sessOK_liftSessReE_noOpArithCons A _ .v3 h10 trivial fun _ _ _ => trivial
  have hPn : SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 .v0)
      (fun _ _ => True) 0 :=
    AutoSessOuterdfSimPolyBase.sessOK_liftSessReE_noOpArithCons A _ .v0 h10 trivial fun _ _ _ => trivial
  have hOptLit : SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE (paramsV1 C K idA idB).addrAB))
      (fun _ y => ∀ addr, y = some addr → addr.length ≤ 64) (2 ^ 20) := by
    rw [liftSessReE_of_qFree]
    · have hBaseLit := optBytesLitE_sessOK hw64 hw192 hPt A qc (Γ := Γ₅)
        (paramsV1 C K idA idB).addrAB
        (fun v hv => (serializedPartyAddresses_len_le_36 .A .B v hv).trans (by decide))
      exact SessOK.ret A _ (fun ρ' _ hρ' => hBaseLit.fits ρ' trivial hρ')
        (fun _ _ _ addr haddr => by
          rw [Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE_eval] at haddr
          exact (serializedPartyAddresses_len_le_36 .A .B addr haddr).trans (by decide))
        (fun ρ' _ hρ' => hBaseLit.dyn ρ' trivial hρ')
    · cases (paramsV1 C K idA idB).addrAB <;> rfl
  have hCond : SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.and (.not q5) (ssUnackA base5)))
      (fun _ _ => True) 0 :=
    AutoSessOuterdfSimPolyBase.sessOK_liftSessReE_noOpArithCons A _
      (.and (.not q5) (ssUnackA base5)) h10 (by trivial) fun _ _ _ => trivial
  have hNone : SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (.none : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ₅ (.opt (B 32))))
      (fun _ (y : Option Bytes) => ∀ addr, y = some addr → addr.length ≤ 64) (2 ^ 20) :=
    AutoSessOuterdfSimPolyBase.sessOK_liftSessReE_noOpArithCons A _
      (.none : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ₅ (.opt (B 32)))
      h10 trivial fun _ _ _ _ h => nomatch h
  have hAddr : SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ'' => ρ'' = ρ₅)
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 addr5)
      (fun _ y => ∀ addr, y = some addr → addr.length ≤ 64) (0 + 2 ^ 20) :=
    liftSessReE_ite_sessOK hCond hOptLit hNone
  exact (liftSessReE_pair_sessOK hPq (liftSessReE_pair_sessOK hRq (liftSessReE_pair_sessOK hPn hAddr))).conseq
    (Q' := fun _ (p : Bytes × BitVec 512 × BitVec 32 × Option Bytes) =>
      p.1.length ≤ 3000000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64)
    (fun _ hp' => hp') (fun _ _ _ ⟨h1, _, _, h4⟩ => ⟨h1, h4⟩) le_rfl

private theorem dfSendStepHaltedC_walk_qfit {qep q k N : ℕ} {Pt : Type} [BitCodec Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hN : 16 * ℓ + 3750 ≤ N)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w hw0 A qc)
 (ρ : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
 (hR : DFReach ℓ q k (envHd (envTl ρ)))
 (hE : EnvFitsW w (aEnc ℓ Pt) ρ)
 (hF : compFitsW w (aEnc ℓ Pt) A (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
 (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
 (.fst (.snd (.snd (.var .zero))))
 (.snd (.snd (.snd (.var .zero)))))) ρ) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) N)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
          (.fst (.snd (.snd (.var .zero))))
          (.snd (.snd (.snd (.var .zero)))))) ρ := by
  let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) N
  have noQ : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ' t),
      QueriesIn (fun _ => False) c → ∀ ρ' : Env Γ',
      compQFit A Qd (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ' :=
    fun c hc ρ' => compQFit_liftSessReC_of_queriesIn C K Dh encPt encT decT lam hw0
      (fig8SmDFWireBij ℓ Pt) N A (fun _ => False) (fun _ h => h.elim) c hc ρ'
  rcases ρ with _ | ⟨arg, _ | ⟨st, _ | ⟨qv, ρ0⟩⟩⟩
  rcases arg with ⟨qB, m0, chal, rOpt⟩
  change DFReach ℓ q k st at hR
  have hret : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t),
      qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) e = true →
      liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.ret e) = .ret e :=
    fun e he => liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e he
  dsimp only [dfSendStepHaltedC] at hF ⊢
  rw [liftSessReC_bind, hret _ rfl] at hF ⊢
  refine qfitW_bind hF trivial ?_
  intro x hx hvx hF1
  have hxe : x = (st, (qB, (m0, (chal, rOpt)))) := mem_gsupp_pure hx
  subst hxe
  -- early guard
  rw [liftSessReC_ite_qFree] at hF1 ⊢ <;> try rfl
  refine qfitW_ite hF1 (fun _ _ => noQ _ (by noq_tac) _) (fun _ hF2 => ?_)
  -- epoch management
  rw [liftSessReC_caseOpt_qFree] at hF2 ⊢ <;> try rfl
  refine qfitW_caseOpt ⟨hvx, hE⟩ hF2 (fun _ _ => noQ _ (by noq_tac) _) (fun mep _ hvm hF3 => ?_)
  -- unsafe-challenge guard
  rw [liftSessReC_ite_qFree] at hF3 ⊢ <;> try rfl
  refine qfitW_ite hF3 (fun _ _ => noQ _ (by noq_tac) _) (fun _ hF4 => ?_)
  -- rq draw
  rw [liftSessReC_bind] at hF4 ⊢
  refine qfitW_bind hF4 (noQ _ (by noq_tac) _) (fun r _ hvr hF5 => ?_)
  -- KEM-fail sub-arm
  rw [liftSessReC_bind] at hF5 ⊢
  refine qfitW_bind hF5 (noQ _ (queriesIn_stepKemFailSendPolyC _ _ _ _) _) (fun kout _ hvk hF6 => ?_)
  -- tracked-candidate guard
  rw [liftSessReC_ite_qFree] at hF6 ⊢ <;> try rfl
  refine qfitW_ite hF6 (fun _ _ => noQ _ (by noq_tac) _) (fun _ hF7 => ?_)
  -- rc draw
  rw [liftSessReC_bind] at hF7 ⊢
  refine qfitW_bind hF7 (noQ _ (by noq_tac) _) (fun rc _ hvrc hF8 => ?_)
  -- pn
  rw [liftSessReC_bind] at hF8 ⊢
  refine qfitW_bind hF8 (noQ _ (by noq_tac) _) (fun pn _ hvpn hF9 => ?_)
  -- mkPub
  let ρ_in : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] :=
    .cons (qB, m0, chal, rOpt) (.cons st (.cons qv ρ0))
  let ρ₅ :=
    Env.cons (t := U32 (ℓ := ℓ) (Pt := Pt)) pn
      (Env.cons (t := .opt (BV256 (ℓ := ℓ) (Pt := Pt))) rc
        (Env.cons (t := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)) kout (Env.cons (t := BV512 (ℓ := ℓ) (Pt := Pt)) r
            (Env.cons (t := simMirT ℓ Pt) mep (Env.cons
                (t := Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase.dfSendHaltedInpT ℓ Pt)
                (st, (qB, (m0, (chal, rOpt)))) ρ_in)))))
  have hE9 : EnvFitsW w (aEnc ℓ Pt) ρ₅ := ⟨hvpn, hvrc, hvk, hvr, hvm, hvx, hE⟩
  refine qfit_mkPubDF_bind (Be := 0 + (0 + (0 + (0 + 2 ^ 20))))
    hw0 C K Dh encPt encT decT lam A qc hMkPub _ _ ρ₅ hE9 hF9
    (mkPubDF_inp_sessOK hw0 hw64 hw192 hPt hℓ C K idA idB Dh encPt encT decT lam A qc
      st hR qB m0 chal rOpt ρ_in mep r kout rc pn)
    (fun y hpost hvy hF10 => ?_)
  -- pub some/none
  rw [liftSessReC_caseOpt_qFree] at hF10 ⊢ <;> try rfl
  refine qfitW_caseOpt ⟨hvy, hE9⟩ hF10 (fun _ _ => noQ _ (by noq_tac) _) (fun out hout _ _ => ?_)
  have hpub := (hpost out hout).2
  -- the `.tr` / `.ch` query node, then the query-free continuation
  rw [liftSessReC_bind]
  rw [liftSessReC_caseOpt_qFree] <;> try rfl
  rw [liftSessReC_query_qFree] <;> try rfl
  rw [liftSessReC_query_qFree] <;> try rfl
  refine ⟨?_, fun _ _ => noQ _ (by noq_tac) _⟩
  rcases chal with _ | m1
  · dsimp only [Qd, compQFit, sessChalQDom, Expr.eval, Expr.v0, Expr.v3, Env.get]
    exact dfQ_tr_le hN (qB, (out.2, m0), rc) hpub
  · dsimp only [Qd, compQFit, sessChalQDom, Expr.eval, Expr.v0, Expr.v1, Env.get]
    exact dfQ_ch_le hN (qB, (out.2, m0), (out.2, m1), rc) hpub hpub

/-- **[H6] DF send `tr`/`ch` arm, generic query budget `N ≥ 16ℓ + 3750`.** -/
theorem dfStepHaltedC_send_qfitN {n qep q k N : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
 (hN : 16 * ℓ + 3750 ≤ N)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 {P : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
 (hP : ∀ ρ, P ρ → DFReach ℓ q k (envHd (envTl ρ))) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    let A : AnsPred J := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
      fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) N
    ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      compQFit (I := J) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
          (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
            (.fst (.snd (.snd (.var .zero))))
            (.snd (.snd (.snd (.var .zero)))))) ρ := by
  intro hw0 J A _Qd ρ hp hE
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let qc := dfSessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    (fig8DFAnsCap ℓ q n) fig8CapNat
  have hSuite := dfQuerySuite_opCap' (ℓ := ℓ) C K Dh encPt encT decT lam hw0 hw192 (fig8DFAnsCap ℓ q n)
  have hCrypto := dfCryptoQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 (fig8DFAnsCap ℓ q n)
  have hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w hw0 A qc := by
    intro Γ P' inpE Be hinp
    exact (wireSnapMkPubAtomicC_sessOK hw64 hw192 hPt hℓ A qc hCrypto inpE
      (hinp.conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1.trans (by norm_num), h.2⟩) le_rfl)).conseq
      (fun _ h => h)
      (fun _ _ _ hy out hout => ⟨(hy out hout).2.1, (hy out hout).2.2.2.2⟩)
      (by
        have hc1 : (2 ^ 20 : ℕ) = 1048576 := by norm_num
        have hc2 : (2 ^ 39 : ℕ) = 549755813888 := by norm_num
        have hc3 : (2 ^ 40 : ℕ) = 1099511627776 := by norm_num
        linarith)
  have hcapTag : ∀ g₀, Fits w (fig8DFAnsCap ℓ q n g₀) := fits_fig8DFAnsCap hWin hℓ hq32 hW
  have hqep0 : Fits w qep := fits_mono (Nat.le_succ qep) hqep
  let inp₀ : (SessG ℓ).Domain := Sum.inl (Sum.inl (Sum.inr (Party.A, ([] : Bytes))))
  have hSOK := dfStepHaltedC_send_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq hqep0 idA idB
    (fig8DFAnsCap ℓ q n) hcapTag ⟨le_rfl, le_rfl⟩ A qc hSuite hMkPub inp₀
  have hR := hP ρ hp
  exact dfSendStepHaltedC_walk_qfit hw0 hw64 hw192 hPt hℓ hN C K idA idB Dh encPt encT decT lam
    A qc hMkPub ρ hR hE (hSOK.fits ρ hR hE)

/-- **[H6] DF send `tr`/`ch` arm** (frozen signature; budget `sessQueryMaxF8 ℓ n`). -/
theorem dfStepHaltedC_send_qfit {n qep q k : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 {P : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
 (hP : ∀ ρ, P ρ → DFReach ℓ q k (envHd (envTl ρ))) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    let A : AnsPred J := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
      fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
    ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      compQFit (I := J) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
          (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
            (.fst (.snd (.snd (.var .zero))))
            (.snd (.snd (.snd (.var .zero)))))) ρ :=
  dfStepHaltedC_send_qfitN hWin hPt hℓ hq32 hk0 hkq hW hqep
    (by dsimp only [sessQueryMaxF8]; omega) C K idA idB Dh encPt encT decT lam hP


end AutoVars

open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.E2E (fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
  spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (sessionWireMin)
open CryptoVerification.SignalSession (realPEParams)
open _root_.MainSecurity (ramQueryIOK ramTime ramTime0 ramTimeK)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (x25519Pt_fixed_width_le_512)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (valFitsW_plain)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (regimeB_ramWidthOK_w192_n2pow130)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (dfReach_valFitsW)

end Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted
