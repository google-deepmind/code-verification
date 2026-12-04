/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted -- proof-setup: allow-public-import simFig8HaltedRawStepC, simHaltedStepDispatchC, recvHookOfBranchesC, recvNewOfFwdC, kemOnDeliverPostAtomicE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess, smRTFitsTS, outerSessTS appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK -- proof-setup: allow-public-import CryptoQuerySuite appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase -- proof-setup: allow-public-import spqrSiteD1600, outerSessXS, RawSnapsWF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import kemTrackReachShp, smRTFitsTS_of_arms_lt1M appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC, liftSessReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase -- proof-setup: allow-public-import F8QuerySuite, F8Reach appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame -- proof-setup: allow-public-import knownSeedBudget, semFwdHookAtomicC_sessOK, recvSameBranchAtomicC_sessOK appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Form1.LeafAllWalk
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeF8 appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Session.FsSim2Ops

/-!
# [H6] `compQFit` for the F8 send `tr`/`ch` arm of `simFig8HaltedStepSendC`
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

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQFitF8Send
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitLift (compQFit_liftSessReC_of_queriesIn
  liftSessReC_qfit_of_queriesIn_false qfitW_bind qfitW_caseOpt qfitW_ite queriesIn_dropSamplePtC_qfit queriesIn_liftCompEmpty)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fig8SmChalPrefix fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDom_tyFlat prefixedFlatSer_bits regQ_ge13 tyFlat_noTbl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij fig8ToQ)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (layEnc_len_le_tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC_caseOpt_qFree
  liftSessReC_query_qFree)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (simSendQueryC unpackSendQE)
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
  recvSameBranchAtomicC_sessOK sat_bv256 sat_bytes32_of_len_le sat_optPt sat_pt768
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
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT dfStepHaltedC)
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


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
/-- A `liftCoinToFig8C` computation issues no `fig8SmIface` query. -/
private theorem queriesIn_liftCoinToFig8C
 {O' : Ops (sSig)} (U : (fig8SmIface ℓ Pt).Tag → Prop) :
    ∀ {Γ : List (Ty (sSig))} {τ : Ty (sSig)}
      (c : Comp O' (coinOnlyIface ℓ Pt) Γ τ), QueriesIn U (liftCoinToFig8C c) := by
  intro Γ τ c
  induction c with
  | query g _ => exact nomatch g
  | ret _ | sample _ _ => trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1, ih2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => exact ih

omit [DecidableEq Pt] in
private theorem fig8ToQ_encode_len_le
 (g₀ : SMTag) (sh : Shp ((fig8SmIface ℓ Pt).dom g₀))
 (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (hx : SatE _ sh x) :
    (BitCodec.encode (fig8ToQ ℓ Pt g₀ x)).length ≤ 24 + tyDomBits _ sh := by
  have hlay := layEnc_len_le_tyDomBits ((fig8SmIface ℓ Pt).dom g₀) (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀)) sh x hx
  have hb := fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 g₀ x
  have hl : ((fig8SmChalSer (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [true] g₀).bits x).length ≤
      24 + (layEnc (sEnc) (sLayPt ℓ Pt ((fig8SmIface ℓ Pt).dom g₀)
          (tyFlat_noTbl _ (fig8SmDom_tyFlat g₀))) x).length := by
    rw [fig8SmChalSer, prefixedFlatSer_bits, ← sLayPt_layEnc, List.length_append]
    have htag : ([true] ++ fig8SmChalPrefix g₀).length ≤ 24 := by
      cases g₀ <;> decide
    exact Nat.add_le_add_right htag _
  have hsum : (BitCodec.encode (.inr (fig8ToQ ℓ Pt g₀ x) :
      (_root_.SessionPrim.sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length =
      (BitCodec.encode (fig8ToQ ℓ Pt g₀ x)).length + 1 := rfl
  rw [hb, hsum] at hl
  omega

/-- **`compQFit` for `simSendQueryC`** under the `sessChalQDom` predicate at the Fig. 8 query
budget `sessQueryMaxF8 ℓ n`: both the `.tr` and `.ch` challenger queries fit, by the shape
bounds on `pub`, `m0`, the optional challenge plaintext, and the optional `BitVec 256` coin. -/
private theorem simSendQueryC_qfit [Inhabited Pt]
 (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 {Γ : List (Ty (sSig))}
 (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
 (pubVE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (lpubT (ℓ := ℓ) (Pt := Pt)))
 (m0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PlainT)
 (chalE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt PlainT))
 (rcOptE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt BV256))
 (hqB : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) qBE = true)
 (hqPub : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) pubVE = true)
 (hqM0 : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) m0E = true)
 (hqChal : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) chalE = true)
 (hqRc : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) rcOptE = true)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
 (ρ : Env Γ)
 (hpub : SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) (pubVE.eval ρ))
 (hm0 : SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (m0E.eval ρ))
 (hchal : SatE (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) (chalE.eval ρ)) :
    compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simSendQueryC qBE pubVE m0E chalE rcOptE)) ρ := by
  have _ := hPt
  have _ := hℓ
  have hret : ∀ {Γ' : List (Ty (sSig))} {t : Ty (sSig)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t),
      qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam) e = true →
      liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 (.ret e) = .ret e :=
    fun e he => liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 e he
  unfold simSendQueryC
  rw [liftSessReC_bind, hret _ (by simp only [qFree, hqB, hqPub, hqM0, hqChal, hqRc, Bool.and_self]),
    liftSessReC_caseOpt_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ _ _ rfl,
    liftSessReC_query_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ _ rfl,
    liftSessReC_query_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ _ rfl]
  refine ⟨trivial, fun x hx => ?_⟩
  have hx' := mem_gsupp_pure hx
  subst hx'
  have hmax : ∀ k : ℕ, k ≤ 36 * ℓ + 2 ^ 22 → k ≤ sessQueryMaxF8 ℓ n := by
    intro k hk; dsimp only [sessQueryMaxF8]; omega
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  rcases hc : chalE.eval ρ with _ | m1
  · let shTr : Shp ((fig8SmIface ℓ Pt).dom .tr) :=
      ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)))
    simp only [compQFit, Expr.eval, Expr.v0, Env.get, hc, sessChalQDom]
    have hsat : SatE ((fig8SmIface ℓ Pt).dom .tr) shTr
        (qBE.eval ρ, ((pubVE.eval ρ, m0E.eval ρ), rcOptE.eval ρ)) := by
      refine ⟨trivial, ⟨hpub, hm0⟩, ?_⟩
      rcases rcOptE.eval ρ with _ | r
      · trivial
      · exact sat_bv256 r
    have htb : tyDomBits ((fig8SmIface ℓ Pt).dom .tr) shTr =
        1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256)) := rfl
    have hl := fig8ToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) .tr shTr _ hsat
    rw [htb] at hl
    exact hmax _ (le_trans hl (by omega))
  · let shCh : Shp ((fig8SmIface ℓ Pt).dom .ch) :=
      ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))))
    rw [hc] at hchal
    simp only [compQFit, Expr.eval, Expr.v0, Expr.v1, Env.get, hc, sessChalQDom]
    have hsat : SatE ((fig8SmIface ℓ Pt).dom .ch) shCh
        (qBE.eval ρ, ((pubVE.eval ρ, m0E.eval ρ), ((pubVE.eval ρ, m1), rcOptE.eval ρ))) := by
      refine ⟨trivial, ⟨hpub, hm0⟩, ⟨hpub, hchal⟩, ?_⟩
      rcases rcOptE.eval ρ with _ | r
      · trivial
      · exact sat_bv256 r
    have htb : tyDomBits ((fig8SmIface ℓ Pt).dom .ch) shCh = 1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) +
          (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256))) := rfl
    have hl := fig8ToQ_encode_len_le (ℓ := ℓ) (Pt := Pt) .ch shCh _ hsat
    rw [htb] at hl
    exact hmax _ (le_trans hl (by omega))


omit [SampleableType Pt] in
/-- **[H3] Input decoding for the send arm.** -/
private theorem unpackSendQE_sat [Inhabited Pt]
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
 (ρ : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
 (hq : envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp)
 (x : ((Ty.opt (.prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512)))) : Ty (sSig)).denote))
 (hx : (unpackSendQE (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) .v1).eval ρ = x) :
    ∀ y, x = some y → SatE PlainT (ℓ / 32 + 1, 8 * ℓ) y.2.1 ∧
      SatE (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) y.2.2.1 := by
  have _ := hQ
  have _ := hq
  intro y hy
  subst hx
  cases ρ with
  | cons s ρ1 =>
    cases ρ1 with
    | cons q ρ2 =>
      rcases q with ⟨b, m, r⟩ | ⟨b, m0, m1, r⟩ | q
      · cases hy
        exact ⟨OuterDFSimF8SOKRecvSame.sat_plain m, trivial⟩
      · cases hy
        exact ⟨OuterDFSimF8SOKRecvSame.sat_plain m0, OuterDFSimF8SOKRecvSame.sat_plain m1⟩
      · cases hy



private theorem liftSessReC_qfit_of_noQ {N : ℕ} [Inhabited Pt]
 (hw0 : 0 < w)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (fig8SmIface ℓ Pt)) Γ t)
 (hc : QueriesIn (fun _ => False) c)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
 (ρ : Env Γ) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) N)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 c) ρ :=
  liftSessReC_qfit_of_queriesIn_false (fig8SmWireBij ℓ Pt) A c hc ρ

/-- **[S1, H-A] KEM-fail sub-arm.** `stepKemFailSendFig8C` is `liftCoinToFig8C` of a coin-only
computation, so it issues no `fig8SmIface` challenger query; after `liftSessReC` its only queries
are base/re-sample tags, on which `sessChalQDom` is `True`. Hence compQFit holds for every env,
every answer predicate `A`, and every output bound `N` (no P / hP needed). -/
theorem stepKemFailSendFig8C_qfit {q N : ℕ} [Inhabited Pt]
 (hw0 : 0 < w)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 {Γ : List (Ty (sSig))}
 (trE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (kemTrackT ℓ Pt))
 (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
 (rqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV512)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
 (ρ : Env Γ) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) N)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (stepKemFailSendFig8C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) q trE qBE rqE)) ρ := by
  let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) N
  refine compQFit_mono A (Q := fun g _ => ∀ x, Qd g x) (fun g x h => h x) _ ρ ?_
  refine compQFit_of_queriesIn _ _ ρ ?_
  have hlift := queriesIn_liftC (I := withAtomicSmp (fig8SmIface ℓ Pt))
    (Emb := TEmbed.mid (_root_.SessionPrim.sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
    (tbl := sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
    (stbl := ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
    (U := fun g => ∀ x, Qd g x) (fun _ _ _ => trivial)
    (stepKemFailSendFig8C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) q trE qBE rqE)
    (CompOps.mono (fun _ _ _ _ => trivial) _ (compOps_true _)) (queriesIn_liftCoinToFig8C _ _)
  exact (queriesIn_reSampC _ _ _).mpr (queriesIn_dropSamplePtC_qfit _ _ _ hlift)

end AutoVars

open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (mkPubAtomicC mkPubRawAtomicC
  mkPubInpE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (spqrSendAtomicC wk1Comp
  renComp wk1Ren emptyE2EIface liftCompEmpty)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (comp_renameM_comp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (wireEval_renameM)

open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC_ite_qFree
  liftSessReC_caseOpt_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr (exprNoOpArithCons
  sessOK_liftSessReE_noOpArithCons simFig8HaltedStepSendC_sessOK MkPubF8SessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (mkPubAtomicC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8AnsCap)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedSendHookC
  stepKemFailSendFig8C)


section AutoVars

variable {ℓ : ℕ} {Pt : Type}

local notation "sSig" => atomicSig ℓ Pt

/-- Byte-length bound from a `B m` shape (used for the `mkPub` input precondition). -/
private theorem blen_le_of_sat [BitCodec Pt] {m : ℕ+} {s : ℕ × ℕ}
 {bs : Bytes} (hs : Sat (aEnc ℓ Pt) (B m) s bs) :
    bs.length ≤ (s.2 - 1) / 9 := by
  dsimp only [B, Sat] at hs
  have h := hs.2
  rw [aEnc_bytes_length] at h
  omega

/-- `mkPubAtomicC` issues no query of the target interface. -/
private theorem queriesIn_mkPubAtomicC [DecidableEq Pt] [Zero Pt]
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {ι : Type} {T : OracleSpec ι} (I' : Iface (sSig) T) (U : I'.Tag → Prop)
 (idA idB : IdentityKey) {Γ : List (Ty (sSig))}
 (sBaseE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simBaseT ℓ Pt))
 (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
 (rqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV512)
 (pnE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ U32) :
    QueriesIn U (mkPubAtomicC I' idA idB sBaseE qBE rqE pnE) := by
  refine ⟨trivial, ⟨trivial, ?_⟩, trivial⟩
  dsimp only [wk1Comp]
  rw [renComp_eq_renameM]
  exact (queriesIn_renameM _ _).mpr (queriesIn_liftCompEmpty _ _)

end AutoVars

/-- `compQFit` step for `.bind mkPub k`: `mkPubAtomicC` is query-free, and its `MkPubF8SessOK`
postcondition (at the singleton env predicate) is handed to the continuation. -/
private theorem qfit_mkPub_bind {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (h10 : Fits w 10)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (idA idB : IdentityKey)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w hw0 A qc)
    {Γ' : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (sb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' (simBaseT ℓ Pt))
    (qb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' .bool)
    (rq : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' BV512)
    (pn : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' U32)
    (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIface ℓ Pt)
      (.opt (.prod (B 32) lpubT) :: Γ') t)
    (ρ' : Env Γ') (hE : EnvFitsW w (aEnc ℓ Pt) ρ') (hF : compFitsW w (aEnc ℓ Pt) A
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (.bind (mkPubAtomicC (fig8SmIface ℓ Pt) idA idB sb qb rq pn) k)) ρ')
    (hsbN : exprNoOpArithCons 10 sb) (hqbN : exprNoOpArithCons 10 qb)
    (hrqN : exprNoOpArithCons 10 rq) (hpnN : exprNoOpArithCons 10 pn)
    (hin : (sb.eval ρ').2.1.1.length ≤ 3000000 ∧ (sb.eval ρ').2.1.2.length ≤ 3000000)
    (hk : ∀ y, (∀ out, y = some out → Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2) →
      ValFitsW w (aEnc ℓ Pt) (.opt (.prod (B 32) lpubT)) y →
      compFitsW w (aEnc ℓ Pt) A (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 k) (.cons y ρ') →
      compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 k) (.cons y ρ')) :
    compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (.bind (mkPubAtomicC (fig8SmIface ℓ Pt) idA idB sb qb rq pn) k)) ρ' := by
  rw [liftSessReC_bind] at hF ⊢
  refine qfitW_bind hF
    (liftSessReC_qfit_of_noQ hw0 C K Dh encPt encT decT lam _ (queriesIn_mkPubAtomicC _ _ _ _ _ _ _ _) A ρ')
    (fun y hy hvy hF' => hk y ?_ hvy hF')
  exact (hMkPub (P := fun ρ'' => ρ'' = ρ') sb qb rq pn
    (sessOK_liftSessReE_noOpArithCons A _ _ h10 hsbN fun _ h _ => by subst h; exact hin)
    (sessOK_liftSessReE_noOpArithCons A _ _ h10 hqbN fun _ _ _ => trivial)
    (sessOK_liftSessReE_noOpArithCons A _ _ h10 hrqN fun _ _ _ => trivial)
    (sessOK_liftSessReE_noOpArithCons A _ _ h10 hpnN fun _ _ _ => trivial)).post ρ' rfl hE y hy

/-- Closes `QueriesIn (fun _ => False) c` side goals for query-free `c`. -/
local macro "noq_tac" : tactic =>
  `(tactic| first | trivial | ((dsimp only [QueriesIn]) <;> trivial))


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {qep : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- **[H6] Hook-level walk.** `compQFit` for the lifted `simFig8HaltedSendHookC`, given
`compFitsW` of the lifted hook at `ρ` (supplied by `simFig8HaltedStepSendC_sessOK.fits`).
The only challenger query is in `simSendQueryC`; its `lpubT` precondition is the
`MkPubF8SessOK` postcondition, instantiated at the singleton env predicate (the env fits by
threading `compFitsW` down the walk). -/
private theorem simFig8HaltedSendHookC_qfit {k : ℕ}
 [Inhabited Pt]
 (hw0 : 0 < w) (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
 (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w hw0 A qc)
 {Γ : List (Ty (sSig))}
 (stE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simHaltedT ℓ Pt))
 (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
 (m0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PlainT)
 (chalE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt PlainT))
 (rE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt BV512))
 (hqTup : qFree (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
 (Expr.pair stE (.pair qBE (.pair m0E (.pair chalE rE)))) = true)
 (ρ : Env Γ) (hE : EnvFitsW w (sEnc) ρ)
 (hF : compFitsW w (sEnc) A (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
 (simFig8HaltedSendHookC idA idB qep q stE qBE m0E chalE rE)) ρ)
 (hReach : F8Reach ℓ q k (stE.eval ρ))
 (hm0 : SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (m0E.eval ρ))
 (hchal : SatE (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) (chalE.eval ρ)) :
    compQFit A
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedSendHookC idA idB qep q stE qBE m0E chalE rE)) ρ := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
    dsimp only [outerPrimCap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
  have noQ : ∀ {Γ' : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (fig8SmIface ℓ Pt)) Γ' t),
      QueriesIn (fun _ => False) c → ∀ ρ' : Env Γ',
      compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 c) ρ' :=
    fun c hc ρ' => liftSessReC_qfit_of_noQ hw0 C K Dh encPt encT decT lam c hc A ρ'
  have hret : liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
      (.ret (Expr.pair stE (.pair qBE (.pair m0E (.pair chalE rE))))) =
      .ret (Expr.pair stE (.pair qBE (.pair m0E (.pair chalE rE)))) :=
    liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 _ hqTup
  dsimp only [simFig8HaltedSendHookC] at hF ⊢
  rw [liftSessReC_bind, hret] at hF ⊢
  refine qfitW_bind hF trivial ?_
  intro x hx hvx hF1
  have hxe : x = (Expr.pair stE (.pair qBE (.pair m0E (.pair chalE rE)))).eval ρ := mem_gsupp_pure hx
  have hx1 : F8Reach ℓ q k x.1 := by rw [hxe]; exact hReach
  have hxm : SatE PlainT (ℓ / 32 + 1, 8 * ℓ) x.2.2.1 := by rw [hxe]; exact hm0
  have hxc : SatE (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) x.2.2.2.1 := by rw [hxe]; exact hchal
  clear hxe hx
  -- top guard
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
  refine qfitW_bind hF5 (stepKemFailSendFig8C_qfit hw0 C K Dh encPt encT decT lam _ _ _ A _)
    (fun kout _ hvk hF6 => ?_)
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
  refine qfit_mkPub_bind hw0 h10 C K Dh encPt encT decT lam idA idB A qc hMkPub _ _ _ _ _ _
    ⟨hvpn, hvrc, hvk, hvr, hvm, hvx, hE⟩ hF9 (by trivial) (by trivial) (by trivial) (by trivial)
    ⟨(blen_le_of_sat (m := 32) hx1.1.1.1.2.1.1).trans
        ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num)),
      (blen_le_of_sat (m := 32) hx1.1.1.1.2.1.2).trans
        ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num))⟩
    (fun y hpost hvy hF10 => ?_)
  -- pub some/none
  rw [liftSessReC_caseOpt_qFree] at hF10 ⊢ <;> try rfl
  refine qfitW_caseOpt ⟨hvy, hvpn, hvrc, hvk, hvr, hvm, hvx, hE⟩ hF10
    (fun _ _ => noQ _ (by noq_tac) _) (fun out hout _ _ => ?_)
  rw [liftSessReC_bind]
  exact (show _ ∧ _ from
    ⟨simSendQueryC_qfit hw0 hPt hℓ C K Dh encPt encT decT lam _ _ _ _ _ rfl rfl rfl rfl rfl A _
      (hpost out hout).2 hxm hxc, fun _ _ => noQ _ (by noq_tac) _⟩)

/-- **[H6] F8 send `tr`/`ch` arm.** -/
theorem simFig8HaltedStepSendC_qfit {k : ℕ} [Inhabited Pt]
 (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
 {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
 (hP : ∀ ρ, P ρ → F8Reach ℓ q k (envHd ρ) ∧
 envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp ∧ HonestSerLeF8 (envHd ρ)) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
    let A : AnsPred J := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let Qd := sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n)
    ∀ ρ, P ρ → EnvFitsW w (sEnc) ρ →
      compQFit (I := J) A Qd
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
          (simFig8HaltedStepSendC idA idB qep q)) ρ := by
  intro hw0 J A Qd ρ hp hE
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let qc := f8SessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    (fig8AnsCap ℓ q n) fig8CapNat
  have hSuite := f8SessQueryCodeAll_opCap_suite (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hw192 (fig8AnsCap ℓ q n)
  have hCrypto := f8CryptoQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 (fig8AnsCap ℓ q n)
  have hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w hw0 A qc := by
    intro Γ P' sBaseE qBE rqE pnE hsb hqb hrq hpn
    exact (mkPubAtomicC_sessOK hw64 hw192 hPt hℓ idA idB A qc hCrypto sBaseE qBE rqE pnE (hsb.conseq (fun _ h => h)
        (fun _ _ _ h => ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩) le_rfl)
      hqb hrq hpn).conseq
      (fun _ h => h)
      (fun _ _ _ hy out hout => ⟨(hy out hout).2.1, (hy out hout).2.2.2.2⟩)
      (by
        have hc1 : (2 ^ 21 : ℕ) = 2097152 := by norm_num
        have hc2 : (2 ^ 39 : ℕ) = 549755813888 := by norm_num
        have hc3 : (2 ^ 40 : ℕ) = 1099511627776 := by norm_num
        linarith)
  have hcapTag : ∀ g₀, Fits w (fig8AnsCap ℓ q n g₀) := fits_fig8AnsCap hWin hℓ hq32 hW
  have hqep0 : Fits w qep := fits_mono (Nat.le_succ qep) hqep
  have hSOK := simFig8HaltedStepSendC_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq hqep0 idA idB
    (fig8AnsCap ℓ q n) hcapTag ⟨le_rfl, le_rfl⟩ A qc hSuite hMkPub inp (P := P)
    (fun ρ' hp' => (hP ρ' hp').1)
  have hF := hSOK.fits ρ hp hE
  have hR := hP ρ hp
  rcases ρ with _ | ⟨st, _ | ⟨qv, ρ0⟩⟩
  dsimp only [simFig8HaltedStepSendC] at hF ⊢
  rw [liftSessReC_caseOpt_qFree] at hF ⊢ <;> try rfl
  refine qfitW_caseOpt hE hF (fun _ _ => liftSessReC_qfit_of_noQ hw0 C K Dh encPt encT decT lam _ (by noq_tac) A _)
    (fun y hy hvy hFy => ?_)
  obtain ⟨hm0, hchal⟩ := unpackSendQE_sat C K Dh encPt encT decT lam inp hQ _ hR.2.1 _ rfl y hy
  rw [liftSessReC_bind] at hFy ⊢
  exact qfitW_bind hFy
    (simFig8HaltedSendHookC_qfit hw0 hw64 hPt hℓ C K idA idB Dh encPt encT decT lam A qc
      hMkPub _ _ _ _ _ rfl _ ⟨hvy, hE⟩ hFy.1 hR.1 hm0 hchal)
    (fun _ _ _ _ => liftSessReC_qfit_of_noQ hw0 C K Dh encPt encT decT lam _ (by noq_tac) A _)

end AutoVars

end Computational.Proofs.WordRAM.Session.OuterDFSimQFitF8Send
