/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost  -- proof-setup: allow-public-import recvSameBranchAtomicC, semFwdHookAtomicC, and shared receive ASTs appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess, RAMWordWindow, and RAMWidthOK appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK  -- proof-setup: allow-public-import CryptoQuerySuite appears in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase  -- proof-setup: allow-public-import spqrSiteD1600, simFullShp, RawSnapsWF, L_honest, L_inj, natCap, listCap, skCap, and outerSessXS appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import liftSessReE_*_sessOK, pureOp_siteD1600_le, tightSessOpHooks, and smRTFitsTS_of_arms_lt1M appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift  -- proof-setup: allow-public-import liftSessReC and liftSessReE appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv  -- proof-setup: allow-public-import shared target-polymorphic receive SOK engine re-exported for F8 callers
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8QuerySuite, F8Reach, f8ReachShp, f8AnsShp, and fig8SmIface SessOK combinators appear in exported theorems
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `simFig8` `recvSame` + `semFwdHook` `SessOK` Step Walk (`Session/OuterDFSimF8SOKRecvSame`, C8-F8RECV)

**Not trusted.** Proves the `SessOK` step walk for `simFig8`'s existing-chain receive branch
(`recvSameBranchAtomicC`), forward hook (`semFwdHookAtomicC`, `semFwdAnswerAtomicC`,
`semResyncAtomicC`), `Kept` receive/evaluation (`keptRecvAtomicE`, `keptEvalAtomicE`,
`sentEvalAtomicE`, `evalCKSAtomicC`), and pure chain/mirror acceptance helpers, within
`outerSessXS ℓ n q`. Also exports compositional `liftSessReE`/`liftSessReC` combinators and
shared wire/point helpers consumed by `OuterDFSimF8SOKRecvNew` and `OuterDFSimF8SOK`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey currentVersion
  maxForwardJumps)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.SM (boolEq healedByE isSomeE maxAccGet maxAccSet maxN minN orE otherE pGet pSet
  posEpoch posEq posIdx posSender posTy senderOfE sendsInE)
open CryptoVerification.E2E (Bytes paramsV1 toU8 vecU8)
open CryptoVerification.E2E.RAM (Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow natToBits)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPtDecOp AtomicPtEncOp AtomicPureOp
  AtomicSort AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp Env Expr GhostStT IdKey Iface Ops
  PK PlainT PtT SMTag Sig Ty U32 U64 U8 Var atomicCurveCheckOps atomicFig8Ops atomicPtDecOps
  atomicPtEncOps atomicPureOps atomicSessionOps atomicSig bits ckaStT e2eSessionCodec fig8CtT
  fig8HdrT fig8SmIface fig8StT findML fsRecvStT fsSendStT lctT liftRen lpubT recvResultDec
  recvResultT signalParsedT smRT smRrT toLEBytes wireSaltCtT)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame

open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (effSaltE injOKAtomicE
  isZeroPtOptAtomicE kDecOutT knownSeedDecryptAtomicFastC lctSaltEqAtomicE lctSaltEqOfLctAtomicE
  orElseOptE parseOutT parseRecvAtomicC toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (eqFig8CAtomicE f8Cur f8Gamma f8Id
  f8Mk f8Root f8Tcur f8VR f8VS fig8ReceiveAtomicE fsReceiveAtomicE keptEvalAtomicE
  keptRecvAtomicE opGroup opPure optPtEqAtomicE sameWireFig8AtomicE sanAtAtomicE sanGammaAtomicE
  sanRSAtomicE senderToFreshVrAtomicE sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet eMapOpt eraseFirstNatC
  eraseFoldStep eval_sOpPure findChainIdxE getChainDE ghostAcceptC ghostRejectsE idKeyAtomLitE
  liftFig8Expr listGetDConstE listSetAtConstE mAcceptE mB mChall mChallContainsE mComp
  mCompContainsE mCorrs mDeleteE mEpoch mIdx mInTransitE mLeaks mMaxAcc mMk mSafeInjE mTL mTrans
  mTrivialE mWin modifyChainAcceptC pkLitE pushChainE runFig8WithIds sOpCurve sOpGrp sOpPtDec
  sOpPtEnc sOpPure sOpSpqr sOpSym scBase scKept scMk scSent scSnaps srecCt srecMsg srecPos ssAmb
  ssChains ssHonest ssMir ssMk ssPn ssPq ssSetMirWin ssStopped ssUnackA takeListE unconsB)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKInpT
  evalCKSAtomicC fwaC' fwaCi? fwaIsDel fwaPk fwaPq' fwaQ fwaSC fwaW fwdAnsInpT fwdHookInpT fwhC'
  fwhCi? fwhHonest fwhIsDel fwhPk fwhPq' fwhQ fwhSC fwhToAnsInp fwhW honestFindE inTransitHonestE
  isResAcceptedE mkCE onAccBase onAccCi? onAccI onAccIsDel onAccM onAccPk onAccPq' onAccQ onAccT
  onAccW onAcceptInpT onAcceptPureAtomicC onAnsBase onAnsCi? onAnsIsDel onAnsPk onAnsPq' onAnsQ
  onAnsRes onAnsW onAnswerInpT onAnswerPureAtomicC poI poLct poPk poPq' poT? recvOutT
  recvRefuseE recvSameBranchAtomicC recvSameInpT resyncInpT rsmCi rsmHonest rsmIsDel rsmParsed
  rsmQ rsmSC rsmW rsyC rsyCi? rsyPk rsyPq' rsyQ rsyR rsySC rsyW scUpdateKeptRecv
  semFwdAnswerAtomicC semFwdHookAtomicC semResyncAtomicC smRrFullT ssAcceptUpdate)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_length_mul loopX)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr appAux chainGenExpr ckaRecvExpr
  fsRecvExpr lPubOfExpr opPtEncPk optBytesEqExpr pkLitExpr prngUpExpr toLEBytes8_length
  unitsPowExpr)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp aExpr aExpr_sound
  le_addMul le_max_left le_refl le_trans loopOk loopShp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8TightChalWeight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (encode_nat_length_eq fig8CapNat)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (aeadDecExpr_sessOK fsRecvExpr_sessOK
  sessOK_by_env)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReE_add liftReE_and liftReE_caseOpt
  liftReE_cons liftReE_eqN liftReE_findB liftReE_foldrB liftReE_fst liftReE_ite liftReE_ite_u
  liftReE_letE liftReE_lt liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_of_qFree
  liftReE_op_atomicPure liftReE_op_sym liftReE_pair liftReE_snd liftReE_some liftReE_sub
  liftReE_take liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bits_le_of_fits bv8List_encode_length
  chainGenExpr_sessOK ckaRecvExpr_sessOK ckaStBitsLe fits_opIo_small fits_u32OfNat_ioW grpTag
  lPubOfExpr_sessOK liftReE_appAux optPtBitsLe prngUpExpr_sessOK ptEncTag pureOpSite srkExpr_sessOK
  symTag unitsPowExpr_sessOK valFitsW_bv128 valFitsW_bv256 valFitsW_bytes_of_le valFitsW_opt_plain
  valFitsW_pk valFitsW_plain valFitsW_u32 valFitsW_u64 valFitsW_u8)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE liftReE_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerHB outerSessTD outerSessTS)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess sessionRAMTimeMax_fits_outerSess)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite SnapEntryWF
  f8CryptoQuerySuite_opCap knownSeedDecryptAtomicFastC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap outerSessXS primAnsShp
  simBaseShp simFullShp simMirShp skCap smRTFitsTS_none smRTFitsTS_of_arms spqrSiteD1600
  tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (isFixedShpTy kemTrackReachShp liftSessReE_caseOpt_sessOK liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK liftSessReE_snd_sessOK liftSessReE_some_sessOK optBytesLitE_sessOK pureOp_siteD1600_le sat_honestBytesShp_of_enc_le sat_primAnsShp_of_isFixedShpTy sessOpAnsCapLocal smRTFitsTS_of_arms_lt1M tightPureHooks tightSessOpHooks)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_caseSum_qFree liftSessReC_foldM_qFree
  liftSessReC_ite_qFree liftSessReC_iter_qFree liftSessReC_query_qFree liftSessReC_renameM
  liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (encode_opt_recvResult_len_le
  lctSaltEqOfLctAtomicE_poly_sessOK sOpPure_plainDefault_sessOK toWireAtomicE_wire_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (exprFitsW_of_noGrowE
  exprWork_of_noOpE fits_of_le_outerSessXS fits_outerSessXS len_le_of_sat_bytes32
  dropSamplePtC_eq_poly dropSamplePtC_renameM_poly liftSessReC_caseSum_qFree_sessOK noSamp_renameM_poly reSampC_renameM_poly
  liftSessReE_and_sessOK liftSessReE_anyB_sessOK liftSessReE_caseSum_sessOK liftSessReE_findB_sessOK
  liftSessReE_inl_sessOK liftSessReE_inr_sessOK liftSessReE_not_sessOK liftSessReE_orE_sessOK
  liftSessReE_pureOp_sessOK listCap_mono natCap_mono noGrowE noGrow_sessOK noOpE noOpE_of_noGrowE
  pure_mem_gsupp_poly qFree_of_noOpE sat_bv256 sat_bytes32_of_len_le sat_keptShp_mono sat_optPt
  sat_pk sat_plain sat_pt768 sat_simBaseShp_succ_of_simBaseShpAmb sat_simFullShpAmb_of_simFullShp
  sat_simFullShp_succ_of_simFullShpAmb sat_u32 sat_u64 sessOK_of_envFitsW simBaseShpAmb simFullShpAmb wireBytesShp
  wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (bytesEq_honest_ioFits
  bytesEq_honest_work_le eqFig8CAtomicE_poly_sessOK findChainIdxE_sessOK getChainDE_sessOK
  ghostAcceptC_sessOK ghostChainShp ghostRejectsE_sessOK keptEvalAtomicE_poly_sessOK
  keptRecvAtomicE_poly_sessOK mAcceptE_sessOK mChallContainsE_sessOK mInTransitE_sessOK
  mSafeInjE_sessOK mTrivialE_sessOK modifyChainAcceptC_sessOK pushChainE_sessOK
  sentEvalAtomicE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (f8QuerySuite_toPolyPrim F8QuerySuite F8Reach f8AnsShp f8QueryWeightBound_opCap f8ReachShp f8ReachShp_mono f8SessQueryCodeAll_opCap_suite liftSessReC_chalQuery_f8_sessOK liftSessReE_grpOp_f8_sessOK liftSessReE_ptEnc_f8_sessOK)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap fig8ChalAnsA_opCap
  sessOpAnsCap sessOpOfBaseTag)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


section F8RecvSame

abbrev liftSessReC_ite_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_ite_rel_sessOK
abbrev liftSessReC_caseOpt_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_caseOpt_rel_sessOK

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt]

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- `SessOK` for `onAcceptPureAtomicC L qep' inpE` (`simBaseShp ℓ q j → simBaseShp ℓ q (j + 1)`, `0 * n`!). -/
theorem onAcceptPureAtomicC_sessOK [DecidableEq Pt] [Zero Pt]
 [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
 {qc : QueryCode
 (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
 (L qep' q j W_cap : ℕ)
 (hL1 : Fits w (L + 1))
 (hqep : Fits w (qep' + 1))
 (hnc3 : Fits w (natCap (j + 1) + 3))
 (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (onAcceptInpT ℓ Pt)}
 {Binp : ℕ}
 (hinp : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) inpE)
 (fun _ x =>
 SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
 x.2.2.1.length ≤ W_cap ∧
 x.2.2.2.2.1 ≤ natCap (j + 1) ∧
 x.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
 SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
 x.2.2.2.2.2.2.2.2.2)
 Binp) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (onAcceptPureAtomicC L qep' inpE))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2)
      (Binp + L * (150 * ℓ + 2 ^ 27)) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (Nat.add_le_add_left (by decide) _) hnc3
  have hncj3 : Fits w (natCap j + 3) := fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  have h0fit : Fits w 0 := fits_mono (Nat.zero_le _) hnc3
  dsimp only [onAcceptPureAtomicC]
  rw [liftSessReC_bind, liftSessReC_bind]
  let P0 : Env (onAcceptInpT ℓ Pt :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
      (envHd ρ₀).2.2.1.length ≤ W_cap ∧
      (envHd ρ₀).2.2.2.2.1 ≤ natCap (j + 1) ∧
      (envHd ρ₀).2.2.2.2.2.1 ≤ natCap (j + 1) ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.2.2.2
  -- Step 1: update `chains` (`caseOpt (onAccCi? .v0)`)
  have hciOpt : SOKw A (WD16 hw0 qc) P0 (liftSessReE C K Dh encPt encT decT lam FI hw0 (onAccCi? .v0))
      (fun _ _ => True) 0 := noGrow_sessOK _ rfl (fun _ _ _ => trivial)
  have hchNone : SOKw A (WD16 hw0 qc) P0 (liftSessReC C K Dh encPt encT decT lam FI hw0 (.bind (ghostAcceptC FI
            (.pair (.some (onAccPk .v0)) (.pair (onAccT .v0) (.pair (.nat 0) .nil)))
            (onAccI .v0))
          (.ret (pushChainE (pGet (ssChains (onAccBase .v1)) (onAccQ .v1)) .v0))))
      (fun _ cs => SatE (.list (ghostChainT ℓ Pt))
        (5, ghostChainShp (natCap (j + 1))) cs) 0 := by
    rw [liftSessReC_bind]
    have hgInit : SOKw A (WD16 hw0 qc) P0 (liftSessReE C K Dh encPt encT decT lam FI hw0
          (.pair (.some (onAccPk .v0)) (.pair (onAccT .v0) (.pair (.nat 0) .nil))))
        (fun _ g => SatE (ghostChainT ℓ Pt) (ghostChainShp (natCap (j + 1))) g) 0 := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A _ (fun _ _ _ => ⟨trivial, trivial, h0fit, trivial⟩)
        (fun ρ₀ hp₀ _ => by
          rcases ρ₀ with (_ | ⟨x, _⟩)
          exact ⟨sat_pk _, hp₀.2.2.2.1, Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩)
        (fun _ _ _ => le_rfl)
    have hiInit : SOKw A (WD16 hw0 qc) P0 (liftSessReE C K Dh encPt encT decT lam FI hw0 (onAccI .v0))
        (fun _ i => i ≤ natCap (j + 1)) 0 :=
      noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2.2.1
    have hgAcc := ghostAcceptC_sessOK hw64 (natCap (j + 1)) hnc1 hgInit hiInit
    have hcsOld : SOKw A (WD16 hw0 qc)
        (fun ρ₁ : Env (ghostChainT ℓ Pt :: onAcceptInpT ℓ Pt :: Γ) =>
          P0 (envTl ρ₁) ∧
            SatE (ghostChainT ℓ Pt) (ghostChainShp (natCap (j + 1))) (envHd ρ₁))
        (liftSessReE C K Dh encPt encT decT lam FI hw0 (pGet (ssChains (onAccBase .v1)) (onAccQ .v1)))
        (fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs) 0 :=
      noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
        have hch : SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) x.1.2.2.2.2.2.1.1 ∧
            SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) x.1.2.2.2.2.2.1.2 :=
          hp₁.1.2.1.2.2.2.2.2.1
        have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
        have hchMono : ∀ {cs : List (ghostChainT ℓ Pt).denote},
            SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) cs →
            SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs :=
          fun h => ⟨h.1, fun g hg => let s := h.2 g hg; ⟨s.1, s.2.1.trans hncLe, s.2.2.1.trans hncLe, s.2.2.2.1,
              fun m hm => (s.2.2.2.2 m hm).trans hncLe⟩⟩
        let qb : Bool := x.2.1
        change SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1)))
          (if qb = true then x.1.2.2.2.2.2.1.2 else x.1.2.2.2.2.2.1.1)
        cases qb
        · exact hchMono hch.1
        · exact hchMono hch.2
    have hg0 : SOKw A (WD16 hw0 qc)
        (fun ρ₁ : Env (ghostChainT ℓ Pt :: onAcceptInpT ℓ Pt :: Γ) =>
          P0 (envTl ρ₁) ∧
            SatE (ghostChainT ℓ Pt) (ghostChainShp (natCap (j + 1))) (envHd ρ₁))
        (liftSessReE C K Dh encPt encT decT lam FI hw0 .v0)
        (fun _ g => SatE (ghostChainT ℓ Pt) (ghostChainShp (natCap (j + 1))) g) 0 :=
      noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2
    have hpush : SOKw A (WD16 hw0 qc)
        (fun ρ₁ : Env (ghostChainT ℓ Pt :: onAcceptInpT ℓ Pt :: Γ) =>
          P0 (envTl ρ₁) ∧
            SatE (ghostChainT ℓ Pt) (ghostChainShp (natCap (j + 1))) (envHd ρ₁))
        (liftSessReC C K Dh encPt encT decT lam FI hw0
          (.ret (pushChainE (pGet (ssChains (onAccBase .v1)) (onAccQ .v1)) .v0)))
        (fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs) (0 + 0) :=
      pushChainE_sessOK hw64 (natCap (j + 1)) hcsOld hg0
    exact (SessOK.bind
      (Qb := fun (_ : Env (onAcceptInpT ℓ Pt :: Γ)) cs =>
        SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs)
      hgAcc hpush) <~ le_rfl
  have hchSome : SOKw A (WD16 hw0 qc) (fun ρ₁ : Env (.nat :: onAcceptInpT ℓ Pt :: Γ) => P0 (envTl ρ₁) ∧ True)
      (liftSessReC C K Dh encPt encT decT lam FI hw0
        (modifyChainAcceptC FI (pGet (ssChains (onAccBase .v1)) (onAccQ .v1)) .v0 (onAccI .v1)))
      (fun _ cs => SatE (.list (ghostChainT ℓ Pt))
        (5, ghostChainShp (natCap (j + 1))) cs) 0 := by
    have hcsOld : SOKw A (WD16 hw0 qc) (fun ρ₁ : Env (.nat :: onAcceptInpT ℓ Pt :: Γ) => P0 (envTl ρ₁) ∧ True)
        (liftSessReE C K Dh encPt encT decT lam FI hw0 (pGet (ssChains (onAccBase .v1)) (onAccQ .v1)))
        (fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs) 0 :=
      noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
        have hch : SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) x.1.2.2.2.2.2.1.1 ∧
            SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) x.1.2.2.2.2.2.1.2 :=
          hp₁.1.2.1.2.2.2.2.2.1
        have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
        have hchMono : ∀ {cs : List (ghostChainT ℓ Pt).denote},
            SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) cs →
            SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs :=
          fun h => ⟨h.1, fun g hg => let s := h.2 g hg; ⟨s.1, s.2.1.trans hncLe, s.2.2.1.trans hncLe, s.2.2.2.1,
              fun m hm => (s.2.2.2.2 m hm).trans hncLe⟩⟩
        let qb : Bool := x.2.1
        change SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1)))
          (if qb = true then x.1.2.2.2.2.2.1.2 else x.1.2.2.2.2.2.1.1)
        cases qb
        · exact hchMono hch.1
        · exact hchMono hch.2
    have hci0 : SOKw A (WD16 hw0 qc) (fun ρ₁ : Env (.nat :: onAcceptInpT ℓ Pt :: Γ) => P0 (envTl ρ₁) ∧ True)
        (liftSessReE C K Dh encPt encT decT lam FI hw0 .v0) (fun _ _ => True) 0 :=
      noGrow_sessOK _ rfl (fun _ _ _ => trivial)
    have hi1 : SOKw A (WD16 hw0 qc) (fun ρ₁ : Env (.nat :: onAcceptInpT ℓ Pt :: Γ) => P0 (envTl ρ₁) ∧ True)
        (liftSessReE C K Dh encPt encT decT lam FI hw0 (onAccI .v1))
        (fun _ i => i ≤ natCap (j + 1)) 0 :=
      noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2.2.1
    exact (modifyChainAcceptC_sessOK hw64 (natCap (j + 1)) hnc1 hcsOld hci0 hi1) <~ le_rfl
  have hchains := (liftSessReC_caseOpt_sessOK
    (Q := fun (_ : Env (onAcceptInpT ℓ Pt :: Γ)) cs =>
      SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs)
    hciOpt
    (hchNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    hchSome).conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) le_rfl
  -- Step 2: walk the final `.ret (...)` (`liftSessReE`)
  let rrShp : Shp (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) :=
    ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ))))
  let outShp : Shp (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)) :=
    (rrShp, simBaseShp (Pt := Pt) ℓ q (j + 1))
  let P1 : Env (.list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (envHd ρ₁)
  -- Helper: `ssAcceptUpdate sE qE mirE csE pq'E` from `mirE` in `simMirShp ℓ q (j + 1)`
  have hUpd : ∀ {Δ} {PΔ : Env Δ → Prop}
      {sE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ (simBaseT ℓ Pt)}
      {qE : Expr _ Δ .bool}
      {mirE : Expr _ Δ (simMirT ℓ Pt)}
      {csE : Expr _ Δ (.list (ghostChainT ℓ Pt))}
      {pq'E : Expr _ Δ (B 32)} {Bm : ℕ},
      noGrowE sE = true → noGrowE qE = true → noGrowE csE = true → noGrowE pq'E = true →
      (∀ ρ, PΔ ρ → SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (sE.eval ρ) ∧
        SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (csE.eval ρ) ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (pq'E.eval ρ)) →
      SOKw A (WD16 hw0 qc) PΔ (liftSessReE C K Dh encPt encT decT lam FI hw0 mirE)
        (fun _ m => SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) m) Bm →
      SOKw A (WD16 hw0 qc) PΔ (liftSessReE C K Dh encPt encT decT lam FI hw0 (ssAcceptUpdate sE qE mirE csE pq'E))
        (fun _ b' => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b') Bm := by
    intro Δ PΔ sE qE mirE csE pq'E Bm hngs hngq hngc hngp hpre hmir
    dsimp only [ssAcceptUpdate, ssMk]
    have hrest : SOKw A (WD16 hw0 qc) PΔ (liftSessReE C K Dh encPt encT decT lam FI hw0
          (.pair (pSet (ssPq sE) qE pq'E) (.pair (ssPn sE) (.pair (.and (ssUnackA sE) qE) (.pair (ssHonest sE)
                  (.pair (pSet (ssChains sE) qE csE) (.pair (ssAmb sE) (ssStopped sE))))))))
        (fun _ r =>
          SatE _ (simBaseShp ℓ q (j + 1)).2 r) 0 := by
      have hngAll : noGrowE (.pair (pSet (ssPq sE) qE pq'E) (.pair (ssPn sE) (.pair (.and (ssUnackA sE) qE)
                (.pair (ssHonest sE) (.pair (pSet (ssChains sE) qE csE)
                    (.pair (ssAmb sE) (ssStopped sE))))))) = true := by
        dsimp only [pSet, eLet, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, Expr.v0, noGrowE]
        simp [hngs, hngq, hngc, hngp]
      exact noGrow_sessOK _ hngAll fun ρ hp _ => by
        obtain ⟨hs0, hcs0, hpq0⟩ := hpre ρ hp
        have hs1 := sat_simBaseShp_succ_of_simBaseShpAmb hs0
        dsimp only [pSet, eLet, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped,
          Expr.eval, Expr.v0, Env.get_cons_zero]
        refine ⟨?_, hs1.2.2.1, trivial, hs1.2.2.2.2.1, ?_, hs1.2.2.2.2.2.2.1, trivial⟩
        · change SatE ((B 32).prod (B 32)) (simBaseShp ℓ q (j + 1)).2.1
            (if qE.eval ρ = true then ((sE.eval ρ).2.1.1, pq'E.eval ρ) else (pq'E.eval ρ, (sE.eval ρ).2.1.2))
          cases qE.eval ρ
          · exact ⟨hpq0, hs1.2.1.2⟩
          · exact ⟨hs1.2.1.1, hpq0⟩
        · change SatE (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)))
            (simBaseShp ℓ q (j + 1)).2.2.2.2.2.1
            (if qE.eval ρ = true then ((sE.eval ρ).2.2.2.2.2.1.1, csE.eval ρ)
             else (csE.eval ρ, (sE.eval ρ).2.2.2.2.2.1.2))
          cases qE.eval ρ
          · exact ⟨hcs0, hs1.2.2.2.2.2.1.2⟩
          · exact ⟨hs1.2.2.2.2.2.1.1, hcs0⟩
    exact (liftSessReE_pair_sessOK hmir hrest).conseq (fun _ h => h)
      (fun _ _ _ h => ⟨h.1, h.2⟩) (Nat.add_zero Bm).le
  -- `isDel = true` branch of final `.ite`
  have hisDel : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam FI hw0 (onAccIsDel .v1))
      (fun _ _ => True) 0 := noGrow_sessOK _ rfl (fun _ _ _ => trivial)
  have hinTr := mInTransitE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I := FI) (A := A) (qc := qc)
    hw64 hw192 hℓ L q j W_cap hL hWio
    (P := P1) (sE := ssMir (onAccBase .v1)) (qE := otherE (onAccQ .v1)) (wE := onAccW .v1)
    (Qw := fun _ _ => True)
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
      exact hp₁.1.2.1.1)
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) (noGrow_sessOK (P := P1) (onAccW .v1) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      exact ⟨hp₁.1.2.2.1, trivial⟩)
  have hdelNone : SOKw A (WD16 hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair .none (onAccBase .v1)))
      (fun _ out => SatE _ outShp out) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      exact ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb hp₁.1.2.1⟩
  let recShp : Shp (simRecT ℓ Pt) := (((), (natCap j, natCap j)), ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ))
  let P2 : Env (simRecT ℓ Pt :: .list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₂ => P1 (envTl ρ₂) ∧ SatE (simRecT ℓ Pt) recShp (envHd ρ₂)
  have hrrDel : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam FI hw0
        (.some (.inr (.pair (onAccT .v2) (.pair (onAccI .v2)
          (.ite (mChallContainsE L (ssMir (onAccBase .v2)) (srecPos .v0)) .none (.some (onAccM .v2))))))))
      (fun _ rr => SatE _ rrShp rr) 0 := by
    have hchC := mChallContainsE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := FI) (hw0 := hw0)
      (A := A) (WD := WD16 hw0 qc)
      L hL
      (P := P2) (sE := ssMir (onAccBase .v2)) (posE := srecPos .v0)
      (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
      (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
    have hmOpt := liftSessReE_ite_sessOK
      (Q := fun (_ : Env (simRecT ℓ Pt :: .list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ))
        (x : Option (Plain ℓ)) => SatE (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) x)
      hchC
      (noGrow_sessOK .none rfl (fun _ _ _ => by dsimp only [Expr.eval]; trivial))
      (noGrow_sessOK (.some (onAccM .v2)) rfl (fun _ _ _ => by dsimp only [Expr.eval]; exact sat_plain _))
    have ht2 : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam FI hw0 (onAccT .v2))
        (fun _ t => t ≤ natCap (j + 1)) 0 :=
      noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₂.1.1.2.2.2.1
    have hi2 : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam FI hw0 (onAccI .v2))
        (fun _ i => i ≤ natCap (j + 1)) 0 :=
      noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₂.1.1.2.2.2.2.1
    exact (liftSessReE_some_sessOK (liftSessReE_inr_sessOK (t₁ := .unit)
      (liftSessReE_pair_sessOK ht2 (liftSessReE_pair_sessOK hi2 hmOpt)))).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨_, hxEq, _, hyEq, ht, hi, hm⟩ => by subst hxEq; subst hyEq; exact ⟨ht, hi, hm⟩) le_rfl
  have hmAccDel := mAcceptE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I := FI) (hw0 := hw0)
    (A := A) (WD := WD16 hw0 qc)
    L q j (j + 1) (Nat.le_succ j) hL1
    (P := P2) (sE := ssMir (onAccBase .v2)) (pE := onAccQ .v2) (posE := srecPos .v0)
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩)
      exact hp₂.1.1.2.1.1)
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨r, _⟩)
      have hnc := natCap_mono (Nat.le_succ j)
      exact ⟨trivial, hp₂.2.1.2.1.trans hnc, hp₂.2.1.2.2.trans hnc⟩)
  have hupdDel := hUpd (sE := onAccBase .v2) (qE := onAccQ .v2) (csE := .v1) (pq'E := onAccPq' .v2) rfl rfl rfl rfl
    (fun ρ₂ hp₂ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩)
      exact ⟨hp₂.1.1.2.1, hp₂.1.2, hp₂.1.1.2.2.2.2.2⟩) hmAccDel
  have hdelSome := (liftSessReE_pair_sessOK hrrDel hupdDel) <~ le_rfl
  have hdelBranch := (liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (.list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ)) out =>
      SatE _ outShp out)
    (hinTr.conseq (B' := L * (150 * ℓ + 2 ^ 27)) (fun _ h => h) (fun _ _ _ h r hr => (h r hr).1) (by linarith))
    hdelNone hdelSome).conseq (B' := L * (150 * ℓ + 2 ^ 27)) (fun _ h => h) (fun _ _ _ h => h)
    (by linarith)
  -- `isDel = false` branch of final `.ite`
  have hltQep : SOKw A (WD16 hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.lt (.nat (qep' + 1)) (onAccT .v1)))
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun _ _ _ => ⟨hqep, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  have hrejS0 : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam FI hw0
        (.pair (.some (.inl .unit)) (onAccBase .v1)))
      (fun _ out => SatE _ outShp out) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      exact ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb hp₁.1.2.1⟩
  let posInjE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ) posTy :=
    .pair (otherE (onAccQ .v1)) (.pair (onAccT .v1) (onAccI .v1))
  have htriv := mTrivialE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I := FI) (hw0 := hw0)
    (A := A) (WD := WD16 hw0 qc)
    L q j hL hncj3
    (P := P1) (sE := ssMir (onAccBase .v1)) (posE := posInjE)
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
      exact hp₁.1.2.1.1)
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
  have hrrInj : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam FI hw0
        (.some (.inr (.pair (onAccT .v1) (.pair (onAccI .v1) (.some (onAccM .v1)))))))
      (fun _ rr => SatE _ rrShp rr) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      exact ⟨hp₁.1.2.2.2.1, hp₁.1.2.2.2.2.1, sat_plain _⟩
  have hmAccInj := mAcceptE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I := FI) (hw0 := hw0)
    (A := A) (WD := WD16 hw0 qc)
    L q j (j + 1) (Nat.le_succ j) hL1
    (P := P1) (sE := ssMir (onAccBase .v1)) (pE := onAccQ .v1) (posE := posInjE)
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
      exact hp₁.1.2.1.1)
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      exact ⟨trivial, hp₁.1.2.2.2.1, hp₁.1.2.2.2.2.1⟩)
  have hupdInj := hUpd (sE := onAccBase .v1) (qE := onAccQ .v1) (csE := .v0) (pq'E := onAccPq' .v1) rfl rfl rfl rfl
    (fun ρ₁ hp₁ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      exact ⟨hp₁.1.2.1, hp₁.2, hp₁.1.2.2.2.2.2⟩) hmAccInj
  have hinjAcc := (liftSessReE_pair_sessOK hrrInj hupdInj) <~ le_rfl
  have hinjWin : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam FI hw0
        (.pair (.some (.inl .unit)) (ssSetMirWin (onAccBase .v1))))
      (fun _ out => SatE _ outShp out) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
      have hs1 := sat_simBaseShp_succ_of_simBaseShpAmb hp₁.1.2.1
      refine ⟨trivial, ?_⟩
      dsimp only [ssSetMirWin, ssMk, Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mSetWin,
        mMk, mB, mEpoch, mIdx, mTL, mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs,
        ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, eLet,
        Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      exact ⟨⟨trivial, trivial, hs1.1.2.2⟩, hs1.2⟩
  have hinjBranch := (liftSessReE_ite_sessOK
    (Q := fun (_ : Env (.list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ)) out =>
      SatE _ outShp out)
    hltQep hrejS0
    ((liftSessReE_ite_sessOK (Q := fun (_ : Env (.list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ)) out =>
        SatE _ outShp out)
      htriv hinjAcc hinjWin) <~ le_rfl)).conseq
    (B' := L * (150 * ℓ + 2 ^ 27))
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
  have hfinal :=
    liftSessReE_ite_sessOK
      (Q := fun (_ : Env (.list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ)) out =>
        SatE _ outShp out)
      hisDel hdelBranch hinjBranch
  exact (SessOK.bind (Qb := fun (_ : Env Γ) out => SatE _ outShp out) hinp (SessOK.bind
      (Qb := fun (_ : Env (onAcceptInpT ℓ Pt :: Γ)) out => SatE _ outShp out)
      hchains hfinal)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-- `SessOK` for `onAnswerPureAtomicC L qep' inpE` (`simBaseShp ℓ q j → simBaseShp ℓ q (j + 1)`, `0 * n`!). -/
theorem onAnswerPureAtomicC_sessOK [DecidableEq Pt] [Zero Pt]
 [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
 {qc : QueryCode
 (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
 (L qep' q j W_cap : ℕ)
 (hL1 : Fits w (L + 1))
 (hqep : Fits w (qep' + 1))
 (hnc3 : Fits w (natCap (j + 1) + 3))
 (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (onAnswerInpT ℓ Pt)}
 {Binp : ℕ}
 (hinp : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) inpE)
 (fun _ x =>
 SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
 x.2.2.1.length ≤ W_cap ∧
 SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
 x.2.2.2.2.2.2.1 ∧
 ∀ rr, x.2.2.2.2.2.2.2 = some (.inr rr) →
 rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1))
 Binp) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (onAnswerPureAtomicC L qep' inpE))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2)
      (Binp + L * (150 * ℓ + 2 ^ 27) + 100 * ℓ + 6400) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  let outShp : Shp (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)) :=
    (((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))), simBaseShp (Pt := Pt) ℓ q (j + 1))
  dsimp only [onAnswerPureAtomicC]
  rw [liftSessReC_bind]
  let P0 : Env (onAnswerInpT ℓ Pt :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
      (envHd ρ₀).2.2.1.length ≤ W_cap ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.1 ∧
      ∀ rr, (envHd ρ₀).2.2.2.2.2.2.2 = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)
  have hscrut : SOKw A (WD16 hw0 qc) P0 (liftSessReE C K Dh encPt encT decT lam FI hw0 (onAnsRes .v0))
      (fun ρ₀ res => ∀ v, res = some v → ∀ rr, v = .inr rr → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)) 0 :=
    noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨x, _⟩)
      intro v hv rr hrr; subst hrr; exact hp₀.2.2.2.2 rr hv
  have hnone : SOKw A (WD16 hw0 qc) P0 (liftSessReE C K Dh encPt encT decT lam FI hw0
        (.pair (.some (.inl .unit)) (onAnsBase .v0)))
      (fun _ out => SatE _ outShp out)
      (L * (150 * ℓ + 2 ^ 27) + 100 * ℓ + 6400) :=
    (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩)
      exact ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb hp₀.2.1⟩) <~ (Nat.zero_le _)
  let P1 : Env (smRrFullT ℓ Pt :: onAnswerInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ ∀ rr, envHd ρ₁ = .inr rr → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)
  have hsumScrut : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam FI hw0 .v0)
      (fun _ v => (∀ x, v = .inl x → True) ∧
        (∀ rr, v = .inr rr → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1))) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨fun _ _ => trivial, hp₁.2⟩
  have hinl : SOKw A (WD16 hw0 qc)
      (fun ρ₂ : Env (.unit :: smRrFullT ℓ Pt :: onAnswerInpT ℓ Pt :: Γ) =>
        P1 (envTl ρ₂) ∧ True)
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair (.some (.inl .unit)) (onAnsBase .v2)))
      (fun _ out => SatE _ outShp out)
      (L * (150 * ℓ + 2 ^ 27) + 100 * ℓ + 6400) :=
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩)
      exact ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb hp₂.1.1.2.1⟩) <~ (Nat.zero_le _)
  let tAcc := Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
  let P2 : Env (tAcc :: smRrFullT ℓ Pt :: onAnswerInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ (envHd ρ₂).1 ≤ natCap (j + 1) ∧ (envHd ρ₂).2.1 ≤ natCap (j + 1)
  have hmDef : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam FI hw0
        (.caseOpt (.snd (.snd .v0)) (sOpPure .plainDefault .unit) (.snd .v0)))
      (fun _ m => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m)
      (100 * ℓ + 6400) := by
    have hsndOpt : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam FI hw0 (.snd (.snd .v0)))
        (fun _ y => ∀ x, y = some x → True) 0 :=
      noGrow_sessOK _ rfl (fun _ _ _ _ _ => trivial)
    have hsomeM : SOKw A (WD16 hw0 qc) (fun ρ₃ : Env (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT :: tAcc ::
            smRrFullT ℓ Pt :: onAnswerInpT ℓ Pt :: Γ) => P2 (envTl ρ₃) ∧ True)
        (liftSessReE C K Dh encPt encT decT lam FI hw0 (.snd .v0))
        (fun _ m => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m)
        (100 * ℓ + 6400) :=
      (noGrow_sessOK _ rfl (fun _ _ _ => sat_plain _)) <~ (Nat.zero_le _)
    exact (liftSessReE_caseOpt_sessOK hsndOpt (sOpPure_plainDefault_sessOK hw64 hw192 hℓ) hsomeM).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  have haccInp : SOKw A (WD16 hw0 qc) P2 (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair (onAnsBase .v2)
          (.pair (onAnsQ .v2) (.pair (onAnsW .v2) (.pair (onAnsIsDel .v2) (.pair (.fst .v0)
                  (.pair (.fst (.snd .v0))
                    (.pair (.caseOpt (.snd (.snd .v0)) (sOpPure .plainDefault .unit) (.snd .v0))
                      (.pair (onAnsCi? .v2) (.pair (onAnsPk .v2) (onAnsPq' .v2)))))))))))
      (fun _ x =>
        SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) x.1 ∧ x.2.2.1.length ≤ W_cap ∧
          x.2.2.2.2.1 ≤ natCap (j + 1) ∧
          x.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
          SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
            x.2.2.2.2.2.2.2.2.2)
      (100 * ℓ + 6400) := by
    have hz := fun {t : Ty (sSig)}
        (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ t) (hng : noGrowE e = true) =>
      noGrow_sessOK (A := A) (WD := WD16 hw0 qc) (P := P2) e hng (fun ρ₂ _ _ => (rfl : e.eval ρ₂ = e.eval ρ₂))
    have hp := liftSessReE_pair_sessOK (hz (onAnsBase .v2) rfl)
      (liftSessReE_pair_sessOK (hz (onAnsQ .v2) rfl) (liftSessReE_pair_sessOK (hz (onAnsW .v2) rfl)
          (liftSessReE_pair_sessOK (hz (onAnsIsDel .v2) rfl) (liftSessReE_pair_sessOK (hz (.fst .v0) rfl)
              (liftSessReE_pair_sessOK (hz (.fst (.snd .v0)) rfl) (liftSessReE_pair_sessOK hmDef
                  (liftSessReE_pair_sessOK (hz (onAnsCi? .v2) rfl)
                    (liftSessReE_pair_sessOK (hz (onAnsPk .v2) rfl) (hz (onAnsPq' .v2) rfl)))))))))
    exact hp.conseq (fun _ h => h)
      (fun ρ₂ x hp₂ hx => by
        rcases ρ₂ with (_ | ⟨acc, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩)
        obtain ⟨hb, _, hw1, _, ht1, hi1, _, _, _, hpq1⟩ := hx
        rw [← hb, ← hw1, ← ht1, ← hi1, ← hpq1]
        exact ⟨hp₂.1.1.2.1, hp₂.1.1.2.2.1, hp₂.2.1, hp₂.2.2, hp₂.1.1.2.2.2.1⟩)
      (by omega)
  have hinr : SOKw A (WD16 hw0 qc) P2
      (liftSessReC C K Dh encPt encT decT lam FI hw0 (onAcceptPureAtomicC L qep' _))
      (fun _ out => SatE _ outShp out)
      (L * (150 * ℓ + 2 ^ 27) + 100 * ℓ + 6400) :=
    (onAcceptPureAtomicC_sessOK hw64 hw192 hℓ L qep' q j W_cap hL1 hqep hnc3 hWio haccInp) <~ (by linarith)
  have hsum : SOKw A (WD16 hw0 qc) P1 (liftSessReC C K Dh encPt encT decT lam FI hw0
        (.caseSum .v0 (.ret (.pair (.some (.inl .unit)) (onAnsBase .v2))) (onAcceptPureAtomicC L qep' _)))
      (fun _ out => SatE _ outShp out)
      (L * (150 * ℓ + 2 ^ 27) + 100 * ℓ + 6400) :=
    (liftSessReC_caseSum_qFree_sessOK (Q := fun (_ : Env (smRrFullT ℓ Pt :: onAnswerInpT ℓ Pt :: Γ)) out =>
        SatE _ outShp out)
      rfl hsumScrut hinl hinr) <~ (by linarith)
  have hcase := liftSessReC_caseOpt_sessOK (Q := fun (_ : Env (onAnswerInpT ℓ Pt :: Γ)) out => SatE _ outShp out)
    hscrut
    (hnone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hsum.conseq (fun ρ₁ h => ⟨h.1, h.2 (envHd ρ₁) rfl⟩) (fun _ _ _ h => h) le_rfl)
  exact (SessOK.bind (Qb := fun (_ : Env Γ) out => SatE _ outShp out) hinp hcase).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-- `SessOK` for `honestFindE L sCE qBE wE` (and `SimFig8StepRecvNewCost.honestLookupE`!):
**`0 * n` dynamic work** because every entry in `ssHonest` has `honestBytesShp ℓ` on `.1`! -/
theorem honestFindE_sessOK [DecidableEq Pt] [Zero Pt]
 [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 {ιW : Type} {W : OracleSpec ιW}
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {I : Iface (sSig) (unifSpec + W)}
 {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
 {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
 (L q j W_cap : ℕ) (hL : Fits w L) (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simFullT ℓ Pt)}
 {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
 {wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)}
 {Bs Bq Bw : ℕ}
 (hs : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam I (by omega) sCE)
 (fun _ sC => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC) Bs)
 (hqP : SOKw A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam I (by omega) qBE) (fun _ _ => True) Bq)
 (hw : SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam I (by omega) wE)
 (fun _ wv => wv.length ≤ W_cap) Bw) :
    SOKw A (WD16 (by omega) qc) P (liftSessReE C K Dh encPt encT decT lam I (by omega) (honestFindE L sCE qBE wE))
      (fun _ c? => ∀ c, c? = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
      (Bs + Bq + Bw + L * (150 * ℓ + 2 ^ 27)) := by
  let hw0 : 0 < w := by omega
  dsimp only [honestFindE, eLet, eMapOpt]
  have harg := liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hqP hw)
  let tTop := Ty.prod (simFullT ℓ Pt) (.prod .bool (B 32))
  let hPairT := Ty.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let hPairShp : Shp hPairT := (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap j))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₁).1 ∧ True ∧ (envHd ρ₁).2.2.length ≤ W_cap
  have hlst : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam I hw0 (ssHonest (scBase (.fst .v0))))
      (fun _ xs => (xs.take L).length ≤ L ∧ ∀ p ∈ xs.take L, SatE hPairT hPairShp p) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨sC, _⟩, _⟩)
      have hh := hp₁.2.1.1.2.2.2.2.1
      exact ⟨List.length_take_le L _, fun p hp => hh.2 p (List.mem_of_mem_take hp)⟩
  let predE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (hPairT :: tTop :: Γ) .bool :=
    .and (sOpPure (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v1))))
      (boolEq (senderOfE (.fst (.fst (.snd .v0)))) (otherE (.fst (.snd .v1))))
  have hpred : SOKw A (WD16 hw0 qc)
      (fun ρ₂ : Env (hPairT :: tTop :: Γ) =>
        P1 (envTl ρ₂) ∧ SatE hPairT hPairShp (envHd ρ₂))
      (liftSessReE C K Dh encPt encT decT lam I hw0 predE)
      (fun _ _ => True) (150 * ℓ + 2 ^ 27) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₂ hp₂ _ => ?_) (fun _ _ _ => trivial) (fun ρ₂ hp₂ _ => ?_)
    · rcases ρ₂ with (_ | ⟨⟨hw0', c0⟩, _ | ⟨⟨sC0, qB0, wv⟩, ρTail⟩⟩)
      have hhLen : hw0'.length ≤ L_honest ℓ := len_le_of_sat_bytes32 hp₂.2.1
      have hwLen : wv.length ≤ W_cap := hp₂.1.2.2.2
      have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
      have h2fit : Fits w 2 := lt_of_lt_of_le (by norm_num) h2pow
      have h1fit : Fits w 1 := fits_mono (by omega) h2fit
      let ρCur : Env (hPairT :: tTop :: Γ) := .cons (hw0', c0) (.cons (sC0, (qB0, wv)) ρTail)
      refine ⟨⟨⟨trivial, trivial⟩, trivial, bytesEq_honest_ioFits Pt hw192 hℓ hWio hhLen hwLen⟩, ?_⟩
      have hsndFit : exprFitsW w (sEnc) (senderOfE (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            (.fst (.fst (.snd .v0)))) ρCur := by
        dsimp only [senderOfE, exprFitsW]
        exact ⟨⟨h2fit, trivial⟩, h1fit⟩
      dsimp only [boolEq, exprFitsW]
      refine ⟨hsndFit, ?_⟩
      cases (senderOfE (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (.fst (.fst (.snd .v0)))).eval ρCur
      · exact exprFitsW_of_noGrowE w (sEnc) _ rfl _
      · exact exprFitsW_of_noGrowE w (sEnc) _ rfl _
    · rcases ρ₂ with (_ | ⟨⟨hw0', c0⟩, _ | ⟨⟨sC0, qB0, wv⟩, ρTail⟩⟩)
      have hhLen : hw0'.length ≤ L_honest ℓ := len_le_of_sat_bytes32 hp₂.2.1
      let bEqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (hPairT :: tTop :: Γ) .bool :=
        boolEq (senderOfE (.fst (.fst (.snd .v0)))) (otherE (.fst (.snd .v1)))
      have h0 : exprWork (WD16 hw0 qc).f bEqE (.cons (hw0', c0) (.cons (sC0, (qB0, wv)) ρTail)) = 0 :=
        exprWork_of_noOpE _ bEqE rfl _
      change ((0 + 0) + (WD16 hw0 qc).f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (hw0', wv)) +
        exprWork (WD16 hw0 qc).f bEqE (.cons (hw0', c0) (.cons (sC0, (qB0, wv)) ρTail)) ≤ 150 * ℓ + 2 ^ 27
      rw [h0, Nat.add_zero, Nat.zero_add]
      exact bytesEq_honest_work_le hw64 qc hhLen
  have hfind : SOKw A (WD16 hw0 qc) P1 (liftSessReE C K Dh encPt encT decT lam I hw0
        (.findB L (ssHonest (scBase (.fst .v0))) predE))
      (fun _ p? => ∀ p, p? = some p → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) p.2)
      (L * (150 * ℓ + 2 ^ 27)) :=
    (liftSessReE_findB_sessOK L L hL hlst hpred).conseq
      (fun _ h => h) (fun _ _ _ h p hp => (h p hp).1.2) (by rw [Nat.zero_add])
  have hmap := liftSessReE_caseOpt_sessOK
    (Q := fun (_ : Env (tTop :: Γ)) c? => ∀ c, c? = some c →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
    hfind
    (noGrow_sessOK .none rfl (fun _ _ _ _ h => nomatch h)) (noGrow_sessOK (.some (.snd .v0)) rfl
      (fun ρ₂ hp₂ _ c hc => by
        rcases ρ₂ with (_ | ⟨p, _⟩)
        dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hc
        injection hc with hcEq; subst hcEq; exact hp₂.2))
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) c? => ∀ c, c? = some c →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
    harg hmap).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)


theorem scUpdateKeptRecv_sessOK [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 (idA idB : IdentityKey) (capTag : SMTag → ℕ)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (T q j wLen : ℕ)
 (hTMfjFit : Fits w (T + maxForwardJumps))
 (hnc1 : Fits w (natCap (j + 1) + 1))
 (hTSk : T + maxForwardJumps ≤ skCap q)
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simFullT ℓ Pt)}
 {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
 {cE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 (hngS : noGrowE sCE = true) (hngQ : noGrowE qBE = true) (hngC : noGrowE cE = true)
 (hpre : ∀ ρ, P ρ → SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q j, keptShp q j) (sCE.eval ρ).2.1 ∧
 (cE.eval ρ).2.2.1.1.length ≤ wLen) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (scUpdateKeptRecv idA idB T sCE qBE cE))
      (fun _ kp =>
        SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt))
          (keptShp q (j + 1), keptShp q (j + 1)) kp)
      (2271 * wLen + 13000 * ℓ + 2 ^ 37) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  dsimp only [scUpdateKeptRecv, pSet, eLet]
  have hpgetNg : noGrowE (pGet (scKept sCE) qBE) = true := by
    dsimp only [pGet, scKept, eLet, Expr.v0, noGrowE]; simp [hngS, hngQ]
  have hk0 : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam FI hw0 (pGet (scKept sCE) qBE))
      (fun _ k => SatE (keptT ℓ Pt) (keptShp q j) k) 0 :=
    noGrow_sessOK _ hpgetNg fun ρ hp _ => by
      have hkp := (hpre ρ hp).1
      let b0 : Bool := qBE.eval ρ
      change SatE (keptT ℓ Pt) (keptShp q j) (if b0 = true then (sCE.eval ρ).2.1.2 else (sCE.eval ρ).2.1.1)
      cases b0
      · exact hkp.1
      · exact hkp.2
  have hc0 : SOKw A (WD16 hw0 qc) P (liftSessReE C K Dh encPt encT decT lam FI hw0 cE)
      (fun _ c => c.2.2.1.1.length ≤ wLen) 0 :=
    noGrow_sessOK _ hngC fun ρ hp _ => (hpre ρ hp).2
  have hkr := keptRecvAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc (f8QuerySuite_toPolyPrim hPt hSuite)
    T q j wLen hTMfjFit hnc1 hTSk hWio hk0 hc0
  have harg := liftSessReE_pair_sessOK
    (noGrow_sessOK (scKept sCE) (by dsimp only [scKept, noGrowE]; simp [hngS]) (fun ρ hp _ => (hpre ρ hp).1))
    (liftSessReE_pair_sessOK (noGrow_sessOK (Q := fun _ _ => True) qBE hngQ (fun _ _ _ => trivial)) hkr)
  have hbody : SOKw A (WD16 hw0 qc)
      (fun ρ₁ : Env (.prod (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (.prod .bool (keptT ℓ Pt)) :: Γ) =>
        P (envTl ρ₁) ∧ SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q j, keptShp q j) (envHd ρ₁).1 ∧
          True ∧ SatE (keptT ℓ Pt) (keptShp q (j + 1)) (envHd ρ₁).2.2)
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.ite (.fst (.snd .v0))
          (.pair (.fst (.fst .v0)) (.snd (.snd .v0)))
          (.pair (.snd (.snd .v0)) (.snd (.fst .v0)))))
      (fun _ kp =>
        SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt))
          (keptShp q (j + 1), keptShp q (j + 1)) kp) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨kpOld, qb, kNew⟩, _⟩)
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
      cases qb
      · exact ⟨hp₁.2.2.2, sat_keptShp_mono (Nat.le_succ j) hp₁.2.1.2⟩
      · exact ⟨sat_keptShp_mono (Nat.le_succ j) hp₁.2.1.1, hp₁.2.2.2⟩
  exact (liftSessReE_letE_sessOK
    (Qb := fun (_ : Env Γ) kp =>
      SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt))
        (keptShp q (j + 1), keptShp q (j + 1)) kp)
    harg hbody).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)

/-- `SessOK` for `keptEvalAtomicE idA idB T B kE cE` (`r.1 ≤ max c.1.1 B ∧ r.2.1 ≤ B`). -/

theorem orElseOptE_sessOK [DecidableEq Pt] [Zero Pt]
 [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {I : Iface (sSig) (unifSpec + W)} {hw0 : 0 < w}
 {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {Γ : List (Ty (sSig))} {α : Ty (sSig)}
 {P : Env Γ → Prop}
 {x y : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt α)}
 {Qx : Env Γ → α.denote → Prop} {Bx By : ℕ}
 (hx : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 x) (fun ρ ox => ∀ v, ox = some v → Qx ρ v) Bx)
 (hy : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 y) (fun ρ oy => ∀ v, oy = some v → Qx ρ v) By) :
    SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 (orElseOptE x y))
      (fun ρ oz => ∀ v, oz = some v → Qx ρ v) (Bx + By) := by
  dsimp only [orElseOptE]
  exact liftSessReE_caseOpt_sessOK (Q := fun (ρ : Env Γ) oz => ∀ v, oz = some v → Qx ρ v) hx hy
    ((noGrow_sessOK (.some .v0) rfl fun ρ' hp' _ v hv => by
      rcases ρ' with (_ | ⟨v0, _⟩)
      have := Option.some.inj hv; subst this; exact hp'.2) <~ (Nat.zero_le By))

end AutoVars

/-- Internal stepping-stone specification for `knownSeedDecryptAtomicFastC`, discharged
unconditionally below via `OuterDFSimCryptoSOK.knownSeedDecryptAtomicFastC_sessOK`.
Note that `evalCKSAtomicC` is ONLY invoked when `isDel = true`, where `w` and `c'` both have
honest wire length `≤ L_honest ℓ` (`0 * n`)! -/

private def KnownSeedSpec {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (idA idB : IdentityKey) (L Kc B_cap q j Bkdec : ℕ) : Prop :=
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (snapsE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (snapT ℓ Pt)))
    (qBE : Expr _ Γ .bool) (tE : Expr _ Γ .nat) (wE : Expr _ Γ (B 32))
    (c'E : Expr _ Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))),
    noOpE snapsE = true → noOpE qBE = true → noOpE tE = true →
    noOpE wE = true → noOpE c'E = true →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 snapsE)
      (fun _ snaps =>
        Sat (aEnc ℓ Pt) (.list (snapT ℓ Pt)) (listCap q j, ((), (natCap j, (2 ^ 25, 2 ^ 25)))) snaps ∧
        RawSnapsWF snaps) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 qBE) (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 tE) (fun _ t => t ≤ natCap j) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 wE)
      (fun _ wv => Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) wv) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 c'E)
      (fun _ c' => Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c') 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (knownSeedDecryptAtomicFastC idA idB L Kc B_cap (fig8SmIface ℓ Pt) snapsE qBE tE wE c'E))
      (fun _ res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ B_cap ∧ r.2.1 ≤ B_cap)
      Bkdec

/-- Internal stepping-stone `SessOK` for `evalCKSAtomicC` (`0 * n` dynamic work!). -/
private theorem evalCKSAtomicC_sessOK_of_knownSeed {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) (L B_cap T Kc q j Bkdec : ℕ)
    (hL : Fits w L) (hB : Fits w B_cap) (hTMfjFit : Fits w (T + maxForwardJumps))
    (hnc1 : Fits w (natCap (j + 1) + 1)) (hTSk : T + maxForwardJumps ≤ skCap q) (hBnc : B_cap ≤ natCap (j + 1))
    (hkdec : KnownSeedSpec (hw0 := by omega) A qc idA idB L Kc B_cap q j Bkdec)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (evalCKInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) inpE)
      (fun _ x =>
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
        RawSnapsWF x.1.2.2.2 ∧
        Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) x.2.2.1 ∧
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) x.2.2.2.1 ∧
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) x.2.2.2.2)
      Binp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (evalCKSAtomicC idA idB L B_cap T Kc inpE))
      (fun _ res =>
        ∀ inner r, res = some inner → inner = some r →
          r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      (Binp + L * (150 * ℓ + 2 ^ 28) + 60000 * ℓ + 2 ^ 39 + Bkdec) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hLh400 : Fits w (400 * L_honest ℓ + 2 ^ 31) := by
    have hc : 400 * (6 * 10 ^ 6 + 2 ^ 22) + 2 ^ 31 < 2 ^ 64 := by norm_num
    have hle : 400 * L_honest ℓ + 2 ^ 31 ≤ 400 * (6 * 10 ^ 6 + 2 ^ 22) + 2 ^ 31 := by
      dsimp only [L_honest]; linarith
    exact lt_of_lt_of_le (lt_of_le_of_lt hle hc) h2pow
  have hc30_31 : (2 : ℕ) ^ 30 ≤ 2 ^ 31 := by norm_num
  have hLh100 : Fits w (100 * L_honest ℓ + 2 ^ 30) := fits_mono (by linarith) hLh400
  dsimp only [evalCKSAtomicC]
  rw [liftSessReC_bind]
  let P0 : Env (evalCKInpT ℓ Pt :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
      RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) (envHd ρ₀).2.2.1 ∧
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₀).2.2.2.1 ∧
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₀).2.2.2.2
  have hkept := keptEvalAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc (f8QuerySuite_toPolyPrim hPt hSuite)
    T B_cap q j (natCap (j + 1)) (L_honest ℓ) hTMfjFit hB hnc1 hTSk hBnc hLh400
    (P := P0) (kE := pGet (scKept (.fst .v0)) (.fst (.snd .v0)))
    (cE := .snd (.snd (.snd (.snd .v0))))
    (noGrow_sessOK (P := P0) (pGet (scKept (.fst .v0)) (.fst (.snd .v0))) (by rfl) fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨x, _⟩)
      let b0 : Bool := x.2.1
      change Sat (aEnc ℓ Pt) (keptT ℓ Pt) (keptShp q j) (if b0 = true then x.1.2.1.2 else x.1.2.1.1)
      cases b0
      · exact hp₀.2.1.2.1.1
      · exact hp₀.2.1.2.1.2)
    (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨x, _⟩)
      exact ⟨hp₀.2.2.2.2.2.1.1, len_le_of_sat_bytes32 hp₀.2.2.2.2.2.2.2.1.1⟩)
  have hsent := sentEvalAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc (f8QuerySuite_toPolyPrim hPt hSuite)
    L B_cap q j (natCap (j + 1)) (L_honest ℓ) (L_honest ℓ) hL hB
    (fits_mono (Nat.le_succ _) hnc1) hLh100 hLh400 (P := P0) (sentE := scSent (.fst .v0))
    (cE := .fst (.snd (.snd (.snd .v0))))
    (c'E := .snd (.snd (.snd (.snd .v0))))
    (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.1.2.2.1)
    (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact len_le_of_sat_bytes32 hp₀.2.2.2.2.1.2.2.1.1)
    (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩)
      exact ⟨hp₀.2.2.2.2.2.1.1, len_le_of_sat_bytes32 hp₀.2.2.2.2.2.2.2.1.1⟩)
  have hpred := orElseOptE_sessOK
    (Qx := fun (_ : Env (evalCKInpT ℓ Pt :: Γ)) inner =>
      ∀ r : (kDecOutT ℓ Pt).denote, inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
    (hkept.conseq (fun _ h => h) (fun _ _ _ h v hv r hr => ⟨(h v r hv hr).1, (h v r hv hr).2.trans hBnc⟩) le_rfl)
    (hsent.conseq (fun _ h => h) (fun _ _ _ h v hv r hr => ⟨(h v r hv hr).1, (h v r hv hr).2.trans hBnc⟩) le_rfl)
  have hkcall : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReC C K Dh encPt encT decT lam FI hw0 (knownSeedDecryptAtomicFastC idA idB L Kc B_cap FI
          (scSnaps (.fst .v0)) (.fst (.snd .v0))
          (.fst (.fst (.fst (.snd (.snd (.snd .v0))))))
          (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))))
      (fun _ res =>
        ∀ inner r, res = some inner → inner = some r →
          r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      Bkdec :=
    (hkdec _ _ _ _ _ rfl rfl rfl rfl rfl (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨_, _⟩); exact ⟨hp₀.2.1.2.2.2, hp₀.2.2.1⟩)
      (noGrow_sessOK _ rfl (fun _ _ _ => trivial))
      (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2.2.1.1.1)
      (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2.1)
      (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2.2.2)).conseq
      (fun _ h => h)
      (fun _ _ _ h inner r h1 h2 =>
        ⟨(h inner r h1 h2).1.trans hBnc, (h inner r h1 h2).2.trans hBnc⟩)
      le_rfl
  have hsomePred : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ₁ : Env (.opt (kDecOutT ℓ Pt) :: evalCKInpT ℓ Pt :: Γ) =>
        P0 (envTl ρ₁) ∧ ∀ r, envHd ρ₁ = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      (liftSessReC C K Dh encPt encT decT lam FI hw0 (.ret (.some .v0)))
      (fun _ res =>
        ∀ inner r, res = some inner → inner = some r →
          r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      Bkdec :=
    (noGrow_sessOK (.some .v0) rfl fun ρ₁ hp₁ _ inner r h1 h2 => by
      rcases ρ₁ with (_ | ⟨v0, _⟩)
      have := Option.some.inj h1; subst this; exact hp₁.2 r h2) <~ (Nat.zero_le Bkdec)
  have hcase := liftSessReC_caseOpt_sessOK
    (Q := fun (_ : Env (evalCKInpT ℓ Pt :: Γ)) res =>
      ∀ inner r, res = some inner → inner = some r →
        r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
    hpred
    (hkcall.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hsomePred.conseq (fun ρ₁ ⟨hp₀, hq⟩ => ⟨hp₀, hq (envHd ρ₁) rfl⟩) (fun _ _ _ h => h) le_rfl)
  have hLhBound : 2 * (2271 * L_honest ℓ + 13000 * ℓ + 2 ^ 37) ≤ 60000 * ℓ + 2 ^ 39 := by
    dsimp only [L_honest]
    have hc : 2 * (2271 * 2 ^ 22 + 2 ^ 37) ≤ 2 ^ 39 := by norm_num
    linarith
  exact (SessOK.bind
    (Qb := fun (_ : Env Γ) res =>
      ∀ inner r, res = some inner → inner = some r →
        r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
    hinp hcase).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by linarith)


/-! ## §4. `inTransitHonestE`, `semResyncAtomicC`, `semFwdAnswerAtomicC`, `semFwdHookAtomicC`, & `recvSameBranchAtomicC` -/


/-- `SessOK` for `inTransitHonestE L sCE qBE c'E` (`≤ Bs + Bq + Bc + L * (300 * ℓ + 2 ^ 29) + 100 * W_cap + 2 ^ 20`). -/
theorem inTransitHonestE_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (capTag : SMTag → ℕ)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (L q j W_cap : ℕ) (hL : Fits w L) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {sCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simFullT ℓ Pt)}
    {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
    {c'E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    {Bs Bq Bc : ℕ} (hs : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) sCE)
      (fun _ sC => Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC) Bs)
    (hq : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) qBE)
      (fun _ _ => True) Bq)
    (hc : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) c'E)
      (fun _ c' => c'.2.2.1.1.length ≤ W_cap) Bc) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (inTransitHonestE L sCE qBE c'E))
      (fun _ _ => True)
      (Bs + Bq + Bc + L * (300 * ℓ + 2 ^ 29) + 100 * W_cap + 2 ^ 20) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  have hc30_31 : (2 : ℕ) ^ 30 ≤ 2 ^ 31 := by norm_num
  have hc800_31 : 800 + (2 : ℕ) ^ 30 ≤ 2 ^ 31 := by norm_num
  have hc73_31 : 73 ≤ (2 : ℕ) ^ 31 := by norm_num
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by linarith) hWio
  have hW8_100 : Fits w (100 * (W_cap + 8) + 2 ^ 30) := fits_mono (by linarith) hWio
  have hWfit : Fits w (9 * (W_cap + 8) + 1) := fits_mono (by linarith) hWio
  have hWMul : 32 * (W_cap / 32) ≤ W_cap := Nat.mul_div_le W_cap 32
  have h16w : 16 * w ≤ 3072 := by linarith
  have hWMio : Fits w (16 * w * (2 * (W_cap / 32) + 12)) := by
    have h1 : 16 * w * (2 * (W_cap / 32) + 12) ≤ 3072 * (2 * (W_cap / 32) + 12) := Nat.mul_le_mul_right _ h16w
    have h2 : 3072 * 2 * (W_cap / 32) = 192 * (32 * (W_cap / 32)) := by ring
    have hc0 : 3072 * 12 ≤ 2 ^ 31 := by norm_num
    exact fits_mono (h1.trans (by linarith)) hWio
  dsimp only [inTransitHonestE, isSomeE, eLet]
  have harg := liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hq hc)
  let tTop := Ty.prod (simFullT ℓ Pt) (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt)))
  let hPairT := Ty.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧
      True ∧ (envHd ρ₁).2.2.2.2.1.1.length ≤ W_cap
  have hlst : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (ssHonest (scBase (.fst .v0))))
      (fun _ xs => (xs.take L).length ≤ L ∧ ∀ p ∈ xs.take L, p.2.2.2.1.1.length ≤ L_honest ℓ) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨sC, _⟩, _⟩)
      refine ⟨List.length_take_le L _, fun p hp => ?_⟩
      have hm := hp₁.2.1.1.2.2.2.2.1.2 p (List.mem_of_mem_take hp)
      exact len_le_of_sat_bytes32 hm.2.2.2.1.1
  have hpred := eqFig8CAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite) W_cap hW100
    (P := fun ρ₂ : Env (hPairT :: tTop :: Γ) =>
      P1 (envTl ρ₂) ∧ (envHd ρ₂).2.2.2.1.1.length ≤ L_honest ℓ)
    (c1 := .snd .v0) (c2 := .snd (.snd .v1))
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2)
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2)
  have hany := liftSessReE_anyB_sessOK L L hL hlst (hpred <~T le_rfl)
  have htw := toWireAtomicE_wire_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (A := A) (qc := qc)
    hw64 hw192 W_cap hWio
    (P := P1) (cE := .snd (.snd .v0))
    (noGrow_sessOK (P := P1) (.snd (.snd .v0)) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩)
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
      exact hp₁.2.2.2)
  have hinTr := mInTransitE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I := FI) (A := A) (qc := qc)
    hw64 hw192 hℓ L q j (W_cap + 8) hL hW8_100
    (P := P1) (sE := ssMir (scBase (.fst .v0)))
    (qE := otherE (.fst (.snd .v0)))
    (wE := toWireAtomicE (.snd (.snd .v0)))
    (Qw := fun _ _ => True)
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨sC, _⟩, _⟩)
      exact hp₁.2.1.1.1)
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) (htw.conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl)
  have hisSome := liftSessReE_caseOpt_sessOK (Q := fun (_ : Env (tTop :: Γ)) (_ : Bool) => True)
    (hinTr.conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (noGrow_sessOK (.bool false) rfl (fun _ _ _ => trivial))
    (noGrow_sessOK (.bool true) rfl (fun _ _ _ => trivial))
  have hbody := liftSessReE_and_sessOK hany hisSome
  have hc29 : L * (150 * ℓ + 2 ^ 28) + L * (150 * ℓ + 2 ^ 27) ≤ L * (300 * ℓ + 2 ^ 29) := by
    have h1 : 150 * ℓ + 2 ^ 28 + (150 * ℓ + 2 ^ 27) ≤ 300 * ℓ + 2 ^ 29 := by
      have : (2 : ℕ) ^ 28 + 2 ^ 27 ≤ 2 ^ 29 := by norm_num
      linarith
    have h2 : L * (150 * ℓ + 2 ^ 28) + L * (150 * ℓ + 2 ^ 27) =
        L * (150 * ℓ + 2 ^ 28 + (150 * ℓ + 2 ^ 27)) := by ring
    rw [h2]
    exact Nat.mul_le_mul_left L h1
  have hc20 : 40000 ≤ (2 : ℕ) ^ 20 := by norm_num
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) harg (hbody <~T le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by linarith)

/-- Helper bounding `tyDomBits (.prod .bool fig8CtT) ((), wireFig8CtShp W_cap nc)` under `Fits w nc`. -/
private theorem chalDom_dl_ij_weight_le {ℓ w W_cap nc : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnc : Fits w nc) :
    97 * (24 + tyDomBits ((fig8SmIface ℓ Pt).dom .dl) ((), wireFig8CtShp W_cap nc)) ≤
      873 * W_cap + 200000 := by
  have hb : bits nc ≤ 192 := (bits_le_of_fits (by omega) hnc).trans hw192
  dsimp only [fig8SmIface, CryptoGames.SM.smIface, fig8CtT, fig8HdrT, lctT, wireSaltCtT,
    wireFig8CtShp, wireBytesShp, PtT, B, U64, BV256, tyDomBits]
  linarith

/-- Helper extracting `.nat` leaf bounds `≤ natCap (j + 1)` from `.dl`/`.ij` challenger answers. -/
private theorem rr_bounds_of_f8AnsShp_dl_ij {ℓ j : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capTag : SMTag → ℕ) (g₀ : SMTag) (hg : g₀ = .dl ∨ g₀ = .ij) (y : ((fig8SmIface ℓ Pt).cod g₀).denote)
    (hs : Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod g₀)
      (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr g₀))) y) :
    match g₀ with
    | .dl | .ij => ∀ rr, y = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)
    | _ => True := by
  have hcap : fig8CapNat ≤ natCap (j + 1) := by
    dsimp only [fig8CapNat, natCap]
    exact (Nat.sub_le (2 ^ 60) 1).trans (Nat.le_add_right _ _)
  rcases hg with rfl | rfl
  · intro rr hy
    rw [hy] at hs
    exact ⟨hs.1.trans hcap, hs.2.1.trans hcap⟩
  · intro rr hy
    rw [hy] at hs
    exact ⟨hs.1.trans hcap, hs.2.1.trans hcap⟩

/-- `SessOK` for `semResyncAtomicC idA idB L qep T inpE` (`0 * n` dynamic work!). -/
theorem semResyncAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) (L qep T q j : ℕ)
    (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1)) (hTMfjFit : Fits w (T + maxForwardJumps))
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hTSk : T + maxForwardJumps ≤ skCap q)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (resyncInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) inpE)
      (fun _ x =>
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
        RawSnapsWF x.1.2.2.2 ∧
        Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) x.2.2.1 ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.1 ∧
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) x.2.2.2.2.2.2.1 ∧
        ∀ r, x.2.2.2.2.2.2.2 = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      Binp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (semResyncAtomicC idA idB L qep T inpE))
      (fun _ out =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.2.2.2)
      (Binp + L * (150 * ℓ + 2 ^ 27) + f8TightChalWeight w capTag .dl + 30000 * ℓ + 2 ^ 38) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (Nat.add_le_add_left (by decide) _) hnc3
  have hncjFit : Fits w (natCap j) :=
    fits_mono ((natCap_mono (Nat.le_succ j)).trans (Nat.le_add_right (natCap (j + 1)) 3)) hnc3
  have hlcLe : listCap q j ≤ listCap q (j + 1) := listCap_mono q (Nat.le_succ j)
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hLh400 : Fits w (400 * L_honest ℓ + 2 ^ 31) := by
    have hc : 400 * (6 * 10 ^ 6 + 2 ^ 22) + 2 ^ 31 < 2 ^ 64 := by norm_num
    have hle : 400 * L_honest ℓ + 2 ^ 31 ≤ 400 * (6 * 10 ^ 6 + 2 ^ 22) + 2 ^ 31 := by
      dsimp only [L_honest]; linarith
    exact lt_of_lt_of_le (lt_of_le_of_lt hle hc) h2pow
  have hc30_31 : (2 : ℕ) ^ 30 ≤ 2 ^ 31 := by norm_num
  have hLh100 : Fits w (100 * L_honest ℓ + 2 ^ 30) := fits_mono (by linarith) hLh400
  let postOut : (recvOutT ℓ Pt).denote → Prop := fun out =>
    Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
    RawSnapsWF out.2.2.2.2
  let BB : ℕ := L * (150 * ℓ + 2 ^ 27) + f8TightChalWeight w capTag .dl + 30000 * ℓ + 2 ^ 38
  dsimp only [semResyncAtomicC]
  rw [liftSessReC_bind]
  let P0 : Env (resyncInpT ℓ Pt :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
      RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) (envHd ρ₀).2.2.1 ∧
      Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.1 ∧
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₀).2.2.2.2.2.2.1 ∧
      ∀ r, (envHd ρ₀).2.2.2.2.2.2.2 = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)
  have hscrR : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (rsyR .v0))
      (fun _ opt => ∀ r, opt = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)) 0 :=
    noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2.2.2.2
  have hnoneR : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair (.some (.inl .unit)) (rsySC .v0)))
      (fun _ out => postOut out) BB :=
    (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩)
      exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb hp₀.2.1, hp₀.2.2.1⟩) <~ (Nat.zero_le _)
  let P1 : Env (kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ ((envHd ρ₁).1 ≤ natCap (j + 1) ∧ (envHd ρ₁).2.1 ≤ natCap (j + 1))
  -- `.query SMTag.dl (.pair (rsyQ .v1) (rsyC .v1))`
  have hdlArg : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1 (.ret (.pair (rsyQ .v1) (rsyC .v1)))
      (fun _ ve => Sat (aEnc ℓ Pt) (FI.dom .dl) ((), wireFig8CtShp (L_honest ℓ) (natCap j)) ve) 0 :=
    SessOK.ret A _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
        exact ⟨trivial, hp₁.1.2.2.2.2.2.1⟩)
      (fun _ _ _ => le_rfl)
  have hdlQry := (liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite
    .dl ((), wireFig8CtShp (L_honest ℓ) (natCap j)) rfl hdlArg).conseq
    (B' := 873 * L_honest ℓ + 200000 + f8TightChalWeight w capTag .dl)
    (fun _ h => h) (fun _ _ _ h => h) (by
      have hd := chalDom_dl_ij_weight_le (Pt := Pt) (ℓ := ℓ) (W_cap := L_honest ℓ) hw64 hw192 hncjFit
      linarith)
  let P2 : Env (.opt (smRrFullT ℓ Pt) :: kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₂ => P1 (envTl ρ₂) ∧ True
  have hscrDl : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam FI hw0 .v0)
      (fun _ opt => ∀ v : (smRrFullT ℓ Pt).denote, opt = some v → True) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ _ _ => trivial)
  have hnoneDl : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair (.some (.inl .unit)) (rsySC .v2)))
      (fun _ out => postOut out)
      (L * (150 * ℓ + 2 ^ 27) + 2271 * L_honest ℓ + 13000 * ℓ + 2 ^ 37) :=
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩)
      exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb hp₂.1.1.2.1, hp₂.1.1.2.2.1⟩) <~ (Nat.zero_le _)
  let P3 : Env (smRrFullT ℓ Pt :: .opt (smRrFullT ℓ Pt) :: kDecOutT ℓ Pt ::
      resyncInpT ℓ Pt :: Γ) → Prop := fun ρ₃ => P2 (envTl ρ₃) ∧ True
  have hscrSum : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P3
      (liftSessReE C K Dh encPt encT decT lam FI hw0 .v0)
      (fun _ v => (∀ x, v = .inl x → True) ∧ (∀ y, v = .inr y → True)) 0 :=
    noGrow_sessOK _ rfl (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
  have hinlSum : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ₄ : Env (.unit :: smRrFullT ℓ Pt :: .opt (smRrFullT ℓ Pt) ::
          kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ) => P3 (envTl ρ₄) ∧ True)
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair (.some (.inl .unit)) (rsySC .v4)))
      (fun _ out => postOut out)
      (L * (150 * ℓ + 2 ^ 27) + 2271 * L_honest ℓ + 13000 * ℓ + 2 ^ 37) :=
    (noGrow_sessOK _ rfl fun ρ₄ hp₄ _ => by
      rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩)
      exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb hp₄.1.1.1.1.2.1, hp₄.1.1.1.1.2.2.1⟩) <~ (Nat.zero_le _)
  let tAcc := Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))
  let P4 : Env (tAcc :: smRrFullT ℓ Pt :: .opt (smRrFullT ℓ Pt) ::
      kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ) → Prop := fun ρ₄ => P3 (envTl ρ₄) ∧ True
  have honAcc := onAcceptPureAtomicC_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (A := A) (qc := qc)
    hw64 hw192 hℓ L qep q j (L_honest ℓ)
    hL1 hqep hnc3 hLh100 (P := P4)
    (inpE := .pair (scBase (rsySC .v4)) (.pair (rsyQ .v4) (.pair (rsyW .v4) (.pair (.bool true)
            (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.snd (.snd (.snd .v3))) (.pair (rsyCi? .v4)
                    (.pair (rsyPk .v4) (rsyPq' .v4))))))))))
    (noGrow_sessOK _ rfl fun ρ₄ hp₄ _ => by
      rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨r0, _ | ⟨inp0, _⟩⟩⟩⟩⟩)
      dsimp only [P4, P3, P2, P1, P0, envHd, envTl] at hp₄
      dsimp only [scBase, rsySC, rsyQ, rsyW, rsyCi?, rsyPk, rsyPq',
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval, Env.get]
      have hp0 := hp₄.1.1.1.1
      exact ⟨hp0.2.1.1, len_le_of_sat_bytes32 hp0.2.2.2.1, hp₄.1.1.1.2.1, hp₄.1.1.1.2.2, hp0.2.2.2.2.1⟩)
  let tAccOut := Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)
  let P5 : Env (tAccOut :: tAcc :: smRrFullT ℓ Pt :: .opt (smRrFullT ℓ Pt) ::
      kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ) → Prop := fun ρ₅ =>
    P4 (envTl ρ₅) ∧
      (Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
        ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρ₅).1 ∧
       Sat (aEnc ℓ Pt) (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρ₅).2)
  have hkeptUpd := scUpdateKeptRecv_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    T q j (L_honest ℓ) hTMfjFit hnc1 hTSk hLh400
    (P := P5) (sCE := rsySC .v5) (qBE := rsyQ .v5) (cE := rsyC .v5) rfl rfl rfl
    (fun ρ₅ hp₅ => by
      rcases ρ₅ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨inp0, _⟩⟩⟩⟩⟩⟩)
      dsimp only [P5, P4, P3, P2, P1, P0, envHd, envTl] at hp₅
      dsimp only [rsySC, rsyC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.eval, Env.get]
      have hp0 := hp₅.1.1.1.1.1
      exact ⟨hp0.2.1.2.1, len_le_of_sat_bytes32 hp0.2.2.2.2.2.1.2.2.1.1⟩)
  have hretPack : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P5
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair (.fst .v0) (scMk (.snd .v0)
            (scUpdateKeptRecv idA idB T (rsySC .v5) (rsyQ .v5) (rsyC .v5))
            (scSent (rsySC .v5))
            (scSnaps (rsySC .v5)))))
      (fun _ out => postOut out)
      (2271 * L_honest ℓ + 13000 * ℓ + 2 ^ 37) := by
    dsimp only [scMk]
    have hrr0 := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P5)
      (Q := fun _ r =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) r)
      (.fst .v0) rfl (fun ρ₅ hp₅ _ => by rcases ρ₅ with (_ | ⟨_, _⟩); exact hp₅.2.1)
    have hb0 := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P5)
      (Q := fun _ b => Sat (aEnc ℓ Pt) (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b)
      (.snd .v0) rfl (fun ρ₅ hp₅ _ => by rcases ρ₅ with (_ | ⟨_, _⟩); exact hp₅.2.2)
    have hrest := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P5)
      (Q := fun _ p =>
        (Sat (aEnc ℓ Pt) (.list (sentEntryT ℓ Pt)) (simFullShp ℓ q (j + 1)).2.2.1 p.1 ∧
         Sat (aEnc ℓ Pt) (.list (snapT ℓ Pt)) (simFullShp ℓ q (j + 1)).2.2.2 p.2) ∧
        RawSnapsWF p.2)
      (.pair (scSent (rsySC .v5)) (scSnaps (rsySC .v5))) rfl
      (fun ρ₅ hp₅ _ => by
        rcases ρ₅ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨inp0, _⟩⟩⟩⟩⟩⟩)
        dsimp only [P5, P4, P3, P2, P1, P0, envHd, envTl] at hp₅
        dsimp only [scSent, scSnaps, rsySC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
          Expr.eval, Env.get]
        have hsFull := sat_simFullShp_succ_of_simFullShpAmb hp₅.1.1.1.1.1.2.1
        exact ⟨⟨hsFull.2.2.1, hsFull.2.2.2⟩, hp₅.1.1.1.1.1.2.2.1⟩)
    exact (liftSessReE_pair_sessOK hrr0
      (liftSessReE_pair_sessOK hb0 (liftSessReE_pair_sessOK hkeptUpd hrest))).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨hrr, hb, hk, hss, hwf⟩ => ⟨hrr, ⟨hb, hk, hss⟩, hwf⟩)
      (by linarith)
  have hinrSum := (liftSessReC_bind (w := w) C K Dh encPt encT decT lam FI hw0 (onAcceptPureAtomicC L qep
      (.pair (scBase (rsySC .v4)) (.pair (rsyQ .v4) (.pair (rsyW .v4) (.pair (.bool true) (.pair (.fst .v3)
                (.pair (.fst (.snd .v3)) (.pair (.snd (.snd (.snd .v3))) (.pair (rsyCi? .v4)
                      (.pair (rsyPk .v4) (rsyPq' .v4)))))))))))
    (.ret (.pair (.fst .v0) (scMk (.snd .v0) (scUpdateKeptRecv idA idB T (rsySC .v5) (rsyQ .v5) (rsyC .v5))
        (scSent (rsySC .v5))
        (scSnaps (rsySC .v5)))))).symm ▸
    (SessOK.bind (Qb := fun _ out => postOut out) honAcc hretPack).conseq
      (B' := L * (150 * ℓ + 2 ^ 27) + 2271 * L_honest ℓ + 13000 * ℓ + 2 ^ 37)
      (fun _ h => h) (fun _ _ _ h => h) (by linarith)
  have hsumDl := (liftSessReC_caseSum_qFree_sessOK (Q := fun (_ : Env (smRrFullT ℓ Pt :: .opt (smRrFullT ℓ Pt) ::
      kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ)) out => postOut out)
    rfl hscrSum hinlSum hinrSum) <~ (Nat.zero_add _).le
  have hcaseDl := (liftSessReC_caseOpt_sessOK
    (Qe := fun _ opt => ∀ v : (smRrFullT ℓ Pt).denote, opt = some v → True)
    (Q := fun (_ : Env (.opt (smRrFullT ℓ Pt) :: kDecOutT ℓ Pt :: resyncInpT ℓ Pt :: Γ)) out =>
      postOut out)
    hscrDl
    (hnoneDl.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hsumDl.conseq (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add _).le
  have hLhBound : 873 * L_honest ℓ + 200000 + 2271 * L_honest ℓ + 13000 * ℓ + 2 ^ 37 ≤ 30000 * ℓ + 2 ^ 38 := by
    dsimp only [L_honest]
    have hc : 873 * 2 ^ 22 + 200000 + 2271 * 2 ^ 22 + 2 ^ 37 ≤ 2 ^ 38 := by norm_num
    linarith
  have hsomeR := (liftSessReC_bind (w := w) C K Dh encPt encT decT lam FI hw0
    (.query SMTag.dl (.pair (rsyQ .v1) (rsyC .v1))) _).symm ▸ (SessOK.bind (Qb := fun _ out => postOut out)
      (hdlQry <~T le_rfl) hcaseDl).conseq
      (B' := BB)
      (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [BB]; linarith)
  have hcaseR := liftSessReC_caseOpt_sessOK
    (Qe := fun _ (opt : Option (kDecOutT ℓ Pt).denote) =>
      ∀ r, opt = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
    (Q := fun (_ : Env (resyncInpT ℓ Pt :: Γ)) out => postOut out)
    hscrR
    (hnoneR.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hsomeR.conseq (fun ρ₁ ⟨hp₀, hq⟩ => ⟨hp₀, hq (envHd ρ₁) rfl⟩) (fun _ _ _ h => h) le_rfl)
  exact (SessOK.bind (Qb := fun (_ : Env Γ) out => postOut out) hinp hcaseR).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by dsimp only [BB]; linarith)

/-- `SessOK` for `semFwdAnswerAtomicC idA idB L qep T inpE`
(`≤ Binp + L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 14000 * ℓ + max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + 2 ^ 38`). -/
theorem semFwdAnswerAtomicC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) (L qep T q j W_cap : ℕ)
    (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1)) (hTMfjFit : Fits w (T + maxForwardJumps))
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hTSk : T + maxForwardJumps ≤ skCap q)
    (hWio : Fits w (400 * W_cap + 2 ^ 31)) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fwdAnsInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) inpE)
      (fun _ x =>
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
        RawSnapsWF x.1.2.2.2 ∧
        x.2.2.1.length ≤ W_cap ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.2.1 ∧
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1)))
          x.2.2.2.2.2.2.2)
      Binp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (semFwdAnswerAtomicC idA idB L qep T inpE))
      (fun _ out =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.2.2.2)
      (Binp + L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 14000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + 2 ^ 38) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  have hL : Fits w L := fits_mono (by omega) hL1
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3
  have hc30_31 : (2 : ℕ) ^ 30 ≤ 2 ^ 31 := by norm_num
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by linarith) hWio
  let postOut : (recvOutT ℓ Pt).denote → Prop := fun out =>
    Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
    RawSnapsWF out.2.2.2.2
  dsimp only [semFwdAnswerAtomicC]
  rw [liftSessReC_bind, liftSessReC_bind, liftSessReC_bind]
  let P0 : Env (fwdAnsInpT ℓ Pt :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
      RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      (envHd ρ₀).2.2.1.length ≤ W_cap ∧
      Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.1 ∧
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₀).2.2.2.2.2.2.2
  -- Step 1: `Comp.ite (inTransitHonestE ...) (.query .dl ...) (.query .ij ...)`
  have hinTr := inTransitHonestE_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite L q j W_cap hL hWio
    (P := P0) (sCE := fwaSC .v0) (qBE := fwaQ .v0) (c'E := fwaC' .v0)
    (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.1)
    (noGrow_sessOK _ rfl (fun _ _ _ => trivial)) (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact len_le_of_sat_bytes32 hp₀.2.2.2.2.2.2.2.1.1)
  let Bchal : ℕ := 873 * W_cap + 200000 + max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij)
  have hdlArg : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0 (.ret (.pair (fwaQ .v0) (fwaC' .v0)))
      (fun _ ve => Sat (aEnc ℓ Pt) (FI.dom .dl) ((), wireFig8CtShp W_cap (natCap (j + 1))) ve) 0 :=
    SessOK.ret A _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ₀ hp₀ _ => by rcases ρ₀ with (_ | ⟨_, _⟩); exact ⟨trivial, hp₀.2.2.2.2.2⟩)
      (fun _ _ _ => le_rfl)
  have hdlQ := (liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite
    .dl ((), wireFig8CtShp W_cap (natCap (j + 1))) rfl hdlArg).conseq
    (B' := Bchal)
    (fun _ h => h) (fun _ y _ hs =>
      rr_bounds_of_f8AnsShp_dl_ij (j := j) capTag .dl (.inl rfl) y hs)
    (by
      have hd := chalDom_dl_ij_weight_le (Pt := Pt) (ℓ := ℓ) (W_cap := W_cap) hw64 hw192 hncFit
      have hm : f8TightChalWeight w capTag .dl ≤
          max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) := le_max_left _ _
      dsimp only [Bchal]; linarith)
  have hijQ := (liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite
    .ij ((), wireFig8CtShp W_cap (natCap (j + 1))) rfl hdlArg).conseq
    (B' := Bchal)
    (fun _ h => h) (fun _ y _ hs =>
      rr_bounds_of_f8AnsShp_dl_ij (j := j) capTag .ij (.inr rfl) y hs)
    (by
      have hd := chalDom_dl_ij_weight_le (Pt := Pt) (ℓ := ℓ) (W_cap := W_cap) hw64 hw192 hncFit
      have hm : f8TightChalWeight w capTag .ij ≤
          max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) := Nat.le_max_right _ _
      change 0 + 97 * (24 + tyDomBits ((fig8SmIface ℓ Pt).dom .dl)
        ((), wireFig8CtShp W_cap (natCap (j + 1)))) + f8TightChalWeight w capTag .ij ≤ Bchal
      dsimp only [Bchal]; linarith)
  have hchalIte := liftSessReC_ite_sessOK
    (Q := fun (_ : Env (fwdAnsInpT ℓ Pt :: Γ)) (y : Option (smRrFullT ℓ Pt).denote) =>
      ∀ rr, y = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1))
    hinTr
    (hdlQ.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hijQ.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
  -- Step 2: `onAnswerPureAtomicC`
  let P1 : Env (.opt (smRrFullT ℓ Pt) :: fwdAnsInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ ∀ rr, envHd ρ₁ = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)
  have honAns := onAnswerPureAtomicC_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (A := A) (qc := qc)
    hw64 hw192 hℓ L qep q j W_cap
    hL1 hqep hnc3 hW100 (P := P1)
    (inpE := .pair (scBase (fwaSC .v1)) (.pair (fwaQ .v1) (.pair (fwaW .v1) (.pair (fwaIsDel .v1)
            (.pair (fwaCi? .v1) (.pair (fwaPk .v1) (.pair (fwaPq' .v1) .v0)))))))
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨res0, _ | ⟨inp0, _⟩⟩)
      dsimp only [P1, P0, envHd, envTl] at hp₁
      dsimp only [scBase, fwaSC, fwaQ, fwaW, fwaIsDel, fwaCi?, fwaPk, fwaPq', Expr.v0, Expr.v1, Expr.eval, Env.get]
      exact ⟨hp₁.1.2.1.1, hp₁.1.2.2.2.1, hp₁.1.2.2.2.2.1, hp₁.2⟩)
  -- Step 3: final `.ret` with `keptNew = .ite (isResAcceptedE .v1) (scUpdateKeptRecv ...) (scKept sC2)`
  let tAnsOut := Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)
  let P2 : Env (tAnsOut :: .opt (smRrFullT ℓ Pt) :: fwdAnsInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧
      (Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
        ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρ₂).1 ∧
       Sat (aEnc ℓ Pt) (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρ₂).2)
  have hisAcc : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (isResAcceptedE .v1))
      (fun _ _ => True) 0 := noGrow_sessOK _ rfl (fun _ _ _ => trivial)
  have hkeptUpd := scUpdateKeptRecv_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    T q j W_cap hTMfjFit hnc1 hTSk hWio
    (P := P2) (sCE := fwaSC .v2) (qBE := fwaQ .v2) (cE := fwaC' .v2) rfl rfl rfl
    (fun ρ₂ hp₂ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨inp0, _⟩⟩⟩)
      dsimp only [P2, P1, P0, envHd, envTl] at hp₂
      dsimp only [fwaSC, fwaC', Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
      exact ⟨hp₂.1.1.2.1.2.1, len_le_of_sat_bytes32 hp₂.1.1.2.2.2.2.2.2.2.1.1⟩)
  have hkeptOld : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (scKept (fwaSC .v2)))
      (fun _ kp => Sat (aEnc ℓ Pt) (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q (j + 1), keptShp q (j + 1)) kp)
      (2271 * W_cap + 13000 * ℓ + 2 ^ 37) :=
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨inp0, _⟩⟩⟩)
      exact ⟨sat_keptShp_mono (Nat.le_succ j) hp₂.1.1.2.1.2.1.1,
        sat_keptShp_mono (Nat.le_succ j) hp₂.1.1.2.1.2.1.2⟩) <~ (Nat.zero_le _)
  have hkeptNew := liftSessReE_ite_sessOK hisAcc hkeptUpd hkeptOld
  have hretPack : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair (.fst .v0) (scMk (.snd .v0)
            (.ite (isResAcceptedE .v1) (scUpdateKeptRecv idA idB T (fwaSC .v2) (fwaQ .v2) (fwaC' .v2))
              (scKept (fwaSC .v2)))
            (scSent (fwaSC .v2))
            (scSnaps (fwaSC .v2)))))
      (fun _ out => postOut out)
      (2271 * W_cap + 13000 * ℓ + 2 ^ 37) := by
    dsimp only [scMk]
    have hrr0 := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2)
      (Q := fun _ r =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) r)
      (.fst .v0) rfl (fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2.1)
    have hb0 := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2)
      (Q := fun _ b => Sat (aEnc ℓ Pt) (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b)
      (.snd .v0) rfl (fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2.2)
    have hrest := noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P2)
      (Q := fun _ p =>
        (Sat (aEnc ℓ Pt) (.list (sentEntryT ℓ Pt)) (simFullShp ℓ q (j + 1)).2.2.1 p.1 ∧
         Sat (aEnc ℓ Pt) (.list (snapT ℓ Pt)) (simFullShp ℓ q (j + 1)).2.2.2 p.2) ∧
        RawSnapsWF p.2)
      (.pair (scSent (fwaSC .v2)) (scSnaps (fwaSC .v2))) rfl
      (fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨inp0, _⟩⟩⟩)
        have hsFull := sat_simFullShp_succ_of_simFullShpAmb hp₂.1.1.2.1
        exact ⟨⟨hsFull.2.2.1, hsFull.2.2.2⟩, hp₂.1.1.2.2.1⟩)
    exact (liftSessReE_pair_sessOK hrr0
      (liftSessReE_pair_sessOK hb0 (liftSessReE_pair_sessOK hkeptNew hrest))).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨hrr, hb, hk, hss, hwf⟩ => ⟨hrr, ⟨hb, hk, hss⟩, hwf⟩)
      (by linarith)
  have hLsum : L * (300 * ℓ + 2 ^ 29) + L * (150 * ℓ + 2 ^ 27) ≤ L * (450 * ℓ + 2 ^ 30) := by
    have h1 : 300 * ℓ + 2 ^ 29 + (150 * ℓ + 2 ^ 27) ≤ 450 * ℓ + 2 ^ 30 := by
      have : (2 : ℕ) ^ 29 + 2 ^ 27 ≤ 2 ^ 30 := by norm_num
      linarith
    have h2 : L * (300 * ℓ + 2 ^ 29) + L * (150 * ℓ + 2 ^ 27) =
        L * (300 * ℓ + 2 ^ 29 + (150 * ℓ + 2 ^ 27)) := by ring
    rw [h2]; exact Nat.mul_le_mul_left L h1
  have hc38 : (2 : ℕ) ^ 20 + 200000 + 6400 + 2 ^ 37 ≤ 2 ^ 38 := by norm_num
  exact (SessOK.bind (Qb := fun (_ : Env Γ) out => postOut out) hinp
    (SessOK.bind (Qb := fun (_ : Env (fwdAnsInpT ℓ Pt :: Γ)) out => postOut out) hchalIte
      (SessOK.bind (Qb := fun (_ : Env (.opt (smRrFullT ℓ Pt) :: fwdAnsInpT ℓ Pt :: Γ)) out =>
        postOut out) honAns hretPack))) <~
    (by dsimp only [Bchal]; linarith)

/-- Internal stepping-stone `SessOK` for `semFwdHookAtomicC`. -/
private theorem semFwdHookAtomicC_sessOK_of_knownSeed {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (L qep B_cap T Kc q j W_cap Bkdec : ℕ) (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1)) (hB : Fits w B_cap)
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hnc3 : Fits w (natCap (j + 1) + 3))
    (hTSk : T + maxForwardJumps ≤ skCap q) (hBnc : B_cap ≤ natCap (j + 1)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hkdec : KnownSeedSpec (hw0 := by omega) A qc idA idB L Kc B_cap q j Bkdec)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fwdHookInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) inpE)
      (fun _ x =>
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
        RawSnapsWF x.1.2.2.2 ∧
        x.2.2.1.length ≤ W_cap ∧
        (x.2.2.2.1 = true → Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) x.2.2.1 ∧
          Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1)))
            x.2.2.2.2.2.2.2.2) ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.2.1 ∧
        (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 →
          Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1)))
          x.2.2.2.2.2.2.2.2)
      Binp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (semFwdHookAtomicC idA idB L qep B_cap T Kc inpE))
      (fun _ out =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.2.2.2)
      (Binp + L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        Bkdec + 2 ^ 40) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  have hL : Fits w L := fits_mono (by omega) hL1
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have hc30_31 : (2 : ℕ) ^ 30 ≤ 2 ^ 31 := by norm_num
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by linarith) hWio
  let postOut : (recvOutT ℓ Pt).denote → Prop := fun out =>
    Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
    RawSnapsWF out.2.2.2.2
  let Btotal : ℕ := L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bkdec + 2 ^ 40
  dsimp only [semFwdHookAtomicC]
  rw [liftSessReC_bind]
  let P0 : Env (fwdHookInpT ℓ Pt :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧
      RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      (envHd ρ₀).2.2.1.length ≤ W_cap ∧
      ((envHd ρ₀).2.2.2.1 = true → Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) (envHd ρ₀).2.2.1 ∧
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1)))
          (envHd ρ₀).2.2.2.2.2.2.2.2) ∧
      Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.1 ∧
      (∀ c0, (envHd ρ₀).2.2.2.2.2.2.2.1 = some c0 →
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1)))
        (envHd ρ₀).2.2.2.2.2.2.2.2
  have hscrHon : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (fwhHonest .v0))
      (fun _ opt => ∀ c0, opt = some c0 →
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) 0 :=
    noGrow_sessOK (fwhHonest .v0) rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩)
      simp only [fwhHonest, Expr.eval, Expr.v0, Env.get_cons_zero]
      exact hp₀.2.2.2.2.2.2.1
  -- `fwhHonest = none` -> `semFwdAnswerAtomicC`
  have hnoneHon : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReC C K Dh encPt encT decT lam FI hw0 (semFwdAnswerAtomicC idA idB L qep T (fwhToAnsInp .v0)))
      (fun _ out => postOut out) Btotal :=
    (semFwdAnswerAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite
      L qep T q j W_cap hL1 hqep hTMfjFit hnc3 hTSk hWio
      (P := P0) (inpE := fwhToAnsInp .v0)
      (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨x, _⟩)
        exact ⟨hp₀.2.1, hp₀.2.2.1, hp₀.2.2.2.1, hp₀.2.2.2.2.2.1, hp₀.2.2.2.2.2.2.2⟩)) <~
      (by
        have hc38_40 : (2 : ℕ) ^ 38 ≤ 2 ^ 40 := by norm_num
        dsimp only [Btotal]; linarith)
  -- `fwhHonest = some c0`
  let P1 : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₁)
  -- Guard `(.and (.not (eqFig8CAtomicE .v0 (fwhC' .v1))) (.and (fwhIsDel .v1) (.not (mSafeInjE ...))))`
  have heqC := eqFig8CAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite) W_cap hW100
    (P := P1) (c1 := .v0) (c2 := fwhC' .v1)
    (noGrow_sessOK .v0 rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨c0, _⟩)
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
      exact len_le_of_sat_bytes32 hp₁.2.2.2.1.1)
    (noGrow_sessOK (fwhC' .v1) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
      have hc'Sat : Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt))
          (wireFig8CtShp W_cap (natCap (j + 1))) x.2.2.2.2.2.2.2.2 := hp₁.1.2.2.2.2.2.2.2
      simp only [fwhC', Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      exact len_le_of_sat_bytes32 hc'Sat.2.2.1.1)
  have hisDel1 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (fwhIsDel .v1))
      (fun ρ₁ b => b = true → (envHd (envTl ρ₁)).2.2.2.1 = true) 0 :=
    noGrow_sessOK (fwhIsDel .v1) rfl fun ρ₁ _ _ hb => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩)
      simp only [fwhIsDel, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hb
      exact hb
  have hncj3 : Fits w (natCap j + 3) := fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  have hsafe := mSafeInjE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I := FI)
    (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc)
    q j hncj3 (P := P1) (sE := ssMir (scBase (fwhSC .v1)))
    (noGrow_sessOK (P := P1) (ssMir (scBase (fwhSC .v1))) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
      have hm : Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q j) x.1.1.1 := hp₁.1.2.1.1.1
      simp only [ssMir, scBase, fwhSC, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]
      exact hm)
  have hguard := (liftSessReE_and_sessOK (liftSessReE_not_sessOK (Q := fun _ _ => True) heqC)
    (liftSessReE_and_sessOK hisDel1 (liftSessReE_not_sessOK (Q := fun _ _ => True) hsafe))).conseq
    (B' := 150 * ℓ + 2 ^ 28)
    (Q' := fun (ρ₁ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ)) b =>
      b = true → (envHd (envTl ρ₁)).2.2.2.1 = true)
    (fun _ h => h) (fun _ _ _ ⟨_, b2, hbEq, _, ⟨b21, _, hb2Eq, h21, _⟩⟩ hb => by
      rw [hbEq] at hb
      have hb2 : b2 = true := (Bool.and_eq_true _ _).mp hb |>.2
      rw [hb2Eq] at hb2
      exact h21 ((Bool.and_eq_true _ _).mp hb2 |>.1))
    (by linarith)
  -- `then` branch (`isDel = true`!): `evalCKSAtomicC` + `semResyncAtomicC`
  let P1del : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P1 ρ₁ ∧ (envHd (envTl ρ₁)).2.2.2.1 = true
  have hevalCK := evalCKSAtomicC_sessOK_of_knownSeed hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    L B_cap T Kc q j Bkdec hL hB hTMfjFit hnc1 hTSk hBnc hkdec
    (P := P1del)
    (inpE := .pair (fwhSC .v1) (.pair (fwhQ .v1) (.pair (fwhW .v1) (.pair .v0 (fwhC' .v1)))))
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨c0, _ | ⟨inp0, _⟩⟩)
      obtain ⟨hwHon, hc'Hon⟩ := hp₁.1.1.2.2.2.2.1 hp₁.2
      exact ⟨hp₁.1.1.2.1, hp₁.1.1.2.2.1, hwHon, hp₁.1.2, hc'Hon⟩)
  let P2ck : Env (.opt (.opt (kDecOutT ℓ Pt)) :: fig8CtT (ℓ := ℓ) (Pt := Pt) ::
      fwdHookInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P1del (envTl ρ₂) ∧
      ∀ inner r, envHd ρ₂ = some inner → inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)
  have hscrCK : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2ck
      (liftSessReE C K Dh encPt encT decT lam FI hw0 .v0)
      (fun _ opt => ∀ inner : Option (kDecOutT ℓ Pt).denote, opt = some inner →
        ∀ r, inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)) 0 :=
    noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _⟩)
      exact fun inner h1 r h2 => hp₂.2 inner r h1 h2
  have hnoneCK : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2ck
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair (.some (.inl .unit)) (fwhSC .v2)))
      (fun _ out => postOut out)
      (L * (150 * ℓ + 2 ^ 27) + f8TightChalWeight w capTag .dl + 30000 * ℓ + 2 ^ 38) :=
    (noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩)
      exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb hp₂.1.1.1.2.1, hp₂.1.1.1.2.2.1⟩) <~ (Nat.zero_le _)
  let P3ck : Env (.opt (kDecOutT ℓ Pt) :: .opt (.opt (kDecOutT ℓ Pt)) ::
      fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ) → Prop := fun ρ₃ =>
    P2ck (envTl ρ₃) ∧ ∀ r, envHd ρ₃ = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)
  have hresync := (semResyncAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite
    L qep T q j hL1 hqep hTMfjFit hnc3 hTSk (P := P3ck)
    (inpE := .pair (fwhSC .v3) (.pair (fwhQ .v3) (.pair (fwhW .v3) (.pair (fwhCi? .v3)
            (.pair (fwhPk .v3) (.pair (fwhPq' .v3) (.pair .v2 .v0)))))))
    (noGrow_sessOK _ rfl fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨rOpt, _ | ⟨_, _ | ⟨c0, _ | ⟨inp0, _⟩⟩⟩⟩)
      have hp1d := hp₃.1.1
      obtain ⟨hwHon, _⟩ := hp1d.1.1.2.2.2.2.1 hp1d.2
      exact ⟨hp1d.1.1.2.1, hp1d.1.1.2.2.1, hwHon, hp1d.1.1.2.2.2.2.2.1, hp1d.1.2, hp₃.2⟩)).conseq
    (B' := L * (150 * ℓ + 2 ^ 27) + f8TightChalWeight w capTag .dl + 30000 * ℓ + 2 ^ 38)
    (fun _ h => h) (fun _ _ _ h => h) (by linarith)
  have hcaseCK := liftSessReC_caseOpt_sessOK
    (Qe := fun (_ : Env (.opt (.opt (kDecOutT ℓ Pt)) :: fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ))
      (opt : Option (Option (kDecOutT ℓ Pt).denote)) =>
      ∀ inner, opt = some inner → ∀ r, inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
    (Q := fun (_ : Env (.opt (.opt (kDecOutT ℓ Pt)) ::
      fig8CtT (ℓ := ℓ) (Pt := Pt) :: fwdHookInpT ℓ Pt :: Γ)) out => postOut out)
    hscrCK
    (hnoneCK.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hresync.conseq (fun ρ₃ ⟨hp₂, hq⟩ => ⟨hp₂, hq (envHd ρ₃) rfl⟩) (fun _ _ _ h => h) le_rfl)
  let Binner : ℕ := L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bkdec + 2 ^ 39 + 2 ^ 38
  have hLsum : L * (150 * ℓ + 2 ^ 28) + L * (150 * ℓ + 2 ^ 27) ≤ L * (450 * ℓ + 2 ^ 30) := by
    have h1 : 150 * ℓ + 2 ^ 28 + (150 * ℓ + 2 ^ 27) ≤ 450 * ℓ + 2 ^ 30 := by
      have hc28_30 : (2 : ℕ) ^ 28 + 2 ^ 27 ≤ 2 ^ 30 := by norm_num
      linarith
    have h2 : L * (150 * ℓ + 2 ^ 28) + L * (150 * ℓ + 2 ^ 27) =
        L * (150 * ℓ + 2 ^ 28 + (150 * ℓ + 2 ^ 27)) := by ring
    rw [h2]; exact Nat.mul_le_mul_left L h1
  have hdlLe : f8TightChalWeight w capTag .dl ≤
      max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) := le_max_left _ _
  have hthenBr := (liftSessReC_bind (w := w) C K Dh encPt encT decT lam FI hw0 (evalCKSAtomicC idA idB L B_cap T Kc
      (.pair (fwhSC .v1) (.pair (fwhQ .v1) (.pair (fwhW .v1) (.pair .v0 (fwhC' .v1)))))) _).symm ▸
    (SessOK.bind (Qb := fun _ out => postOut out) hevalCK hcaseCK).conseq (B' := Binner)
      (fun _ h => h) (fun _ _ _ h => h)
      (by dsimp only [Binner]; linarith)
  -- `else` branch -> `semFwdAnswerAtomicC`
  have helseBr : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReC C K Dh encPt encT decT lam FI hw0 (semFwdAnswerAtomicC idA idB L qep T (fwhToAnsInp .v1)))
      (fun _ out => postOut out)
      Binner :=
    (semFwdAnswerAtomicC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite
      L qep T q j W_cap hL1 hqep hTMfjFit hnc3 hTSk hWio
      (P := P1) (inpE := fwhToAnsInp .v1)
      (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨x, _⟩⟩)
        exact ⟨hp₁.1.2.1, hp₁.1.2.2.1, hp₁.1.2.2.2.1, hp₁.1.2.2.2.2.2.1, hp₁.1.2.2.2.2.2.2.2⟩)) <~
      (by dsimp only [Binner]; linarith)
  have hsomeHon :=
    (liftSessReC_ite_sessOK (Q := fun _ out => postOut out) hguard
      (hthenBr.conseq (fun _ ⟨h1, h2⟩ => ⟨h1, h2 rfl⟩) (fun _ _ _ h => h) le_rfl)
      (helseBr.conseq (fun _ ⟨h1, _⟩ => h1) (fun _ _ _ h => h) le_rfl)).conseq
      (B' := Btotal)
      (fun _ h => h) (fun _ _ _ h => h)
      (by
        have hc40 : (2 : ℕ) ^ 28 + 2 ^ 39 + 2 ^ 38 ≤ 2 ^ 40 := by norm_num
        dsimp only [Binner, Btotal]; linarith)
  have hcaseHon := liftSessReC_caseOpt_sessOK
    (Qe := fun _ opt => ∀ c0, opt = some c0 →
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
    (Q := fun (_ : Env (fwdHookInpT ℓ Pt :: Γ)) out => postOut out)
    hscrHon
    (hnoneHon.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (hsomeHon.conseq (fun ρ₁ ⟨hp₀, hq⟩ => ⟨hp₀, hq (envHd ρ₁) rfl⟩) (fun _ _ _ h => h) le_rfl)
  exact (SessOK.bind (Qb := fun (_ : Env Γ) out => postOut out) hinp hcaseHon) <~
    (by dsimp only [Btotal]; linarith)

/-- Relational `SessOK` rule for `mkCE honestCE tE T?E lctE` proving any relational predicate `Qc`
closed under both `honestCE` (`some c0`) and fallback `((t, T?), lct)`. -/
theorem mkCE_pred_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (Qc : Env Γ → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    {honestCE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {tE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat}
    {T?E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt PtT)}
    {lctE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (lctT (ℓ := ℓ) (Pt := Pt))}
    {Bh Bfb : ℕ} (hhon : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) honestCE)
      (fun ρ c? => ∀ c, c? = some c → Qc ρ c) Bh)
    (hfb : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.pair (.pair tE T?E) lctE))
      Qc Bfb) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (mkCE honestCE tE T?E lctE))
      Qc (Bh + Bfb + 16000) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  dsimp only [mkCE, eLet]
  have harg := liftSessReE_pair_sessOK hhon hfb
  let tTop := Ty.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (∀ c, (envHd ρ₁).1 = some c → Qc (envTl ρ₁) c) ∧ Qc (envTl ρ₁) (envHd ρ₁).2
  have hscrut : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.fst .v0))
      (fun ρ₁ c? => ∀ c, c? = some c → Qc (envTl ρ₁) c) 0 :=
    noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1
  have hnone : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.snd .v0))
      (fun ρ₁ c' => Qc (envTl ρ₁) c') 16000 :=
    (noGrow_sessOK _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2) <~ (Nat.zero_le _)
  let P2 : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ Qc (envTl (envTl ρ₂)) (envHd ρ₂)
  have hsalt := (lctSaltEqOfLctAtomicE_poly_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (A := A) (qc := qc) hw64 hw192
    (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc)
      (P := P2) (Q := fun _ _ => True) .v0 (by rfl) (fun _ _ _ => trivial))
    (noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc)
      (P := P2) (Q := fun _ _ => True) (.snd (.snd .v1)) (by rfl) (fun _ _ _ => trivial))) <~T (by omega : 0 + 0 + 16000 ≤ 16000)
  have hthen : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam FI hw0 .v0)
      (fun ρ₂ c' => Qc (envTl (envTl ρ₂)) c') 0 :=
    noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2
  have helse : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P2
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.snd .v1))
      (fun ρ₂ c' => Qc (envTl (envTl ρ₂)) c') 0 :=
    noGrow_sessOK _ rfl fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2
  have hsome := (liftSessReE_ite_sessOK
    (Q := fun (ρ₂ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ)) c' =>
      Qc (envTl (envTl ρ₂)) c')
    hsalt hthen helse) <~ (by omega : 16000 + 0 ≤ 16000)
  have hcase := (liftSessReE_caseOpt_sessOK (Q := fun (ρ₁ : Env (tTop :: Γ)) c' => Qc (envTl ρ₁) c')
    hscrut hnone hsome) <~ (by omega : 0 + 16000 ≤ 16000)
  exact (liftSessReE_letE_sessOK (Qb := Qc) harg hcase).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

private theorem honestBytesShp_eq_wire (ℓ : ℕ) :
    honestBytesShp ℓ = wireBytesShp (L_honest ℓ) :=
  (show ∀ m : ℕ, ((m + 31) / 32, 9 * m + 1) = wireBytesShp m from fun _ => rfl) (L_honest ℓ)

private theorem honestFig8CtShp_eq_wire (ℓ : ℕ) {Pt : Type} (nc : ℕ) :
    honestFig8CtShp (Pt := Pt) ℓ nc = wireFig8CtShp (L_honest ℓ) nc := by
  dsimp only [honestFig8CtShp, wireFig8CtShp]
  rw [honestBytesShp_eq_wire]

private theorem wireFig8CtShp_of_mono {ℓ W₁ W₂ nc₁ nc₂ : ℕ} {Pt : Type} [BitCodec Pt]
    {c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W₁ nc₁) c0)
    (hW : W₁ ≤ W₂) (hnc : nc₁ ≤ nc₂) :
    Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W₂ nc₂) c0 := by
  have hwb1 : (W₁ + 31) / 32 ≤ (W₂ + 31) / 32 := Nat.div_le_div_right (by omega)
  have hwb2 : 9 * W₁ + 1 ≤ 9 * W₂ + 1 := by omega
  exact ⟨⟨h.1.1.trans hnc, h.1.2⟩, h.2.1.trans hnc,
    ⟨⟨h.2.2.1.1.1.trans hwb1, h.2.2.1.1.2.trans hwb2⟩, h.2.2.1.2⟩, h.2.2.2⟩

/-- Internal stepping-stone `SessOK` for `recvSameBranchAtomicC`. -/
private theorem recvSameBranchAtomicC_sessOK_of_knownSeed {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (L qep B_cap T Kc q j W_cap Bkdec : ℕ) (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1)) (hB : Fits w B_cap)
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hnc3 : Fits w (natCap (j + 1) + 3))
    (hTSk : T + maxForwardJumps ≤ skCap q) (hBnc : B_cap ≤ natCap (j + 1)) (hLhLe : L_honest ℓ ≤ W_cap)
    (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hkdec : KnownSeedSpec (hw0 := by omega) A qc idA idB L Kc B_cap q j Bkdec)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (recvSameInpT ℓ Pt)} {Binp : ℕ}
    (hinp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) inpE)
      (fun _ x =>
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
        RawSnapsWF x.1.2.2.2 ∧
        x.2.2.1.length ≤ W_cap ∧
        (x.2.2.2.1 = true → x.2.2.1.length ≤ L_honest ℓ) ∧
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.1.1 ∧
        x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
        x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
        (∀ c0, x.2.2.2.2.2.1 = some c0 →
          Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0))
      Binp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (recvSameBranchAtomicC idA idB L qep B_cap T Kc inpE))
      (fun _ out =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.2.2.2)
      (Binp + L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        Bkdec + 2 ^ 40 + 2 ^ 20) := by
  let hw0 : 0 < w := by omega
  let FI := fig8SmIface ℓ Pt
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  let postOut : (recvOutT ℓ Pt).denote → Prop := fun out =>
    Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
    Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
    RawSnapsWF out.2.2.2.2
  dsimp only [recvSameBranchAtomicC]
  rw [liftSessReC_bind]
  let P0 : Env (recvSameInpT ℓ Pt :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧
      RawSnapsWF (envHd ρ₀).1.2.2.2 ∧
      (envHd ρ₀).2.2.1.length ≤ W_cap ∧
      ((envHd ρ₀).2.2.2.1 = true → (envHd ρ₀).2.2.1.length ≤ L_honest ℓ) ∧
      Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.1.1 ∧
      (envHd ρ₀).2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
      (envHd ρ₀).2.2.2.2.1.2.2.2.2.2.1.1.length ≤ (envHd ρ₀).2.2.1.length ∧
      (∀ c0, (envHd ρ₀).2.2.2.2.2.1 = some c0 →
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
  have hcs0 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)))
      (fun _ cs => Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) cs) 0 :=
    noGrow_sessOK _ (by rfl) fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨x, _⟩)
      dsimp only [P0, envHd, envTl] at hp₀
      let b0 : Bool := x.2.1
      change Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j))
        (if b0 = true then x.1.1.2.2.2.2.2.1.2 else x.1.1.2.2.2.2.2.1.1)
      cases b0
      · exact hp₀.2.1.1.2.2.2.2.2.1.1
      · exact hp₀.2.1.1.2.2.2.2.2.1.2
  have hgE := getChainDE_sessOK hw64 (natCap j) hcs0 (noGrow_sessOK (rsmCi .v0) rfl (fun _ _ _ => trivial))
  have hrej := ghostRejectsE_sessOK hw64 (hgE <~T le_rfl)
    (noGrow_sessOK (poI (rsmParsed .v0)) rfl (fun _ _ _ => trivial))
  let Bfwd : ℕ := L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
    max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) + Bkdec + 2 ^ 40 + 16000
  have hrejBr : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReE C K Dh encPt encT decT lam FI hw0 (.pair (.some (.inl .unit)) (rsmSC .v0)))
      (fun _ out => postOut out) Bfwd :=
    (noGrow_sessOK _ rfl fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩)
      exact ⟨trivial, sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp hp₀.2.1),
        hp₀.2.2.1⟩) <~ (Nat.zero_le _)
  let Qc : Env (recvSameInpT ℓ Pt :: Γ) → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun ρ₀ c' =>
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
      ((envHd ρ₀).2.2.2.1 = true →
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c')
  have hgT := liftSessReE_fst_sessOK (Q₁ := fun _ t => t ≤ natCap (j + 1))
    (liftSessReE_snd_sessOK (Q₂ := fun _ (p : ℕ × ℕ × List ℕ) => p.1 ≤ natCap j) hgE (fun _ g hg => hg.2.1))
    (fun _ p hp => hp.trans hncLe)
  have hfb := (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hgT
      (noGrow_sessOK (P := P0) (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) op)
        (poT? (rsmParsed .v0)) rfl (fun _ _ _ => sat_optPt hPt _)))
    (noGrow_sessOK (P := P0)
      (Q := fun ρ₀ (lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd ρ₀).2.2.1.length)
      (poLct (rsmParsed .v0)) rfl fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨x, _⟩)
        simp only [poLct, rsmParsed, Expr.eval, Expr.v0, Env.get_cons_zero]
        exact ⟨hp₀.2.2.2.2.2.2.1, hp₀.2.2.2.2.2.2.2.1⟩)).conseq
    (Q' := Qc) (fun _ h => h)
    (fun ρ₀ c' hp₀ ⟨⟨ht1, hT1⟩, hlct1, hlctLen⟩ => by
      rcases ρ₀ with (_ | ⟨x, _⟩)
      refine ⟨⟨⟨ht1, hT1⟩, hlct1, ⟨sat_bytes32_of_len_le (hlctLen.trans hp₀.2.2.2.1), sat_u64 _⟩,
        sat_bv256 _⟩, fun hdel => ?_⟩
      exact ⟨⟨ht1, hT1⟩, hlct1,
        ⟨sat_bytes32_of_len_le (hlctLen.trans (hp₀.2.2.2.2.1 hdel)), sat_u64 _⟩, sat_bv256 _⟩)
    (by omega : (0 + 0 + 0) + 0 ≤ 0)
  have hmkC := (mkCE_pred_sessOK hw64 hw192 Qc
    (noGrow_sessOK (rsmHonest .v0) rfl fun ρ₀ hp₀ _ c0 hc0 => by
      rcases ρ₀ with (_ | ⟨x, _⟩)
      have hs0 := hp₀.2.2.2.2.2.2.2.2 c0 hc0
      have hsW : Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt))
          (wireFig8CtShp (L_honest ℓ) (natCap j)) c0 :=
        (honestFig8CtShp_eq_wire ℓ (natCap j)) ▸ hs0
      exact ⟨wireFig8CtShp_of_mono hsW hLhLe hncLe,
        fun _ => (honestFig8CtShp_eq_wire ℓ (natCap (j + 1))).symm ▸
          wireFig8CtShp_of_mono hsW le_rfl hncLe⟩)
    hfb) <~ (by omega : 0 + 0 + 16000 ≤ 16000)
  have hz := fun {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ t) (hng : noGrowE e = true) =>
    noGrow_sessOK (A := A) (WD := spqrSiteD1600 (w := w) hw0 qc) (P := P0) (Q := fun ρ₀ v => v = e.eval ρ₀) e hng
      (fun ρ₀ _ _ => (rfl : e.eval ρ₀ = e.eval ρ₀))
  have hfwdInp := (liftSessReE_pair_sessOK (hz (rsmSC .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmQ .v0) rfl)
      (liftSessReE_pair_sessOK (hz (rsmW .v0) rfl) (liftSessReE_pair_sessOK (hz (rsmIsDel .v0) rfl)
          (liftSessReE_pair_sessOK (hz (.some (rsmCi .v0)) rfl)
            (liftSessReE_pair_sessOK (hz (poPk (rsmParsed .v0)) rfl)
              (liftSessReE_pair_sessOK (hz (poPq' (rsmParsed .v0)) rfl)
                (liftSessReE_pair_sessOK (hz (rsmHonest .v0) rfl) hmkC)))))))).conseq
    (Q' := fun (_ : Env (recvSameInpT ℓ Pt :: Γ)) (y : (fwdHookInpT ℓ Pt).denote) =>
      Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) y.1 ∧
      RawSnapsWF y.1.2.2.2 ∧
      y.2.2.1.length ≤ W_cap ∧
      (y.2.2.2.1 = true → Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) y.2.2.1 ∧
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1)))
          y.2.2.2.2.2.2.2.2) ∧
      Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y.2.2.2.2.2.2.1 ∧
      (∀ c0, y.2.2.2.2.2.2.2.1 = some c0 →
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1)))
        y.2.2.2.2.2.2.2.2)
    (fun _ h => h) (fun ρ₀ y hp₀ ⟨hsEq, _, hwEq, hdelEq, _, _, hpqEq, hhonEq, hcWire, hcHon⟩ => by
      rcases ρ₀ with (_ | ⟨x, _⟩)
      dsimp only [P0, envHd, envTl] at hp₀
      dsimp only [rsmSC, rsmW, rsmIsDel, poPq', rsmParsed, rsmHonest,
        Expr.eval, Expr.v0, Env.get] at hsEq hwEq hdelEq hpqEq hhonEq
      rw [hsEq, hwEq, hdelEq, hpqEq, hhonEq]
      exact ⟨sat_simFullShpAmb_of_simFullShp hp₀.2.1, hp₀.2.2.1, hp₀.2.2.2.1,
        fun hdel => ⟨sat_bytes32_of_len_le (hp₀.2.2.2.2.1 hdel), hcHon hdel⟩,
        hp₀.2.2.2.2.2.1, hp₀.2.2.2.2.2.2.2.2, hcWire⟩)
    (by simp only [Nat.zero_add]; exact le_rfl)
  have hfwdBr : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReC C K Dh encPt encT decT lam FI hw0 (semFwdHookAtomicC idA idB L qep B_cap T Kc _))
      (fun _ out => postOut out) Bfwd :=
    (semFwdHookAtomicC_sessOK_of_knownSeed hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite
      L qep B_cap T Kc q j W_cap Bkdec hL1 hqep hB hTMfjFit hnc3 hTSk hBnc hWio hkdec
      hfwdInp) <~
      (by dsimp only [Bfwd]; linarith)
  have hite := liftSessReC_ite_sessOK (Q := fun (_ : Env (recvSameInpT ℓ Pt :: Γ)) out => postOut out) hrej
    (hrejBr.conseq (fun _ ⟨h, _⟩ => h) (fun _ _ _ h => h) le_rfl)
    (hfwdBr.conseq (fun _ ⟨h, _⟩ => h) (fun _ _ _ h => h) le_rfl)
  exact (SessOK.bind (Qb := fun (_ : Env Γ) out => postOut out) hinp hite) <~
    (by
      have hc20 : 16000 ≤ (2 : ℕ) ^ 20 := by norm_num
      dsimp only [Bfwd]; linarith)

/-- Dynamic work budget of `knownSeedDecryptAtomicFastC` on honest `deliver` wires (`0 * n`). -/
@[expose] def knownSeedBudget (ℓ w L Kc : ℕ) : ℕ :=
  2500 * L_honest ℓ + L * (3 * w + 2 ^ 37) + (Kc + 1) * (w + 2 ^ 20) + 3 * w + 2 ^ 37


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "f8BaseI" => sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "f8ReFn" => sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
local notation "lF8E" => liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "lF8C" => liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Unconditional discharge of `KnownSeedSpec` from `OuterDFSimCryptoSOK.knownSeedDecryptAtomicFastC_sessOK`
in both Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`). -/
private theorem knownSeedSpec_of_crypto [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (f8BaseI) (f8ReFn (by omega))))
 (qc : QueryCode (f8BaseI))
 (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc)
 (idA idB : IdentityKey) (L Kc B_cap q j : ℕ)
 (hL64 : L + 1 < 2 ^ 64) (hKc64 : Kc < 2 ^ 64) (hB64 : B_cap < 2 ^ 64)
 (hnc62 : natCap j ≤ 2 ^ 62) :
    KnownSeedSpec (hw0 := by omega) A qc idA idB L Kc B_cap q j (knownSeedBudget ℓ w L Kc) := by
  intro Γ P snapsE qBE tE wE c'E _ _ _ _ _ hsn0 hq0 ht0 hw0_ok hc'0
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
  have hbC : Fits w (400 * (L_honest ℓ + 8) + 2 ^ 31) := by
    have hc : 400 * (6 * 10 ^ 6 + 2 ^ 22 + 8) + 2 ^ 31 < (2 : ℕ) ^ 64 := by norm_num
    have hle : 400 * (L_honest ℓ + 8) + 2 ^ 31 ≤ 400 * (6 * 10 ^ 6 + 2 ^ 22 + 8) + 2 ^ 31 := by
      dsimp only [L_honest]; linarith
    exact lt_of_lt_of_le (lt_of_le_of_lt hle hc) h2pow
  have hbW : Fits w (400 * L_honest ℓ + 2 ^ 31) := fits_mono (by linarith) hbC
  have hsn : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) snapsE)
      (fun _ snaps => ∀ e ∈ snaps.take L, SnapEntryWF e) 0 :=
    hsn0.conseq (fun _ h => h)
      (fun _ snaps _ ⟨hsat, hwf⟩ e he =>
        let heMem := List.mem_of_mem_take he
        ⟨(hsat.2 e heMem).2.1.trans hnc62, hwf e heMem⟩)
      le_rfl
  have ht := ht0 <~T le_rfl
  have hw := hw0_ok.conseq (fun _ h => h) (fun _ _ _ hs => len_le_of_sat_bytes32 hs) le_rfl
  have hc' := hc'0.conseq (fun _ h => h) (fun _ _ _ hs => len_le_of_sat_bytes32 hs.2.2.1.1) le_rfl
  exact (knownSeedDecryptAtomicFastC_sessOK hw64 hw192 hPt hℓ hbW hbC hL64 hKc64 hB64
    A qc hCrypto idA idB snapsE qBE tE wE c'E hsn hq0 ht hw hc').conseq
    (fun _ h => h) (fun _ _ _ hy inner r h1 h2 => ⟨(hy inner r h1 h2).1, (hy inner r h1 h2).2.1⟩)
    (by dsimp only [knownSeedBudget]; linarith)

/-- **Zero-residual `SessOK` step walk for `semFwdHookAtomicC idA idB L qep B_cap T Kc inpE`**. -/
theorem semFwdHookAtomicC_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (A : AnsPred (reSampI (f8BaseI) (f8ReFn (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc)
 (L qep B_cap T Kc q j W_cap : ℕ)
 (hL64 : L + 1 < 2 ^ 64) (hKc64 : Kc < 2 ^ 64) (hB64 : B_cap < 2 ^ 64)
 (hnc62 : natCap j ≤ 2 ^ 62)
 (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1)) (hB : Fits w B_cap)
 (hTMfjFit : Fits w (T + maxForwardJumps))
 (hnc3 : Fits w (natCap (j + 1) + 3))
 (hTSk : T + maxForwardJumps ≤ skCap q)
 (hBnc : B_cap ≤ natCap (j + 1))
 (hWio : Fits w (400 * W_cap + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {inpE : Expr (aSessOps) Γ (fwdHookInpT ℓ Pt)}
 {Binp : ℕ}
 (hinp : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) inpE)
 (fun _ x =>
 SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) x.1 ∧
 RawSnapsWF x.1.2.2.2 ∧
 x.2.2.1.length ≤ W_cap ∧
 (x.2.2.2.1 = true → SatE (B 32) (honestBytesShp ℓ) x.2.2.1 ∧
 SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1)))
 x.2.2.2.2.2.2.2.2) ∧
 SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.2.2.1 ∧
 (∀ c0, x.2.2.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0) ∧
 SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1)))
 x.2.2.2.2.2.2.2.2)
 Binp) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (semFwdHookAtomicC idA idB L qep B_cap T Kc inpE))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.2.2.2)
      (Binp + L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        knownSeedBudget ℓ w L Kc + 2 ^ 40) :=
  semFwdHookAtomicC_sessOK_of_knownSeed hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite
    L qep B_cap T Kc q j W_cap (knownSeedBudget ℓ w L Kc) hL1 hqep hB hTMfjFit hnc3 hTSk hBnc hWio
    (knownSeedSpec_of_crypto hw64 hw192 hPt hℓ A qc hCrypto idA idB L Kc B_cap q j hL64 hKc64 hB64 hnc62) hinp

/-- **Zero-residual `SessOK` step walk for `simFig8`'s existing-chain receive branch
(`recvSameBranchAtomicC idA idB L qep B_cap T Kc inpE`)**. -/
theorem recvSameBranchAtomicC_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (A : AnsPred (reSampI (f8BaseI) (f8ReFn (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc)
 (L qep B_cap T Kc q j W_cap : ℕ)
 (hL64 : L + 1 < 2 ^ 64) (hKc64 : Kc < 2 ^ 64) (hB64 : B_cap < 2 ^ 64)
 (hnc62 : natCap j ≤ 2 ^ 62)
 (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1)) (hB : Fits w B_cap)
 (hTMfjFit : Fits w (T + maxForwardJumps))
 (hnc3 : Fits w (natCap (j + 1) + 3))
 (hTSk : T + maxForwardJumps ≤ skCap q)
 (hBnc : B_cap ≤ natCap (j + 1))
 (hLhLe : L_honest ℓ ≤ W_cap)
 (hWio : Fits w (400 * W_cap + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {inpE : Expr (aSessOps) Γ (recvSameInpT ℓ Pt)}
 {Binp : ℕ}
 (hinp : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) inpE)
 (fun _ x =>
 SatE (simFullT ℓ Pt) (simFullShp ℓ q j) x.1 ∧
 RawSnapsWF x.1.2.2.2 ∧
 x.2.2.1.length ≤ W_cap ∧
 (x.2.2.2.1 = true → x.2.2.1.length ≤ L_honest ℓ) ∧
 SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.1.1 ∧
 x.2.2.2.2.1.2.2.2.2.1 ≤ natCap (j + 1) ∧
 x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
 (∀ c0, x.2.2.2.2.2.1 = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0))
 Binp) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (recvSameBranchAtomicC idA idB L qep B_cap T Kc inpE))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.2.2.2)
      (Binp + L * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 90000 * ℓ +
        max (f8TightChalWeight w capTag .dl) (f8TightChalWeight w capTag .ij) +
        knownSeedBudget ℓ w L Kc + 2 ^ 40 + 2 ^ 20) :=
  recvSameBranchAtomicC_sessOK_of_knownSeed hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite
    L qep B_cap T Kc q j W_cap (knownSeedBudget ℓ w L Kc) hL1 hqep hB hTMfjFit hnc3 hTSk hBnc
    hLhLe hWio
    (knownSeedSpec_of_crypto hw64 hw192 hPt hℓ A qc hCrypto idA idB L Kc B_cap q j hL64 hKc64 hB64 hnc62) hinp

end AutoVars

end F8RecvSame

-- Compatibility re-exports for downstream F8 and QFit modules (external & internal)
abbrev bytesEq_honest_ioFits := @AutoSessOuterdfSimRecv.bytesEq_honest_ioFits
abbrev bytesEq_honest_work_le := @AutoSessOuterdfSimRecv.bytesEq_honest_work_le
abbrev encode_opt_recvResult_len_le := @AutoSessOuterdfSimPolyAux.encode_opt_recvResult_len_le
abbrev exprFitsW_of_noGrowE := @AutoSessOuterdfSimPolyBase.exprFitsW_of_noGrowE
abbrev exprWork_of_noOpE := @AutoSessOuterdfSimPolyBase.exprWork_of_noOpE
abbrev findChainIdxE_sessOK := @AutoSessOuterdfSimRecv.findChainIdxE_sessOK
abbrev fits_of_le_outerSessXS := @AutoSessOuterdfSimPolyBase.fits_of_le_outerSessXS
abbrev fits_outerSessXS := @AutoSessOuterdfSimPolyBase.fits_outerSessXS
abbrev getChainDE_sessOK := @AutoSessOuterdfSimRecv.getChainDE_sessOK
abbrev lctSaltEqOfLctAtomicE_sessOK := @AutoSessOuterdfSimPolyAux.lctSaltEqOfLctAtomicE_poly_sessOK
abbrev len_le_of_sat_bytes32 := @AutoSessOuterdfSimPolyBase.len_le_of_sat_bytes32
abbrev liftSessReE_and_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_and_sessOK
abbrev liftSessReE_anyB_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_anyB_sessOK
abbrev liftSessReE_caseSum_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_caseSum_sessOK
abbrev liftSessReE_inl_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_inl_sessOK
abbrev liftSessReE_not_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_not_sessOK
abbrev liftSessReE_orE_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_orE_sessOK
abbrev liftSessReE_pureOp_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_pureOp_sessOK
abbrev listCap_mono := @AutoSessOuterdfSimPolyBase.listCap_mono
abbrev mInTransitE_sessOK := @AutoSessOuterdfSimRecv.mInTransitE_sessOK
abbrev mSafeInjE_sessOK := @AutoSessOuterdfSimRecv.mSafeInjE_sessOK
abbrev natCap_mono := @AutoSessOuterdfSimPolyBase.natCap_mono
abbrev noGrow_sessOK := @AutoSessOuterdfSimPolyBase.noGrow_sessOK
abbrev noOpE_of_noGrowE := @AutoSessOuterdfSimPolyBase.noOpE_of_noGrowE
abbrev qFree_of_noOpE := @AutoSessOuterdfSimPolyBase.qFree_of_noOpE
abbrev sat_bv256 := @AutoSessOuterdfSimPolyBase.sat_bv256
abbrev sat_bytes32_of_len_le := @AutoSessOuterdfSimPolyBase.sat_bytes32_of_len_le
abbrev sat_optPt := @AutoSessOuterdfSimPolyBase.sat_optPt
abbrev sat_plain := @AutoSessOuterdfSimPolyBase.sat_plain
abbrev sat_pt768 := @AutoSessOuterdfSimPolyBase.sat_pt768
abbrev sat_simFullShpAmb_of_simFullShp := @AutoSessOuterdfSimPolyBase.sat_simFullShpAmb_of_simFullShp
abbrev sat_simFullShp_succ_of_simFullShpAmb := @AutoSessOuterdfSimPolyBase.sat_simFullShp_succ_of_simFullShpAmb
abbrev sat_u32 := @AutoSessOuterdfSimPolyBase.sat_u32
abbrev sat_u64 := @AutoSessOuterdfSimPolyBase.sat_u64

export AutoSessOuterdfSimPolyBase (noGrowE noOpE wireBytesShp wireFig8CtShp)
export AutoSessOuterdfSimPolyBase (simBaseShpAmb simFullShpAmb)
export AutoSessOuterdfSimRecv (ghostChainShp)

end Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame
