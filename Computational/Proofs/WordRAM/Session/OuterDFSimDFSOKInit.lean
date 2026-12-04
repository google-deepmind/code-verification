/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported size/cost theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase  -- proof-setup: allow-public-import dfHaltedT, RawSnapsWF, dfQueryWeightBound, and outerSessXI/outerSessXF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift  -- proof-setup: allow-public-import liftSessReC and spqrSiteD1600 appear in exported SessOK signatures
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin

/-!
# `DFQuerySuite`, Tight Fixed-Sort Hooks, `DFReach`, Static Size/Cost, & `init`/`finish` `SessOK` (`OuterDFSimDFSOKInit`)

**Not trusted.** First concrete `SessOK` module for `SESS-ODF-2` (`simDeliverForge`):

* **§1 `sessOpAnsCapLocal`, `dfQueryWeightBound_opCap`, `DFQuerySuite`, & Tight Fixed-Sort Hooks**:
  defines per-`SessOp` answer caps (`sessOpAnsCapLocal`, `rfl`-matching `SessOpAnsCap.sessOpAnsCap`),
  `dfQueryWeightBound_opCap`, `DFQuerySuite`, and `tightPureHooks` / `tightSessOpHooks` /
  `tightIfHooksAt` (`sessSpqrTight_of_aComp`, `sessTightExpr_ok`, `sessTight_ret_aExpr`,
  `optBytesLitE_ok`) giving exact intrinsic bit-lengths on all fixed-size base sorts and samplers.
* **§2 `DFReach` (`kemTrackReachShp`, `dfReachShp`), Monotonicity, & `smRTFitsTS` `< 10 ^ 6` Closure**:
  step-indexed reachable-state invariant `DFReach ℓ q k s` (with `pqShp` on `kemSentEntryT`
  `payloadSuffix`), `caps_dfReachShp`, `dfReach_valFitsW`, `sat_honestBytesShp_of_enc_le`, and
  `smRTFitsTS_of_arms_lt1M`.
* **§3 Static `size ≤ 2 ^ 25` & `cost ≤ 2 ^ 28 * (q + 2)` Bounds**:
  closes `simDeliverForgeClamped_size_le` and `simDeliverForgeClamped_cost_le` for
  `(v1SessionRedsHaltedClamped …).simDeliverForge`.
* **§4 `simDeliverForgeInitHaltedC_sessOK` (`≤ outerSessXI ℓ`) & `simDeliverForgeFinishHaltedC_sessOK` (`≤ outerSessXF`)**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (pGet pSet posTy sendsInE)
open CryptoVerification.E2E (Bytes paramsV1 v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG SessG)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSort AtomicSpqrKemOp
  AtomicSymOp BV256 BV512 B Comp CostedReduction Env Expr GhostStT Iface Ops PK PlainT PtT SMTagDF
  Sig Ty U32 UniformSamplerTag Var atomicCurveCheckOps atomicPureOps atomicSamplers
  atomicSessionOps atomicSig atomicSessionOps_sizeHonest atomicSig_ioCapSound bits e2eSessionCodec
  fig8CtT fig8SmIfaceDF fig8StT fsRecvStT fsSendStT liftRen lpubT recvResultDec recvResultT
  reductionSizeBudget smQT smRT smRrT)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (atomicDraw256
  sessCurveOp sessGroupOp sessPtDecOp sessPtEncOp sessPureOp sessSpqrKemOp sessSymOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted (honestExchangeFailsPolyC
  honestExchangeFailsPolyC_cost_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
  (findRevHonestIdxE findRevHonestIdxE_cost kemOnDeliverPostAtomicE kemOnDeliverPostAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE
  initV1BraidStAtomicE kemCoinsT kemSentEntryT kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (boolEqE ekSideIsAE
  encRandBvAtomicE isHeaderReceivedV1E isKeysUnsampledV1E nextKemCoinsAtomicE stepPostKemSendE
  trE_c trE_cand trE_e trE_sendCtr trE_sentB trE_st trMk)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfDrawRcOptC dfDrawRqC dfHaltedT dfRecvArgTH dfSendArgTH dfSendHaltedInpT dfSendStepHaltedC
  dfStepHaltedC nextKemCandPolyC simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC
  simDeliverForgeRedProgHalted smRRecvPackEH stepKemFailSendPolyC wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost
  (simDeliverForgeFinishHaltedC_cost_le simDeliverForgeInitHaltedC_cost_le simDeliverForgeRedProgHalted_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (dfFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC
  dfRecvHookC_cost)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfRecvOutT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfIdxPredU32E
  dfIsSomeE dfNatNeE dfOrE dfPostSendArgT dfPostSendStateE dfSmRNoneE dfSmRSendSomeE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (serializedPartyAddresses_len_le_36)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (f8Id f8Tcur f8VS keptSendAtomicE
  keptSendAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT initSimCE
  initSimMirE keptT keptUnknownE sentEntryT simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (bits_le_of_lt_pow bits_zero
  cost_eLet cost_mEpMgmtE cost_mNoBobEpoch0E cost_mRecordE cost_mSafeChE cost_sOpPure cost_sOpSpqr
  eLet mEpMgmtE mEpoch mIdx mNoBobEpoch0E mRecordE mSafeChE mWin scBase scKept scMk scSent scSnaps
  sOpPure ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (mkPubAtomicC mkPubAtomicC_cost
  optBytesLitE optBytesLitE_cost toWireAtomicE toWireAtomicE_cost)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl TEmbed guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (curveTbl fig8Tbl fsTbl grpTbl ptDecTbl
  ptEncTbl sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat IfHooks OpHooks Sat Shp aComp
  aExpr sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks genOpHooks_sound lenCap
  ofB overrideHooks)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessPureOpSz_le_ioW)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtSamp isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl exprFitsW_renameM
  exprWork_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfTightChalWeight sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (smRTFlatConst)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_simDeliverForge_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest RawSnapsWF caps_dfAnsShp
  caps_primAnsShp dfAnsShp dfQueryWeightBound honestBytesShp honestFig8CtShp keptShp listCap natCap
  outerPrimCap outerSessTS outerSessXF outerSessXI primAnsShp primBaseShp sat_dfAnsShp_of_ansA
  simBaseShp simFullShp simMirShp skCap spqrSiteD1600 tagHmacBits tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (cWork eWork liftSessReC
  liftSessReC_bind liftSessReC_query_qFree liftSessReE liftSessReE_of_qFree sessOK_of_aComp
  sessOK_ret_aExpr sessExpr_ok sessOpCw1600 sessOpCw1600_le_of_gate wComp wExpr)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (outerPureHooks outerPureHooks_sound)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length sessCap sessCap_sound
  sessExc sessExcB sessGateHooks sessGateHooks_sound sessIfHooksAt sessIfHooksAt_smpSound
  sessPureHooks sumOpHooks sumOpHooks_sound)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. `sessOpAnsCapLocal`, `dfQueryWeightBound_opCap`, `DFQuerySuite`, & Tight Fixed-Sort Hooks -/

section QuerySuiteAndTightHooks

/-- Per-`SessOp` encoded answer bit-length ceiling (`rfl` match with `SessOpAnsCap.sessOpAnsCap`). -/
@[expose] def sessOpAnsCapLocal (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc | .sym .aes256CbcDec | .sym .signalMsgEncode => 18 * ℓ + 2 ^ 14
  | .spqr .spqrChainNextKey => 1024
  | .spqr _ => 2 ^ 23
  | _ => 1024

/-- Underlying `SessOp` of a primitive/sampler tag in `sessBaseIface` (`rfl` match with
`SessOpAnsCap.sessOpOfBaseTag`). -/
@[expose] def sessOpOfBaseTagLocal {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Option SessOp
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => some .ptEnc
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => some (.sym o)
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => some (.grp o)
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => some .ptDec
  | .inl ⟨.inl (.inr (.inr o)), _⟩ => some (.curve o)
  | .inl ⟨.inr o, _⟩ => some (.spqr o)
  | .inr (.inl ⟨.base .pt, _⟩) => some .samplePt
  | .inr (.inl ⟨.bool, h⟩) | .inr (.inl ⟨.index _, h⟩) | .inr (.inl ⟨.base .bv128, h⟩)
  | .inr (.inl ⟨.base .bv256, h⟩) | .inr (.inl ⟨.base .bv512, h⟩) => nomatch h
  | .inr (.inr _) => none

/-- Shape-driven `XQ + 6` bound for `dfSessQueryCodeAll_opCap` at `(sessOpAnsCapLocal ℓ, capTag)`. -/
@[expose] def dfQueryWeightBound_opCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (sh : Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom g)) : ℕ :=
  dfQueryWeightBound w
    (match sessOpOfBaseTagLocal g with
     | some o => sessOpAnsCapLocal ℓ o
     | none => 0)
    capTag g sh

/-- Parametric `(A, qc)` assumptions discharged by `(dfChalAnsA_opCap, dfSessQueryCodeAll_opCap)`
in `OuterDFSimDFSOK`. -/
structure DFQuerySuite {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))) :
    Prop where
  ans_at : ∀ g x y, A g x y →
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w (outerPrimCap ℓ) capTag fig8CapNat g x y
  xq_le : ∀ g sh x, Sat (aEnc ℓ Pt) _ sh x →
    qc.XQ g x + 6 ≤ dfQueryWeightBound_opCap w capTag g sh

/-- Fixed-size base sorts whose `Sat` shape is independent of runtime values. -/
@[expose] def isFixedBase : AtomicSort → Bool
  | .pu32 | .u8 | .u32 | .u64 | .bv128 | .bv256 | .bv512 | .pk | .idKey | .pt | .plain => true
  | .bytes _ | .pbytes _ | .fin _ | .ghostSt | .binSt => false

/-- Types built exclusively from `isFixedBase`, `.unit`, `.bool`, `.opt`, `.prod`, and `.sum`. -/
@[expose] def isFixedShpTy {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base b => isFixedBase b
  | .unit | .bool => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => isFixedShpTy t
  | .prod t u | .sum t u => isFixedShpTy t && isFixedShpTy u

theorem sat_primAnsShp_of_isFixedShpTy {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) : ∀ (t : Ty (atomicSig ℓ Pt)), isFixedShpTy t = true →
      ∀ v : t.denote, Sat (aEnc ℓ Pt) t (primAnsShp ℓ 0 0 t) v
  | .base b, h, v => by
      cases b with
      | pu32 =>
          exact ⟨le_rfl, by change (BitCodec.encode v.toBitVec).length ≤ 32; rw [encode_bv_length]⟩
      | u8 =>
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 8; rw [encode_bv_length]⟩
      | u32 =>
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩
      | u64 =>
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 64; rw [encode_bv_length]⟩
      | bv128 =>
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 128; rw [encode_bv_length]⟩
      | bv256 =>
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [encode_bv_length]⟩
      | bv512 =>
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 512; rw [encode_bv_length]⟩
      | pk =>
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [pk_len]⟩
      | idKey =>
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 256; rw [encode_identityKey_len]⟩
      | pt =>
          exact ⟨le_rfl, hPt v⟩
      | plain =>
          exact ⟨le_rfl, by change (BitCodec.encode v).length ≤ 8 * ℓ; rw [encode_plain_len]⟩
      | bytes _ | pbytes _ | fin _ | ghostSt | binSt =>
          exact Bool.noConfusion h
  | .unit, _, _ | .bool, _, _ => trivial
  | .nat, h, _ | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h
  | .opt _, _, none => trivial
  | .opt t, h, some a => sat_primAnsShp_of_isFixedShpTy hPt t h a
  | .prod t u, h, (a, b) =>
      ⟨sat_primAnsShp_of_isFixedShpTy hPt t (Bool.and_eq_true_iff.mp h).1 a,
       sat_primAnsShp_of_isFixedShpTy hPt u (Bool.and_eq_true_iff.mp h).2 b⟩
  | .sum t _, h, .inl a =>
      sat_primAnsShp_of_isFixedShpTy hPt t (Bool.and_eq_true_iff.mp h).1 a
  | .sum _ u, h, .inr b =>
      sat_primAnsShp_of_isFixedShpTy hPt u (Bool.and_eq_true_iff.mp h).2 b

/-- Refinement of `outerPureHooks` returning exact intrinsic `primAnsShp ℓ 0 0` shapes on all
fixed-sort pure codomains (`.u32Lit`, `.bv256Lit`, `.idKeyLit`, `.pkLit`, `.u32OfNat`, etc.). -/
@[expose] def tightPureHooks (ℓ : ℕ) (Pt : Type) : OpHooks (atomicPureOps ℓ Pt) where
  opShp o s :=
    if isFixedShpTy ((atomicPureOps ℓ Pt).cod o) then
      primAnsShp ℓ 0 0 ((atomicPureOps ℓ Pt).cod o)
    else
      (outerPureHooks ℓ Pt).opShp o s
  opIo := (outerPureHooks ℓ Pt).opIo

/-- Full `OpHooks` on `atomicSessionOps` lifting `tightPureHooks ℓ Pt`. -/
@[expose] def tightSessOpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OpHooks (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  sumOpHooks
    (sumOpHooks (sumOpHooks (sumOpHooks (tightPureHooks ℓ Pt) (genOpHooks _ (sessCap ℓ Pt)))
        (genOpHooks _ (sessCap ℓ Pt)))
      (genOpHooks _ (sessCap ℓ Pt)))
    (genOpHooks _ (sessCap ℓ Pt))


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {ι : Type} {T : OracleSpec ι}

local notation "sBaseIM" => sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOpsM" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Direct `1600 * (cost + ioW)` site-weight bound on `spqrSiteD1600` for any pure op `p`. -/
theorem pureOp_siteD1600_le
 (hw64 : 64 ≤ w)
 (qc : QueryCode (sBaseIM))
 (p : AtomicPureOp) (x : (p.dom ℓ Pt).denote) :
    (WD16 (by omega) qc).f (.inl (.inl (.inl (.inl p)))) x ≤
      1600 * ((atomicPureOps ℓ Pt).cost p + (atomicPureOps ℓ Pt).ioW p x) := by
  let o : (aSessOpsM).Op := .inl (.inl (.inl (.inl p)))
  have hsz := sessPureOpSz_le_ioW (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 o x
  have hio : (aSessOpsM).ioW o x = (atomicPureOps ℓ Pt).ioW p x := rfl
  have hc : (aSessOpsM).cost o = (atomicPureOps ℓ Pt).cost p := rfl
  change 1600 * (aSessOpsM).cost o +
    1600 * Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessPureOpSz ℓ Pt w o x ≤ _
  rw [hc]
  rw [hio] at hsz
  omega

/-- Environment-free `exprFitsW ∧ Sat ∧ exprWork ≤ 2 ^ 20` certificate for `optBytesLitE a`
when `a` has byte length `≤ 128` (covering `(paramsV1 C K idA idB).addrAB` and `.addrBA`). -/
theorem optBytesLitE_ok
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (_hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))}
 (a : Option Bytes) (ha : ∀ v, a = some v → v.length ≤ 128) (ρ : Env Γ) :
    let e := optBytesLitE (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ) a
    exprFitsW w (sEnc) e ρ ∧ SatE (.opt (B 32)) (4, 9 * 128 + 1) (e.eval ρ) ∧
      exprWork (WD16 (by omega) qc).f e ρ ≤ 2 ^ 20 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  cases a with
  | none => exact ⟨trivial, trivial, Nat.zero_le _⟩
  | some v =>
      have hv : v.length ≤ 128 := ha v rfl
      have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 32 v) () ≤ 7 := by
        change 1 + ((v.length + 31) / 32 + 1) ≤ 7
        omega
      have hc : (atomicPureOps ℓ Pt).cost (.bytesLit 32 v) ≤ 160 := by
        dsimp only [atomicPureOps, AtomicPureOp.cost]
        rw [hp32]
        omega
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨trivial, ?_, ?_⟩
        · show (sEnc (.bytes 32) v).length < 2 ^ w
          rw [aEnc_bytes_length]
          exact lt_of_lt_of_le (by omega) h2pow
        · show opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesLit 32 v) () + 1) < 2 ^ w
          dsimp only [opFitsK]
          have hm : 16 * w * ((atomicPureOps ℓ Pt).ioW (.bytesLit 32 v) () + 1) ≤ 16 * 192 * 8 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
          exact lt_of_lt_of_le (by omega) h2pow
      · refine ⟨?_, ?_⟩
        · change (v.length + 31) / 32 ≤ 4; omega
        · show (sEnc (.bytes 32) v).length ≤ 9 * 128 + 1
          rw [aEnc_bytes_length]; omega
      · have hpf := pureOp_siteD1600_le hw64 qc (.bytesLit 32 v) ()
        change 0 + (WD16 (by omega) qc).f (.inl (.inl (.inl (.inl (.bytesLit 32 v))))) () ≤ 2 ^ 20
        omega

/-- `SessOK` certificate for `.ret (optBytesLitE a)` when `a` has byte length `≤ 128`. -/
theorem optBytesLitE_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (A : AnsPred (reSampI (sBaseIM) (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
 (qc : QueryCode (sBaseIM))
 {Γ : List (Ty (sSig))}
 (a : Option Bytes) (ha : ∀ v, a = some v → v.length ≤ 128) :
    SessOK w (sEnc) A (WD16 (by omega) qc) (fun (_ : Env Γ) => True)
      (.ret (optBytesLitE (C := C) (K := K_ml) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) a))
      (fun _ y => SatE (.opt (B 32)) (4, 9 * 128 + 1) y)
      (2 ^ 20) :=
  SessOK.ret A (WD16 (by omega) qc)
    (fun ρ _ _ => (optBytesLitE_ok hw64 hw192 hPt qc a ha ρ).1)
    (fun ρ _ _ => (optBytesLitE_ok hw64 hw192 hPt qc a ha ρ).2.1)
    (fun ρ _ _ => (optBytesLitE_ok hw64 hw192 hPt qc a ha ρ).2.2)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem dropSamplePtC_eq_local
 {O : Ops (sSig)}
 {J : Iface (sSig) T} {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 {c₁ c₂ : Comp O (withAtomicSmp J) Γ t}
 (hc : c₁ = c₂)
 (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by
  subst hc; rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem dropSamplePtC_renameM_local
 {O : Ops (sSig)}
 {J : Iface (sSig) T} :
    ∀ {Γ Δ : List (Ty (sSig))} {t : Ty (sSig)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true)
      (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, _, ξ, .bind c k, _, _ =>
      congrArg₂ Comp.bind (dropSamplePtC_renameM_local ξ c _ _) (dropSamplePtC_renameM_local (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, _, _ =>
      congrArg₂ (Comp.ite (b.renameM ξ))
        (dropSamplePtC_renameM_local ξ c _ _) (dropSamplePtC_renameM_local ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, _, _ =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ))
        (dropSamplePtC_renameM_local ξ n _ _) (dropSamplePtC_renameM_local (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, _, _ =>
      congrArg₂ (Comp.caseSum (e.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) l _ _)
        (dropSamplePtC_renameM_local (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e body, _, _ =>
      congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) body _ _)
  | _, _, _, ξ, .findM K l p, _, _ =>
      congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, _, _ =>
      congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, _, _ =>
      congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, _, _ =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (dropSamplePtC_renameM_local (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, _, _ =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (dropSamplePtC_renameM_local (liftRen (liftRen ξ)) f _ _)

end AutoVars

private theorem reSampC_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (reSampC_renameM_local f ξ c) (reSampC_renameM_local f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM_local f ξ c) (reSampC_renameM_local f ξ d)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ)) (reSampC_renameM_local f ξ n) (reSampC_renameM_local f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum (e.renameM ξ))
        (reSampC_renameM_local f (liftRen ξ) l) (reSampC_renameM_local f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e body =>
      congrArg (Comp.iter n (e.renameM ξ)) (reSampC_renameM_local f (liftRen ξ) body)
  | _, _, _, ξ, .findM K l p =>
      congrArg (Comp.findM K (l.renameM ξ)) (reSampC_renameM_local f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p =>
      congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_renameM_local f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g =>
      congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_renameM_local f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (reSampC_renameM_local f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (reSampC_renameM_local f (liftRen (liftRen ξ)) g)

private theorem pure_mem_gsupp_local {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {α : Type} (a : α) : a ∈ gsupp I A (pure a) := by
  simp [gsupp]

private theorem noSamp_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (bad : J.smp.Samp → Bool) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O J Γ t),
      noSamp bad (c.renameM ξ) = noSamp bad c
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Bool.and (noSamp_renameM_local bad ξ c) (noSamp_renameM_local bad (liftRen ξ) k)
  | _, _, _, ξ, .ite _ c d =>
      congrArg₂ Bool.and (noSamp_renameM_local bad ξ c) (noSamp_renameM_local bad ξ d)
  | _, _, _, ξ, .caseOpt _ n s =>
      congrArg₂ Bool.and (noSamp_renameM_local bad ξ n) (noSamp_renameM_local bad (liftRen ξ) s)
  | _, _, _, ξ, .caseSum _ l r =>
      congrArg₂ Bool.and (noSamp_renameM_local bad (liftRen ξ) l) (noSamp_renameM_local bad (liftRen ξ) r)
  | _, _, _, ξ, .iter _ _ body => noSamp_renameM_local bad (liftRen ξ) body
  | _, _, _, ξ, .findM _ _ p | _, _, _, ξ, .anyM _ _ p | _, _, _, ξ, .mapM _ _ p
  | _, _, _, ξ, .consumeFirstM _ _ p _ => noSamp_renameM_local bad (liftRen ξ) p
  | _, _, _, ξ, .foldM _ _ _ f => noSamp_renameM_local bad (liftRen (liftRen ξ)) f


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sTblL" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Compositional `SessOK` rule for `liftSessReE … (.letE e b)` (unconditional in `qFree`). -/
theorem liftSessReE_letE_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {a t : Ty (sSig)}
 {P : Env Γ → Prop}
 {e : Expr (aSessOps) Γ a}
 {b : Expr (aSessOps) (a :: Γ) t}
 {Qe : Env Γ → a.denote → Prop} {Qb : Env Γ → t.denote → Prop} {Be Bb : ℕ}
 (he : SOKw A WD P (lReE hw0 e) Qe Be)
 (hb : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ'))
 (lReE hw0 b) (fun ρ' y => Qb (envTl ρ') y) Bb) :
    SOKw A WD P
      (lReE hw0 (.letE e b)) Qb (Be + Bb) := by
  by_cases hq : qFree (sTblL) (.letE e b) = true
  · obtain ⟨hqe, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.letE e b) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hqe] at he
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 b hqb] at hb
    refine SessOK.ret A WD (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_)
    · have hfe := he.fits ρ hp hρ
      have hve := exprFitsW_val w (sEnc) e ρ hρ hfe
      have hqe' := he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_local (e.eval ρ))
      exact ⟨hfe, hb.fits (.cons (e.eval ρ) ρ) ⟨hp, hqe'⟩ ⟨hve, hρ⟩⟩
    · have hfe := he.fits ρ hp hρ
      have hve := exprFitsW_val w (sEnc) e ρ hρ hfe
      have hqe' := he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_local (e.eval ρ))
      exact hb.post (.cons (e.eval ρ) ρ) ⟨hp, hqe'⟩ ⟨hve, hρ⟩
        (b.eval (.cons (e.eval ρ) ρ)) (pure_mem_gsupp_local (b.eval (.cons (e.eval ρ) ρ)))
    · have hfe := he.fits ρ hp hρ
      have hve := exprFitsW_val w (sEnc) e ρ hρ hfe
      have hqe' := he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_local (e.eval ρ))
      exact Nat.add_le_add (he.dyn ρ hp hρ) (hb.dyn (.cons (e.eval ρ) ρ) ⟨hp, hqe'⟩ ⟨hve, hρ⟩)
  · have hqf : qFree (sTblL) (.letE e b) = false :=
      Bool.eq_false_iff.mpr hq
    have heq : lReE hw0 (.letE e b) = .bind (lReE hw0 e) (lReE hw0 b) := by
      dsimp only [liftSessReE, liftSessReC]
      exact congrArg (reSampC _)
        (dropSamplePtC_eq_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (c₂ := .bind
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret e))
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret b)))
          (by dsimp only [liftC, liftE, guardQ]; rw [hqf]; rfl)
          _
          (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret e),
             noSamplePt_liftC W I (sTblL) (.ret b)⟩))
    rw [heq]
    exact SessOK.bind he hb

/-- Compositional `SessOK` rule for `liftSessReE … (.fst a)` (unconditional in `qFree`). -/
theorem liftSessReE_fst_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {t₁ t₂ : Ty (sSig)}
 {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (.prod t₁ t₂)}
 {Qa : Env Γ → (t₁.prod t₂).denote → Prop} {Q₁ : Env Γ → t₁.denote → Prop} {Ba : ℕ}
 (ha : SOKw A WD P (lReE hw0 a) Qa Ba)
 (hQ : ∀ ρ p, Qa ρ p → Q₁ ρ p.1) :
    SOKw A WD P
      (lReE hw0 (.fst a)) Q₁ Ba := by
  by_cases hq : qFree (sTblL) (.fst a) = true
  · rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.fst a) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 a hq] at ha
    exact SessOK.ret A WD (fun ρ hp hρ => ha.fits ρ hp hρ)
      (fun ρ hp hρ => hQ ρ (a.eval ρ) (ha.post ρ hp hρ (a.eval ρ) (pure_mem_gsupp_local _)))
      (fun ρ hp hρ => ha.dyn ρ hp hρ)
  · have hqf : qFree (sTblL) (.fst a) = false :=
      Bool.eq_false_iff.mpr hq
    have heq : lReE hw0 (.fst a) = .bind (lReE hw0 a) (.ret (.fst (.var .zero))) := by
      dsimp only [liftSessReE, liftSessReC]
      exact congrArg (reSampC _)
        (dropSamplePtC_eq_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (c₂ := .bind
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a))
            (.ret (.fst (.var .zero))))
          (by dsimp only [liftC, liftE, guardQ]; rw [hqf]; rfl)
          _
          (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret a), rfl⟩))
    rw [heq]
    exact (SessOK.bind ha (SessOK.ret A WD (e := .fst (.var .zero)) (B := 0) (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨p, ρ₀⟩); exact hQ ρ₀ p hp'.2)
        (fun _ _ _ => le_rfl))) <~ (by omega)

/-- Compositional `SessOK` rule for `liftSessReE … (.snd a)` (unconditional in `qFree`). -/
theorem liftSessReE_snd_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {t₁ t₂ : Ty (sSig)}
 {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (.prod t₁ t₂)}
 {Qa : Env Γ → (t₁.prod t₂).denote → Prop} {Q₂ : Env Γ → t₂.denote → Prop} {Ba : ℕ}
 (ha : SOKw A WD P (lReE hw0 a) Qa Ba)
 (hQ : ∀ ρ p, Qa ρ p → Q₂ ρ p.2) :
    SOKw A WD P
      (lReE hw0 (.snd a)) Q₂ Ba := by
  by_cases hq : qFree (sTblL) (.snd a) = true
  · rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.snd a) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 a hq] at ha
    exact SessOK.ret A WD (fun ρ hp hρ => ha.fits ρ hp hρ)
      (fun ρ hp hρ => hQ ρ (a.eval ρ) (ha.post ρ hp hρ (a.eval ρ) (pure_mem_gsupp_local _)))
      (fun ρ hp hρ => ha.dyn ρ hp hρ)
  · have hqf : qFree (sTblL) (.snd a) = false :=
      Bool.eq_false_iff.mpr hq
    have heq : lReE hw0 (.snd a) = .bind (lReE hw0 a) (.ret (.snd (.var .zero))) := by
      dsimp only [liftSessReE, liftSessReC]
      exact congrArg (reSampC _)
        (dropSamplePtC_eq_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (c₂ := .bind
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a))
            (.ret (.snd (.var .zero))))
          (by dsimp only [liftC, liftE, guardQ]; rw [hqf]; rfl)
          _
          (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret a), rfl⟩))
    rw [heq]
    exact (SessOK.bind ha (SessOK.ret A WD (e := .snd (.var .zero)) (B := 0) (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨p, ρ₀⟩); exact hQ ρ₀ p hp'.2)
        (fun _ _ _ => le_rfl))) <~ (by omega)

/-- Compositional `SessOK` rule for `liftSessReE … (.some a)` (unconditional in `qFree`). -/
theorem liftSessReE_some_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ t}
 {Qa : Env Γ → t.denote → Prop} {Ba : ℕ}
 (ha : SOKw A WD P (lReE hw0 a) Qa Ba) :
    SOKw A WD P (lReE hw0 (.some a))
      (fun ρ y => ∃ x, y = some x ∧ Qa ρ x) Ba := by
  by_cases hq : qFree (sTblL) (.some a) = true
  · rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.some a) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 a hq] at ha
    exact SessOK.ret A WD (fun ρ hp hρ => ha.fits ρ hp hρ)
      (fun ρ hp hρ => ⟨a.eval ρ, rfl, ha.post ρ hp hρ (a.eval ρ) (pure_mem_gsupp_local _)⟩)
      (fun ρ hp hρ => ha.dyn ρ hp hρ)
  · have hqf : qFree (sTblL) (.some a) = false :=
      Bool.eq_false_iff.mpr hq
    have heq : lReE hw0 (.some a) = .bind (lReE hw0 a) (.ret (.some (.var .zero))) := by
      dsimp only [liftSessReE, liftSessReC]
      exact congrArg (reSampC _)
        (dropSamplePtC_eq_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (c₂ := .bind
            (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sTblL) (ptStbl ℓ Pt W I) (.ret a))
            (.ret (.some (.var .zero))))
          (by dsimp only [liftC, liftE, guardQ]; rw [hqf]; rfl)
          _
          (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret a), rfl⟩))
    rw [heq]
    exact (SessOK.bind ha (SessOK.ret A WD (e := .some (.var .zero)) (B := 0) (fun _ _ _ => trivial)
        (fun ρ' hp' _ => by rcases ρ' with (_ | ⟨x, _⟩); exact ⟨x, rfl, hp'.2⟩)
        (fun _ _ _ => le_rfl))) <~ (by omega)

/-- Compositional `SessOK` rule for `liftSessReE … (.pair a b)` (unconditional in `qFree`). -/
theorem liftSessReE_pair_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {t₁ t₂ : Ty (sSig)}
 {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ t₁}
 {b : Expr (aSessOps) Γ t₂}
 {Qa : Env Γ → t₁.denote → Prop} {Qb : Env Γ → t₂.denote → Prop} {Ba Bb : ℕ}
 (ha : SOKw A WD P (lReE hw0 a) Qa Ba)
 (hb : SOKw A WD P (lReE hw0 b) Qb Bb) :
    SOKw A WD P (lReE hw0 (.pair a b))
      (fun ρ y => Qa ρ y.1 ∧ Qb ρ y.2) (Ba + Bb) := by
  by_cases hq : qFree (sTblL) (.pair a b) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.pair a b) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 a hqa] at ha
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 b hqb] at hb
    exact SessOK.ret A WD (fun ρ hp hρ => ⟨ha.fits ρ hp hρ, hb.fits ρ hp hρ⟩)
      (fun ρ hp hρ =>
        ⟨ha.post ρ hp hρ (a.eval ρ) (pure_mem_gsupp_local (a.eval ρ)),
         hb.post ρ hp hρ (b.eval ρ) (pure_mem_gsupp_local (b.eval ρ))⟩)
      (fun ρ hp hρ => Nat.add_le_add (ha.dyn ρ hp hρ) (hb.dyn ρ hp hρ))
  · have hqf : qFree (sTblL) (.pair a b) = false :=
      Bool.eq_false_iff.mpr hq
    let ξ : ∀ ⦃u⦄, Var Γ u → Var (t₁ :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let lb : Comp _ J0 Γ t₂ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sTblL) (ptStbl ℓ Pt W I) (.ret b)
    have hnsb : noSamp (J := J0) isSamplePt (lb.renameM ξ) = true :=
      (noSamp_renameM_local (J := J0) isSamplePt ξ lb).trans (noSamplePt_liftC W I (sTblL) (.ret b))
    have heq : lReE hw0 (.pair a b) = .bind (lReE hw0 a) (.bind ((lReE hw0 b).renameM ξ)
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [liftSessReE, liftSessReC]
      have h1 := dropSamplePtC_eq_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (c₁ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sTblL) (ptStbl ℓ Pt W I) (.ret (.pair a b)))
        (c₂ := .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sTblL) (ptStbl ℓ Pt W I) (.ret a))
          (.bind (lb.renameM ξ) (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
        (by dsimp only [lb, liftC, liftE, guardQ, Comp.wk1]; rw [hqf]; rfl)
        (noSamplePt_liftC W I (sTblL) (.ret (.pair a b)))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret a), Bool.and_eq_true_iff.mpr ⟨hnsb, rfl⟩⟩)
      rw [h1]
      dsimp only [dropSamplePtC, reSampC]
      congr 1
      congr 1
      rw [dropSamplePtC_renameM_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ lb
            (noSamplePt_liftC W I (sTblL) (.ret b)) hnsb,
          reSampC_renameM_local]
    rw [heq]
    have hb' : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) ((lReE hw0 b).renameM ξ)
        (fun ρ' vb => Qa (envTl ρ') (envHd ρ') ∧ Qb (envTl ρ') vb) Bb :=
      hb.renameM ξ fun ρ' hp' hρ' => by
        rcases ρ' with (_ | ⟨va, ρ₀⟩)
        exact ⟨ρ₀, hp'.1, hρ'.2, fun _ _ => rfl, fun vb hvb => ⟨hp'.2, hvb⟩⟩
    have hret : SOKw A WD
        (fun ρ'' : Env (t₂ :: t₁ :: Γ) =>
          (P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd (envTl ρ''))) ∧
            (Qa (envTl (envTl ρ'')) (envHd (envTl ρ'')) ∧ Qb (envTl (envTl ρ'')) (envHd ρ'')))
        (.ret (.pair (.var (.succ .zero)) (.var .zero)))
        (fun ρ'' y => Qa (envTl (envTl ρ'')) y.1 ∧ Qb (envTl (envTl ρ'')) y.2) 0 :=
      SessOK.ret A WD (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ'' hp'' _ => by
          rcases ρ'' with (_ | ⟨vb, _ | ⟨va, ρ₀⟩⟩)
          exact ⟨hp''.2.1, hp''.2.2⟩)
        (fun _ _ _ => le_rfl)
    exact (SessOK.bind ha (SessOK.bind hb' hret)) <~ (by omega)

/-- Compositional `SessOK` rule for `liftSessReE … (.ite c a b)` (unconditional in `qFree`). -/
theorem liftSessReE_ite_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 {P : Env Γ → Prop}
 {c : Expr (aSessOps) Γ .bool}
 {a b : Expr (aSessOps) Γ t}
 {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
 (hc : SOKw A WD P (lReE hw0 c) (fun _ _ => True) Bc)
 (ha : SOKw A WD P (lReE hw0 a) Q Bbody)
 (hb : SOKw A WD P (lReE hw0 b) Q Bbody) :
    SOKw A WD P
      (lReE hw0 (.ite c a b)) Q (Bc + Bbody) := by
  by_cases hq : qFree (sTblL) (.ite c a b) = true
  · obtain ⟨⟨hqc, hqa⟩, hqb⟩ :=
      (Bool.and_eq_true_iff.mp hq).imp_left Bool.and_eq_true_iff.mp
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.ite c a b) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 c hqc] at hc
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 a hqa] at ha
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 b hqb] at hb
    refine SessOK.ret A WD (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_)
    · refine ⟨hc.fits ρ hp hρ, ?_⟩
      cases c.eval ρ
      · exact hb.fits ρ hp hρ
      · exact ha.fits ρ hp hρ
    · dsimp only [Expr.eval]
      cases c.eval ρ
      · exact hb.post ρ hp hρ (b.eval ρ) (pure_mem_gsupp_local (b.eval ρ))
      · exact ha.post ρ hp hρ (a.eval ρ) (pure_mem_gsupp_local (a.eval ρ))
    · dsimp only [exprWork]
      exact Nat.add_le_add (hc.dyn ρ hp hρ) (Nat.max_le.mpr ⟨ha.dyn ρ hp hρ, hb.dyn ρ hp hρ⟩)
  · have hqf : qFree (sTblL) (.ite c a b) = false :=
      Bool.eq_false_iff.mpr hq
    let ξ : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let la : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sTblL) (ptStbl ℓ Pt W I) (.ret a)
    let lb : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sTblL) (ptStbl ℓ Pt W I) (.ret b)
    have hnsa : noSamp (J := J0) isSamplePt (la.renameM ξ) = true :=
      (noSamp_renameM_local (J := J0) isSamplePt ξ la).trans (noSamplePt_liftC W I (sTblL) (.ret a))
    have hnsb : noSamp (J := J0) isSamplePt (lb.renameM ξ) = true :=
      (noSamp_renameM_local (J := J0) isSamplePt ξ lb).trans (noSamplePt_liftC W I (sTblL) (.ret b))
    have heq : lReE hw0 (.ite c a b) = .bind (lReE hw0 c) (.ite (.var .zero) ((lReE hw0 a).renameM ξ)
            ((lReE hw0 b).renameM ξ)) := by
      dsimp only [liftSessReE, liftSessReC]
      have h1 := dropSamplePtC_eq_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (c₁ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sTblL) (ptStbl ℓ Pt W I) (.ret (.ite c a b)))
        (c₂ := .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sTblL) (ptStbl ℓ Pt W I) (.ret c))
          (.ite (.var .zero) (la.renameM ξ) (lb.renameM ξ)))
        (by dsimp only [la, lb, liftC, liftE, guardQ, Comp.wk1]; rw [hqf]; rfl)
        (noSamplePt_liftC W I (sTblL) (.ret (.ite c a b)))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret c), Bool.and_eq_true_iff.mpr ⟨hnsa, hnsb⟩⟩)
      rw [h1]
      dsimp only [dropSamplePtC, reSampC]
      congr 1
      congr 1
      · rw [dropSamplePtC_renameM_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ la
              (noSamplePt_liftC W I (sTblL) (.ret a)) hnsa,
            reSampC_renameM_local]
      · rw [dropSamplePtC_renameM_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ lb
              (noSamplePt_liftC W I (sTblL) (.ret b)) hnsb,
            reSampC_renameM_local]
    rw [heq]
    let O_sess := aSessOps
    have ha' : SOKw A WD
        (fun ρ' : Env (.bool :: Γ) =>
          (P (envTl ρ') ∧ True) ∧ (Expr.var (O := O_sess) .zero).eval ρ' = true)
        ((lReE hw0 a).renameM ξ)
        (fun ρ' y => Q (envTl ρ') y) Bbody :=
      ha.renameM ξ fun ρ' hp' hρ' => by
        rcases ρ' with (_ | ⟨_, ρ₀⟩)
        exact ⟨ρ₀, hp'.1.1, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩
    have hb' : SOKw A WD
        (fun ρ' : Env (.bool :: Γ) =>
          (P (envTl ρ') ∧ True) ∧ (Expr.var (O := O_sess) .zero).eval ρ' = false)
        ((lReE hw0 b).renameM ξ)
        (fun ρ' y => Q (envTl ρ') y) Bbody :=
      hb.renameM ξ fun ρ' hp' hρ' => by
        rcases ρ' with (_ | ⟨_, ρ₀⟩)
        exact ⟨ρ₀, hp'.1.1, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩
    exact (SessOK.bind hc
      (SessOK.ite (b := .var .zero) (Bb := 0) (fun _ _ _ => ⟨trivial, le_rfl⟩) ha' hb')) <~ (by omega)

/-- Compositional `SessOK` rule for `liftSessReE … (.caseOpt e n s)` (unconditional in `qFree`). -/
theorem liftSessReE_caseOpt_sessOK
 {hw0 : 0 < w}
 {A : AnsPred (reSampI (sBaseI) (sReFn hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sBaseI) (sReFn hw0))}
 {Γ : List (Ty (sSig))} {a t : Ty (sSig)}
 {P : Env Γ → Prop}
 {e : Expr (aSessOps) Γ (.opt a)}
 {n : Expr (aSessOps) Γ t}
 {s : Expr (aSessOps) (a :: Γ) t}
 {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
 (he : SOKw A WD P (lReE hw0 e) (fun ρ y => ∀ x, y = some x → Qa ρ x) Be)
 (hn : SOKw A WD P (lReE hw0 n) Q Bbody)
 (hs : SOKw A WD (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
 (lReE hw0 s) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOKw A WD P
      (lReE hw0 (.caseOpt e n s)) Q (Be + Bbody) := by
  by_cases hq : qFree (sTblL) (.caseOpt e n s) = true
  · obtain ⟨⟨hqe, hqn⟩, hqs⟩ :=
      (Bool.and_eq_true_iff.mp hq).imp_left Bool.and_eq_true_iff.mp
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 e hqe] at he
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 n hqn] at hn
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 s hqs] at hs
    refine SessOK.ret A WD (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_) (fun ρ hp hρ => ?_)
    · have hfe := he.fits ρ hp hρ
      have hve := exprFitsW_val w (sEnc) e ρ hρ hfe
      have hep := he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_local (e.eval ρ))
      refine ⟨hfe, ?_⟩
      cases hev : e.eval ρ with
      | none => exact hn.fits ρ hp hρ
      | some x =>
          rw [hev] at hve
          exact hs.fits (.cons x ρ) ⟨hp, hep x hev⟩ ⟨hve, hρ⟩
    · have hfe := he.fits ρ hp hρ
      have hve := exprFitsW_val w (sEnc) e ρ hρ hfe
      have hep := he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_local (e.eval ρ))
      dsimp only [Expr.eval]
      cases hev : e.eval ρ with
      | none => exact hn.post ρ hp hρ (n.eval ρ) (pure_mem_gsupp_local (n.eval ρ))
      | some x =>
          rw [hev] at hve
          exact hs.post (.cons x ρ) ⟨hp, hep x hev⟩ ⟨hve, hρ⟩
            (s.eval (.cons x ρ)) (pure_mem_gsupp_local (s.eval (.cons x ρ)))
    · have hfe := he.fits ρ hp hρ
      have hve := exprFitsW_val w (sEnc) e ρ hρ hfe
      have hep := he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_local (e.eval ρ))
      dsimp only [exprWork]
      cases hev : e.eval ρ with
      | none => exact Nat.add_le_add (he.dyn ρ hp hρ) (hn.dyn ρ hp hρ)
      | some x =>
          rw [hev] at hve
          exact Nat.add_le_add (he.dyn ρ hp hρ) (hs.dyn (.cons x ρ) ⟨hp, hep x hev⟩ ⟨hve, hρ⟩)
  · have hqf : qFree (sTblL) (.caseOpt e n s) = false :=
      Bool.eq_false_iff.mpr hq
    let ξ : ∀ ⦃u⦄, Var Γ u → Var (.opt a :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let ln : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sTblL) (ptStbl ℓ Pt W I) (.ret n)
    let ls : Comp _ J0 (a :: Γ) t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sTblL) (ptStbl ℓ Pt W I) (.ret s)
    have hnsn : noSamp (J := J0) isSamplePt (ln.renameM ξ) = true :=
      (noSamp_renameM_local (J := J0) isSamplePt ξ ln).trans (noSamplePt_liftC W I (sTblL) (.ret n))
    have hnss : noSamp (J := J0) isSamplePt (ls.renameM (liftRen ξ)) = true :=
      (noSamp_renameM_local (J := J0) isSamplePt (liftRen ξ) ls).trans (noSamplePt_liftC W I (sTblL) (.ret s))
    have heq : lReE hw0 (.caseOpt e n s) = .bind (lReE hw0 e) (.caseOpt (.var .zero) ((lReE hw0 n).renameM ξ)
            ((lReE hw0 s).renameM (liftRen ξ))) := by
      dsimp only [liftSessReE, liftSessReC]
      have h1 := dropSamplePtC_eq_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (c₁ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sTblL) (ptStbl ℓ Pt W I) (.ret (.caseOpt e n s)))
        (c₂ := .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sTblL) (ptStbl ℓ Pt W I) (.ret e))
          (.caseOpt (.var .zero) (ln.renameM ξ) (ls.renameM (liftRen ξ))))
        (by dsimp only [ln, ls, liftC, liftE, guardQ, Comp.wk1]; rw [hqf]; rfl)
        (noSamplePt_liftC W I (sTblL) (.ret (.caseOpt e n s)))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I (sTblL) (.ret e), Bool.and_eq_true_iff.mpr ⟨hnsn, hnss⟩⟩)
      rw [h1]
      dsimp only [dropSamplePtC, reSampC]
      congr 1
      congr 1
      · rw [dropSamplePtC_renameM_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ ln
              (noSamplePt_liftC W I (sTblL) (.ret n)) hnsn,
            reSampC_renameM_local]
      · rw [dropSamplePtC_renameM_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (liftRen ξ) ls
              (noSamplePt_liftC W I (sTblL) (.ret s)) hnss,
            reSampC_renameM_local]
    rw [heq]
    let O_sess := aSessOps
    have hn' : SOKw A WD
        (fun ρ' : Env (.opt a :: Γ) =>
          (P (envTl ρ') ∧ ∀ x, envHd ρ' = some x → Qa (envTl ρ') x) ∧
            (Expr.var (O := O_sess) .zero).eval ρ' = none)
        ((lReE hw0 n).renameM ξ)
        (fun ρ' y => Q (envTl ρ') y) Bbody :=
      hn.renameM ξ fun ρ' hp' hρ' => by
        rcases ρ' with (_ | ⟨_, ρ₀⟩)
        exact ⟨ρ₀, hp'.1.1, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩
    have hs' : SOKw A WD
        (fun ρ'' : Env (a :: .opt a :: Γ) =>
          (P (envTl (envTl ρ'')) ∧ ∀ x, envHd (envTl ρ'') = some x → Qa (envTl (envTl ρ'')) x) ∧
            Qa (envTl (envTl ρ'')) (envHd ρ''))
        ((lReE hw0 s).renameM (liftRen ξ))
        (fun ρ'' y => Q (envTl (envTl ρ'')) y) Bbody :=
      hs.renameM (liftRen ξ) fun ρ'' hp'' hρ'' => by
        rcases ρ'' with (_ | ⟨va, _ | ⟨_, ρ₀⟩⟩)
        exact ⟨.cons va ρ₀, ⟨hp''.1.1, hp''.2⟩, ⟨hρ''.1, hρ''.2.2⟩, fun _ v => by cases v <;> rfl, fun _ hy => hy⟩
    exact (SessOK.bind he (SessOK.caseOpt (Qa := fun ρ' x => Qa (envTl ρ') x) (Be := 0)
        (fun ρ' hp' _ => by
          rcases ρ' with (_ | ⟨ve, ρ₀⟩)
          exact ⟨trivial, le_rfl, fun x hx => hp'.2 x hx⟩)
        hn' hs')) <~ (by omega)

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Direct `SessOK.sample` certificate for `Comp.sample (.base .bv256) .unit` (and `atomicDraw256 rfl`). -/
theorem liftSessReC_draw256_sessOK
 (hw64 : 64 ≤ w)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop} :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (Comp.sample (I := fig8SmIfaceDF ℓ Pt) (.base .bv256) .unit))
      (fun _ k => SatE BV256 (1, 256) k) 16 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let O_sess := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))
  dsimp only [liftSessReC, reSampC, dropSamplePtC, dropSamplePtSamp, liftC, liftE, ptStbl, qFree]
  exact (SessOK.sample (w := w) (enc := sEnc) (O := O_sess) (I := J_re) (W := WD16 (by omega) qc)
    (UniformSamplerTag.base .bv256) .unit (Be := 0) (Bs := 6)
    (fun _ _ _ => ⟨by trivial, le_rfl, le_rfl⟩) (fun _ _ _ y _ => by
      let y' : BitVec 256 := y
      have hlen : (BitCodec.encode y').length = 256 := encode_bv_length y'
      exact ⟨lt_of_lt_of_le (by show (BitCodec.encode y').length < 2 ^ 64; rw [hlen]; decide) h2pow,
        ⟨le_rfl, by show (BitCodec.encode y').length ≤ 256; rw [hlen]⟩⟩)) <~ (by decide)

/-- Direct `SessOK.sample` certificate for `Comp.sample (.base .bv512) .unit`. -/
theorem liftSessReC_draw512_sessOK
 (hw64 : 64 ≤ w)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop} :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (Comp.sample (I := fig8SmIfaceDF ℓ Pt) (.base .bv512) .unit))
      (fun _ k => SatE BV512 (2, 512) k) 16 := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let O_sess := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))
  dsimp only [liftSessReC, reSampC, dropSamplePtC, dropSamplePtSamp, liftC, liftE, ptStbl, qFree]
  exact (SessOK.sample (w := w) (enc := sEnc) (O := O_sess) (I := J_re) (W := WD16 (by omega) qc)
    (UniformSamplerTag.base .bv512) .unit (Be := 0) (Bs := 6)
    (fun _ _ _ => ⟨by trivial, le_rfl, le_rfl⟩) (fun _ _ _ y _ => by
      let y' : BitVec 512 := y
      have hlen : (BitCodec.encode y').length = 512 := encode_bv_length y'
      exact ⟨lt_of_lt_of_le (by show (BitCodec.encode y').length < 2 ^ 64; rw [hlen]; decide) h2pow,
        ⟨le_rfl, by show (BitCodec.encode y').length ≤ 512; rw [hlen]⟩⟩)) <~ (by decide)

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- Shared `SessOK.query` core for any primitive tag `.inl g₁` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)`. -/
private theorem primBaseQuery_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (g₁ : { o // (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam o).isSome = true })
 (sh : Shp ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom (.inl g₁)))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {ca : Comp (aSessOps)
 (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega)))
 Γ ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).dom (.inl g₁))}
 {Ba Bq : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P ca (fun _ va => SatE _ sh va) Ba)
 (hBq : dfQueryWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
 (encT := encT) (decT := decT) (lam := lam) w capTag (.inl g₁) sh ≤ Bq) :
    let J_re := reSampI (dfBaseI)
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))
    let codTy := (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).cod (.inl g₁)
    SOKw A (WD16 (by omega) qc) P
      (.bind ca (.bind (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))))
      (fun _ y =>
        SatE codTy (primAnsShp ℓ (outerPrimCap ℓ) 0 codTy) y ∧
          (isFixedShpTy codTy = true → SatE codTy (primAnsShp ℓ 0 0 codTy) y))
      (Ba + Bq) := by
  intro J_re codTy
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hpq : Fits w (outerPrimCap ℓ) :=
    lt_of_lt_of_le (lt_trans (by dsimp only [outerPrimCap]; omega : outerPrimCap ℓ < 2 ^ 30)
      (by decide : 2 ^ 30 < 2 ^ 64)) h2pow
  have hcaps : Caps w codTy (primAnsShp ℓ (outerPrimCap ℓ) 0 codTy) :=
    caps_primAnsShp hw64 hℓ hpq (Nat.two_pow_pos w) codTy
  have hq : SOKw A (WD16 (by omega) qc) (fun ρ' => P (envTl ρ') ∧ SatE _ sh (envHd ρ'))
      (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero))
      (fun _ y =>
        SatE codTy (primAnsShp ℓ (outerPrimCap ℓ) 0 codTy) y ∧
          (isFixedShpTy codTy = true → SatE codTy (primAnsShp ℓ 0 0 codTy) y))
      Bq :=
    (SessOK.query (I := J_re) (W := WD16 (by omega) qc) (Sum.inl g₁) (.var .zero) (Be := 0) (Bq := Bq)
      (fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨va, _⟩)
        exact ⟨trivial, le_rfl, (hSuite.xq_le (.inl g₁) sh va hp'.2).trans hBq⟩)
      (fun ρ' _ _ y hy => by
        rcases ρ' with (_ | ⟨va, _⟩)
        have hsat : SatE codTy (primAnsShp ℓ (outerPrimCap ℓ) 0 codTy) y :=
          sat_dfAnsShp_of_ansA hPt768 capTag (.inl g₁) va y (hSuite.ans_at (.inl g₁) va y hy)
        exact ⟨valFitsW_of_sat (sEnc) w codTy _ y hcaps hsat,
          hsat, fun hf => sat_primAnsShp_of_isFixedShpTy hPt768 codTy hf y⟩)) <~ (by omega)
  exact (SessOK.bind ha (SessOK.bind hq (SessOK.ret A (WD16 (by omega) qc) (e := .var .zero) (B := 0)
        (fun _ _ _ => trivial)
        (fun ρ'' hp'' _ => by rcases ρ'' with (_ | ⟨y, _⟩); exact hp''.2)
        (fun _ _ _ => le_rfl)))) <~ (by omega)

/-- Fast `SessOK` combinator for any `sessSpqrKemOp o a` (`o : AtomicSpqrKemOp`), completely avoiding
`aComp` and `sessTblL` unfolding! -/
theorem liftSessReE_spqrOp_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (o : AtomicSpqrKemOp) (sh : Shp (o.dom ℓ Pt))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (o.dom ℓ Pt)}
 {Ba : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) a) (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (sessSpqrKemOp o a))
      (fun _ y =>
        SatE (o.cod ℓ Pt) (primAnsShp ℓ (outerPrimCap ℓ) 0 (o.cod ℓ Pt)) y ∧
          (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + (if o == .spqrChainAddEpoch then 4097 else 97) * (24 + tyDomBits (o.dom ℓ Pt) sh) +
        (sLayPtK (o.cod ℓ Pt) + 2) * 2 ^ 23 + sLayPtK (o.cod ℓ Pt) + w + 33000) := by
  let g₁ : { op // (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam op).isSome = true } := ⟨.inr o, rfl⟩
  let J0 := withAtomicSmp (sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
  let J_re := reSampI (dfBaseI)
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))
  have heq : lDFE (by omega) (sessSpqrKemOp o a) = .bind (lDFE (by omega) a)
        (.bind (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) :=
    congrArg (reSampC _)
      (dropSamplePtC_eq_local
        (J := sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (c₂ := .bind (liftC (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
            (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
            (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) (.ret a))
          (.bind (Comp.query (I := J0) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))))
        rfl _
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)
            (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) (.ret a), rfl⟩))
  rw [heq]
  have hBq : dfQueryWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w capTag (.inl g₁) sh ≤
      (if o == .spqrChainAddEpoch then 4097 else 97) * (24 + tyDomBits (o.dom ℓ Pt) sh) +
        (sLayPtK (o.cod ℓ Pt) + 2) * 2 ^ 23 + sLayPtK (o.cod ℓ Pt) + w + 33000 := by
    have hm := Nat.mul_le_mul_left (sLayPtK (o.cod ℓ Pt) + 2) (by decide : 1024 ≤ 2 ^ 23)
    dsimp only [g₁, dfQueryWeightBound_opCap, sessOpOfBaseTagLocal, sessOpAnsCapLocal]
    cases o <;> (
      dsimp only [dfQueryWeightBound, tagHmacBits, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, spqrTbl,
        atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
        ReductionDsl.atomicSpqrKemOps, Ops.sum] at hm ⊢
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      omega)
  exact (primBaseQuery_sessOK hw64 hPt hℓ capTag A qc hSuite g₁ sh ha hBq) <~ (by omega)

/-- Fast `SessOK` combinator for any `sessGroupOp o a` (`o : AtomicGroupOp`). -/
theorem liftSessReE_grpOp_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (o : AtomicGroupOp) (sh : Shp (o.dom ℓ Pt))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ (o.dom ℓ Pt)}
 {Ba : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) a) (fun _ va => SatE (o.dom ℓ Pt) sh va) Ba) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (sessGroupOp o a))
      (fun _ y =>
        SatE (o.cod ℓ Pt) (primAnsShp ℓ (outerPrimCap ℓ) 0 (o.cod ℓ Pt)) y ∧
          (isFixedShpTy (o.cod ℓ Pt) = true → SatE (o.cod ℓ Pt) (primAnsShp ℓ 0 0 (o.cod ℓ Pt)) y))
      (Ba + 97 * (24 + tyDomBits (o.dom ℓ Pt) sh) + 312 * 1024 + w + 33310) := by
  let g₁ : { op // (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam op).isSome = true } :=
    ⟨.inl (.inl (.inr o)), rfl⟩
  let J0 := withAtomicSmp (sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
  let J_re := reSampI (dfBaseI)
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))
  have hcod : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).cod (.inl g₁) = o.cod ℓ Pt := rfl
  have hK : sLayPtK ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).cod (.inl g₁)) ≤ 310 := by
    rw [hcod]
    cases o <;> (
      dsimp only [sLayPtK, AtomicGroupOp.cod, SessionPrim.grpCod, B, BV256, PtT]
      omega)
  have heq : lDFE (by omega) (sessGroupOp o a) = .bind (lDFE (by omega) a)
        (.bind (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) :=
    congrArg (reSampC _)
      (dropSamplePtC_eq_local
        (J := sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (c₂ := .bind (liftC (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
            (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
            (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) (.ret a))
          (.bind (Comp.query (I := J0) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))))
        rfl _
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)
            (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) (.ret a), rfl⟩))
  rw [heq]
  have hBq : dfQueryWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w capTag (.inl g₁) sh ≤
      97 * (24 + tyDomBits (o.dom ℓ Pt) sh) + 312 * 1024 + w + 33310 := by
    dsimp only [g₁, dfQueryWeightBound_opCap, sessOpOfBaseTagLocal, sessOpAnsCapLocal]
    cases o <;> (
      dsimp only [dfQueryWeightBound, tagHmacBits, sessBaseIface, withBaseSmp, sessPtIface,
        withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, grpTbl,
        atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
        ReductionDsl.atomicGroupOps, Ops.sum, sLayPtK, AtomicGroupOp.cod, SessionPrim.grpCod,
        B, BV256, PtT]
      omega)
  exact (primBaseQuery_sessOK hw64 hPt hℓ capTag A qc hSuite g₁ sh ha hBq) <~ (by omega)

/-- Fast `SessOK` combinator for `sessPtEncOp .ptEncPk a`. -/
theorem liftSessReE_ptEnc_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {a : Expr (aSessOps) Γ PtT}
 {Ba : ℕ}
 (ha : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) a) (fun _ va => SatE PtT (1, 768) va) Ba) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (sessPtEncOp .ptEncPk a)) (fun _ y => SatE PK (2, 256) y)
      (Ba + w + 300000) := by
  let g₁ : { op // (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam op).isSome = true } :=
    ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩
  let J0 := withAtomicSmp (sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
  let J_re := reSampI (dfBaseI)
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))
  have hcod : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).cod (.inl g₁) = PK := rfl
  have hK : sLayPtK ((sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)).cod (.inl g₁)) ≤ 150 := by
    rw [hcod]; dsimp only [sLayPtK, PK]; omega
  have heq : lDFE (by omega) (sessPtEncOp .ptEncPk a) = .bind (lDFE (by omega) a)
        (.bind (Comp.query (I := J_re) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))) :=
    congrArg (reSampC _)
      (dropSamplePtC_eq_local
        (J := sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (c₂ := .bind (liftC (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
            (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
            (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) (.ret a))
          (.bind (Comp.query (I := J0) (Sum.inl g₁) (.var .zero)) (.ret (.var .zero))))
        rfl _
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)
            (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) (.ret a), rfl⟩))
  rw [heq]
  have hBq : dfQueryWeightBound_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w capTag (.inl g₁) (1, 768) ≤ w + 300000 := by
    have hm := Nat.mul_le_mul_right 1024 (Nat.add_le_add_right hK 2)
    dsimp only [g₁, dfQueryWeightBound_opCap, sessOpOfBaseTagLocal, sessOpAnsCapLocal,
      dfQueryWeightBound, tagHmacBits, sessBaseIface, withBaseSmp, sessPtIface,
      withOpQ, Sum.elim, Option.get, Option.map, sessTblL, sessTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum, fig8Tbl, fsTbl, ptEncTbl,
      atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
      ReductionDsl.atomicPtEncOps, Ops.sum, PtT, tyDomBits] at hm ⊢
    omega
  exact (primBaseQuery_sessOK hw64 hPt hℓ capTag A qc hSuite g₁ (1, 768) ha hBq).conseq (fun _ hp => hp)
    (fun _ y _ _ => by
      let y' : PublicKey := y
      exact ⟨le_rfl, by show (BitCodec.encode y').length ≤ 256; rw [pk_len]⟩)
    (by omega)

/-- Fast `SessOK` combinator for challenger queries `Comp.query g₀ e` (`g₀ : SMTagDF`, `qFree e`). -/
theorem liftSessReC_chalQuery_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (A : AnsPred (reSampI (dfBaseI) (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (g₀ : SMTagDF) (sh : Shp ((fig8SmIfaceDF ℓ Pt).dom g₀))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {e : Expr (aSessOps) Γ ((fig8SmIfaceDF ℓ Pt).dom g₀)}
 {Be : ℕ}
 (hqf : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam) e = true)
 (he : SOKw A (WD16 (by omega) qc) P (.ret e) (fun _ ve => SatE ((fig8SmIfaceDF ℓ Pt).dom g₀) sh ve) Be) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (Comp.query (I := fig8SmIfaceDF ℓ Pt) g₀ e))
      (fun _ y =>
        SatE ((fig8SmIfaceDF ℓ Pt).cod g₀)
          (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
            (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr g₀))) y)
      (Be + 97 * (24 + tyDomBits ((fig8SmIfaceDF ℓ Pt).dom g₀) sh) +
        dfTightChalWeight w capTag g₀) := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hpq : Fits w (outerPrimCap ℓ) :=
    lt_of_lt_of_le (lt_trans (by dsimp only [outerPrimCap]; omega : outerPrimCap ℓ < 2 ^ 30)
      (by decide : 2 ^ 30 < 2 ^ 64)) h2pow
  have hcapNat : Fits w fig8CapNat := lt_of_lt_of_le (by dsimp only [fig8CapNat]; decide) h2pow
  have hcaps := caps_dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw64 hℓ hpq capTag hcapTag hcapNat (.inr (.inr g₀))
  rw [liftSessReC_query_qFree C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) g₀ e hqf]
  exact (SessOK.query (W := WD16 (by omega) qc) (.inr (.inr g₀)) e (Be := Be)
    (Bq := 97 * (24 + tyDomBits ((fig8SmIfaceDF ℓ Pt).dom g₀) sh) + dfTightChalWeight w capTag g₀)
    (fun ρ hp hρ => by
      have hsv := he.post ρ hp hρ (e.eval ρ) (pure_mem_gsupp_local _)
      have hxq := hSuite.xq_le (.inr (.inr g₀)) sh (e.eval ρ) hsv
      change qc.XQ (.inr (.inr g₀)) (e.eval ρ) + 6 ≤
        97 * (24 + 0 + tyDomBits ((fig8SmIfaceDF ℓ Pt).dom g₀) sh) + dfTightChalWeight w capTag g₀ at hxq
      refine ⟨he.fits ρ hp hρ, he.dyn ρ hp hρ, ?_⟩
      change qc.XQ (.inr (.inr g₀)) (e.eval ρ) + 6 ≤ _
      omega)
    (fun ρ _ _ y hy => by
      have hsat := sat_dfAnsShp_of_ansA hPt768 capTag (.inr (.inr g₀)) (e.eval ρ) y
        (hSuite.ans_at (.inr (.inr g₀)) (e.eval ρ) y hy)
      exact ⟨valFitsW_of_sat (sEnc) w _ _ y hcaps hsat, hsat⟩)) <~ (by omega)

end AutoVars

end QuerySuiteAndTightHooks

/-! ## §2. `DFReach` (`kemTrackReachShp`, `dfReachShp`), Monotonicity, & `smRTFitsTS` `< 10 ^ 6` Closure -/

section DFReachAndPhaseOut

/-- Shape of `kemTrackT ℓ Pt` after `j` handled queries, using `pqShp` on `kemSentEntryT`
`payloadSuffix` (`B 64` produced by `.spqrBraidSend`). -/
@[expose] def kemTrackReachShp (ℓ q j : ℕ) {Pt : Type} : Shp (kemTrackT ℓ Pt) :=
  let nc := natCap j
  let lc := listCap q j
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  ((1, 64), (((), ((2, 512), ((2, 512), (1, 256)))), ((pqShp, pqShp), ((lc, (((1, 64), pqShp), (1, 32))),
       ((nc, nc), ((2, 512), (1, 256)))))))

/-- Full step-indexed shape of `dfHaltedT ℓ Pt` after `j = q - k` handled queries. -/
@[expose] def dfReachShp (ℓ q j : ℕ) {Pt : Type} : Shp (dfHaltedT ℓ Pt) :=
  ((simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j))), kemTrackReachShp ℓ q j)

/-- Step-indexed reachable-state invariant for `(v1SessionRedsHaltedClamped …).simDeliverForge`
(`k ≤ q` remaining queries). -/
@[expose] def DFReach (ℓ q : ℕ) {Pt : Type} [BitCodec Pt]
    (k : ℕ) (s : (dfHaltedT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (dfHaltedT ℓ Pt) (dfReachShp ℓ q (q - k)) s ∧
    RawSnapsWF s.1.1.2.2.2

theorem caps_dfReachShp {ℓ w q j : ℕ} {Pt : Type}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q) :
    Caps w (dfHaltedT ℓ Pt) (dfReachShp ℓ q j) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h230 : 2 ^ 30 < 2 ^ 64 := by decide
  have hnc : Fits w (natCap j) := by
    refine lt_of_lt_of_le ?_ h2pow
    dsimp only [natCap]
    have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    omega
  have hlc : Fits w (listCap q j) := by
    refine lt_of_lt_of_le ?_ h2pow
    dsimp only [listCap]
    have hqlt : q + 4 ≤ 2 ^ 31 := by omega
    have hjm : j * (q + 4) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) hqlt
    omega
  have hsk : Fits w (skCap q) := lt_of_lt_of_le (by dsimp only [skCap]; omega) h2pow
  have hpq : Fits w (outerPrimCap ℓ) :=
    lt_of_lt_of_le (lt_trans (by dsimp only [outerPrimCap]; omega : outerPrimCap ℓ < 2 ^ 30) h230) h2pow
  have hhon : Fits w (9 * L_honest ℓ + 1) := by
    have hL : L_honest ℓ ≤ 10200000 := by dsimp only [L_honest]; omega
    exact lt_of_lt_of_le (lt_trans (by omega : 9 * L_honest ℓ + 1 < 2 ^ 30) h230) h2pow
  have h8ℓ : Fits w (8 * ℓ) := lt_of_lt_of_le (lt_trans (by omega : 8 * ℓ < 2 ^ 30) h230) h2pow
  have h32 : Fits w 32 := lt_of_lt_of_le (by decide) h2pow
  have h64 : Fits w 64 := lt_of_lt_of_le (by decide) h2pow
  have h256 : Fits w 256 := lt_of_lt_of_le (by decide) h2pow
  have h512 : Fits w 512 := lt_of_lt_of_le (by decide) h2pow
  have h768 : Fits w 768 := lt_of_lt_of_le (by decide) h2pow
  have h5 : Fits w 5 := lt_of_lt_of_le (by decide) h2pow
  have h2000 : Fits w 2000 := lt_of_lt_of_le (by decide) h2pow
  have h225 : Fits w (2 ^ 25) := lt_of_lt_of_le (by decide) h2pow
  have hpos : Caps w (posTy : Ty (atomicSig ℓ Pt)) ((), (natCap j, natCap j)) := ⟨trivial, hnc, hnc⟩
  have hct : Caps w (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) :=
    ⟨⟨hnc, h768⟩, hnc, ⟨hhon, h64⟩, h256⟩
  have hmir : Caps w (simMirT ℓ Pt) (simMirShp ℓ q j) :=
    ⟨trivial, trivial, ⟨hnc, hnc⟩, ⟨hnc, hnc⟩, hnc, ⟨hlc, hpos, h8ℓ, hhon⟩, ⟨hlc, hpos⟩, ⟨hlc, hpos⟩,
      ⟨hnc, hnc⟩, ⟨hlc, hnc⟩, hlc, trivial, hnc⟩
  have hch : Caps w (ghostChainT ℓ Pt) ((2, 256), (natCap j, (natCap j, (2000, natCap j)))) :=
    ⟨h256, hnc, hnc, h2000, hnc⟩
  have hbase : Caps w (simBaseT ℓ Pt) (simBaseShp ℓ q j) :=
    ⟨hmir, ⟨hpq, hpq⟩, ⟨h32, h32⟩, trivial, ⟨hlc, hhon, hct⟩, ⟨⟨h5, hch⟩, h5, hch⟩, hnc, trivial⟩
  have hrs : Caps w (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), (natCap j, (skCap q, (natCap j, (1, 256))))) :=
    ⟨h256, hnc, hsk, hnc, h256⟩
  have hkept : Caps w (keptT ℓ Pt) (keptShp q j) :=
    ⟨⟨trivial, h256, ⟨h256, hnc⟩, hrs, ⟨h768, h256⟩, h768, hnc⟩, hrs⟩
  have hfull : Caps w (simFullT ℓ Pt) (simFullShp ℓ q j) :=
    ⟨hbase, ⟨hkept, hkept⟩, ⟨hlc, hct, h256, hnc⟩, hlc, trivial, hnc, h225⟩
  have htr : Caps w (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) :=
    ⟨h64, ⟨trivial, h512, h512, h256⟩, ⟨hpq, hpq⟩, ⟨hlc, ⟨h64, hpq⟩, h32⟩, ⟨hnc, hnc⟩, h512, h256⟩
  exact ⟨⟨hfull, hlc, hct⟩, htr⟩

theorem dfReach_valFitsW {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {s : (dfHaltedT ℓ Pt).denote} (_hk : k ≤ q) (hR : DFReach ℓ q k s) :
    ValFitsW w (aEnc ℓ Pt) (dfHaltedT ℓ Pt) s :=
  valFitsW_of_sat (aEnc ℓ Pt) w (dfHaltedT ℓ Pt) (dfReachShp ℓ q (q - k)) s
    (caps_dfReachShp hw64 hℓ hq32 (Nat.sub_le q k)) hR.1

theorem dfReachShp_mono {ℓ q j₁ j₂ : ℕ} {Pt : Type} (hj : j₁ ≤ j₂) :
    Shp.Le (dfHaltedT ℓ Pt) (dfReachShp ℓ q j₁) (dfReachShp ℓ q j₂) := by
  have hnc : natCap j₁ ≤ natCap j₂ := by
    dsimp only [natCap]; exact Nat.add_le_add_left (Nat.mul_le_mul_right 25010 hj) _
  have hlc : listCap q j₁ ≤ listCap q j₂ := by
    dsimp only [listCap]; exact Nat.add_le_add_right (Nat.mul_le_mul_right (q + 4) hj) _
  have hpos : Shp.Le (posTy : Ty (atomicSig ℓ Pt))
      ((), (natCap j₁, natCap j₁)) ((), (natCap j₂, natCap j₂)) := ⟨trivial, hnc, hnc⟩
  have hct : Shp.Le (fig8CtT (ℓ := ℓ) (Pt := Pt))
      (honestFig8CtShp ℓ (natCap j₁)) (honestFig8CtShp ℓ (natCap j₂)) :=
    ⟨⟨hnc, ⟨le_rfl, le_rfl⟩⟩, hnc, ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩⟩
  have hmir : Shp.Le (simMirT ℓ Pt) (simMirShp ℓ q j₁) (simMirShp ℓ q j₂) :=
    ⟨trivial, trivial, ⟨hnc, hnc⟩, ⟨hnc, hnc⟩, hnc, ⟨hlc, hpos, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩,
     ⟨hlc, hpos⟩, ⟨hlc, hpos⟩, ⟨hnc, hnc⟩, ⟨hlc, hnc⟩, ⟨hlc, trivial, hnc⟩⟩
  have hch : Shp.Le (ghostChainT ℓ Pt) ((2, 256), (natCap j₁, (natCap j₁, (2000, natCap j₁))))
      ((2, 256), (natCap j₂, (natCap j₂, (2000, natCap j₂)))) :=
    ⟨⟨le_rfl, le_rfl⟩, hnc, hnc, le_rfl, hnc⟩
  have hbase : Shp.Le (simBaseT ℓ Pt) (simBaseShp ℓ q j₁) (simBaseShp ℓ q j₂) :=
    ⟨hmir, ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩,
     trivial, ⟨hlc, ⟨le_rfl, le_rfl⟩, hct⟩,
     ⟨⟨le_rfl, hch⟩, le_rfl, hch⟩, hnc, trivial⟩
  have hrs : Shp.Le (fsRecvStT (ℓ := ℓ) (Pt := Pt)) ((1, 256), (natCap j₁, (skCap q, (natCap j₁, (1, 256)))))
      ((1, 256), (natCap j₂, (skCap q, (natCap j₂, (1, 256))))) :=
    ⟨⟨le_rfl, le_rfl⟩, hnc, le_rfl, hnc, ⟨le_rfl, le_rfl⟩⟩
  have hkept : Shp.Le (keptT ℓ Pt) (keptShp q j₁) (keptShp q j₂) :=
    ⟨⟨trivial, ⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, hnc⟩, hrs,
      ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩, hnc⟩, hrs⟩
  have hfull : Shp.Le (simFullT ℓ Pt) (simFullShp ℓ q j₁) (simFullShp ℓ q j₂) :=
    ⟨hbase, ⟨hkept, hkept⟩, ⟨hlc, hct, ⟨le_rfl, le_rfl⟩, hnc⟩, ⟨hlc, trivial, hnc, ⟨le_rfl, le_rfl⟩⟩⟩
  have htr : Shp.Le (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j₁) (kemTrackReachShp ℓ q j₂) :=
    ⟨⟨le_rfl, le_rfl⟩, ⟨trivial, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩,
     ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩,
     ⟨hlc, ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩⟩,
     ⟨hnc, hnc⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
  exact ⟨⟨hfull, hlc, hct⟩, htr⟩

/-- Recovers `Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) v` from ANY `(sb, se)` shape with
`se ≤ 9 * L_honest ℓ + 1`. -/
theorem sat_honestBytesShp_of_enc_le {ℓ sb se : ℕ} {Pt : Type} [BitCodec Pt] {v : Bytes}
    (hv : Sat (aEnc ℓ Pt) (B 32) (sb, se) v) (hse : se ≤ 9 * L_honest ℓ + 1) :
    Sat (aEnc ℓ Pt) (B 32) (honestBytesShp ℓ) v := by
  have henc : (aEnc ℓ Pt (.bytes 32) v).length ≤ se := hv.2
  rw [aEnc_bytes_length] at henc
  have hlen : v.length ≤ L_honest ℓ := by omega
  refine ⟨?_, ?_⟩
  · change (v.length + 31) / 32 ≤ (L_honest ℓ + 31) / 32
    exact Nat.div_le_div_right (by omega)
  · show (aEnc ℓ Pt (.bytes 32) v).length ≤ 9 * L_honest ℓ + 1
    rw [aEnc_bytes_length]; omega

/-- `smRTFitsTS ℓ Pt (outerSessTS ℓ) q_sess v` at `ℓ < 10 ^ 6` with `.tr`/`.ch` `48 * ℓ + 2 ^ 25 + 2 ^ 17`
headroom on `v.1`. -/
theorem smRTFitsTS_of_arms_lt1M {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hℓ : ℓ < 10 ^ 6) (q_sess : (SessG ℓ).Domain)
    (v : (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))).denote)
    (h0 : (BitCodec.encode v.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17)
    (h1 : (BitCodec.encode (v.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024)
    (h2 : (BitCodec.encode v.2.2).length ≤ 2 ^ 25 + 8) : smRTFitsTS ℓ Pt (outerSessTS ℓ) q_sess v := by
  have hfc : smRTFlatConst ℓ Pt ≤ 512 := by
    dsimp only [smRTFlatConst, flatTimeConst, recvResultT, smRrT, GhostStT]
    decide
  dsimp only [smRTFitsTS, Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase.smRTFitsTS, outerSessTS]
  rcases q_sess with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _)
  · change 2 * (64 + 48 * (BitCodec.encode v.1).length + smRTFlatConst ℓ Pt) ≤ _
    omega
  · change 2 * (64 + 48 * (BitCodec.encode v.1).length + smRTFlatConst ℓ Pt) ≤ _
    omega
  · change 2 * (64 + 48 * (BitCodec.encode (v.2.1.map recvResultDec)).length + smRTFlatConst ℓ Pt) ≤ _
    omega
  · change 2 * (64 + 48 * (BitCodec.encode (v.2.1.map recvResultDec)).length + smRTFlatConst ℓ Pt) ≤ _
    omega
  · have hmap : Option.map id v.2.2 = v.2.2 := by cases v.2.2 <;> rfl
    change 2 * (64 + 48 * (BitCodec.encode (Option.map id v.2.2)).length + smRTFlatConst ℓ Pt) ≤ _
    rw [hmap]
    omega

end DFReachAndPhaseOut

/-! ## §3. Static `size ≤ 2 ^ 25` & `cost ≤ 2 ^ 28 * (q + 2)` Bounds -/

section StaticSizeAndCost

theorem simDeliverForgeClamped_size_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simDeliverForge).size ≤ 2 ^ 25 := by
  rw [v1SessionRedsHaltedClamped_simDeliverForge_eq,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted]
  set qep' := min qep (q + 4)
  have hqep : qep' ≤ q + 10 := (Nat.min_le_right qep (q + 4)).trans (by omega)
  have hsz := simDeliverForgeRedProgHalted_size_le (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep' q hqep
  have hq1 : q + 1 < 2 ^ 31 := by omega
  have hsq : (q + 1) ^ 2 < 2 ^ 62 := by nlinarith
  have hqepLt : qep' + 1 < 2 ^ 32 := by have := Nat.min_le_right qep (q + 4); omega
  have hbqep : bits (qep' + 1) ≤ 32 := bits_le_of_lt_pow (by decide) hqepLt
  have hrcb : ratchetCostBudget q (qep' + 1) < 2 ^ 89 := by
    unfold ratchetCostBudget
    have hmfj : maxForwardJumps = 25000 := rfl
    rw [hmfj]
    have hm1 : 25000 + bits (qep' + 1) < 2 ^ 15 := by omega
    have hm2 : (q + 1) ^ 2 * (25000 + bits (qep' + 1)) < 2 ^ 62 * 2 ^ 15 := Nat.mul_lt_mul_of_lt_of_lt hsq hm1
    have hm3 : 2 ^ 12 * ((q + 1) ^ 2 * (25000 + bits (qep' + 1))) < 2 ^ 12 * (2 ^ 62 * 2 ^ 15) :=
      Nat.mul_lt_mul_of_pos_left hm2 (by decide)
    rw [← Nat.mul_assoc] at hm3
    omega
  have hbrcb : bits (ratchetCostBudget q (qep' + 1)) ≤ 89 := bits_le_of_lt_pow (by decide) hrcb
  have hred : reductionSizeBudget = 2 ^ 24 := rfl
  omega


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt

omit [SampleableType Pt] in
private theorem stepKemFailSendPolyC_cost_local
 (q : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface (sSig) T}
 {Γ : List (Ty (sSig))}
 (trE : Expr (aSessOps) Γ (kemTrackT ℓ Pt))
 (qBE : Expr (aSessOps) Γ .bool)
 (rqE : Expr (aSessOps) Γ BV512) :
    (stepKemFailSendPolyC q (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) trE qBE rqE).cost ≤
      trE.cost + qBE.cost + rqE.cost + 4 * q + 1160000 := by
  let Γ0 := Ty.prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ
  let Γc := BV512 :: Ty.sum BV512 (.prod BV512 BV256) :: Ty.prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ0
  have hhon := honestExchangeFailsPolyC_cost_le (I := I) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γc) .v0
    (encRandBvAtomicE (.snd (.snd .v2)))
  dsimp only [stepKemFailSendPolyC, nextKemCandPolyC, stepPostKemSendE, nextKemCoinsAtomicE,
    encRandBvAtomicE, isKeysUnsampledV1E, isHeaderReceivedV1E, ekSideIsAE, boolEqE,
    trE_e, trE_c, trE_st, trE_sentB, trE_sendCtr, trE_cand, trMk, pGet, pSet] at hhon ⊢
  generalize honestExchangeFailsPolyC (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) .v0 _ = cHon at hhon ⊢
  have hb1 : bits 1 = 1 := rfl
  have hb2 : bits 2 = 2 := rfl
  have hp1 : ((1 : ℕ+) : ℕ) = 1 := rfl
  have hp32 : ((32 : ℕ+) : ℕ) = 32 := rfl
  have hp64 : ((64 : ℕ+) : ℕ) = 64 := rfl
  simp only [cost_eLet, cost_sOpSpqr, cost_sOpPure, ReductionDsl.AtomicSpqrKemOp.cost, AtomicPureOp.cost,
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, List.length_singleton,
    hb1, hb2, hp1, hp32, hp64] at hhon ⊢
  omega

omit [SampleableType Pt] in
private theorem dfPostSendStateE_cost_local
 (idA idB : IdentityKey) (hℓ : ℓ < 10 ^ 6)
 {Γ : List (Ty (sSig))}
 (stE : Expr (aSessOps) Γ (dfFullT ℓ Pt))
 (s1E : Expr (aSessOps) Γ (simMirT ℓ Pt))
 (qE : Expr (aSessOps) Γ .bool)
 (m0E : Expr (aSessOps) Γ PlainT)
 (isChallE : Expr (aSessOps) Γ .bool)
 (pq'E : Expr (aSessOps) Γ (B 32))
 (pnE : Expr (aSessOps) Γ U32)
 (cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    (dfPostSendStateE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idA idB stE s1E qE m0E isChallE pq'E pnE cE).cost ≤
      stE.cost + s1E.cost + qE.cost + m0E.cost + isChallE.cost + pq'E.cost + pnE.cost +
        cE.cost + 700000 := by
  let AOps := aSessOps
  let Γ1 := dfPostSendArgT ℓ Pt :: Γ
  let Γ2 := B (ℓ := ℓ) (Pt := Pt) 32 :: Γ1
  have hw := toWireAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (Γ := Γ1) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))
  let s1' : Expr AOps Γ2 (simMirT ℓ Pt) := .fst (.snd .v1)
  let q1 : Expr AOps Γ2 .bool := .fst (.snd (.snd .v1))
  let recE : Expr AOps Γ2 (simRecT ℓ Pt) :=
    .pair (.pair q1 (.pair (pGet (mEpoch s1') q1) (.add (pGet (mIdx s1') q1) (.nat 1))))
      (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)
  have hmr := cost_mRecordE s1' q1 recE (.fst (.snd (.snd (.snd (.snd .v1)))))
  have hks := keptSendAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) idA idB (Γ := Γ2) (pGet (scKept (.fst (.fst .v1))) q1)
  have hb0 : bits 0 = 1 := bits_zero
  have hb1 : bits 1 = 1 := rfl
  have hb2 : bits 2 = 2 := rfl
  dsimp only [Γ1, Γ2, s1', q1, recE, pGet, mEpoch, mIdx, scKept, Expr.v0, Expr.v1, Expr.cost] at hw hmr hks
  simp only [hb1] at hmr
  dsimp only [dfPostSendStateE, dfSmRSendSomeE, pGet, pSet, sendsInE, scBase, scKept, scSent, scSnaps, scMk,
    ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, ssMk,
    mEpoch, mIdx, f8Id, f8VS, f8Tcur, Expr.v0, Expr.v1, Expr.v2]
  generalize toWireAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ = ew at hw ⊢
  generalize mRecordE (ℓ := ℓ) (Pt := Pt) _ _ _ _ = emr at hmr ⊢
  generalize keptSendAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ _ _ = eks at hks ⊢
  simp only [cost_eLet, Expr.cost, hb0, hb1, hb2]
  omega

private theorem dfSendStepHaltedC_cost_local
 (idA idB : IdentityKey) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
 {Γ : List (Ty (sSig))}
 (stHaltedE : Expr (aSessOps) Γ (dfHaltedT ℓ Pt))
 (qE : Expr (aSessOps) Γ .bool)
 (m0E : Expr (aSessOps) Γ PlainT)
 (chalE : Expr (aSessOps) Γ (.opt PlainT))
 (rE : Expr (aSessOps) Γ (.opt BV512)) :
    (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      idA idB qep q stHaltedE qE m0E chalE rE).cost ≤
      stHaltedE.cost + qE.cost + m0E.cost + chalE.cost + rE.cost +
        10000000 + 100 * q + 512 * bits (qep + 1) := by
  let AOps := aSessOps
  let DFIface := fig8SmIfaceDF ℓ Pt
  have hbqep : bits qep ≤ bits (qep + 1) := bits_mono (Nat.le_succ qep)
  let inpT := dfSendHaltedInpT ℓ Pt
  let trPairT : Ty (sSig) := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)
  let pubPairT : Ty (sSig) := .prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt))
  let Γ0 := inpT :: Γ
  let Γ1 := simMirT ℓ Pt :: Γ0
  let Γ2 := BV512 (ℓ := ℓ) (Pt := Pt) :: Γ1
  let Γ3 := trPairT :: Γ2
  let Γ4 := Ty.opt (BV256 (ℓ := ℓ) (Pt := Pt)) :: Γ3
  let Γ5 := U32 (ℓ := ℓ) (Pt := Pt) :: Γ4
  let Γ6 := Ty.opt pubPairT :: Γ5
  let Γ7 := pubPairT :: Γ6
  let Γ8 := Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: Γ7
  let Γ9 := fig8CtT (ℓ := ℓ) (Pt := Pt) :: Γ8
  let mir0 : Expr AOps Γ0 (simMirT ℓ Pt) := ssMir (scBase (.fst (.fst (.fst .v0))))
  let q0 : Expr AOps Γ0 .bool := .fst (.snd .v0)
  have hmnb := cost_mNoBobEpoch0E mir0 q0
  have hmep := cost_mEpMgmtE qep mir0 q0 (dfIsSomeE (.snd (.snd (.snd (.snd .v0)))))
  have hmsc := cost_mSafeChE (O' := AOps) (Γ := Γ1) .v0 (.fst (.snd .v1))
  have hdrq : (dfDrawRqC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ1)
      (.snd (.snd (.snd (.snd .v1))))).cost ≤
      (Expr.snd (.snd (.snd (.snd (.v1 : Expr AOps Γ1 _))))).cost + 50 := by
    dsimp only [dfDrawRqC, fig8SmIfaceDF, ReductionDsl.atomicSamplers,
      ReductionDsl.unifSamplers, ReductionDsl.AtomicUnifBase.cost, Expr.v0, Comp.cost, Expr.cost]
    omega
  have htrk := stepKemFailSendPolyC_cost_local q (I := DFIface) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ2)
    (.snd (.fst .v2)) (.fst (.snd .v2)) .v0
  have hdrc : (dfDrawRcOptC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ3)
      (.snd (.snd (.snd (.snd .v3))))).cost ≤
      (Expr.snd (.snd (.snd (.snd (.v3 : Expr AOps Γ3 _))))).cost + 50 := by
    dsimp only [dfDrawRcOptC, fig8SmIfaceDF, ReductionDsl.atomicSamplers,
      ReductionDsl.unifSamplers, ReductionDsl.AtomicUnifBase.cost, Expr.v0, Comp.cost, Expr.cost]
    omega
  let inp4 : Expr AOps Γ4 inpT := .var (.succ (.succ (.succ (.succ .zero))))
  let mir4 : Expr AOps Γ4 (simMirT ℓ Pt) := ssMir (scBase (.fst (.fst (.fst inp4))))
  let q4 : Expr AOps Γ4 .bool := .fst (.snd inp4)
  let pn4 : Expr AOps Γ4 U32 :=
    .ite (dfNatNeE (pGet (mEpoch .v3) q4) (pGet (mEpoch mir4) q4)) (dfIdxPredU32E (pGet (mIdx mir4) q4))
      (pGet (ssPn (scBase (.fst (.fst (.fst inp4))))) q4)
  have hpn4 : pn4.cost ≤ 150 := by
    have hb1 : bits 1 = 1 := rfl
    dsimp only [inpT, trPairT, Γ0, Γ1, Γ2, Γ3, Γ4, inp4, mir4, q4, pn4, dfNatNeE, dfOrE,
      dfIdxPredU32E, pGet, mEpoch, mIdx, ssPn, ssMir, scBase, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    simp only [cost_eLet, cost_sOpPure, AtomicPureOp.cost, Expr.cost, hb1]
    omega
  let inp5 : Expr AOps Γ5 inpT := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
  let base5 : Expr AOps Γ5 (simBaseT ℓ Pt) := scBase (.fst (.fst (.fst inp5)))
  let q5 : Expr AOps Γ5 .bool := .fst (.snd inp5)
  let addr5 : Expr AOps Γ5 (.opt (B 32)) :=
    .ite (.and (.not q5) (ssUnackA base5)) (optBytesLitE (paramsV1 C K idA idB).addrAB) .none
  have hpub : (mkPubAtomicC DFIface
      (.pair (pGet (ssPq base5) q5) (.pair .v3 (.pair .v0 addr5)))).cost ≤ 2144300 := by
    have hm := mkPubAtomicC_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) DFIface (Γ := Γ5)
      (.pair (pGet (ssPq base5) q5) (.pair .v3 (.pair .v0 addr5)))
    have hab := optBytesLitE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (Γ := Γ5) (paramsV1 C K idA idB).addrAB 36
      (serializedPartyAddresses_len_le_36 .A .B)
    dsimp only [inpT, trPairT, Γ0, Γ1, Γ2, Γ3, Γ4, Γ5, inp5, base5, q5, addr5,
      pGet, ssPq, ssUnackA, scBase, Expr.v0, Expr.v3] at hm hab ⊢
    generalize optBytesLitE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) _ = eab at hab hm ⊢
    simp only [Expr.cost] at hm ⊢
    omega
  let inp9 : Expr AOps Γ9 inpT :=
    .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have hpost := dfPostSendStateE_cost_local (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB hℓ (Γ := Γ9)
    (.fst (.fst inp9)) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.fst (.snd inp9)) (.fst (.snd (.snd inp9))) (dfIsSomeE (.fst (.snd (.snd (.snd inp9)))))
    (.fst .v2) (.var (.succ (.succ (.succ (.succ .zero))))) .v0
  dsimp only [AOps, DFIface, inpT, trPairT, pubPairT, Γ0, Γ1, Γ2, Γ3, Γ4, Γ5, Γ6, Γ7, Γ8, Γ9,
    mir0, q0, inp4, mir4, q4, pn4, inp5, base5, q5, addr5, inp9,
    dfSendStepHaltedC, dfOrE, dfIsSomeE, dfSmRNoneE, trE_cand,
    ssStopped, mWin, ssMir, scBase, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    at hmnb hmep hmsc hdrq htrk hdrc hpn4 hpub hpost ⊢
  generalize mNoBobEpoch0E (ℓ := ℓ) (Pt := Pt) _ _ = emnb at hmnb ⊢
  generalize mEpMgmtE (ℓ := ℓ) (Pt := Pt) _ _ _ _ = emep at hmep ⊢
  generalize mSafeChE (ℓ := ℓ) (Pt := Pt) _ _ = emsc at hmsc ⊢
  generalize dfDrawRqC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _ = cdrq at hdrq ⊢
  generalize stepKemFailSendPolyC q (I := fig8SmIfaceDF ℓ Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _ _ _ = ctrk at htrk ⊢
  generalize dfDrawRcOptC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _ = cdrc at hdrc ⊢
  generalize (Expr.ite (dfNatNeE _ _) _ _ : Expr (aSessOps) _ _) = epn4 at hpn4 ⊢
  generalize mkPubAtomicC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ _ = cpub at hpub ⊢
  generalize dfPostSendStateE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ _ _ _ _ _ _ _ _ _ = epost at hpost ⊢
  simp only [cost_eLet, Comp.cost, Expr.cost] at hmnb hmep hmsc hdrq htrk hdrc hpn4 hpub hpost ⊢
  omega

end AutoVars

private theorem dfStepHaltedC_cost_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (hℓ : ℓ < 10 ^ 6) : (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q).cost ≤
      199000000 + 100000000 * q + 4096 * bits (qep + 1) := by
  let ASig := atomicSig ℓ Pt
  let AOps := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  let DFIface := fig8SmIfaceDF ℓ Pt
  let Γs : List (Ty ASig) := [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γr0 : List (Ty ASig) :=
    [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γr2 : List (Ty ASig) :=
    [dfRecvOutT ℓ Pt, .opt .nat, dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool,
      dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γc : List (Ty ASig) := [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  have hs := dfSendStepHaltedC_cost_local (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB qep q hℓ (Γ := Γs)
    (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
    (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero))))
  have hfnd := findRevHonestIdxE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γr0)
    (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero))))))) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
  have hr : Comp.cost (O := AOps) (I := DFIface)
      (dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q) ≤
      185000000 + 40000000 * q + 512 * bits (qep + 1) :=
    dfRecvHookC_cost (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q hℓ
  have hdel := kemOnDeliverPostAtomicE_cost (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q (Γ := Γr2)
    (.fst (.var (.succ (.succ .zero)))) (.var (.succ .zero)) (.fst (.var .zero))
    (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
  let sc := simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q
  have hc := sc.hcorr_c hℓ (Γ := Γc) (.fst (.var (.succ (.succ .zero)))) (.var .zero)
  dsimp only [AOps, DFIface, dfStepHaltedC, classifySmQEH, smRRecvPackEH, wkTop1CompH] at hs hfnd hr hdel hc ⊢
  generalize dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB qep q _ _ _ _ _ = cSend at hs ⊢
  generalize findRevHonestIdxE (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q _ _ _ = eFnd at hfnd ⊢
  generalize dfRecvHookC (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q = cRecv
    at hr ⊢
  generalize kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q _ _ _ _ = eDel at hdel ⊢
  generalize sc.corrC (Γ := Γc) (.fst (.var (.succ (.succ .zero)))) (.var .zero) = cCorr at hc ⊢
  dsimp only [ssHonest, scBase] at hfnd ⊢
  simp only [Comp.cost, Expr.cost, Comp.renameM_cost] at hs hfnd hr hdel hc ⊢
  omega

theorem simDeliverForgeClamped_cost_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge
    R.init.cost ≤ 2 ^ 28 * (q + 2) ∧ R.handle.cost ≤ 2 ^ 28 * (q + 2) ∧
      R.finish.cost ≤ 2 ^ 28 * (q + 2) := by
  intro R
  dsimp only [R]
  rw [v1SessionRedsHaltedClamped_simDeliverForge_eq,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted]
  by_cases hℓ : ℓ < 10 ^ 6
  · have hEq : simDeliverForgeRedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (min qep (q + 4)) q =
      { σ := dfHaltedT ℓ Pt, init := simDeliverForgeInitHaltedC C K Dh encPt encT decT lam,
        handle := dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q
        finish := simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam } :=
      by unfold simDeliverForgeRedProgHalted; simp only [hℓ, ↓reduceDIte]
    rw [hEq]
    have hi := simDeliverForgeInitHaltedC_cost_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    have hf := simDeliverForgeFinishHaltedC_cost_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    set qep' := min qep (q + 4)
    have hqepLt : qep' + 1 < 2 ^ 32 := by have := Nat.min_le_right qep (q + 4); omega
    have hbqep : bits (qep' + 1) ≤ 32 := bits_le_of_lt_pow (by decide) hqepLt
    have hs := dfStepHaltedC_cost_le_local C K idA idB Dh encPt encT decT lam qep' q hℓ
    dsimp only
    exact ⟨by omega, by omega, by omega⟩
  · have hEq : simDeliverForgeRedProgHalted (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (min qep (q + 4)) q =
      dummyBoolSessionRed (fig8SmIfaceDF ℓ Pt) .unit :=
      by unfold simDeliverForgeRedProgHalted; simp only [hℓ, ↓reduceDIte]
    rw [hEq]
    dsimp only [dummyBoolSessionRed, Comp.cost, Expr.cost]
    exact ⟨by omega, by omega, by omega⟩

end StaticSizeAndCost

/-! ## §4. `simDeliverForgeInitHaltedC_sessOK` & `simDeliverForgeFinishHaltedC_sessOK` -/

section InitAndFinishSessOK

private theorem exprWork_sessPureOp_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (qc : QueryCode
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) (ρ : Env Γ) :
    exprWork (spqrSiteD1600 (w := w) (by omega) qc).f
        (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) o a) ρ ≤
      exprWork (spqrSiteD1600 (w := w) (by omega) qc).f a ρ +
        1600 * ((atomicPureOps ℓ Pt).cost o + (atomicPureOps ℓ Pt).ioW o (a.eval ρ)) :=
  Nat.add_le_add le_rfl (pureOp_siteD1600_le hw64 qc o (a.eval ρ))


section AutoVars

variable {ℓ : ℕ} {w : ℕ}

local notation "WD16" => spqrSiteD1600 (w := w)

private theorem spqrV1Init_sessOK {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (isAlice : Bool) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (sessSpqrKemOp .spqrV1InitOp (.pair (.bool isAlice) (.var .zero))))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y)
      (2 * 10 ^ 9) := by
  have ha : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) (.pair (.bool isAlice) (.var .zero)))
      (fun _ va => Sat (aEnc ℓ Pt) (.prod .bool BV256) ((), (1, 256)) va) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by rcases ρ with (_ | ⟨k, _⟩); exact ⟨trivial, hp⟩)
      (fun _ _ _ => le_rfl)
  refine (liftSessReE_spqrOp_sessOK hw64 hPt hℓ capTag A qc hSuite .spqrV1InitOp
    ((), (1, 256)) ha).conseq (fun _ hp => hp) (fun _ _ _ h => h.1) ?_
  have hbeq : (AtomicSpqrKemOp.spqrV1InitOp == AtomicSpqrKemOp.spqrChainAddEpoch) = false := rfl
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [AtomicSpqrKemOp.dom, AtomicSpqrKemOp.cod, SessionPrim.spqrCod, BV256, B, sLayPtK, tyDomBits]
  omega

private theorem negotiateInitArg_sessOK {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 {Γ : List (Ty (atomicSig ℓ Pt))} (isAlice : Bool) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env (BV256 :: Γ) => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (.pair (sessPureOp (.u8Lit 1#8) .unit) (.pair (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
            (sessPureOp .bv256ToBytes32 (.var .zero)))))
      (fun _ va => Sat (aEnc ℓ Pt) (.prod ReductionDsl.U8 (.prod U32 (B 32)))
        ((1, 8), ((1, 32), (1, 9 * 32 + 1))) va)
      (2 ^ 20) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let argE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (BV256 :: Γ)
      (.prod ReductionDsl.U8 (.prod U32 (B 32))) :=
    .pair (sessPureOp (.u8Lit 1#8) .unit)
      (.pair (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
        (sessPureOp .bv256ToBytes32 (.var .zero)))
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
  refine SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => ?_) (fun ρ _ _ => ?_) (fun ρ _ _ => ?_)
  · have hm8 : 16 * w * ((atomicPureOps ℓ Pt).ioW (.u8Lit 1#8) () + 1) < 2 ^ 64 := by
      have : (atomicPureOps ℓ Pt).ioW (.u8Lit 1#8) () = 2 := rfl
      rw [this]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192)) (by norm_num)
    have hm32 : 16 * w * ((atomicPureOps ℓ Pt).ioW
        (.u32Lit (if isAlice then 0#32 else 1#32)) () + 1) < 2 ^ 64 := by
      have : (atomicPureOps ℓ Pt).ioW (.u32Lit (if isAlice then 0#32 else 1#32)) () = 2 := rfl
      rw [this]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left 16 hw192)) (by norm_num)
    have hmbv : ∀ x : BitVec 256, 16 * w * ((atomicPureOps ℓ Pt).ioW .bv256ToBytes32 x + 1) < 2 ^ 64 := fun x => by
      have hlen : (AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length = 32 := by
        change (CryptoGames.HMAC.keyToBytes32 x).length = 32
        simp [CryptoGames.HMAC.keyToBytes32]
      have hio : (atomicPureOps ℓ Pt).ioW .bv256ToBytes32 x = 3 := by
        change 1 + (((AtomicPureOp.eval ℓ Pt .bv256ToBytes32 x).length + 31) / 32 + 1) = 3
        rw [hlen]
      rw [hio]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left 16 hw192)) (by norm_num)
    have hv8 : ValFitsW w (aEnc ℓ Pt) ReductionDsl.U8 (1#8) :=
      lt_of_lt_of_le (by show (BitCodec.encode (1#8)).length < 2 ^ 64; rw [encode_bv_length]; norm_num) h2pow
    have hv32 : ValFitsW w (aEnc ℓ Pt) U32 (if isAlice then 0#32 else 1#32) :=
      lt_of_lt_of_le (by show (BitCodec.encode (_ : BitVec 32)).length < 2 ^ 64; rw [encode_bv_length]; norm_num) h2pow
    have hvbv : ∀ x : BitVec 256, ValFitsW w (aEnc ℓ Pt) (B 32) (CryptoGames.HMAC.keyToBytes32 x) := fun x => by
      have hlen : (CryptoGames.HMAC.keyToBytes32 x).length = 32 := by simp [CryptoGames.HMAC.keyToBytes32]
      show (aEnc ℓ Pt (.bytes 32) (CryptoGames.HMAC.keyToBytes32 x)).length < 2 ^ w
      rw [aEnc_bytes_length, hlen]
      exact lt_of_lt_of_le (by norm_num) h2pow
    exact ⟨⟨trivial, hv8, lt_of_lt_of_le hm8 h2pow⟩, ⟨trivial, hv32, lt_of_lt_of_le hm32 h2pow⟩,
      ⟨trivial, hvbv _, lt_of_lt_of_le (hmbv _) h2pow⟩⟩
  · rcases ρ with (_ | ⟨k, _⟩)
    refine ⟨⟨le_rfl, by change (BitCodec.encode (1#8)).length ≤ 8; rw [encode_bv_length]⟩,
      ⟨le_rfl, by change (BitCodec.encode _).length ≤ 32; rw [encode_bv_length]⟩, ?_⟩
    have hlen : (CryptoGames.HMAC.keyToBytes32 k).length = 32 := by simp [CryptoGames.HMAC.keyToBytes32]
    refine ⟨?_, ?_⟩
    · change ((CryptoGames.HMAC.keyToBytes32 k).length + 31) / 32 ≤ 1
      rw [hlen]
    · show (aEnc ℓ Pt (.bytes 32) (CryptoGames.HMAC.keyToBytes32 k)).length ≤ 9 * 32 + 1
      rw [aEnc_bytes_length, hlen]
  · rcases ρ with (_ | ⟨k, ρ₀⟩)
    have h1 := exprWork_sessPureOp_le hw64 qc (.u8Lit 1#8) .unit (Env.cons k ρ₀)
    have h2 := exprWork_sessPureOp_le hw64 qc (.u32Lit (if isAlice then 0#32 else 1#32)) .unit (Env.cons k ρ₀)
    have h3 := exprWork_sessPureOp_le hw64 qc .bv256ToBytes32 (.var .zero) (Env.cons k ρ₀)
    have hlen : (CryptoGames.HMAC.keyToBytes32 k).length = 32 := by simp [CryptoGames.HMAC.keyToBytes32]
    have hio3 : (atomicPureOps ℓ Pt).ioW .bv256ToBytes32
        ((Expr.var Var.zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval
          (Env.cons k ρ₀)) = 3 := by
      change 1 + (((CryptoGames.HMAC.keyToBytes32 k).length + 31) / 32 + 1) = 3
      rw [hlen]
    have hc1 : (atomicPureOps ℓ Pt).cost (.u8Lit 1#8) = 1 := rfl
    have hc2 : (atomicPureOps ℓ Pt).cost (.u32Lit (if isAlice then 0#32 else 1#32)) = 1 := rfl
    have hc3 : (atomicPureOps ℓ Pt).cost .bv256ToBytes32 = 32 := rfl
    have hio1 : (atomicPureOps ℓ Pt).ioW (.u8Lit 1#8)
        ((Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval (Env.cons k ρ₀)) = 2 := rfl
    have hio2 : (atomicPureOps ℓ Pt).ioW (.u32Lit (if isAlice then 0#32 else 1#32))
        ((Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval (Env.cons k ρ₀)) = 2 := rfl
    have hw0_u : exprWork (WD16 (by omega) qc).f
        (Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _)
        (Env.cons k ρ₀) = 0 := rfl
    have hw0_v : exprWork (WD16 (by omega) qc).f
        (Expr.var Var.zero : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _)
        (Env.cons k ρ₀) = 0 := rfl
    rw [hw0_u, hc1, hio1] at h1
    rw [hw0_u, hc2, hio2] at h2
    rw [hw0_v, hc3, hio3] at h3
    have heq_w : exprWork (WD16 (by omega) qc).f argE (Env.cons k ρ₀) = exprWork (WD16 (by omega) qc).f
          (sessPureOp (.u8Lit 1#8) .unit) (Env.cons k ρ₀) +
        (exprWork (WD16 (by omega) qc).f
            (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit) (Env.cons k ρ₀) +
          exprWork (WD16 (by omega) qc).f
            (sessPureOp .bv256ToBytes32 (.var .zero)) (Env.cons k ρ₀)) := by
      dsimp only [argE]
      generalize (WD16 (by omega) qc).f = wf
      rfl
    rw [heq_w]
    exact (Nat.add_le_add h1 (Nat.add_le_add h2 h3)).trans (by norm_num)

private theorem braidScrut_sessOK {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (atomicSig ℓ Pt))} (isAlice : Bool) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env (BV256 :: Γ) => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (.snd (sessSpqrKemOp .spqrNegotiateInit (.pair (sessPureOp (.u8Lit 1#8) .unit)
            (.pair (sessPureOp (.u32Lit (if isAlice then 0#32 else 1#32)) .unit)
              (sessPureOp .bv256ToBytes32 (.var .zero)))))))
      (fun _ y => ∀ x, y = some x → Sat (aEnc ℓ Pt) (.opt (B 32)) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x)
      (25 * 10 ^ 8) := by
  have hArg := negotiateInitArg_sessOK hw64 hw192 C K Dh encPt encT decT lam A qc (Γ := Γ) isAlice
  have hSpqr := liftSessReE_spqrOp_sessOK hw64 hPt hℓ capTag A qc hSuite
    .spqrNegotiateInit ((1, 8), ((1, 32), (1, 9 * 32 + 1))) hArg
  refine (liftSessReE_snd_sessOK hSpqr (fun _ p hp => ?_)).conseq (fun _ hp => hp) (fun _ _ _ h => h) ?_
  · intro x hx
    have hs2 := hp.1.2
    rw [hx] at hs2
    exact hs2
  · have hbeq : (AtomicSpqrKemOp.spqrNegotiateInit == AtomicSpqrKemOp.spqrChainAddEpoch) = false := rfl
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [AtomicSpqrKemOp.dom, AtomicSpqrKemOp.cod, SessionPrim.spqrCod, ReductionDsl.U8,
      U32, B, sLayPtK, tyDomBits]
    have hconst : 2 ^ 20 + 97 * (24 + (8 + (32 + (9 * 32 + 1)))) + (25 + (147 + 35 + 35) + 12 + 2) * 2 ^ 23 +
        (25 + (147 + 35 + 35) + 12) + 192 + 33000 ≤ 25 * 10 ^ 8 := by norm_num
    exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33000).trans hconst

private theorem emptyBytes32_sessOK {Pt : Type} [BitCodec Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) (sessPureOp (.bytesLit 32 []) .unit))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y)
      (2 ^ 20) := by
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
  refine SessOK.ret A (WD16 (by omega) qc) (fun ρ _ _ => ?_) (fun _ _ _ => ?_) (fun ρ _ _ => ?_)
  · exact (optBytesLitE_ok (C := C) (K_ml := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw64 hw192 hPt qc (some []) (by intro _ h; cases h; decide) ρ).1
  · refine ⟨by show (([] : Bytes).length + 31) / 32 ≤ outerPrimCap ℓ / 9 + 1; exact Nat.zero_le _, ?_⟩
    show (aEnc ℓ Pt (.bytes 32) ([] : Bytes)).length ≤ outerPrimCap ℓ
    rw [aEnc_bytes_length, List.length_nil]
    dsimp only [outerPrimCap]
    exact (by norm_num : 9 * 0 + 1 ≤ 2 ^ 23).trans (Nat.le_add_left _ _)
  · have hok := (optBytesLitE_ok (C := C) (K_ml := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw64 hw192 hPt qc (some []) (by intro _ h; cases h; decide) ρ).2.2
    have heq_opt : exprWork (WD16 (by omega) qc).f (sessPureOp (.bytesLit 32 []) .unit) ρ =
      exprWork (WD16 (by omega) qc).f
        (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (some [])) ρ := by
      generalize (WD16 (by omega) qc).f = wf
      rfl
    rw [heq_opt]
    exact hok

private theorem initV1BraidSt_sessOK {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (atomicSig ℓ Pt))} (isAlice : Bool) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env (BV256 :: Γ) => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) isAlice (.var .zero)))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) y)
      (25 * 10 ^ 8 + 2 ^ 20) := by
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  dsimp only [initV1BraidStAtomicE]
  refine liftSessReE_caseOpt_sessOK (Qa := fun _ x => Sat (aEnc ℓ Pt) (.opt (B 32)) pqShp x)
    (Be := 25 * 10 ^ 8) (Bbody := 2 ^ 20)
    (braidScrut_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam capTag A qc hSuite isAlice)
    (emptyBytes32_sessOK hw64 hw192 hPt C K Dh encPt encT decT lam A qc) ?_
  · -- some branch: `.caseOpt (.var .zero) (sessPureOp (.bytesLit 32 []) .unit) (.var .zero)`
    have hVar0 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ' : Env (.opt (B 32) :: BV256 :: Γ) =>
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ')) ∧
            Sat (aEnc ℓ Pt) (.opt (B 32)) pqShp (envHd ρ'))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) (.var .zero))
        (fun _ y => ∀ x, y = some x → Sat (aEnc ℓ Pt) (B 32) pqShp x) 0 := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => trivial)
        (fun ρ' hp' _ x hx => by
          rcases ρ' with (_ | ⟨v, _⟩)
          have hs : Sat (aEnc ℓ Pt) (.opt (B 32)) pqShp v := hp'.2
          have hv : v = some x := hx
          rw [hv] at hs
          exact hs)
        (fun _ _ _ => le_rfl)
    have hSome0 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ'' : Env (B 32 :: .opt (B 32) :: BV256 :: Γ) =>
          (Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl (envTl ρ''))) ∧
            Sat (aEnc ℓ Pt) (.opt (B 32)) pqShp (envHd (envTl ρ''))) ∧
          Sat (aEnc ℓ Pt) (B 32) pqShp (envHd ρ''))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) (.var .zero))
        (fun _ y => Sat (aEnc ℓ Pt) (B 32) pqShp y) (2 ^ 20) := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => trivial)
        (fun ρ'' hp'' _ => by rcases ρ'' with (_ | ⟨bs, _⟩); exact hp''.2)
        (fun _ _ _ => Nat.zero_le _)
    exact (liftSessReE_caseOpt_sessOK (Qa := fun _ bs => Sat (aEnc ℓ Pt) (B 32) pqShp bs)
      (Be := 0) (Bbody := 2 ^ 20) hVar0
      (emptyBytes32_sessOK hw64 hw192 hPt C K Dh encPt encT decT lam A qc)
      hSome0) <~ (Nat.zero_add _).le

/-- **`SessOK` certificate for `simDeliverForgeInitHaltedC`** (`xInit ≤ outerSessXI ℓ`,
establishing `DFReach ℓ q q v.2`). -/
theorem simDeliverForgeInitHaltedC_sessOK {q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) (fun _ => True)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (simDeliverForgeInitHaltedC C K Dh encPt encT decT lam))
      (fun _ v => DFReach ℓ q q v.2)
      (outerSessXI ℓ) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  dsimp only [simDeliverForgeInitHaltedC, initSimCE]
  rw [liftSessReC_bind]
  -- Step 1: `atomicDraw256`
  have hDraw : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) (fun _ : Env [.unit] => True)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (atomicDraw256 (I := fig8SmIfaceDF ℓ Pt) rfl))
      (fun _ k => Sat (aEnc ℓ Pt) BV256 (1, 256) k)
      16 :=
    liftSessReC_draw256_sessOK hw64 C K Dh encPt encT decT lam A qc
  -- Step 2: `initSimCE pqA pqB`
  have hpqA := spqrV1Init_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam capTag A qc hSuite true
  have hpqB := spqrV1Init_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam capTag A qc hSuite false
  have hpqAB := liftSessReE_pair_sessOK hpqA hpqB
  have hMir : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) initSimMirE)
      (fun _ m => Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirShp ℓ q 0) m) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun _ _ _ => le_rfl)
    · dsimp only [initSimMirE, exprFitsW]; repeat' first | refine ⟨?_, ?_⟩ | trivial | exact Nat.two_pow_pos w
    · dsimp only [initSimMirE, Expr.eval, simMirShp, natCap, listCap, Sat]
      repeat' first
        | refine ⟨?_, ?_⟩
        | trivial
        | exact Nat.zero_le _
        | (intro i; exact Nat.zero_le _)
        | (intro _ h; cases h)
  let zero32E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, .unit] U32 :=
    sessPureOp (.u32Lit 0) .unit
  let initChainAE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, .unit]
      (ghostChainT ℓ Pt) := .pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))
  let restBaseE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, .unit] (.prod (.prod U32 U32)
        (.prod .bool (.prod (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))
            (.prod (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))) (.prod .nat .bool))))) :=
    .pair (.pair zero32E zero32E)
      (.pair (.bool true) (.pair .nil (.pair (.pair (.cons initChainAE .nil) .nil)
        (.pair (.nat 0) (.bool false)))))
  have hRestBase : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) restBaseE)
      (fun _ r =>
        Sat (aEnc ℓ Pt) _
          (((1, 32), (1, 32)), ((), ((listCap q 0, (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap 0))),
            (((5, ((2, 256), (natCap 0, (natCap 0, (2000, natCap 0))))),
              (5, ((2, 256), (natCap 0, (natCap 0, (2000, natCap 0)))))),
             (natCap 0, ()))))) r)
      (2 ^ 20) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun ρ _ _ => ?_)
    · have hm32 : 16 * w * ((atomicPureOps ℓ Pt).ioW (.u32Lit 0) () + 1) < 2 ^ 64 := by
        have : (atomicPureOps ℓ Pt).ioW (.u32Lit 0) () = 2 := rfl
        rw [this]; omega
      have hv0 : ValFitsW w (aEnc ℓ Pt) U32 0#32 :=
        lt_of_lt_of_le (by show (BitCodec.encode (0#32)).length < 2 ^ 64; rw [encode_bv_length]; decide) h2pow
      exact ⟨⟨⟨trivial, hv0, lt_of_lt_of_le hm32 h2pow⟩, ⟨trivial, hv0, lt_of_lt_of_le hm32 h2pow⟩⟩,
        trivial, trivial, ⟨⟨⟨trivial, ⟨Nat.two_pow_pos w, Nat.two_pow_pos w, trivial⟩⟩,
          trivial, lt_of_lt_of_le (by change 0 + 1 < 2 ^ 64; decide) h2pow⟩, trivial⟩,
        Nat.two_pow_pos w, trivial⟩
    · dsimp only [restBaseE, zero32E, initChainAE, sessPureOp, Expr.eval, Sat, listCap, natCap]
      refine ⟨⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩, trivial, ⟨Nat.zero_le _, fun _ h => by cases h⟩,
        ⟨⟨by simp only [List.length_singleton]; decide, ?_⟩, Nat.zero_le _, fun _ h => by cases h⟩,
        Nat.zero_le _, trivial⟩
      · change (BitCodec.encode (0 : BitVec 32)).length ≤ 32; rw [encode_bv_length]
      · change (BitCodec.encode (0 : BitVec 32)).length ≤ 32; rw [encode_bv_length]
      · intro c hc
        rcases List.mem_singleton.mp hc with rfl
        exact ⟨trivial, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩
    · have h1 := pureOp_siteD1600_le hw64 qc (.u32Lit 0) ()
      have hc1 : (atomicPureOps ℓ Pt).cost (.u32Lit 0) = 1 := rfl
      have hio1 : (atomicPureOps ℓ Pt).ioW (.u32Lit 0) () = 2 := rfl
      rw [hc1, hio1] at h1
      dsimp only [restBaseE, zero32E, initChainAE, sessPureOp, exprWork, Expr.eval]
      omega
  have hBaseE := liftSessReE_pair_sessOK hMir (liftSessReE_pair_sessOK hpqAB hRestBase)
  let restFullE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, .unit]
      (.prod (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (.prod (.list (sentEntryT ℓ Pt)) (.list (snapT ℓ Pt)))) :=
    .pair (.pair keptUnknownE keptUnknownE) (.pair .nil .nil)
  have hRestFull : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) restFullE)
      (fun _ r =>
        Sat (aEnc ℓ Pt)
          (.prod (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (.prod (.list (sentEntryT ℓ Pt)) (.list (snapT ℓ Pt))))
          ((keptShp q 0, keptShp q 0), ((listCap q 0, (honestFig8CtShp ℓ (natCap 0), ((1, 256), natCap 0))),
            (listCap q 0, ((), (natCap 0, (2 ^ 25, 2 ^ 25)))))) r ∧
          r.2.2 = [])
      0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A (WD16 (by omega) qc)
      (fun _ _ _ => ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial, trivial⟩)
      (fun _ _ _ => ⟨?_, rfl⟩)
      (fun _ _ _ => le_rfl)
    refine ⟨⟨⟨trivial, fun _ => trivial⟩, ⟨trivial, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ h => by cases h⟩,
      ⟨Nat.zero_le _, fun _ h => by cases h⟩⟩
  have hSimCE := liftSessReE_pair_sessOK hBaseE hRestFull
  have hExNil : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (.nil : Expr _ [BV256, .unit] (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))))
      (fun _ ex =>
        Sat (aEnc ℓ Pt) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))
          (listCap q 0, honestFig8CtShp ℓ (natCap 0)) ex) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => trivial)
      (fun _ _ _ => ⟨Nat.zero_le _, fun _ h => by cases h⟩)
      (fun _ _ _ => le_rfl)
  have hDfFull := liftSessReE_pair_sessOK hSimCE hExNil
  -- Step 3: `initKemTrackAtomicE (.var .zero)`
  have hTr : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.var .zero)))
      (fun _ tr => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q 0) tr)
      (6 * 10 ^ 9) := by
    dsimp only [initKemTrackAtomicE, eLet]
    have hVar : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) (.var .zero))
        (fun _ k => Sat (aEnc ℓ Pt) BV256 (1, 256) k) 0 := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A (WD16 (by omega) qc)
        (fun _ _ _ => trivial) (fun ρ hp _ => by rcases ρ with (_ | ⟨k, _⟩); exact hp)
        (fun _ _ _ => le_rfl)
    have hv1A : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ : Env [BV256, BV256, .unit] =>
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
            Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
          (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) true (.var .zero)))
        (fun _ y => Sat (aEnc ℓ Pt) (B 32) pqShp y) (25 * 10 ^ 8 + 2 ^ 20) :=
      (initV1BraidSt_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam capTag A qc
        hSuite (Γ := [BV256, .unit]) true).conseq
        (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl
    have hv1B : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ : Env [BV256, BV256, .unit] =>
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
            Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
          (initV1BraidStAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) false (.var .zero)))
        (fun _ y => Sat (aEnc ℓ Pt) (B 32) pqShp y) (25 * 10 ^ 8 + 2 ^ 20) :=
      (initV1BraidSt_sessOK hw64 hw192 hPt hℓ C K Dh encPt encT decT lam capTag A qc
        hSuite (Γ := [BV256, .unit]) false).conseq
        (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl
    have hv1AB := liftSessReE_pair_sessOK hv1A hv1B
    let e1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, BV256, .unit] _ :=
      sessPureOp (.u64Lit 1#64) .unit
    have he1 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ : Env [BV256, BV256, .unit] =>
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
            Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) e1E)
        (fun _ u => Sat (aEnc ℓ Pt) ReductionDsl.U64 (1, 64) u) (2 ^ 20) := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      refine SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun ρ _ _ => ?_)
      · have hm64 : 16 * w * ((atomicPureOps ℓ Pt).ioW (.u64Lit 1#64) () + 1) < 2 ^ 64 := by
          have : (atomicPureOps ℓ Pt).ioW (.u64Lit 1#64) () = 2 := rfl
          rw [this]; omega
        have hv64 : ValFitsW w (aEnc ℓ Pt) ReductionDsl.U64 1#64 :=
          lt_of_lt_of_le (by show (BitCodec.encode (1#64)).length < 2 ^ 64; rw [encode_bv_length]; decide) h2pow
        exact ⟨trivial, hv64, lt_of_lt_of_le hm64 h2pow⟩
      · exact ⟨le_rfl, by change (BitCodec.encode (1#64)).length ≤ 64; rw [encode_bv_length]⟩
      · have h1 := exprWork_sessPureOp_le hw64 qc (.u64Lit 1#64) .unit ρ
        have hc1 : (atomicPureOps ℓ Pt).cost (.u64Lit 1#64) = 2 := rfl
        have hio1 : (atomicPureOps ℓ Pt).ioW (.u64Lit 1#64)
            ((Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _).eval ρ) =
            2 := rfl
        have hw0_u : exprWork (WD16 (by omega) qc).f
            (Expr.unit : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _) ρ = 0 := rfl
        rw [hw0_u, hc1, hio1] at h1
        dsimp only [e1E]
        omega
    let c0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, BV256, .unit]
        (kemCoinsT ℓ Pt) := .inl .unit
    have hc0 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ : Env [BV256, BV256, .unit] =>
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
            Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) c0E)
        (fun _ c => Sat (aEnc ℓ Pt) (kemCoinsT ℓ Pt)
          ((), ((2, 512), ((2, 512), (1, 256)))) c) 0 := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    let restTrE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [BV256, BV256, .unit]
        (.prod (.list (kemSentEntryT ℓ Pt)) (.prod (.prod (.tbl .nat) (.tbl .nat)) (.opt (.prod BV512 BV256)))) :=
      .pair .nil (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0))) .none)
    have hRestTr : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ : Env [BV256, BV256, .unit] =>
          Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd (envTl ρ)) ∧
            Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega) restTrE)
        (fun _ r =>
          Sat (aEnc ℓ Pt) _
            ((listCap q 0, (((1, 64), pqShp), (1, 32))),
             ((natCap 0, natCap 0), ((2, 512), (1, 256)))) r) 0 := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A (WD16 (by omega) qc)
        (fun _ _ _ => ⟨trivial, ⟨Nat.two_pow_pos w, Nat.two_pow_pos w⟩, trivial⟩)
        (fun _ _ _ => ⟨⟨Nat.zero_le _, fun _ h => by cases h⟩,
          ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, trivial⟩)
        (fun _ _ _ => le_rfl)
    have hBody := liftSessReE_pair_sessOK he1 (liftSessReE_pair_sessOK hc0 (liftSessReE_pair_sessOK hv1AB hRestTr))
    exact (liftSessReE_letE_sessOK hVar hBody) <~ (by norm_num)
  -- Step 4: assemble `(.pair .unit (.pair dfFull tr))`
  have hUnit : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ : Env [BV256, .unit] => Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (.unit : Expr _ [BV256, .unit] .unit))
      (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  refine (SessOK.bind hDraw ((liftSessReE_pair_sessOK hUnit (liftSessReE_pair_sessOK hDfFull hTr)).conseq
      (fun _ hp => hp.2)
      (fun _ v _ hpost => ?_)
      le_rfl)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) ?_
  · have hsub0 : q - q = 0 := Nat.sub_self q
    dsimp only [DFReach]
    rw [hsub0]
    refine ⟨⟨⟨⟨hpost.2.1.1.1, hpost.2.1.1.2.1⟩, hpost.2.1.2⟩, hpost.2.2⟩, ?_⟩
    change RawSnapsWF v.2.1.1.2.2.2
    rw [hpost.2.1.1.2.2]
    intro _ hm; cases hm
  · dsimp only [outerSessXI]
    exact (by
      norm_num :
      16 + (0 + ((0 + ((2 * 10 ^ 9 + 2 * 10 ^ 9) + 2 ^ 20) + 0 + 0) + 6 * 10 ^ 9)) ≤
        10 ^ 10 + 2 ^ 30).trans (by omega)

/-- **`SessOK` certificate for `simDeliverForgeFinishHaltedC`** (`xFin ≤ outerSessXF`). -/
theorem simDeliverForgeFinishHaltedC_sessOK {q k : ℕ} {Pt : Type} [BitCodec Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 {hw0 : 0 < w}
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))) :
    SessOK w (aEnc ℓ Pt) A (WD16 hw0 qc) (fun ρ => DFReach ℓ q k (envHd ρ))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam))
      (fun _ _ => True)
      outerSessXF :=
  SessOK.ret A (WD16 hw0 qc)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _)

end AutoVars

end InitAndFinishSessOK

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit
