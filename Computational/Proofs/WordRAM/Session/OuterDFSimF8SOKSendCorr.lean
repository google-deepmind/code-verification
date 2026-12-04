/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simFig8StepCorrC, simFig8HaltedStepSendC, simFig8HaltedSendHookC, stepKemFailSendFig8C, callSub2C, and simHaltedT appear in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr  -- proof-setup: allow-public-import exprNoOpArithCons and sessOK_liftSessReE_noOpArithCons re-exported for SimFig8QPredSend51
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8QuerySuite, F8Reach, f8ReachShp, f8TightChalWeight, spqrSiteD1600, and liftSessReC appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin

/-!
# `SessOK` Certificates for Halted `Corrupt` & `Send` Arms of `simFig8` (`OuterDFSimF8SOKSendCorr`)

**Not trusted.** Proves `SessOK` at `spqrSiteD1600 (w := w) (by omega) qc` under `F8QuerySuite` for
the halted **Corrupt** (`simFig8StepCorrBody`, `simFig8StepCorrC`, `callSub2C` wrapper) and **Send**
(`stepKemFailSendFig8C`, `simSendQueryC`, `keptSendAtomicE`, `scPostSendAtomicE`,
`simFig8HaltedSendHookC`, `simFig8HaltedStepSendC`, and the combined `isHaltedSendOrChallE` branch)
arms of `#51` (`simFig8`), establishing step-indexed `F8Reach ℓ q (k - 1)` preservation and
`smRTFitsTS ℓ Pt (outerSessTS ℓ)` output bounds within `outerSessXS ℓ n q`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey currentVersion)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.SM (boolEq healedByE isSomeE maxN maxOptE orE otherE pGet pSet posEpoch posEq
  posIdx posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes toU8)
open CryptoVerification.E2E.RAM (Fig8G SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp
  Env Expr GhostStT IdKey Iface Ops PK PlainT PtT SMTag Sig Ty U8 U32 U64 UniformSamplerTag Var
  atomicFig8Ops atomicPtEncOps atomicPureOps atomicSessionOps atomicSig bits ckaStT drRecvChainT
  drSenderChainT fig8CtT fig8HdrT fig8SmIface fig8StT fsRecvStT fsSendStT lctT liftRen lpubT
  partyToBool recvResultDec recvResultT signalHdrT smQT smRT top2Ren wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessCurveOp sessGroupOp
  sessPtDecOp sessPtEncOp sessPureOp sessSpqrKemOp sessSymOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemCoinsT kemSentEntryT kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (boolEqE boolOrE
  bytes2EqLitE ekSideIsAE encRandBvAtomicE honestExchangeFailsAtomicC isHeaderReceivedV1E
  isKeysUnsampledV1E issue1275FixEsC issue1275ScanStepE nextKemCandAtomicC nextKemCoinsAtomicE
  stepKemFailSendAtomicC stepPostKemSendE swapPairsStepE trE_c trE_cand trE_e
  trE_sendCtr trE_sentB trE_st trMk)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (mkPubAtomicC toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C haltedSendInpT
  isHaltedSendOrChallE liftCoinToFig8C simFig8HaltedSendHookC simFig8HaltedStepSendC simHaltedT
  stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE f8Cur f8Gamma f8Id
  f8Mk f8Root f8Tcur f8VR f8VS fig8SendStepAtomicE keptOfStAtomicE keptSendAtomicE opPure)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (compTblEmptyE compTblGetE
  compTblInsertE compTblOfListE compTblTy eLet eval_eLet eval_sOpPure idKeyAtomLitE liftFig8Expr
  mAfterCorrFastE mB mChall mComp mCorrAllowedFastE mCorrs mEpMgmtE mEpoch mIdx mInWinE mLeakE
  mLeaks mMaxAcc mMk mNoBobEpoch0E mNoSpkCorrE mRecordE mSafeChE mTL mTrans mWin pkLitE
  revealSpkChainsE runFig8WithIds sOpGrp sOpPtEnc sOpPure sOpSym scBase scKept scMk scSent scSnaps
  srecPos ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA toGhostE toGhostRcSomeE
  toGhostRcsE toGhostScE toGhostTailE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrBlockedE corrChainsUpdE
  corrNoneReplyE corrSomeOutE simFig8StepCorrBody simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE simSendQueryC
  unpackSendQE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_mul loopX
  loopX_le_mul)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadEncExpr appAux chainGenExpr ckaSendExpr
  defaultEExpr fsSendExpr opGrp opPtEncPk opSym pkLitExpr prngUpExpr)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8TightChalWeight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest RawSnapsWF fig8CrAnsShp
  ghostJoinEval_wf_and_fits_wide honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap
  outerSessTS outerSessXS primAnsShp sat_ghostSt_of_wf simBaseShp simFullShp simMirShp skCap
  smRTFitsTS_none spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (isFixedShpTy kemTrackReachShp
  liftSessReE_caseOpt_sessOK liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK
  liftSessReE_pair_sessOK liftSessReE_snd_sessOK liftSessReE_some_sessOK pureOp_siteD1600_le
  sat_honestBytesShp_of_enc_le sat_primAnsShp_of_isFixedShpTy sessOpAnsCapLocal
  smRTFitsTS_of_arms_lt1M)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseOpt_qFree liftSessReC_caseSum_qFree liftSessReC_ite_qFree liftSessReC_iter_qFree
  liftSessReC_renameM liftSessReE liftSessReE_of_qFree liftSessReE_renameM)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (boolEqE_poly_sessOK
  boolOrE_poly_sessOK bv256Eq_poly_sessOK bytesCat_poly_sessOK bytesDrop_poly_sessOK
  bytesEq_poly_sessOK bytesLen_poly_sessOK bytesLit_poly_sessOK bytesTakeK_poly_sessOK
  u32OfNat_poly_sessOK u64ToNat_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (bytes_len_le_of_sat
  exprFitsW_of_noOpArithCons exprNoOp exprNoOpArithCons exprNoOpArithCons_of_B
  exprWork_of_exprNoOp exprWork_of_noOpArithCons liftSessReC_caseOpt_sessOK liftSessReC_ite_sessOK
  liftSessReE_caseSum_sessOK liftSessReE_not_sessOK liftSessReE_spqrOp_nonAdd_poly_sessOK
  pure_mem_gsupp_poly qFree_of_exprNoOp qFree_of_noOpArithCons sessOK_liftSessReE_noOpArithCons
  sessOK_poly_pure sessOK_poly_pureB)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr (honestExchangeFails_gen_sessOK
  issue1275ScanStepPolyE_poly_sessOK nextKemCand_gen_sessOK bytes2EqLitE_poly_sessOK
  encRandBvAtomicE_poly_sessOK keptSendAtomicE_poly_sessOK mAfterCorrFastE_sat
  mEpMgmtE_poly_sessOK mSafeChE_fits_poly revealSpkChainsE_poly_sessOK simMirMidShp
  stepPostKemSendE_poly_sessOK toGhostE_poly_sessOK toWireAtomicE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (f8QuerySuite_toPolyPrim F8QuerySuite F8Reach f8AnsShp f8ReachShp f8ReachShp_mono liftSessReC_chalQuery_f8_sessOK liftSessReC_draw256_f8_sessOK liftSessReC_draw512_f8_sessOK liftSessReE_grpOp_f8_sessOK liftSessReE_ptEnc_f8_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. `liftSessReE_caseSum_sessOK`, Zero-Work Pure Engine, Pure Op Helpers, & `callSub2C` -/


section F8SendCorr

@[simp] private theorem env_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl

@[simp] private theorem env_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get v.succ = ρ.get v := rfl

@[simp] private theorem env_get_zero_hd {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) : ρ.get Var.zero = envHd ρ := by
  cases ρ; rfl

@[simp] private theorem env_get_succ_tl {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) (v : Var Γ b) : ρ.get v.succ = (envTl ρ).get v := by
  cases ρ; rfl


private theorem sessOK_monoB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {WD : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {c : Comp O I Γ t} {Q : Env Γ → t.denote → Prop}
    {B B' : ℕ} (hB : B ≤ B') (h : SessOK w enc A WD P c Q B) : SessOK w enc A WD P c Q B' :=
  h <~ hB


/-- Syntactic `Bool` check that an expression contains no `Expr.op` nodes (allowing `.add`,
`.mulK`, `.cons`, `.appendL`, `.foldrB`, etc.): implies `qFree = true` and `exprWork = 0`. -/

private theorem exprFitsW_letE {S : Sig} {O : Ops S} {w : ℕ}
    (enc : (b : S.Base) → S.den b → List Bool) {Γ : List (Ty S)} {a b : Ty S}
    {e : Expr O Γ a} {body : Expr O (a :: Γ) b} {ρ : Env Γ} (he : exprFitsW w enc e ρ)
    (hbody : ∀ x, x = e.eval ρ → exprFitsW w enc body (.cons x ρ)) : exprFitsW w enc (.letE e body) ρ :=
  ⟨he, hbody (e.eval ρ) rfl⟩

private theorem exprFitsW_foldrB {S : Sig} {O : Ops S} {w : ℕ}
    (enc : (b : S.Base) → S.den b → List Bool) {Γ : List (Ty S)} {α β : Ty S}
    {K : ℕ} {l : Expr O Γ (.list α)} {z : Expr O Γ β} {f : Expr O (α :: β :: Γ) β} {ρ : Env Γ}
    (hK : Fits w K) (hl : exprFitsW w enc l ρ) (hz : exprFitsW w enc z ρ)
    (hf : ∀ idx x, ((l.eval ρ).take K)[idx]? = some x → exprFitsW w enc f (.cons x (.cons
        ((((l.eval ρ).take K).drop (idx + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ)))
          (z.eval ρ)) ρ))) :
    exprFitsW w enc (.foldrB K l z f) ρ :=
  ⟨hK, hl, hz, hf⟩



section AutoVars

variable {ℓ : ℕ} {w : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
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

theorem callSub2C_sessOK
 {ιW : Type} {W : OracleSpec ιW}
 {I : Iface (sSig) (unifSpec + W)} {hw0 : 0 < w}
 {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {WD : SiteD (aSessOps)
 (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {Γ : List (Ty (sSig))} {Ta Tb R : Ty (sSig)}
 {P : Env Γ → Prop} {Qa : Ta.denote → Prop} {Qb : Tb.denote → Prop}
 {Q : R.denote → Prop} {Ba Bb Bc : ℕ}
 {c : Comp (aSessOps) (withAtomicSmp I) [Ta, Tb] R}
 {aE : Expr (aSessOps) Γ Ta}
 {bE : Expr (aSessOps) Γ Tb}
 (ha : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 aE) (fun _ va => Qa va) Ba)
 (hb : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 bE) (fun _ vb => Qb vb) Bb)
 (hc : SOKw A WD (fun ρ₂ : Env [Ta, Tb] => Qa (envHd ρ₂) ∧ Qb (envHd (envTl ρ₂)))
 (liftSessReC C K Dh encPt encT decT lam I hw0 c) (fun _ r => Q r) Bc) :
    SOKw A WD P (liftSessReC C K Dh encPt encT decT lam I hw0 (callSub2C c aE bE))
      (fun _ r => Q r) (Bb + Ba + Bc) := by
  dsimp only [callSub2C, Comp.wkTop2]
  rw [liftSessReC_bind, liftSessReC_bind,
    show liftSessReC C K Dh encPt encT decT lam I hw0 (.ret (aE.renameM (fun ⦃_⦄ v => .succ v))) =
      liftSessReE C K Dh encPt encT decT lam I hw0 (aE.renameM (fun ⦃_⦄ v => .succ v)) from rfl,
    liftSessReE_renameM, liftSessReC_renameM]
  have ha' : SOKw A WD (fun ρ₁ : Env (Tb :: Γ) => P (envTl ρ₁) ∧ Qb (envHd ρ₁))
      ((liftSessReE C K Dh encPt encT decT lam I hw0 aE).renameM (fun ⦃_⦄ v => .succ v))
      (fun _ va => Qa va) Ba :=
    ha.renameM (fun ⦃_⦄ v => .succ v) fun ρ₁ hp₁ hρ₁ => by
      rcases ρ₁ with (_ | ⟨_, ρ₀⟩)
      exact ⟨ρ₀, hp₁.1, hρ₁.2, fun _ _ => rfl, fun _ hva => hva⟩
  refine SessOK.conseq (SessOK.bind hb (SessOK.bind ha' ?_))
    (fun _ hp => hp) (fun _ _ _ h => h) (Nat.add_assoc Bb Ba Bc).symm.le
  exact hc.renameM _ fun ρ₂ hp₂ hρ₂ => by
    rcases ρ₂ with (_ | ⟨va, _ | ⟨vb, _⟩⟩)
    exact ⟨.cons va (.cons vb .nil), ⟨hp₂.2, hp₂.1.2⟩, ⟨hρ₂.1, hρ₂.2.1, trivial⟩, And.intro
        (fun ⦃_⦄ v => by
          cases v with
          | zero => rfl
          | succ v => cases v with | zero => rfl | succ v => nomatch v)
        (fun _ hr => hr)⟩


/-! ## §2. Halted Corrupt Arm (`simFig8StepCorrBody_sessOK`, `simFig8StepCorrC_sessOK`, `simHaltedStepDispatchC_corr_sessOK`) -/


omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem foldr_afterCorr_len_and_sat {nc : ℕ}
 (stepF : (simRecT ℓ Pt).denote → List (posTy : Ty (sSig)).denote × (compTblTy (ℓ := ℓ) (Pt := Pt)).denote →
 List (posTy : Ty (sSig)).denote × (compTblTy (ℓ := ℓ) (Pt := Pt)).denote)
 (hstep : ∀ r acc, SatE posTy ((), (nc, nc)) r.1 → (∀ p ∈ acc.1, SatE posTy ((), (nc, nc)) p) →
 (stepF r acc).1.length ≤ acc.1.length + 1 ∧
 ∀ p ∈ (stepF r acc).1, SatE posTy ((), (nc, nc)) p) :
    ∀ (xs : List (simRecT ℓ Pt).denote)
      (init : List (posTy : Ty (sSig)).denote × (compTblTy (ℓ := ℓ) (Pt := Pt)).denote),
      (∀ r ∈ xs, SatE posTy ((), (nc, nc)) r.1) →
      (∀ p ∈ init.1, SatE posTy ((), (nc, nc)) p) →
      (xs.foldr stepF init).1.length ≤ init.1.length + xs.length ∧
      ∀ p ∈ (xs.foldr stepF init).1, SatE posTy ((), (nc, nc)) p
  | [], init, _, hinit => ⟨by simp, hinit⟩
  | r :: xs, init, hxs, hinit => by
      obtain ⟨hl, hs⟩ := foldr_afterCorr_len_and_sat stepF hstep xs init
        (fun r' hr' => hxs r' (List.mem_cons_of_mem r hr')) hinit
      obtain ⟨hl1, hs1⟩ := hstep r (xs.foldr stepF init) (hxs r List.mem_cons_self) hs
      exact ⟨by simp only [List.foldr_cons, List.length_cons]; omega, hs1⟩

private theorem corrChainsUpdE_f8_sessOK {j : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTag → ℕ)
 (A : AnsPred (reSampI (f8BaseI) (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sE : Expr (aSessOps) Γ (simFullT ℓ Pt)}
 {qE : Expr (aSessOps) Γ .bool}
 {stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 (hs : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) sE) (fun _ s => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) s) 0)
 (hq : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qE) (fun _ _ => True) 0)
 (hst : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) stE) (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
 (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0) :
    let chShpJ : Shp (ghostChainT ℓ Pt) := ((2, 256), (natCap j, (natCap j, (2000, natCap j))))
    SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (corrChainsUpdE sE qE stE))
      (fun _ cs => SatE (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)))
        ((5, chShpJ), (5, chShpJ)) cs)
      (2 ^ 24) := by
  intro chShpJ
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [corrChainsUpdE, eLet]
  let argT := Ty.prod (simFullT ℓ Pt) (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt)))
  let chPairT := Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))
  let P0 : Env (argT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₁).1 ∧ True ∧
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) (envHd ρ₁).2.2
  have hCond : SOKw A (WD16 (by omega) qc) P0 (lF8E (by omega)
        (.and (.fst (.snd .v0)) (.eqN (.snd (mEpoch (ssMir (scBase (.fst .v0))))) (.nat 0))))
      (fun _ _ => True) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨trivial, trivial, show 0 ≤ 10 by norm_num⟩ fun _ _ _ => trivial
  have hFalse : SOKw A (WD16 (by omega) qc) P0 (lF8E (by omega) (ssChains (scBase (.fst .v0))))
      (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs) (2 ^ 24) :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨s, _, _⟩, _⟩)
      exact hp₁.2.1.1.2.2.2.2.2.1
  have hTrue : SOKw A (WD16 (by
          omega) qc) P0 (lF8E (by omega) (.caseSum (f8Gamma (.snd (.snd .v0)))
          (ssChains (scBase (.fst .v1)))
          (.pair (revealSpkChainsE (.fst (ssChains (scBase (.fst .v1))))
              (sOpPtEnc .ptEncPk (sOpGrp .ptDh (.pair .v0 (sOpGrp .ptBase .unit)))))
            (.snd (ssChains (scBase (.fst .v1)))))))
      (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs) (2 ^ 24) := by
    have hGam : SOKw A (WD16 (by omega) qc) P0 (lF8E (by omega) (f8Gamma (.snd (.snd .v0))))
        (fun _ g =>
          (∀ h, g = .inl h → SatE PtT (1, 768) h) ∧
          (∀ x, g = .inr x → SatE BV256 (1, 256) x)) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨_, _, st⟩, _⟩)
        have hgs : SatE (ckaStT (ℓ := ℓ) (Pt := Pt)) ((1, 768), (1, 256)) st.2.2.2.2.1 := hp₁.2.2.2.2.2.2.2.1
        exact ⟨fun h hh => by rw [show st.2.2.2.2.1 = .inl h from hh] at hgs; exact hgs,
          fun x hx => by rw [show st.2.2.2.2.1 = .inr x from hx] at hgs; exact hgs⟩
    have hInl : SOKw A (WD16 (by omega) qc)
        (fun ρL : Env (PtT :: argT :: Γ) =>
          P0 (envTl ρL) ∧ SatE PtT (1, 768) (envHd ρL))
        (lF8E (by omega) (ssChains (scBase (.fst .v1))))
        (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs) (2 ^ 24) :=
      sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρL hpL _ => by
        rcases ρL with (_ | ⟨_, _ | ⟨⟨s, _, _⟩, _⟩⟩)
        exact hpL.1.2.1.1.2.2.2.2.2.1
    have hInr : SOKw A (WD16 (by omega) qc)
        (fun ρR : Env (BV256 :: argT :: Γ) =>
          P0 (envTl ρR) ∧ SatE BV256 (1, 256) (envHd ρR))
        (lF8E (by
              omega) (.pair (revealSpkChainsE (.fst (ssChains (scBase (.fst .v1))))
              (sOpPtEnc .ptEncPk (sOpGrp .ptDh (.pair .v0 (sOpGrp .ptBase .unit)))))
            (.snd (ssChains (scBase (.fst .v1))))))
        (fun _ cs => SatE chPairT ((5, chShpJ), (5, chShpJ)) cs) (2 ^ 24) := by
      let PR : Env (BV256 :: argT :: Γ) → Prop := fun ρR => P0 (envTl ρR) ∧ SatE BV256 (1, 256) (envHd ρR)
      have hUnit : SOKw A (WD16 (by omega) qc) PR (lF8E (by omega) .unit) (fun _ u => SatE .unit () u) 0 :=
        sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
      have hBasePt := (liftSessReE_grpOp_f8_sessOK hw64 hPt hℓ capTag A qc hSuite .ptBase () hUnit).conseq
        (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 21)
        (fun _ hp => hp) (fun _ _ _ h => h.2 rfl)
        (by
          dsimp only [AtomicGroupOp.dom, tyDomBits]
          have hc : 0 + 97 * (24 + 0) + 312 * 1024 + 192 + 33310 ≤ 2 ^ 21 := by norm_num
          exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans hc)
      have hX0 : SOKw A (WD16 (by omega) qc) PR (lF8E (by omega) .v0) (fun _ x => SatE BV256 (1, 256) x) 0 :=
        sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρR hpR _ => by
          rcases ρR with (_ | ⟨x, _⟩); exact hpR.2
      have hDh := (liftSessReE_grpOp_f8_sessOK hw64 hPt hℓ capTag A qc hSuite
        .ptDh ((1, 256), (1, 768)) (liftSessReE_pair_sessOK hX0 hBasePt)).conseq
        (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 22)
        (fun _ hp => hp)
        (fun _ _ _ h => h.2 rfl)
        (by
          dsimp only [AtomicGroupOp.dom, BV256, PtT, tyDomBits]
          have hc : (0 + 2 ^ 21) + 97 * (24 + (256 + 768)) + 312 * 1024 + 192 + 33310 ≤ 2 ^ 22 := by norm_num
          exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 33310).trans hc)
      have hPk := (liftSessReE_ptEnc_f8_sessOK hw64 hPt hℓ capTag A qc hSuite hDh).conseq
        (Q' := fun _ pk => SatE PK (2, 256) pk) (B' := 2 ^ 23)
        (fun _ hp => hp) (fun _ _ _ h => h)
        (by
          have hc : 2 ^ 22 + 192 + 300000 ≤ 2 ^ 23 := by norm_num
          exact (Nat.add_le_add_right (Nat.add_le_add_left hw192 _) 300000).trans hc)
      have hCsA : SOKw A (WD16 (by omega) qc) PR (lF8E (by omega) (.fst (ssChains (scBase (.fst .v1)))))
          (fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, chShpJ) cs) 0 :=
        sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρR hpR _ => by
          rcases ρR with (_ | ⟨_, _ | ⟨⟨s, _, _⟩, _⟩⟩)
          exact hpR.1.2.1.1.2.2.2.2.2.1.1
      have hCsB : SOKw A (WD16 (by omega) qc) PR (lF8E (by omega) (.snd (ssChains (scBase (.fst .v1)))))
          (fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, chShpJ) cs) 0 :=
        sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρR hpR _ => by
          rcases ρR with (_ | ⟨_, _ | ⟨⟨s, _, _⟩, _⟩⟩)
          exact hpR.1.2.1.1.2.2.2.2.2.1.2
      exact (liftSessReE_pair_sessOK (revealSpkChainsE_poly_sessOK hw64 A qc hCsA hPk) hCsB).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)
    exact (liftSessReE_caseSum_sessOK hGam hInl hInr) <~ (Nat.zero_add _).le
  exact (liftSessReE_letE_sessOK (liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hq hst))
    (liftSessReE_ite_sessOK hCond hTrue hFalse)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

private theorem ite_cons_pair_len_and_sat {α β : Type} (P : α → Prop) (b : Bool)
    (x : α) (acc : List α × β) (y1 : β) (hx : P x) (hacc : ∀ z ∈ acc.1, P z) :
    (if b = true then (x :: acc.1, y1) else acc).1.length ≤ acc.1.length + 1 ∧
      ∀ z ∈ (if b = true then (x :: acc.1, y1) else acc).1, P z := by
  cases b
  · exact ⟨Nat.le_succ _, hacc⟩
  · refine ⟨le_rfl, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hm
    · exact hx
    · exact hacc z hm

private theorem ite_prop_both {b : Bool} {P Q : Prop} (hp : P) (hq : Q) : (if b = true then P else Q) := by
  cases b
  · exact hq
  · exact hp


private theorem corrSomeOutE_f8_sessOK {j : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (idA idB : IdentityKey) (capTag : SMTag → ℕ)
 (hCapCr : capTag .cr ≤ skCap q)
 (A : AnsPred (reSampI (f8BaseI) (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sE : Expr (aSessOps) Γ (simFullT ℓ Pt)}
 {qE : Expr (aSessOps) Γ .bool}
 {stE : Expr (aSessOps) Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
 (hs : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) sE)
 (fun _ s => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) s ∧ RawSnapsWF s.2.2.2) 0)
 (hq : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qE) (fun _ _ => True) 0)
 (hst : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) stE) (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
 (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0) :
    SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (corrSomeOutE idA idB q sE qE stE))
      (fun _ res =>
        (BitCodec.encode res.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
        (BitCodec.encode (res.1.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
        (BitCodec.encode res.1.2.2).length ≤ 2 ^ 25 + 8 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) res.2 ∧
        RawSnapsWF res.2.2.2.2)
      (2 ^ 36) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hqFits : Fits w q := lt_of_lt_of_le (by omega) h2pow
  have hq10 : Fits w (q + 10) := lt_of_lt_of_le (by omega) h2pow
  have hjLe : j ≤ q := Nat.le_of_lt hj
  have hncStep : natCap j ≤ natCap (j + 1) := by dsimp only [natCap]; omega
  have hlcStep : listCap q j + q + 1 ≤ listCap q (j + 1) := by dsimp only [listCap]; rw [Nat.succ_mul]; omega
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := by
    dsimp only [listCap]
    have hqlt : q + 4 ≤ 2 ^ 31 := by omega
    have hjm : (j + 1) * (q + 4) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) hqlt
    exact lt_of_le_of_lt (Nat.add_le_add_right hjm 8) (by norm_num)
  have hcapNatLe : fig8CapNat ≤ natCap (j + 1) := by dsimp only [fig8CapNat, natCap]; omega
  dsimp only [corrSomeOutE, eLet]
  let arg0T := Ty.prod (simFullT ℓ Pt) (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt)))
  let chPairT := Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))
  let chShpJ : Shp (ghostChainT ℓ Pt) := ((2, 256), (natCap j, (natCap j, (2000, natCap j))))
  let P0 : Env (arg0T :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.2.2.2) ∧ True ∧
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) (envHd ρ₁).2.2
  have hS0 : SOKw A (WD16 (by omega) qc) P0 (lF8E (by omega) (.fst .v0))
      (fun _ s => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) s) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨s, _, _⟩, _⟩); exact hp₁.2.1.1
  have hQ0 : SOKw A (WD16 (by omega) qc) P0 (lF8E (by omega) (.fst (.snd .v0))) (fun _ _ => True) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
  have hSt0 : SOKw A (WD16 (by omega) qc) P0 (lF8E (by omega) (.snd (.snd .v0)))
      (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨_, _, st⟩, _⟩); exact hp₁.2.2.2
  have hChains := corrChainsUpdE_f8_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite hS0 hQ0 hSt0
  let P1 : Env (chPairT :: arg0T :: Γ) → Prop := fun ρ₂ =>
    P0 (envTl ρ₂) ∧ SatE chPairT ((5, chShpJ), (5, chShpJ)) (envHd ρ₂)
  have hBaseForGhost : SOKw A (WD16 (by omega) qc) P1 (lF8E (by omega)
        (ssMk (ssMir (scBase (.fst .v1))) (ssPq (scBase (.fst .v1)))
          (ssPn (scBase (.fst .v1))) (ssUnackA (scBase (.fst .v1)))
          .nil .v0 (ssAmb (scBase (.fst .v1))) (ssStopped (scBase (.fst .v1)))))
      (fun _ b => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) b) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨cs1, _ | ⟨⟨s, _, _⟩, _⟩⟩)
        have hb := hp₂.1.2.1.1.1
        exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
          ⟨Nat.zero_le _, fun _ h => by cases h⟩, hp₂.2, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩
  have hQ1 : SOKw A (WD16 (by omega) qc) P1 (lF8E (by omega) (.fst (.snd .v1))) (fun _ _ => True) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
  have hSt1 : SOKw A (WD16 (by omega) qc) P1 (lF8E (by omega) (.snd (.snd .v1)))
      (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, st⟩, _⟩⟩); exact hp₂.1.2.2.2
  have hGhost := toGhostE_poly_sessOK hw64 hw192 hPt hℓ hq32 hjLe idA idB A qc (f8QuerySuite_toPolyPrim hPt hSuite)
    hBaseForGhost hQ1 hSt1
  let P2 : Env (GhostStT (ℓ := ℓ) (Pt := Pt) :: chPairT :: arg0T :: Γ) → Prop := fun ρ₃ =>
    P1 (envTl ρ₃) ∧ (GhostSnapWF (envHd ρ₃) ∧ SatE (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 25, 2 ^ 25) (envHd ρ₃))
  let postExpr : Expr (aSessOps) (GhostStT (ℓ := ℓ) (Pt := Pt) :: chPairT :: arg0T :: Γ)
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)) :=
    .pair (.pair .none (.pair .none (.some .v0)))
      (scMk (ssMk (mAfterCorrFastE q (ssMir (scBase (.fst .v2))) (.fst (.snd .v2)))
          (ssPq (scBase (.fst .v2))) (ssPn (scBase (.fst .v2)))
          (ssUnackA (scBase (.fst .v2))) (ssHonest (scBase (.fst .v2)))
          .v1 (ssAmb (scBase (.fst .v2))) (ssStopped (scBase (.fst .v2))))
        (.ite (.fst (.snd .v2)) (.pair (.fst (scKept (.fst .v2))) (keptOfStAtomicE (.snd (.snd .v2))))
          (.pair (keptOfStAtomicE (.snd (.snd .v2))) (.snd (scKept (.fst .v2)))))
        (scSent (.fst .v2))
        (.cons (.pair (.fst (.snd .v2)) (.pair (.ite (.fst (.snd .v2)) (.snd (mEpoch (ssMir (scBase (.fst .v2)))))
                (.fst (mEpoch (ssMir (scBase (.fst .v2)))))) .v0))
          (scSnaps (.fst .v2))))
  have hPost : SOKw A (WD16 (by omega) qc) P2 (lF8E (by omega) postExpr)
      (fun _ res =>
        (BitCodec.encode res.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
        (BitCodec.encode (res.1.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
        (BitCodec.encode res.1.2.2).length ≤ 2 ^ 25 + 8 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) res.2 ∧
        RawSnapsWF res.2.2.2.2) 0 := by
    have hnoOp : exprNoOp postExpr = true := rfl
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_exprNoOp _ postExpr hnoOp)]
    refine SessOK.ret A (WD16 (by omega) qc) (fun ρ₃ hp₃ _ => ?_) (fun ρ₃ hp₃ _ => ?_)
      (fun ρ₃ _ _ => Nat.le_of_eq (exprWork_of_exprNoOp _ postExpr hnoOp ρ₃))
    · rcases ρ₃ with (_ | ⟨gh, _ | ⟨cs1, _ | ⟨⟨s, qB, fig8st⟩, tail⟩⟩⟩)
      have hsJ : SatE (simFullT ℓ Pt) (simFullShp ℓ q j) s := hp₃.1.1.2.1.1
      have hmir : SatE (simMirT ℓ Pt) (simMirShp ℓ q j) s.1.1 := hsJ.1.1
      let mir := s.1.1
      let ρm := Env.cons (t := Ty.prod (simMirT ℓ Pt) .bool) (mir, qB)
        (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail)))
      let stepE : Expr (aSessOps) (simRecT ℓ Pt :: .prod (.list posTy) (compTblTy (ℓ := ℓ) (Pt := Pt)) ::
            .prod (simMirT ℓ Pt) .bool :: GhostStT (ℓ := ℓ) (Pt := Pt) :: chPairT :: arg0T :: Γ)
          (.prod (.list posTy) (compTblTy (ℓ := ℓ) (Pt := Pt))) :=
        .ite (.and (boolEq (posSender (srecPos .v0)) (otherE (.snd .v2)))
            (.not (compTblGetE (.snd .v1) (srecPos .v0))))
          (.pair (.cons (srecPos .v0) (.fst .v1)) (compTblInsertE (.snd .v1) (srecPos .v0)))
          .v1
      let stepF := fun r acc =>
        stepE.eval (.cons r (.cons (t := Ty.prod (.list posTy) (compTblTy (ℓ := ℓ) (Pt := Pt))) acc ρm))
      have hstepF : ∀ r acc, SatE posTy ((), (natCap j, natCap j)) r.1 →
          (∀ p ∈ acc.1, SatE posTy ((), (natCap j, natCap j)) p) →
          (stepF r acc).1.length ≤ acc.1.length + 1 ∧
          ∀ p ∈ (stepF r acc).1, SatE posTy ((), (natCap j, natCap j)) p := by
        intro r acc hr hacc
        dsimp only [stepF, stepE, srecPos, Expr.v0, Expr.v1, Expr.eval, env_get_zero, env_get_succ]
        exact ite_cons_pair_len_and_sat _ _ r.1 acc _ hr hacc
      have hcompTblFit : exprFitsW (O := aSessOps) w (sEnc) (compTblOfListE q (mComp (.fst .v0))) ρm :=
        exprFitsW_of_noOpArithCons (sEnc) hq10 (compTblOfListE q (mComp (.fst .v0)))
          (by
            simp only [compTblOfListE, compTblEmptyE, compTblInsertE, eLet, pGet, pSet, mComp,
              posSender, posEpoch, posIdx, exprNoOpArithCons, Expr.v0, Expr.v1,
              and_self, and_true]
            exact Nat.le_add_right q 10) ρm
      have hmAfterFit : exprFitsW (O := aSessOps) w (sEnc)
          (mAfterCorrFastE q (ssMir (scBase (.fst .v2))) (.fst (.snd .v2)))
          (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail))) := by
        dsimp only [mAfterCorrFastE, eLet]
        refine exprFitsW_letE (sEnc) ⟨trivial, trivial⟩ fun sq hsq => ?_
        have hsqEq : sq = (mir, qB) := hsq
        subst hsqEq
        refine exprFitsW_letE (sEnc)
          (exprFitsW_foldrB (sEnc) hqFits trivial ⟨trivial, hcompTblFit⟩ fun idx r hget => ?_)
          fun compOut _ => ?_
        · let initComp := (mir.2.2.2.2.2.2.2.1, (compTblOfListE (O' := aSessOps) q (mComp (.fst .v0))).eval ρm)
          have hsub := foldr_afterCorr_len_and_sat (ℓ := ℓ) (Pt := Pt) stepF hstepF
            (((mir.2.2.2.2.2.1).take q).drop (idx + 1))
            initComp
            (fun r' hr' => (hmir.2.2.2.2.2.1.2 r' (List.mem_of_mem_take (List.mem_of_mem_drop hr'))).1)
            hmir.2.2.2.2.2.2.2.1.2
          have hdropL : (((mir.2.2.2.2.2.1).take q).drop (idx + 1)).length < q := by
            rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, _⟩
            have htq : ((mir.2.2.2.2.2.1).take q).length ≤ q := List.length_take_le q _
            rw [List.length_drop]; omega
          have hcompL : mir.2.2.2.2.2.2.2.1.length ≤ listCap q j := hmir.2.2.2.2.2.2.2.1.1
          have hsubLen : ((((mir.2.2.2.2.2.1).take q).drop (idx + 1)).foldr stepF initComp).1.length ≤
              mir.2.2.2.2.2.2.2.1.length + (((mir.2.2.2.2.2.1).take q).drop (idx + 1)).length :=
            hsub.1
          have haccFit : Fits w
              (((((mir.2.2.2.2.2.1).take q).drop (idx + 1)).foldr stepF initComp).1.length + 1) :=
            lt_of_le_of_lt (by omega : _ ≤ listCap q (j + 1)) (lt_of_lt_of_le hlcLt64 h2pow)
          refine ⟨⟨exprFitsW_of_noOpArithCons (sEnc) h10 (boolEq (posSender (srecPos .v0)) (otherE (.snd .v2)))
              (by dsimp only [boolEq, posSender, srecPos, otherE, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) _,
            exprFitsW_of_noOpArithCons (sEnc) h10 (.not (compTblGetE (.snd .v1) (srecPos .v0)))
              (by dsimp only [compTblGetE, posSender, posEpoch, posIdx, srecPos, pGet, eLet, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) _⟩, ?_⟩
          exact ite_prop_both
            ⟨⟨trivial, trivial, haccFit⟩, exprFitsW_of_noOpArithCons (sEnc) h10
                (compTblInsertE (.snd .v1) (srecPos .v0))
                (by dsimp only [compTblInsertE, posSender, posEpoch, posIdx, srecPos, pGet, pSet,
                      eLet, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) _⟩
            trivial
        · have hleaks0 : mir.2.2.2.2.2.2.2.2.2.1.length ≤ listCap q j :=
            hmir.2.2.2.2.2.2.2.2.2.1.1
          have hleaksL : mir.2.2.2.2.2.2.2.2.2.1.length + 1 < 2 ^ w :=
            lt_of_le_of_lt (by omega : _ ≤ listCap q (j + 1)) (lt_of_lt_of_le hlcLt64 h2pow)
          have hcorrs0 : mir.2.2.2.2.2.2.2.2.2.2.length ≤ listCap q j := hmir.2.2.2.2.2.2.2.2.2.2.1
          have hcorrsL : mir.2.2.2.2.2.2.2.2.2.2.length + 1 < 2 ^ w :=
            lt_of_le_of_lt (by omega : _ ≤ listCap q (j + 1)) (lt_of_lt_of_le hlcLt64 h2pow)
          let Γc : List (Ty (sSig)) :=
            .list posTy :: .prod (simMirT ℓ Pt) .bool :: GhostStT (ℓ := ℓ) (Pt := Pt) :: chPairT :: arg0T :: Γ
          let ρc : Env Γc := Env.cons (t := .list posTy) compOut ρm
          let s1E : Expr (aSessOps) Γc (simMirT ℓ Pt) :=
            mMk (mB (.fst .v1)) (mWin (.fst .v1)) (mEpoch (.fst .v1)) (mIdx (.fst .v1))
              (mTL (.fst .v1)) (mTrans (.fst .v1)) (mChall (.fst .v1)) .v0
              (mMaxAcc (.fst .v1)) (mLeaks (.fst .v1)) (mCorrs (.fst .v1))
          let s2E : Expr (aSessOps) Γc (simMirT ℓ Pt) :=
            mLeakE s1E (maxN (.fst (mEpoch (.fst .v1))) (.snd (mEpoch (.fst .v1))))
          have hs2Fit : exprFitsW w (sEnc) s2E ρc := by
            dsimp only [s2E, mLeakE, eLet]
            refine exprFitsW_letE (sEnc)
              ⟨exprFitsW_of_noOpArithCons (sEnc) h10 s1E
                (by dsimp only [s1E, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mMaxAcc,
                      mLeaks, mCorrs, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) ρc,
               exprFitsW_of_noOpArithCons (sEnc) h10 (maxN (.fst (mEpoch (.fst .v1))) (.snd (mEpoch (.fst .v1))))
                (by dsimp only [maxN, CryptoGames.SM.leN, mEpoch, eLet, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) ρc⟩
              fun sl hsl => ?_
            have hs1Leaks : sl.1.2.2.2.2.2.2.2.2.2.1 = mir.2.2.2.2.2.2.2.2.2.1 :=
              congrArg (fun p : (simMirT ℓ Pt).denote × ℕ => p.1.2.2.2.2.2.2.2.2.2.1) hsl
            refine exprFitsW_letE (sEnc)
              (exprFitsW_of_noOpArithCons (sEnc) h10 (maxOptE (mTL (.fst .v0)) (.snd .v0))
                (by dsimp only [maxOptE, maxN, CryptoGames.SM.leN, mTL, eLet, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) _)
              fun tlNew _ => ?_
            have hleaksSl : Fits w (((mLeaks (.fst (.v1 (O := aSessOps)))).eval
                  (.cons tlNew (.cons sl ρc))).length + 1) := by
              change Fits w (sl.1.2.2.2.2.2.2.2.2.2.1.length + 1)
              rw [hs1Leaks]
              exact hleaksL
            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
              ⟨trivial, trivial, hleaksSl⟩, trivial⟩
          have hcorrsS2 : Fits w (((mCorrs s2E).eval ρc).length + 1) := hcorrsL
          exact ⟨hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit, hs2Fit,
            ⟨⟨trivial, exprFitsW_of_noOpArithCons (sEnc) h10 (pGet (mEpoch (.fst .v1)) (.snd .v1))
                (by dsimp only [pGet, mEpoch, eLet, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) ρc⟩,
             hs2Fit, hcorrsS2⟩⟩
      have hsnaps0 : s.2.2.2.length ≤ listCap q j := hsJ.2.2.2.1
      have hsnapsL : s.2.2.2.length + 1 < 2 ^ w :=
        lt_of_le_of_lt (by omega : _ ≤ listCap q (j + 1)) (lt_of_lt_of_le hlcLt64 h2pow)
      have hkeptFit : exprFitsW (O := aSessOps) w (sEnc)
          (.ite (.fst (.snd .v2)) (.pair (.fst (scKept (.fst .v2))) (keptOfStAtomicE (.snd (.snd .v2))))
            (.pair (keptOfStAtomicE (.snd (.snd .v2))) (.snd (scKept (.fst .v2)))))
          (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail))) :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _
          (by dsimp only [scKept, keptOfStAtomicE, f8VR, eLet, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) _
      have hepFit : exprFitsW (O := aSessOps) w (sEnc)
          (.ite (.fst (.snd .v2)) (.snd (mEpoch (ssMir (scBase (.fst .v2)))))
            (.fst (mEpoch (ssMir (scBase (.fst .v2))))))
          (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail))) :=
        exprFitsW_of_noOpArithCons (sEnc) h10 _
          (by dsimp only [mEpoch, ssMir, scBase, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) _
      exact ⟨⟨trivial, trivial, trivial⟩,
        ⟨⟨hmAfterFit, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
         ⟨hkeptFit, trivial, ⟨⟨trivial, ⟨hepFit, trivial⟩⟩, trivial, hsnapsL⟩⟩⟩⟩
    · rcases ρ₃ with (_ | ⟨gh, _ | ⟨cs1, _ | ⟨⟨s, qB, fig8st⟩, tail⟩⟩⟩)
      have hsJ : SatE (simFullT ℓ Pt) (simFullShp ℓ q j) s := hp₃.1.1.2.1.1
      have hraw := hp₃.1.1.2.1.2
      have hf8Sat := hp₃.1.1.2.2.2
      obtain ⟨hghWF, hghSat⟩ := hp₃.2
      have harm0 : (BitCodec.encode (none : Option Bytes)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 := by
        have : (BitCodec.encode (none : Option Bytes)).length = 1 := rfl; omega
      have harm1 : (BitCodec.encode
          ((none : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote).map recvResultDec)).length ≤
          8 * ℓ + 1024 := by
        have : (BitCodec.encode (Option.map recvResultDec
          (none : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote))).length = 1 := rfl; omega
      have harm2 : (BitCodec.encode (some gh)).length ≤ 2 ^ 25 + 8 := by
        change (true :: BitCodec.encode gh).length ≤ 2 ^ 25 + 8
        simp only [List.length_cons]
        have henc : (BitCodec.encode gh).length ≤ 2 ^ 25 := hghWF.2.2.2.2
        omega
      have hfull1 : SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) s :=
        sat_mono (sEnc) (simFullT ℓ Pt) (simFullShp ℓ q j) (simFullShp ℓ q (j + 1)) s
          (f8ReachShp_mono (Nat.le_succ j)).1 hsJ
      have hmirJ : SatE (simMirT ℓ Pt) (simMirShp ℓ q j) s.1.1 := hsJ.1.1
      have hmir1 : SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) s.1.1 := hfull1.1.1
      let mir := s.1.1
      have hmirOut : SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) ((mAfterCorrFastE (O' := aSessOps)
              q (ssMir (scBase (.fst .v2))) (.fst (.snd .v2))).eval
            (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail)))) :=
        mAfterCorrFastE_sat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam)
          (ssMir (scBase (.fst .v2))) (.fst (.snd .v2))
          (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail)))
          hmirJ hmir1
      have hcs1Sat : SatE chPairT ((5, ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1)))))),
           (5, ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1))))))) cs1 := by
        have hchLe : Shp.Le (ghostChainT ℓ Pt) chShpJ
            ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1))))) :=
          ⟨⟨le_rfl, le_rfl⟩, hncStep, hncStep, le_rfl, hncStep⟩
        exact sat_mono (sEnc) chPairT ((5, chShpJ), (5, chShpJ))
          ((5, ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1)))))),
           (5, ((2, 256), (natCap (j + 1), (natCap (j + 1), (2000, natCap (j + 1)))))))
          cs1 ⟨⟨le_rfl, hchLe⟩, ⟨le_rfl, hchLe⟩⟩ hp₃.1.2
      have hkeptNew : SatE (keptT ℓ Pt) (keptShp q (j + 1)) (some fig8st, fig8st.2.2.2.1) := by
        have hrsLe : Shp.Le (fsRecvStT (ℓ := ℓ) (Pt := Pt))
            ((1, 256), (fig8CapNat, (capTag .cr, (fig8CapNat, (1, 256)))))
            ((1, 256), (natCap (j + 1), (skCap q, (natCap (j + 1), (1, 256))))) :=
          ⟨⟨le_rfl, le_rfl⟩, hcapNatLe, hCapCr, hcapNatLe, ⟨le_rfl, le_rfl⟩⟩
        have hf8Le : Shp.Le (fig8StT (ℓ := ℓ) (Pt := Pt))
            (fig8CrAnsShp (capTag .cr) fig8CapNat) (keptShp q (j + 1)).1 :=
          ⟨trivial, ⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, hcapNatLe⟩, hrsLe,
           ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩, hcapNatLe⟩
        exact ⟨sat_mono (sEnc) (fig8StT (ℓ := ℓ) (Pt := Pt)) _ _ fig8st hf8Le hf8Sat,
          fun t => sat_mono (sEnc) (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) _ _ _ hrsLe
            (hf8Sat.2.2.2.1 t)⟩
      have hkeptPair : SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q (j + 1), keptShp q (j + 1))
          ((Expr.ite (O := aSessOps) (.fst (.snd .v2))
              (.pair (.fst (scKept (.fst .v2))) (keptOfStAtomicE (.snd (.snd .v2))))
              (.pair (keptOfStAtomicE (.snd (.snd .v2))) (.snd (scKept (.fst .v2))))).eval
            (.cons gh (.cons (t := chPairT) cs1 (.cons (t := arg0T) (s, qB, fig8st) tail)))) := by
        cases qB <;> dsimp only [scKept, keptOfStAtomicE, f8VR, eLet, Expr.eval,
            Expr.v0, Expr.v2, env_get_zero, env_get_succ]
        · exact ⟨hkeptNew, hfull1.2.1.2⟩
        · exact ⟨hfull1.2.1.1, hkeptNew⟩
      have hsnaps0 : s.2.2.2.length ≤ listCap q j := hsJ.2.2.2.1
      have hsnapsSat : SatE (.list (snapT ℓ Pt)) (listCap q (j + 1), ((), (natCap (j + 1), (2 ^ 25, 2 ^ 25))))
          ((qB, ((if qB then mir.2.2.1.2 else mir.2.2.1.1), gh)) :: s.2.2.2) := by
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        intro sn hsn
        rcases List.mem_cons.mp hsn with rfl | hm
        · refine ⟨trivial, ?_, hghSat⟩
          cases qB
          · exact hmir1.2.2.1.1
          · exact hmir1.2.2.1.2
        · exact hfull1.2.2.2.2 sn hm
      have hrawNew : RawSnapsWF ((qB, ((if qB then mir.2.2.1.2 else mir.2.2.1.1), gh)) :: s.2.2.2) := by
        intro sn hsn
        rcases List.mem_cons.mp hsn with rfl | hm
        · exact hghWF
        · exact hraw sn hm
      dsimp only [postExpr, scMk, ssMk, mEpoch, ssMir, scBase, scSent,
        scSnaps, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
      refine ⟨harm0, harm1, harm2, ⟨?_, hkeptPair, hfull1.2.2.1, ?_⟩, ?_⟩
      · exact ⟨hmirOut, hfull1.1.2.1, hfull1.1.2.2.1, hfull1.1.2.2.2.1,
          hfull1.1.2.2.2.2.1, hcs1Sat, hfull1.1.2.2.2.2.2.2.1, hfull1.1.2.2.2.2.2.2.2⟩
      · cases qB <;> exact hsnapsSat
      · cases qB <;> exact hrawNew
  exact (liftSessReE_letE_sessOK (liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hq hst))
    (liftSessReE_letE_sessOK hChains (liftSessReE_letE_sessOK hGhost hPost))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

/-- **`SessOK` certificate for `simFig8StepCorrBody idA idB q sE qE`**
(`≤ 2 ^ 37 + f8TightChalWeight w capTag .cr`). -/
theorem simFig8StepCorrBody_sessOK {k : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hk0 : 0 < k) (hkq : k ≤ q)
 (idA idB : IdentityKey) (capTag : SMTag → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ skCap q)
 (A : AnsPred (reSampI (f8BaseI) (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (inp : (SessG ℓ).Domain)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 (sE : Expr (aSessOps) Γ (simFullT ℓ Pt))
 (qE : Expr (aSessOps) Γ .bool)
 (hs : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) sE)
 (fun _ s =>
 SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - k)) s ∧ RawSnapsWF s.2.2.2) 0)
 (hq : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qE) (fun _ _ => True) 0) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (simFig8StepCorrBody idA idB q sE qE))
      (fun _ res =>
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - (k - 1))) res.2 ∧
        RawSnapsWF res.2.2.2.2)
      (2 ^ 37 + f8TightChalWeight w capTag .cr) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hq10 : Fits w (q + 10) := lt_of_lt_of_le (by omega) h2pow
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  have hjLt : q - k < q := by omega
  let j := q - k
  have hMonoSt : ∀ s : (simFullT ℓ Pt).denote, SatE (simFullT ℓ Pt) (simFullShp ℓ q j) s →
      SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) s :=
    fun s hsat =>
      sat_mono (sEnc) (simFullT ℓ Pt) (simFullShp ℓ q j) (simFullShp ℓ q (j + 1)) s
        (f8ReachShp_mono (Nat.le_succ j)).1 hsat
  dsimp only [simFig8StepCorrBody]
  rw [liftSessReC_bind]
  let pairT := Ty.prod (simFullT ℓ Pt) .bool
  let Ppair : Env (pairT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.2.2.2) ∧ True
  let corrGuard : Expr (aSessOps) (pairT :: Γ) .bool := corrBlockedE q (.fst (.var .zero)) (.snd (.var .zero))
  have hGuardNoOp : exprNoOpArithCons (q + 10) corrGuard := by
    dsimp only [corrGuard, corrBlockedE, orE, mCorrAllowedFastE, compTblOfListE, compTblEmptyE,
      compTblInsertE, compTblGetE, mInWinE, mNoSpkCorrE, sendsInE, pGet, pSet, boolEq, otherE,
      posSender, posEpoch, posIdx, srecPos, mChall, mTrans, mComp, mEpoch, mWin, ssMir,
      ssStopped, scBase, eLet, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial | omega
  rw [liftSessReC_ite_qFree _ _ _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpArithCons _ corrGuard hGuardNoOp)]
  have hTrueBr : SOKw A (WD16 (by omega) qc) (fun ρ₁ => Ppair ρ₁ ∧ corrGuard.eval ρ₁ = true) (lF8E (by omega)
        (.pair corrNoneReplyE (.fst (.var .zero))))
      (fun _ res =>
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - (k - 1))) res.2 ∧
        RawSnapsWF res.2.2.2.2)
      (2 ^ 37 + f8TightChalWeight w capTag .cr) :=
    sessOK_liftSessReE_noOpArithCons A _ _ hq10 ⟨⟨trivial, trivial, trivial⟩, trivial⟩
      fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨s, _⟩, _⟩)
        rw [hjEq]
        exact ⟨smRTFitsTS_none Pt inp, hMonoSt s hp₁.1.2.1.1, hp₁.1.2.1.2⟩
  have hFalseBr : SOKw A (WD16 (by omega) qc) (fun ρ₁ => Ppair ρ₁ ∧ corrGuard.eval ρ₁ = false) (lF8C (by omega)
        (.bind (.query (I := fig8SmIface ℓ Pt) SMTag.cr (.snd (.var .zero))) (.caseOpt (.var .zero)
            (.ret (.pair corrNoneReplyE (.fst (.var (.succ .zero)))))
            (.ret (corrSomeOutE idA idB q (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero))))
              (.var .zero))))))
      (fun _ res =>
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - (k - 1))) res.2 ∧
        RawSnapsWF res.2.2.2.2)
      (2 ^ 37 + f8TightChalWeight w capTag .cr) := by
    rw [liftSessReC_bind]
    have hQryArg : SOKw A (WD16 (by omega) qc) (fun ρ₁ : Env (pairT :: Γ) => Ppair ρ₁ ∧ corrGuard.eval ρ₁ = false)
        (.ret (.snd (.var .zero)))
        (fun _ ve => SatE ((fig8SmIface ℓ Pt).dom .cr) () ve) 0 :=
      SessOK.ret A (WD16 (by omega) qc) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    have hQry := liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .cr () rfl hQryArg
    rw [liftSessReC_caseOpt_qFree _ _ _ _ _ _ _ _ _ _ _ _ rfl]
    let outStT := Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (simFullT ℓ Pt)
    let Qcorr : outStT.denote → Prop := fun res =>
      smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
      SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - (k - 1))) res.2 ∧
      RawSnapsWF res.2.2.2.2
    let Popt : Env (.opt (fig8StT (ℓ := ℓ) (Pt := Pt)) :: pairT :: Γ) → Prop := fun ρ₂ =>
      (Ppair (envTl ρ₂) ∧ corrGuard.eval (envTl ρ₂) = false) ∧
        SatE ((fig8SmIface ℓ Pt).cod .cr)
          (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
            (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr .cr))) (envHd ρ₂)
    have hNoneCr : SOKw A (WD16 (by omega) qc)
        (fun ρ₂ => Popt ρ₂ ∧ (Expr.var Var.zero (O := aSessOps)).eval ρ₂ = none)
        (lF8E (by omega) (.pair corrNoneReplyE (.fst (.var (.succ .zero)))))
        (fun _ res => Qcorr res)
        (2 ^ 36) :=
      sessOK_liftSessReE_noOpArithCons A _ _ hq10 ⟨⟨trivial, trivial, trivial⟩, trivial⟩
        fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨s, _⟩, _⟩⟩)
          dsimp only [Qcorr]
          rw [hjEq]
          exact ⟨smRTFitsTS_none Pt inp, hMonoSt s hp₂.1.1.1.2.1.1, hp₂.1.1.1.2.1.2⟩
    let Psome : Env (fig8StT (ℓ := ℓ) (Pt := Pt) ::
        .opt (fig8StT (ℓ := ℓ) (Pt := Pt)) :: pairT :: Γ) → Prop := fun ρ₃ =>
      Popt (envTl ρ₃) ∧ SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) (envHd ρ₃)
    have hS2 : SOKw A (WD16 (by omega) qc) Psome (lF8E (by omega) (.fst (.var (.succ (.succ .zero)))))
        (fun _ s =>
          SatE (simFullT ℓ Pt) (simFullShp ℓ q j) s ∧ RawSnapsWF s.2.2.2) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ hq10 trivial fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨⟨s, _⟩, _⟩⟩⟩)
        exact hp₃.1.1.1.2.1
    have hQ2 : SOKw A (WD16 (by omega) qc) Psome (lF8E (by omega) (.snd (.var (.succ (.succ .zero)))))
        (fun _ _ => True) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ hq10 trivial fun _ _ _ => trivial
    have hSt0 : SOKw A (WD16 (by omega) qc) Psome (lF8E (by omega) (.var .zero))
        (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0 :=
      sessOK_liftSessReE_noOpArithCons A _ _ hq10 trivial fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨st, _⟩); exact hp₃.2
    have hSomeCr := (corrSomeOutE_f8_sessOK hw64 hw192 hPt hℓ hq32 hjLt idA idB capTag hCapCr
      A qc hSuite hS2 hQ2 hSt0).conseq
      (Q' := fun (_ : Env _) (res : outStT.denote) => Qcorr res)
      (fun _ hp => hp)
      (fun _ (res : outStT.denote) _ h => by
        dsimp only [Qcorr]
        rw [hjEq]
        exact ⟨smRTFitsTS_of_arms_lt1M hℓ inp res.1 h.1 h.2.1 h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      le_rfl
    refine (SessOK.bind hQry (SessOK.caseOpt (e := .var .zero)
        (Qa := fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) st)
        (Q := fun _ res => Qcorr res)
        (Be := 0) (Bbody := 2 ^ 36)
        (fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨v, _⟩)
          exact ⟨trivial, le_rfl, fun st hst => by
            have hsat : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (fig8CrAnsShp (capTag .cr) fig8CapNat) v := hp₂.2
            rw [show v = some st from hst] at hsat
            exact hsat⟩)
        hNoneCr hSomeCr)) <~ ?_
    dsimp only [tyDomBits]
    have hc : 97 * (24 + 1) + 2 ^ 36 ≤ 2 ^ 37 := by norm_num
    simp only [Nat.zero_add]
    rw [Nat.add_assoc, Nat.add_comm (f8TightChalWeight w capTag .cr) (2 ^ 36), ← Nat.add_assoc]
    exact Nat.add_le_add_right hc _
  exact (SessOK.bind (liftSessReE_pair_sessOK hs hq) (SessOK.ite (b := corrGuard) (Bb := 0)
      (fun ρ₁ _ _ => ⟨exprFitsW_of_noOpArithCons (sEnc) hq10 corrGuard hGuardNoOp ρ₁,
        Nat.le_of_eq (exprWork_of_noOpArithCons _ corrGuard hGuardNoOp ρ₁)⟩)
      hTrueBr hFalseBr)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by simp)

/-- **`SessOK` certificate for `simFig8StepCorrC idA idB q`** on `[simFullT ℓ Pt, smQT]`
(`≤ 2 ^ 37 + f8TightChalWeight w capTag .cr`). -/
theorem simFig8StepCorrC_sessOK {k : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hk0 : 0 < k) (hkq : k ≤ q)
 (idA idB : IdentityKey) (capTag : SMTag → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ skCap q)
 (A : AnsPred (reSampI (f8BaseI) (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (inp : (SessG ℓ).Domain) :
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - k)) (envHd ρ) ∧
        RawSnapsWF (envHd ρ).2.2.2)
      (lF8C (by omega) (simFig8StepCorrC idA idB q))
      (fun _ res =>
        smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - (k - 1))) res.2 ∧
        RawSnapsWF res.2.2.2.2)
      (2 ^ 37 + f8TightChalWeight w capTag .cr) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  have hMonoSt : ∀ s : (simFullT ℓ Pt).denote, SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - k)) s →
      SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - (k - 1))) s := by
    intro s hsat
    rw [hjEq]
    exact sat_mono (sEnc) (simFullT ℓ Pt) (simFullShp ℓ q (q - k))
      (simFullShp ℓ q ((q - k) + 1)) s (f8ReachShp_mono (Nat.le_succ _)).1 hsat
  let Qout : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)).denote → Prop :=
    fun res =>
      smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧
      SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - (k - 1))) res.2 ∧
      RawSnapsWF res.2.2.2.2
  let Btot := 2 ^ 37 + f8TightChalWeight w capTag .cr
  have hNoop : ∀ {Δ : List (Ty (sSig))} {PΔ : Env Δ → Prop} (sVar : Var Δ (simFullT ℓ Pt)), (∀ ρ : Env Δ, PΔ ρ →
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - k)) (ρ.get sVar) ∧
        RawSnapsWF (ρ.get sVar).2.2.2) →
      SOKw A (WD16 (by omega) qc) PΔ (lF8E (by omega) (.pair corrNoneReplyE (.var sVar)))
        (fun _ res => Qout res) Btot := fun sVar hsV =>
    sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨⟨trivial, trivial, trivial⟩, trivial⟩
      fun ρ hp _ => ⟨smRTFitsTS_none Pt inp, hMonoSt _ (hsV ρ hp).1, (hsV ρ hp).2⟩
  dsimp only [simFig8StepCorrC]
  rw [liftSessReC_caseSum_qFree _ _ _ _ _ _ _ _ _ _ _ _ rfl]
  refine SessOK.conseq ?_ (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add Btot).le
  refine SessOK.caseSum (e := .var (.succ .zero)) (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    (Be := 0) (Bbody := Btot)
    (fun _ _ _ => ⟨trivial, le_rfl, fun _ _ => trivial, fun _ _ => trivial⟩)
    (hNoop (.succ .zero) fun ρ hp => by rcases ρ with (_ | ⟨_, _ | ⟨s, _⟩⟩); exact hp.1) ?_
  rw [liftSessReC_caseSum_qFree _ _ _ _ _ _ _ _ _ _ _ _ rfl]
  refine SessOK.conseq ?_ (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add Btot).le
  refine SessOK.caseSum (e := .var .zero) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Be := 0) (Bbody := Btot)
    (fun _ _ _ => ⟨trivial, le_rfl, fun _ _ => trivial, fun _ _ => trivial⟩)
    (hNoop (.succ (.succ .zero)) fun ρ hp => by
      rcases ρ with (_ | ⟨_, _ | ⟨_, _ | ⟨s, _⟩⟩⟩); exact hp.1.1) ?_
  rw [liftSessReC_caseSum_qFree _ _ _ _ _ _ _ _ _ _ _ _ rfl]
  refine SessOK.conseq ?_ (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add Btot).le
  refine SessOK.caseSum (e := .var .zero) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Be := 0) (Bbody := Btot)
    (fun _ _ _ => ⟨trivial, le_rfl, fun _ _ => trivial, fun _ _ => trivial⟩)
    (hNoop (.succ (.succ (.succ .zero))) fun ρ hp => by
      rcases ρ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨s, _⟩⟩⟩⟩); exact hp.1.1.1) ?_
  rw [liftSessReC_caseSum_qFree _ _ _ _ _ _ _ _ _ _ _ _ rfl]
  refine SessOK.conseq ?_ (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add Btot).le
  refine SessOK.caseSum (e := .var .zero) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Be := 0) (Bbody := Btot)
    (fun _ _ _ => ⟨trivial, le_rfl, fun _ _ => trivial, fun _ _ => trivial⟩)
    (hNoop (.succ (.succ (.succ (.succ .zero)))) fun ρ hp => by
      rcases ρ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨s, _⟩⟩⟩⟩⟩); exact hp.1.1.1.1) ?_
  refine simFig8StepCorrBody_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq idA idB capTag hcapTag hCapCr
    A qc hSuite inp _ _ ?_ ?_
  · exact sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨s, _⟩⟩⟩⟩⟩)
      exact hp.1.1.1.1
  · exact sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial

/-- **`SessOK` certificate for the halted Corrupt dispatch arm of `simHaltedStepDispatchC`**
(`.bind (callSub2C (simFig8StepCorrC idA idB q) (.fst .v0) .v1) (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))`,
`≤ 2 ^ 37 + f8TightChalWeight w capTag .cr`, and `≤ (2 ^ 41 + 2 ^ 38) * (q + 2) ≤ outerSessXS ℓ n q`
at `capTag .cr ≤ 2 ^ 28 * (q + 2)`). -/
theorem simHaltedStepDispatchC_corr_sessOK {k : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hk0 : 0 < k) (hkq : k ≤ q)
 (idA idB : IdentityKey) (capTag : SMTag → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ skCap q)
 (A : AnsPred (reSampI (f8BaseI) (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
 (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (inp : (SessG ℓ).Domain)
 {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
 (hP : ∀ ρ, P ρ → F8Reach ℓ q k (envHd ρ)) :
    SOKw A (WD16 (by omega) qc) P
      (lF8C (by
          omega) (.bind (callSub2C (simFig8StepCorrC idA idB q) (.fst .v0) .v1)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (2 ^ 37 + f8TightChalWeight w capTag .cr) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  rw [liftSessReC_bind]
  have hA : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (.fst .v0))
      (fun _ s => SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - k)) s ∧ RawSnapsWF s.2.2.2) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨st, _⟩)
      exact ⟨(hP _ hp).1.1, (hP _ hp).2⟩
  have hB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) .v1) (fun _ _ => True) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 trivial fun _ _ _ => trivial
  have hCall := callSub2C_sessOK hA hB
    ((simFig8StepCorrC_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq idA idB capTag hcapTag hCapCr
      A qc hSuite inp).conseq (fun _ hp => hp.1) (fun _ _ _ h => h) le_rfl)
  have hPack : SOKw A (WD16 (by omega) qc)
      (fun ρ' : Env (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt) ::
          simHaltedT ℓ Pt :: smQT (ℓ := ℓ) (Pt := Pt) :: []) =>
        P (envTl ρ') ∧
          (smRTFitsTS ℓ Pt (outerSessTS ℓ) inp (envHd ρ').1 ∧
           SatE (simFullT ℓ Pt) (simFullShp ℓ q (q - (k - 1))) (envHd ρ').2 ∧
           RawSnapsWF (envHd ρ').2.2.2.2))
      (lF8E (by omega) (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1) 0 :=
    sessOK_liftSessReE_noOpArithCons A _ _ h10 ⟨trivial, trivial, trivial⟩ fun ρ' hp' _ => by
      rcases ρ' with (_ | ⟨⟨out, s'⟩, _ | ⟨st, _ | ⟨q_in, _⟩⟩⟩)
      have htrMono : SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - (k - 1))) st.2 := by
        rw [hjEq]
        exact (sat_mono (sEnc) (.prod (simFullT ℓ Pt) (kemTrackT ℓ Pt))
          (f8ReachShp ℓ q (q - k)) (f8ReachShp ℓ q ((q - k) + 1)) st
          (f8ReachShp_mono (Nat.le_succ _)) (hP _ hp'.1).1).2
      exact ⟨⟨⟨hp'.2.2.1, htrMono⟩, hp'.2.2.2⟩, hp'.2.1⟩
  exact (SessOK.bind hCall hPack).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)


/-! ## §3. Halted Send Arm (`stepKemFailSendFig8C`, `keptSendAtomicE`, `scPostSendAtomicE`, `simFig8HaltedStepSendC`) -/


/-! ### §3.0 Compositional `Comp` Combinators & Pure Byte/Word Helpers -/

private theorem swapPairsStepE_f8_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (A : AnsPred (reSampI (f8BaseI) (f8ReFn (by omega))))
 (qc : QueryCode (f8BaseI))
 {Γ : List (Ty (sSig))} {P : Env (.prod (B 2048) (B 2048) :: Γ) → Prop}
 (hP : ∀ ρ, P ρ → (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048) :
    SOKw A (WD16 (by omega) qc) P (lF8E (by omega) swapPairsStepE)
      (fun _ out => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048)
      (2 ^ 27) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hRem : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (.fst .v0)) (fun _ bs => bs.length ≤ 2048) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩); exact (hP (.cons p tl) hp).1
  have hAcc : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (.snd .v0)) (fun _ bs => bs.length ≤ 2048) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩); exact (hP (.cons p tl) hp).2
  have hLen := bytesLen_poly_sessOK hw64 hw192 A qc 2048 (by decide) (L := 2048) (by norm_num) hRem
  have hCond : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (.lt (.nat 1) (sOpPure (.bytesLen 2048) (.fst .v0))))
      (fun _ _ => True) (2 ^ 22) := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) _ rfl]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) _ rfl] at hLen
    exact SessOK.ret A _ (fun ρ hp hρ => ⟨lt_of_lt_of_le (by norm_num) h2pow, hLen.fits ρ hp hρ⟩)
      (fun _ _ _ => trivial)
      (fun ρ hp hρ => by
        change 0 + exprWork _ (sOpPure (.bytesLen 2048) (.fst .v0)) ρ ≤ 2 ^ 22
        rw [Nat.zero_add]
        exact (hLen.dyn ρ hp hρ).trans (by norm_num))
  have hFalse : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) .v0)
      (fun _ out => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048) (2 ^ 26 + 2 ^ 25) :=
    sessOK_poly_pure hw64 h10 trivial fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩); exact hP (.cons p tl) hp
  have hb0 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2048 1 (by decide) (by decide)
    (L := 2048) (by norm_num) hRem).conseq (B' := 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1)
    (by norm_num)
  have hDrop1Arg : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (.pair (.nat 1) (.fst .v0)))
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2048) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩)
      exact ⟨show 1 < 2 ^ 60 by norm_num, (hP (.cons p tl) hp).1⟩
  have hDrop1 := (bytesDrop_poly_sessOK hw64 hw192 A qc 2048 (by decide) (L := 2048) (by norm_num)
    hDrop1Arg).conseq (B' := 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hb1 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2048 1 (by decide) (by decide)
    (L := 2048) (by norm_num) hDrop1).conseq (B' := 2 ^ 25) (fun _ hp => hp) (fun _ _ _ h => h.1)
    (by norm_num)
  have hSwap2 := (bytesCat_poly_sessOK hw64 hw192 A qc 1 1 (by decide) (by decide)
    (L₁ := 1) (L₂ := 1) (by decide) (by decide) (liftSessReE_pair_sessOK hb1 hb0)).conseq
    (B' := 2 ^ 26) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hDrop2Arg : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (.pair (.nat 2) (.fst .v0)))
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2048) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ hp _ => by
      rcases ρ with (_ | ⟨p, tl⟩)
      exact ⟨show 2 < 2 ^ 60 by norm_num, (hP (.cons p tl) hp).1⟩
  have hRem' := (bytesDrop_poly_sessOK hw64 hw192 A qc 2048 (by decide) (L := 2048) (by norm_num)
    hDrop2Arg).conseq (B' := 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hCatAcc := (bytesCat_poly_sessOK hw64 hw192 A qc 2048 2 (by decide) (by decide)
    (L₁ := 2048) (L₂ := 2) (by decide) (by decide) (liftSessReE_pair_sessOK hAcc hSwap2)).conseq
    (B' := 2 ^ 26 + 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hAcc' := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2050 2048 (by decide) (by decide)
    (L := 2050) (by norm_num) hCatAcc).conseq
    (Q' := fun _ (bs : Bytes) => bs.length ≤ 2048) (B' := 2 ^ 26 + 2 ^ 25)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hTrue := (liftSessReE_pair_sessOK hRem' hAcc').conseq
    (B' := 2 ^ 26 + 2 ^ 25 + 2 ^ 24) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  exact (liftSessReE_ite_sessOK hCond hTrue (hFalse <~ (by norm_num))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

private theorem issue1275FixEsC_f8_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 (A : AnsPred (reSampI (f8BaseI) (f8ReFn (by omega))))
 (qc : QueryCode (f8BaseI))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {esE : Expr (aSessOps) Γ (B 2080)} {Bes : ℕ}
 (hes : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) esE)
 (fun _ bs => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) bs) Bes) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (liftCoinToFig8C (issue1275FixEsC esE)))
      (fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (Bes + (2 ^ 38 + 2 ^ 37)) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h2048 : Fits w 2048 := lt_of_lt_of_le (by norm_num) h2pow
  have h256 : Fits w 256 := lt_of_lt_of_le (by norm_num) h2pow
  have h1024 : Fits w 1024 := lt_of_lt_of_le (by norm_num) h2pow
  have hCapGe : 9 * 2080 + 1 ≤ outerPrimCap ℓ := by
    dsimp only [outerPrimCap]
    exact le_trans (by norm_num : 9 * 2080 + 1 ≤ 2 ^ 23) (Nat.le_add_left _ _)
  have hPrimLen : ∀ bs : Bytes, SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) bs →
      bs.length ≤ 2 ^ 22 := fun bs hbs => by
    have h1 := bytes_len_le_of_sat (m := 2080) hbs
    have hop : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
      dsimp only [outerPrimCap]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
    have hdiv : (outerPrimCap ℓ - 1) / 9 ≤ 2 ^ 22 :=
      (Nat.div_le_div_right (Nat.sub_le_sub_right hop 1)).trans (by norm_num)
    exact h1.trans hdiv
  dsimp only [issue1275FixEsC, liftCoinToFig8C]
  rw [liftSessReC_bind]
  let P1 : Env (B 2080 :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) (envHd ρ₁)
  have hDrop1536Arg : SOKw A (WD16 (by omega) qc) P1 (lF8E (by omega) (.pair (.nat 1536) .v0))
      (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2 ^ 22) 0 :=
    sessOK_poly_pureB hw64 h2048 rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨es, _⟩)
      exact ⟨show 1536 < 2 ^ 60 by norm_num, hPrimLen es hp₁.2⟩
  have hDrop1536 := (bytesDrop_poly_sessOK hw64 hw192 A qc 2080 (by decide) (L := 2 ^ 22) (by norm_num)
    hDrop1536Arg).conseq (B' := 2 ^ 34) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hErrSlice := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2080 512 (by decide) (by decide)
    (L := 2 ^ 22) (by norm_num) hDrop1536).conseq (B' := 2 ^ 35)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
  have hNoneB : SOKw A (WD16 (by omega) qc) P1 (lF8E (by omega) (.none : Expr (aSessOps) _ (.opt .bool)))
      (fun _ (_ : Option Bool) => True) 0 :=
    sessOK_poly_pure hw64 h2048 trivial fun _ _ _ => trivial
  have hInitScan := (liftSessReE_pair_sessOK hErrSlice hNoneB).conseq
    (Q' := fun _ (out : Bytes × Option Bool) => out.1.length ≤ 512) (B' := 2 ^ 35)
    (fun _ hp => hp) (fun _ _ _ h => h.1) (Nat.add_zero _).le
  rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) _ rfl] at hInitScan
  rw [liftSessReC_bind,
    liftSessReC_iter_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) 256 _ _ rfl]
  have hScanIter : SOKw A (WD16 (by omega) qc) P1 (.iter 256 _ (lF8E (by omega) issue1275ScanStepE))
      (fun _ (out : Bytes × Option Bool) => out.1.length ≤ 512)
      (2 ^ 35 + 256 * 2 ^ 29) :=
    SessOK.iter 256 _ _ (fun _ _ (out : Bytes × Option Bool) => out.1.length ≤ 512) h256
      (fun ρ₁ hp₁ hρ₁ => ⟨hInitScan.fits ρ₁ hp₁ hρ₁, hInitScan.dyn ρ₁ hp₁ hρ₁,
        hInitScan.post ρ₁ hp₁ hρ₁ _ (pure_mem_gsupp_poly _)⟩)
      (fun _ _ => issue1275ScanStepPolyE_poly_sessOK hw64 hw192 A qc fun _ hp' => hp'.2)
  let P2 : Env (.prod (B 512) (.opt .bool) :: B 2080 :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ (envHd ρ₂).1.length ≤ 512
  have hNeedsFlip : SOKw A (WD16 (by omega) qc) P2 (lF8E (by omega) (.caseOpt (.snd .v0) (.bool false) .v0))
      (fun _ _ => True) 0 :=
    sessOK_poly_pureB hw64 h2048 rfl fun _ _ _ => trivial
  have hNoFlip : SOKw A (WD16 (by omega) qc) P2 (lF8E (by omega) .v1)
      (fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (2 ^ 37 + 2 ^ 36 + 2 ^ 34) :=
    sessOK_poly_pure hw64 h2048 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨es, _⟩⟩); exact hp₂.1.2
  have hFlipBr : SOKw A (WD16 (by
          omega) qc) P2 (lF8C (by omega) (.bind
          (.iter 1024 (.pair (sOpPure (.bytesTakeK 2080 2048) .v1) (sOpPure (.bytesLit 2048 []) .unit))
            (.ret swapPairsStepE))
          (.ret (sOpPure (.bytesCat 2048 32) (.pair (.snd .v0)
              (sOpPure (.bytesTakeK 2080 32) (sOpPure (.bytesDrop 2080) (.pair (.nat 2048) .v2))))))))
      (fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (2 ^ 37 + 2 ^ 36 + 2 ^ 34) := by
    rw [liftSessReC_bind,
      liftSessReC_iter_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) 1024 _ _ rfl]
    have hEs1 : SOKw A (WD16 (by omega) qc) P2 (lF8E (by omega) .v1) (fun _ bs => bs.length ≤ 2 ^ 22) 0 :=
      sessOK_poly_pure hw64 h2048 trivial fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨es, _⟩⟩); exact hPrimLen es hp₂.1.2
    have hTake2048 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2080 2048 (by decide) (by decide)
      (L := 2 ^ 22) (by norm_num) hEs1).conseq (B' := 2 ^ 33)
      (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
    have hLitNil := (bytesLit_poly_sessOK hw64 hw192 A qc 2048 [] (by decide)
      (show 0 ≤ 64 by decide) (P := P2)).conseq
      (Q' := fun _ (bs : Bytes) => bs.length ≤ 2048) (fun _ hp => hp)
      (fun _ (bs : Bytes) _ h => by rw [h.1]; decide) le_rfl
    have hInitSwap := (liftSessReE_pair_sessOK hTake2048 hLitNil).conseq
      (B' := 2 ^ 34) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) _ rfl] at hInitSwap
    have hSwapIter : SOKw A (WD16 (by omega) qc) P2 (.iter 1024 _ (lF8E (by omega) swapPairsStepE))
        (fun _ (out : Bytes × Bytes) => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048)
        (2 ^ 34 + 1024 * 2 ^ 27) :=
      SessOK.iter 1024 _ _ (fun _ _ (out : Bytes × Bytes) => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048) h1024
        (fun ρ₂ hp₂ hρ₂ => ⟨hInitSwap.fits ρ₂ hp₂ hρ₂, hInitSwap.dyn ρ₂ hp₂ hρ₂,
          hInitSwap.post ρ₂ hp₂ hρ₂ _ (pure_mem_gsupp_poly _)⟩)
        (fun _ _ => swapPairsStepE_f8_sessOK hw64 hw192 A qc fun _ hp' => hp'.2)
    let P3 : Env (.prod (B 2048) (B 2048) :: .prod (B 512) (.opt .bool) :: B 2080 :: Γ) → Prop :=
      fun ρ₃ => P2 (envTl ρ₃) ∧ ((envHd ρ₃).1.length ≤ 2048 ∧ (envHd ρ₃).2.length ≤ 2048)
    have hAccOut : SOKw A (WD16 (by omega) qc) P3 (lF8E (by omega) (.snd .v0)) (fun _ bs => bs.length ≤ 2048) 0 :=
      sessOK_poly_pure hw64 h2048 trivial fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _⟩); exact hp₃.2.2
    have hDrop2048Arg : SOKw A (WD16 (by omega) qc) P3 (lF8E (by omega) (.pair (.nat 2048) .v2))
        (fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2 ^ 22) 0 :=
      sessOK_poly_pureB hw64 h2048 rfl fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨es, tl⟩⟩⟩)
        exact ⟨show 2048 < 2 ^ 60 by norm_num, hPrimLen es hp₃.1.1.2⟩
    have hDrop2048 := (bytesDrop_poly_sessOK hw64 hw192 A qc 2080 (by decide) (L := 2 ^ 22) (by norm_num)
      hDrop2048Arg).conseq (B' := 2 ^ 34) (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
    have hTail32 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2080 32 (by decide) (by decide)
      (L := 2 ^ 22) (by norm_num) hDrop2048).conseq (B' := 2 ^ 35)
      (fun _ hp => hp) (fun _ _ _ h => h.1) (by norm_num)
    have hCatFinal := (bytesCat_poly_sessOK hw64 hw192 A qc 2048 32 (by decide) (by decide)
      (L₁ := 2048) (L₂ := 32) (by decide) (by decide)
      (liftSessReE_pair_sessOK hAccOut hTail32)).conseq
      (Q' := fun _ (out : Bytes) => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (B' := 2 ^ 36)
      (fun _ hp => hp)
      (fun _ (out : Bytes) _ h => by
        have hlen2080 : out.length ≤ 2080 := h.1
        have hblk : (out.length + 2079) / 2080 ≤ outerPrimCap ℓ / 9 + 1 := by
          have hle1 : (out.length + 2079) / 2080 ≤ 1 :=
            Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2080)).mpr (by omega))
          exact hle1.trans (Nat.le_add_left 1 _)
        have henc : (sEnc (.bytes 2080) out).length ≤ outerPrimCap ℓ := by
          rw [aEnc_bytes_length]
          exact (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hlen2080) 1).trans hCapGe
        exact ⟨hblk, henc⟩)
      (by norm_num)
    exact sessOK_monoB (by norm_num) (SessOK.bind hSwapIter hCatFinal)
  exact sessOK_monoB
    (by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left
        (by norm_num : (2 ^ 35 + 256 * 2 ^ 29) + (0 + (2 ^ 37 + 2 ^ 36 + 2 ^ 34)) ≤ 2 ^ 38 + 2 ^ 37) Bes)
    (SessOK.bind hes (SessOK.bind hScanIter (liftSessReC_ite_sessOK hNeedsFlip hFlipBr hNoFlip)))


private theorem honestExchangeFailsAtomicC_f8_sessOK
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTag → ℕ)
 (A : AnsPred (reSampI (f8BaseI) (f8ReFn (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {seedE : Expr (aSessOps) Γ BV512}
 {randE : Expr (aSessOps) Γ BV256}
 {Bs Br : ℕ}
 (hseed : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) seedE) (fun _ s => SatE BV512 (2, 512) s) Bs)
 (hrand : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) randE) (fun _ r => SatE BV256 (1, 256) r) Br) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (liftCoinToFig8C (honestExchangeFailsAtomicC seedE randE)))
      (fun _ _ => True)
      (Bs + Br + (2 ^ 39 + 2 ^ 36)) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  rw [show liftCoinToFig8C (honestExchangeFailsAtomicC seedE randE) =
      .bind (.ret (.pair (sessSpqrKemOp .kem768FromSeed seedE) randE))
        (.caseOpt (sessSpqrKemOp .kem768Encaps1 (.pair (.fst (.fst .v0)) (.snd .v0))) (.ret (.bool true))
          (.ite (.not (sessSpqrKemOp .kem768ValidPk (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1))))))
            (.ret (.bool true))
            (.bind (liftCoinToFig8C (issue1275FixEsC (.fst (.snd .v0))))
              (.ret (.caseOpt (sessSpqrKemOp .kem768Encaps2 (.pair .v0 (.fst (.snd (.fst .v2))))) (.bool true)
                (.caseOpt (sessSpqrKemOp .kem768Decaps (.pair (.snd (.snd (.fst .v3))) (.pair (.fst .v2) .v0)))
                  (.bool true)
                  (.not (sOpPure .bv256Eq (.pair .v0 (.snd (.snd .v3))))))))))) from rfl]
  exact (honestExchangeFails_gen_sessOK hw64 hw192 hPt hℓ A qc
    (f8QuerySuite_toPolyPrim hPt hSuite) seedE randE hseed hrand
    (liftCoinToFig8C (issue1275FixEsC (.fst (.snd .v0)))) (Bfix := 2 ^ 38 + 2 ^ 37)
    (fun hP1 => (issue1275FixEsC_f8_sessOK hw64 hw192 hℓ A qc
      (sessOK_poly_pureB (e := .fst (.snd .v0)) hw64 h10 rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _⟩); exact hP1 _ hp₁)) <~ (Nat.zero_add _).le)) <~T
    (Nat.add_le_add_left (by norm_num : 2 ^ 38 + 2 ^ 37 + 2 ^ 37 + 2 ^ 36 ≤ 2 ^ 39 + 2 ^ 36) (Bs + Br))

private theorem nextKemCandAtomicC_f8_sessOK {j : ℕ}
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTag → ℕ)
 (A : AnsPred (reSampI (f8BaseI) (f8ReFn (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {trE : Expr (aSessOps) Γ (kemTrackT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {rqE : Expr (aSessOps) Γ BV512}
 (htr : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) trE)
 (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qBE) (fun _ _ => True) 0)
 (hrq : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) rqE) (fun _ rq => SatE BV512 (2, 512) rq) 0) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (liftCoinToFig8C (nextKemCandAtomicC trE qBE rqE)))
      (fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand)
      (2 ^ 39 + 2 ^ 38) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  rw [show liftCoinToFig8C (nextKemCandAtomicC trE qBE rqE) = .bind (.ret (.pair trE (.pair qBE rqE)))
        (.caseOpt (trE_cand (.fst .v0)) (.ite (.and (boolEqE (ekSideIsAE (trE_e (.fst .v0))) (.fst (.snd .v0)))
              (isHeaderReceivedV1E (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))))
            (.caseSum (trE_c (.fst .v0)) (.ret .none) (.caseSum .v0
                (.bind (liftCoinToFig8C (honestExchangeFailsAtomicC .v0 (encRandBvAtomicE (.snd (.snd .v2)))))
                  (.ret (.ite .v0 (.some (.pair .v1 (encRandBvAtomicE (.snd (.snd .v3))))) .none)))
                (.ret .none)))
            (.ret .none))
          (.ret (.some .v0))) from rfl]
  exact (nextKemCand_gen_sessOK hw64 hw192 hℓ A qc htr hqB hrq
    (liftCoinToFig8C (honestExchangeFailsAtomicC .v0 (encRandBvAtomicE (.snd (.snd .v2)))))
    (fun hPRL => honestExchangeFailsAtomicC_f8_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite
      (sessOK_poly_pureB (B := 0) (e := .v0) hw64 h10 rfl fun ρL hpL _ => by
        rcases ρL with (_ | ⟨a, b⟩); exact hPRL (.cons a b) hpL)
      (encRandBvAtomicE_poly_sessOK hw64 hw192 A qc
        (sessOK_poly_pureB (B := 0) (e := .snd (.snd .v2)) hw64 h10 rfl fun _ _ _ => trivial)))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)

theorem stepKemFailSendFig8C_sessOK {j : ℕ}
 [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (capTag : SMTag → ℕ)
 (A : AnsPred (reSampI (f8BaseI) (f8ReFn (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {trE : Expr (aSessOps) Γ (kemTrackT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {rqE : Expr (aSessOps) Γ BV512}
 (htr : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) trE)
 (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qBE) (fun _ _ => True) 0)
 (hrq : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) rqE) (fun _ rq => SatE BV512 (2, 512) rq) 0) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (stepKemFailSendFig8C q trE qBE rqE))
      (fun _ p =>
        SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.1 ∧
        SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.2)
      (2 ^ 40) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  dsimp only [stepKemFailSendFig8C, stepKemFailSendAtomicC, liftCoinToFig8C]
  rw [liftSessReC_bind, liftSessReC_bind]
  let inpT : Ty (sSig) := .prod (kemTrackT ℓ Pt) (.prod .bool BV512)
  let P0 : Env (inpT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      (SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) (envHd ρ₀).1 ∧ True ∧ SatE BV512 (2, 512) (envHd ρ₀).2.2)
  have hCand := nextKemCandAtomicC_f8_sessOK (j := j) hw64 hw192 hPt hℓ capTag A qc hSuite
    (P := P0) (trE := .fst .v0) (qBE := .fst (.snd .v0)) (rqE := .snd (.snd .v0))
    (sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.1)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2)
  let P1 : Env (.opt (.prod BV512 BV256) :: inpT :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) (envHd ρ₁)
  have hPost := stepPostKemSendE_poly_sessOK hw64 hw192 hPt hℓ hq32 hj.le A qc (f8QuerySuite_toPolyPrim hPt hSuite)
    (P := P1) (trE := .fst .v1) (qBE := .fst (.snd .v1))
    (rqE := .snd (.snd .v1)) (candE := .v0)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.1)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2)
  exact sessOK_monoB (by norm_num)
    (SessOK.bind (liftSessReE_pair_sessOK htr (liftSessReE_pair_sessOK hqB hrq)) (SessOK.bind hCand hPost))

/-! ### §3.2 `keptSendAtomicE`, `toWireAtomicE`, & `scPostSendAtomicE` (`F8Reach` Send State Step) -/


theorem scPostSendAtomicE_f8_sessOK {j : ℕ} [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (idA idB : IdentityKey) (capTag : SMTag → ℕ)
 (A : AnsPred (reSampI (f8BaseI) (f8ReFn (by omega))))
 (qc : QueryCode (f8BaseI))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sCE : Expr (aSessOps) Γ (simFullT ℓ Pt)}
 {s1E : Expr (aSessOps) Γ (simMirT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {m0E : Expr (aSessOps) Γ PlainT}
 {chBE : Expr (aSessOps) Γ .bool}
 {pq'E : Expr (aSessOps) Γ (B 32)}
 {pnE : Expr (aSessOps) Γ U32}
 {cVE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 (hsC : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) sCE)
 (fun _ sC =>
 SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC ∧ RawSnapsWF sC.2.2.2) 0)
 (hs1 : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) s1E)
 (fun _ s1 => SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) s1) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qBE) (fun _ _ => True) 0)
 (hm0 : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) m0E) (fun _ m0 => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m0) 0)
 (hchB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) chBE) (fun _ _ => True) 0)
 (hpq' : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) pq'E)
 (fun _ pq' => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq') 0)
 (hpn : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) pnE) (fun _ pn => SatE U32 (1, 32) pn) 0)
 (hcV : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) cVE)
 (fun _ c =>
 SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
 (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0) :
    SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (scPostSendAtomicE idA idB sCE s1E qBE m0E chBE pq'E pnE cVE))
      (fun _ out =>
        (sEnc (.bytes 32) out.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.2.2.2)
      (2 ^ 39 + 2 ^ 34) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hncjLt61 : natCap j < 2 ^ 61 := by
    dsimp only [natCap]
    have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)
  have hncjLt62 : natCap j < 2 ^ 62 := lt_trans hncjLt61 (by norm_num)
  have hlcLt63 : listCap q j + 1 < 2 ^ 64 := by
    dsimp only [listCap]
    have hqlt : q + 4 ≤ 2 ^ 31 := by omega
    have hjm : j * (q + 4) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) hqlt
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hjm 8) 1) (by norm_num)
  have hlcStep : listCap q j + 1 ≤ listCap q (j + 1) := by dsimp only [listCap]; rw [Nat.succ_mul]; omega
  have hncStep : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; omega
  have hncMono : natCap j ≤ natCap (j + 1) := (Nat.le_succ _).trans hncStep
  have hlcMono : listCap q j ≤ listCap q (j + 1) := (Nat.le_succ _).trans hlcStep
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  let argsT : Ty (sSig) :=
    .prod (simFullT ℓ Pt) (.prod (simMirT ℓ Pt)
      (.prod .bool (.prod PlainT (.prod .bool (.prod (B 32) (.prod U32 (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))
  dsimp only [scPostSendAtomicE, eLet]
  have hArgs := liftSessReE_pair_sessOK hsC
    (liftSessReE_pair_sessOK hs1 (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hm0
          (liftSessReE_pair_sessOK hchB (liftSessReE_pair_sessOK hpq' (liftSessReE_pair_sessOK hpn hcV))))))
  let P₀ : Env (argsT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      ((SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₀).1 ∧ RawSnapsWF (envHd ρ₀).1.2.2.2) ∧
       SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (envHd ρ₀).2.1 ∧
       True ∧
       SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).2.2.2.1 ∧
       True ∧
       SatE (B 32) pqShp (envHd ρ₀).2.2.2.2.2.1 ∧
       SatE U32 (1, 32) (envHd ρ₀).2.2.2.2.2.2.1 ∧
       (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₀).2.2.2.2.2.2.2 ∧
        (sEnc (.bytes 32) (envHd ρ₀).2.2.2.2.2.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16))
  have hc0 : SOKw A (WD16 (by omega) qc) P₀ (lF8E (by omega) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
      (fun _ c =>
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2.2.2.2.2.2
  have hWire := (toWireAtomicE_poly_sessOK hw64 hw192 hℓ A qc hc0).conseq
    (B' := 2 ^ 32) (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add _).le
  let P₁ : Env (B 32 :: argsT :: Γ) → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧
      (SatE (B 32) (honestBytesShp ℓ) (envHd ρ₁) ∧
       (sEnc (.bytes 32) (envHd ρ₁)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72)
  have hk1 : SOKw A (WD16 (by omega) qc) P₁ (lF8E (by omega) (pGet (scKept (.fst .v1)) (.fst (.snd (.snd .v1)))))
      (fun _ k => SatE (keptT ℓ Pt) (keptShp q j) k) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨⟨sC, _, qB, _⟩, _⟩⟩)
      cases qB
      · exact hp₁.1.2.1.1.2.1.1
      · exact hp₁.1.2.1.1.2.1.2
  have hKept := (keptSendAtomicE_poly_sessOK hw64 hw192 hPt hℓ hq32 hj idA idB
    A qc (f8QuerySuite_toPolyPrim hPt hSuite) hk1).conseq
    (B' := 2 ^ 39 + 2 ^ 30) (fun _ hp => hp) (fun _ _ _ h => h) (Nat.zero_add _).le
  let P₂ : Env (keptT ℓ Pt :: B 32 :: argsT :: Γ) → Prop := fun ρ₂ =>
    P₁ (envTl ρ₂) ∧ SatE (keptT ℓ Pt) (keptShp q (j + 1)) (envHd ρ₂)
  have hBody : SOKw A (WD16 (by
         omega) qc) P₂ (lF8E (by omega) (let ks0 : Expr _ _ (keptT ℓ Pt) := .v0
         let w0 : Expr _ _ (B 32) := .v1
         let sC2 : Expr _ _ (simFullT ℓ Pt) := .fst .v2
         let s12 : Expr _ _ (simMirT ℓ Pt) := .fst (.snd .v2)
         let q2 : Expr _ _ .bool := .fst (.snd (.snd .v2))
         let m2 : Expr _ _ PlainT := .fst (.snd (.snd (.snd .v2)))
         let ch2 : Expr _ _ .bool := .fst (.snd (.snd (.snd (.snd .v2))))
         let pq2 : Expr _ _ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd .v2)))))
         let pn2 : Expr _ _ U32 := .fst (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))
         let c2 : Expr _ _ (fig8CtT (ℓ := ℓ) (Pt := Pt)) := .snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))
         let b2 := scBase sC2
         let posE : Expr _ _ (posTy (S' := sSig)) :=
           .pair q2 (.pair (pGet (mEpoch s12) q2) (.add (pGet (mIdx s12) q2) (.nat 1)))
         let recE : Expr _ _ (simRecT ℓ Pt) := .pair posE (.pair m2 w0)
         let mir'E := mRecordE s12 q2 recE ch2
         let base'E := ssMk mir'E (pSet (ssPq b2) q2 pq2) (pSet (ssPn b2) q2 pn2)
           (ssUnackA b2) (.cons (.pair w0 c2) (ssHonest b2)) (ssChains b2) (ssAmb b2)
           (ssStopped b2)
         let kept'E := pSet (scKept sC2) q2 ks0
         let sent'E : Expr _ _ (.list (sentEntryT ℓ Pt)) :=
           .caseOpt (.fst (pGet (scKept sC2) q2)) (scSent sC2)
             (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent (.fst .v3))
               (.caseOpt (f8VS .v0) (scSent (.fst .v3))
                 (.cons (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4))))))) .v0) (scSent (.fst .v4)))))
         .pair w0 (scMk base'E kept'E sent'E (scSnaps sC2))))
      (fun _ out =>
        (sEnc (.bytes 32) out.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 ∧
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.2.2.2) 0 := by
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) _ rfl]
    refine SessOK.ret A _ (fun ρ₂ hp₂ _ => ?_) (fun ρ₂ hp₂ _ => ?_)
      (fun ρ₂ _ _ => by rw [exprWork_of_exprNoOp _ _ rfl ρ₂])
    · rcases ρ₂ with (_ | ⟨ks0, _ | ⟨w0, _ | ⟨⟨sC, s1, qB, m0, chB, pq', pn, cV⟩, tl⟩⟩⟩)
      have hsC0 := hp₂.1.1.2.1.1
      have hs10 := hp₂.1.1.2.2.1
      have hidxF : Fits w ((if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1) := by
        have hi : (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) ≤ natCap j := by
          cases qB
          · exact hs10.2.2.2.1.1
          · exact hs10.2.2.2.1.2
        exact lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right (lt_of_le_of_lt hi hncjLt62) 1) (by norm_num)) h2pow
      let ρ₂' : Env (keptT ℓ Pt :: B 32 :: argsT :: Γ) :=
        .cons ks0 (.cons w0 (.cons (t := argsT) (sC, (s1, (qB, (m0, (chB, (pq', (pn, cV))))))) tl))
      have hpGetEpF : exprFitsW w (sEnc) (pGet (mEpoch (.fst (.snd (.v2 (O := aSessOps)))))
            (.fst (.snd (.snd .v2)))) ρ₂' := by
        refine exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B ?_) ρ₂'; rfl
      have hpGetIdxF : exprFitsW w (sEnc) (pGet (mIdx (.fst (.snd (.v2 (O := aSessOps)))))
            (.fst (.snd (.snd .v2)))) ρ₂' := by
        refine exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B ?_) ρ₂'; rfl
      have hposF : exprFitsW w (sEnc) (.pair (.fst (.snd (.snd (.v2 (O := aSessOps)))))
            (.pair (pGet (mEpoch (.fst (.snd .v2))) (.fst (.snd (.snd .v2))))
              (.add (pGet (mIdx (.fst (.snd .v2))) (.fst (.snd (.snd .v2)))) (.nat 1)))) ρ₂' := by
        refine ⟨trivial, hpGetEpF, hpGetIdxF, lt_of_lt_of_le (by norm_num) h2pow, ?_⟩
        dsimp only [pGet, mIdx, Expr.eval, Expr.v0, Expr.v2, Env.get, env_get_zero, env_get_succ, ρ₂']
        exact hidxF
      have hmirF : exprFitsW w (sEnc) (mRecordE (.fst (.snd (.v2 (O := aSessOps)))) (.fst (.snd (.snd .v2)))
            (.pair (.pair (.fst (.snd (.snd .v2)))
              (.pair (pGet (mEpoch (.fst (.snd .v2))) (.fst (.snd (.snd .v2))))
                (.add (pGet (mIdx (.fst (.snd .v2))) (.fst (.snd (.snd .v2)))) (.nat 1))))
              (.pair (.fst (.snd (.snd (.snd .v2)))) .v1))
            (.fst (.snd (.snd (.snd (.snd .v2)))))) ρ₂' := by
        let recVal := ((qB, (if qB then s1.2.2.1.2 else s1.2.2.1.1,
            (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1)), (m0, w0))
        let ρRec := Env.cons (t := .prod (simMirT ℓ Pt) (.prod .bool (.prod (simRecT ℓ Pt) .bool)))
          (s1, (qB, (recVal, chB))) ρ₂'
        have hpSetIdxF : exprFitsW w (sEnc) (pSet (mIdx (.fst (.v0 (O := aSessOps))))
              (.fst (.snd .v0)) (posIdx (srecPos (.fst (.snd (.snd .v0)))))) ρRec := by
          refine exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B ?_) ρRec; rfl
        have htrLenF : Fits w (s1.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right hs10.2.2.2.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
        have hchLenF : Fits w (s1.2.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right hs10.2.2.2.2.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
        have hcpLenF : Fits w (s1.2.2.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt (Nat.add_le_add_right hs10.2.2.2.2.2.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
        have hsafeF : exprFitsW w (sEnc) (mSafeChE (.fst (.v0 (O := aSessOps))) (.fst (.snd .v0))) ρRec :=
          mSafeChE_fits_poly hw64 (.fst .v0) (.fst (.snd .v0)) ρRec trivial trivial fun v hv => by
            have ht : SatE (.opt .nat) (natCap j + 1) s1.2.2.2.2.1 := hs10.2.2.2.2.1
            dsimp only [Expr.eval, Expr.v0, Env.get, env_get_zero, ρRec] at hv
            rw [hv] at ht
            exact lt_of_le_of_lt ht (lt_trans (Nat.add_lt_add_right hncjLt61 1) (by norm_num))
        have hiteRecP : ∀ (b : Bool) (P1 P2 : Prop), P1 → P2 → (if b then P1 else P2) :=
          fun b _ _ ha hb => by cases b; exact hb; exact ha
        exact ⟨⟨trivial, trivial, ⟨hposF, trivial, trivial⟩, trivial⟩,
          trivial, trivial, trivial, hpSetIdxF, trivial,
          ⟨trivial, trivial, htrLenF⟩,
          ⟨trivial, hiteRecP _ _ _ ⟨trivial, trivial, hchLenF⟩ trivial⟩,
          ⟨hsafeF, hiteRecP _ _ _ trivial ⟨trivial, trivial, hcpLenF⟩⟩,
          trivial, trivial, trivial⟩
      have hhonLenF : Fits w (sC.1.2.2.2.2.1.length + 1) :=
        lt_of_le_of_lt (Nat.add_le_add_right hsC0.1.2.2.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
      have hsentLenF : Fits w (sC.2.2.1.length + 1) :=
        lt_of_le_of_lt (Nat.add_le_add_right hsC0.2.2.1.1 1) (lt_of_lt_of_le hlcLt63 h2pow)
      have hpSetPqF : exprFitsW w (sEnc) (pSet (ssPq (scBase (.fst (.v2 (O := aSessOps)))))
            (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))) ρ₂' := by
        refine exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B ?_) ρ₂'; rfl
      have hpSetPnF : exprFitsW w (sEnc) (pSet (ssPn (scBase (.fst (.v2 (O := aSessOps)))))
            (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) ρ₂' := by
        refine exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B ?_) ρ₂'; rfl
      have hpSetKeptF : exprFitsW w (sEnc) (pSet (scKept (.fst (.v2 (O := aSessOps))))
            (.fst (.snd (.snd .v2))) .v0) ρ₂' := by
        refine exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B ?_) ρ₂'; rfl
      have hpGetKeptFstF : exprFitsW w (sEnc) (.fst (pGet (scKept (.fst (.v2 (O := aSessOps))))
            (.fst (.snd (.snd .v2))))) ρ₂' := by
        refine exprFitsW_of_noOpArithCons (sEnc) h10 _ (exprNoOpArithCons_of_B ?_) ρ₂'; rfl
      have hsentF : exprFitsW w (sEnc) (.caseOpt (.fst (pGet (scKept (.fst (.v2 (O := aSessOps))))
              (.fst (.snd (.snd .v2)))))
            (scSent (.fst .v2))
            (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent (.fst .v3)) (.caseOpt (f8VS .v0)
                (scSent (.fst .v3))
                (.cons (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4))))))) .v0)
                  (scSent (.fst .v4)))))) ρ₂' := by
        refine ⟨hpGetKeptFstF, ?_⟩
        have hstOpt : (Expr.fst (pGet (scKept (.fst (.v2 (O := aSessOps)))) (.fst (.snd (.snd .v2))))).eval ρ₂' =
            (if qB then sC.2.1.2.1 else sC.2.1.1.1) := by
          cases qB <;> rfl
        rw [hstOpt]
        cases hstQ : (if qB then sC.2.1.2.1 else sC.2.1.1.1) with
        | none => exact trivial
        | some stQ =>
            have hstQSat : SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 stQ := by
              cases qB
              · have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (keptShp q j).1
                    sC.2.1.1.1 := hsC0.2.1.1.1
                simp only [Bool.false_eq_true, ↓reduceIte] at hstQ
                rw [hstQ] at hs; exact hs
              · have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))) (keptShp q j).1
                    sC.2.1.2.1 := hsC0.2.1.2.1
                simp only [↓reduceIte] at hstQ
                rw [hstQ] at hs; exact hs
            have htcLeJ : stQ.2.2.2.2.2.2 ≤ natCap j := hstQSat.2.2.2.2.2.2
            have htcF : Fits w (stQ.2.2.2.2.2.2 + 1) :=
              lt_of_lt_of_le (lt_trans (Nat.add_lt_add_right
                (lt_of_le_of_lt htcLeJ hncjLt62) 1) (by norm_num)) h2pow
            have hiteSentP : ∀ (b : Bool) (P1 P2 : Prop), P1 → P2 → (if b then P1 else P2) :=
              fun b _ _ ha hb => by cases b; exact hb; exact ha
            have hsendsF : exprFitsW w (sEnc) (sendsInE (f8Id (.v0 (O := aSessOps))) (.add (f8Tcur .v0) (.nat 1)))
                (.cons stQ ρ₂') := by
              dsimp only [sendsInE, exprFitsW]
              exact ⟨⟨trivial, trivial, lt_of_lt_of_le (by norm_num) h2pow, htcF⟩, trivial, hiteSentP _ _ _
                  ⟨⟨lt_of_lt_of_le (by norm_num) h2pow, trivial⟩, lt_of_lt_of_le (by norm_num) h2pow⟩
                  ⟨⟨lt_of_lt_of_le (by norm_num) h2pow, trivial⟩, lt_of_lt_of_le (by norm_num) h2pow⟩⟩
            refine ⟨hsendsF, hiteSentP _ _ _ trivial ⟨trivial, ?_⟩⟩
            cases hvs : stQ.2.2.1 with
              | none =>
                  dsimp only [f8VS, Expr.eval, Expr.v0, Env.get, env_get_zero]; rw [hvs]; exact trivial
              | some _ =>
                  dsimp only [f8VS, Expr.eval, Expr.v0, Env.get, env_get_zero]; rw [hvs]
                  exact ⟨⟨trivial, trivial⟩, trivial, hsentLenF⟩
      exact ⟨trivial, ⟨hmirF, hpSetPqF, hpSetPnF, trivial, ⟨⟨trivial, trivial⟩, trivial, hhonLenF⟩,
         trivial, trivial, trivial⟩,
        hpSetKeptF, hsentF, trivial⟩
    · rcases ρ₂ with (_ | ⟨ks0, _ | ⟨w0, _ | ⟨⟨sC, s1, qB, m0, chB, pq', pn, cV⟩, tl⟩⟩⟩)
      have hsCUp := sat_mono (sEnc) (simFullT ℓ Pt) (simFullShp ℓ q j) (simFullShp ℓ q (j + 1)) sC
        (f8ReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).1
        hp₂.1.1.2.1.1
      have hs10 : SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) s1 := hp₂.1.1.2.2.1
      have hw0Sat : SatE (B 32) (honestBytesShp ℓ) w0 := hp₂.1.2.1
      have hw0Enc : (sEnc (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 := hp₂.1.2.2
      have hpqSat : SatE (B 32) pqShp pq' := hp₂.1.1.2.2.2.2.2.2.1
      have hpnSat : SatE U32 (1, 32) pn := hp₂.1.1.2.2.2.2.2.2.2.1
      have hcVSat : SatE (fig8CtT (ℓ := ℓ) (Pt := Pt))
          (honestFig8CtShp ℓ (natCap (j + 1))) cV := hp₂.1.1.2.2.2.2.2.2.2.2.1
      have hks0Sat : SatE (keptT ℓ Pt) (keptShp q (j + 1)) ks0 := hp₂.2
      refine ⟨hw0Enc, ?_, hp₂.1.1.2.1.2⟩
      have hposSat : SatE (posTy : Ty (sSig)) ((), (natCap (j + 1), natCap (j + 1)))
          (qB, (if qB then s1.2.2.1.2 else s1.2.2.1.1,
            (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1)) := by
        refine ⟨trivial, ?_, ?_⟩
        · cases qB
          · exact hs10.2.2.1.1.trans hncStep
          · exact hs10.2.2.1.2.trans hncStep
        · cases qB
          · exact (Nat.add_le_add_right hs10.2.2.2.1.1 1).trans hncStep
          · exact (Nat.add_le_add_right hs10.2.2.2.1.2 1).trans hncStep
      have hrecSat : SatE (simRecT ℓ Pt)
          (((), (natCap (j + 1), natCap (j + 1))), ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ))
          ((qB, (if qB then s1.2.2.1.2 else s1.2.2.1.1, (if qB then s1.2.2.2.1.2 else s1.2.2.2.1.1) + 1)),
           (m0, w0)) :=
        ⟨hposSat, hp₂.1.1.2.2.2.2.1, hw0Sat⟩
      have hposMono : ∀ p, SatE (posTy : Ty (sSig)) ((), (natCap j, natCap j)) p →
          SatE (posTy : Ty (sSig)) ((), (natCap (j + 1), natCap (j + 1))) p :=
        fun p hp => ⟨trivial, hp.2.1.trans hncMono, hp.2.2.trans hncMono⟩
      let ρ₂v := Env.cons ks0 (.cons w0 (.cons (t := argsT) (sC, (s1, (qB, (m0, (chB, (pq', (pn, cV))))))) tl))
      have hmir'Sat : SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) ((mRecordE (.fst (.snd (.v2 (O := aSessOps))))
            (.fst (.snd (.snd .v2)))
            (.pair (.pair (.fst (.snd (.snd .v2)))
              (.pair (pGet (mEpoch (.fst (.snd .v2))) (.fst (.snd (.snd .v2))))
                (.add (pGet (mIdx (.fst (.snd .v2))) (.fst (.snd (.snd .v2)))) (.nat 1))))
              (.pair (.fst (.snd (.snd (.snd .v2)))) .v1))
            (.fst (.snd (.snd (.snd (.snd .v2)))))).eval ρ₂v) := by
        dsimp only [ρ₂v, mRecordE, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
          mMaxAcc, mLeaks, mCorrs, pSet, pGet, posIdx, srecPos, eLet, Expr.eval,
          Expr.v0, Expr.v1, Expr.v2, Env.get, env_get_zero, env_get_succ]
        refine ⟨trivial, trivial, ⟨hs10.2.2.1.1.trans hncStep, hs10.2.2.1.2.trans hncStep⟩, ?_,
          by cases htl : s1.2.2.2.2.1 with
             | none => exact trivial
             | some v =>
                 have hv := hs10.2.2.2.2.1; rw [htl] at hv; exact hv.trans hncStep,
          ⟨(Nat.add_le_add_right hs10.2.2.2.2.2.1.1 1).trans hlcStep, fun r hr => by
             rcases List.mem_cons.mp hr with rfl | hm
             · exact hrecSat
             · have hrm := hs10.2.2.2.2.2.1.2 r hm
               exact ⟨hposMono r.1 hrm.1, hrm.2⟩⟩,
          ?_, ?_,
          ⟨fun i => (hs10.2.2.2.2.2.2.2.2.1.1 i).trans hncMono,
           fun i => (hs10.2.2.2.2.2.2.2.2.1.2 i).trans hncMono⟩,
          ⟨hs10.2.2.2.2.2.2.2.2.2.1.1.trans hlcStep, fun l hl => (hs10.2.2.2.2.2.2.2.2.2.1.2 l hl).trans hncStep⟩,
          ⟨hs10.2.2.2.2.2.2.2.2.2.2.1.trans hlcMono,
           fun ce hce => ⟨trivial, (hs10.2.2.2.2.2.2.2.2.2.2.2 ce hce).2.trans hncMono⟩⟩⟩
        · cases qB
          · exact ⟨(Nat.add_le_add_right hs10.2.2.2.1.1 1).trans hncStep, hs10.2.2.2.1.2.trans hncMono⟩
          · exact ⟨hs10.2.2.2.1.1.trans hncMono, (Nat.add_le_add_right hs10.2.2.2.1.2 1).trans hncStep⟩
        · cases chB
          · exact ⟨hs10.2.2.2.2.2.2.1.1.trans hlcMono, fun p hp => hposMono p (hs10.2.2.2.2.2.2.1.2 p hp)⟩
          · exact ⟨(Nat.add_le_add_right hs10.2.2.2.2.2.2.1.1 1).trans hlcStep, fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hm
              · exact hposSat
              · exact hposMono p (hs10.2.2.2.2.2.2.1.2 p hm)⟩
        · have hiteComp : ∀ (b : Bool) (xs ys : List (Ty.denote (posTy (S' := sSig)))),
              SatE (.list posTy) (listCap q (j + 1), ((), (natCap (j + 1), natCap (j + 1)))) xs →
              SatE (.list posTy) (listCap q (j + 1), ((), (natCap (j + 1), natCap (j + 1)))) ys →
              SatE (.list posTy) (listCap q (j + 1), ((), (natCap (j + 1), natCap (j + 1))))
                (if b then xs else ys) := fun b _ _ hx hy => by
            cases b; exact hy; exact hx
          exact hiteComp _ _ _
            ⟨hs10.2.2.2.2.2.2.2.1.1.trans hlcMono, fun p hp => hposMono p (hs10.2.2.2.2.2.2.2.1.2 p hp)⟩
            ⟨(Nat.add_le_add_right hs10.2.2.2.2.2.2.2.1.1 1).trans hlcStep, fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hm
              · exact hposSat
              · exact hposMono p (hs10.2.2.2.2.2.2.2.1.2 p hm)⟩
      have hHon'Sat : SatE (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))
          (listCap q (j + 1), (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap (j + 1))))
          ((w0, cV) :: sC.1.2.2.2.2.1) := by
        refine ⟨(Nat.add_le_add_right hp₂.1.1.2.1.1.1.2.2.2.2.1.1 1).trans hlcStep, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨hw0Sat, hcVSat⟩
        · exact hsCUp.1.2.2.2.2.1.2 e hm
      have hPSetSat : ∀ {τ : Ty (sSig)} (sh : Shp τ) (m : τ.denote × τ.denote) (b : Bool) (v : τ.denote),
          SatE (.prod τ τ) (sh, sh) m →
          SatE τ sh v →
          SatE (.prod τ τ) (sh, sh) (if b then (m.1, v) else (v, m.2)) :=
        fun _ _ b _ hm hv => by cases b; exact ⟨hv, hm.2⟩; exact ⟨hm.1, hv⟩
      dsimp only [scMk, ssMk, scBase, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb,
        ssStopped, scKept, scSnaps, pSet, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
        Env.get, env_get_zero, env_get_succ]
      refine ⟨⟨hmir'Sat, hPSetSat pqShp sC.1.2.1 qB pq' hsCUp.1.2.1 hpqSat,
        hPSetSat (1, 32) sC.1.2.2.1 qB pn hsCUp.1.2.2.1 hpnSat,
        trivial, hHon'Sat,
        hsCUp.1.2.2.2.2.2.1, hsCUp.1.2.2.2.2.2.2.1, trivial⟩,
        hPSetSat (keptShp q (j + 1)) sC.2.1 qB ks0 hsCUp.2.1 hks0Sat,
        ?_, hsCUp.2.2.2⟩
      have hsentCons : ∀ (vs0 : fsSendStT.denote), SatE fsSendStT ((1, 256), natCap (j + 1)) vs0 →
          SatE (.list (sentEntryT ℓ Pt)) (simFullShp ℓ q (j + 1)).2.2.1
            ((cV, vs0) :: sC.2.2.1) := fun vs0 hvsSat => by
        refine ⟨(Nat.add_le_add_right hp₂.1.1.2.1.1.2.2.1.1 1).trans hlcStep, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hm
        · exact ⟨hcVSat, hvsSat⟩
        · exact hsCUp.2.2.1.2 e hm
      have hsentMain : ∀ (shS : Shp (.list (sentEntryT ℓ Pt))), SatE (.list (sentEntryT ℓ Pt)) shS sC.2.2.1 →
          (∀ vs0, SatE fsSendStT ((1, 256), natCap (j + 1)) vs0 →
            SatE (.list (sentEntryT ℓ Pt)) shS ((cV, vs0) :: sC.2.2.1)) →
          SatE (.list (sentEntryT ℓ Pt)) shS
            ((Expr.caseOpt (.fst (pGet (scKept (.fst (.v2 (O := aSessOps)))) (.fst (.snd (.snd .v2)))))
              (scSent (.fst .v2))
              (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent (.fst .v3)) (.caseOpt (f8VS .v0)
                  (scSent (.fst .v3))
                  (.cons (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4))))))) .v0)
                    (scSent (.fst .v4)))))).eval ρ₂v) :=
        fun shS hBase hCons => by
          have hiteS : ∀ (b : Bool) (xs ys : (Ty.list (sentEntryT ℓ Pt)).denote),
              SatE (.list (sentEntryT ℓ Pt)) shS xs →
              SatE (.list (sentEntryT ℓ Pt)) shS ys →
              SatE (.list (sentEntryT ℓ Pt)) shS (if b then xs else ys) :=
            fun b _ _ hx hy => by cases b; exact hy; exact hx
          dsimp only [ρ₂v, pGet, scKept, scSent, f8VS, Expr.eval, Expr.v0, Expr.v2, Expr.v3,
            Expr.v4, Env.get, env_get_zero, env_get_succ]
          cases qB
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hstQ : sC.2.1.1.1 with
            | none => exact hBase
            | some stQ =>
                refine hiteS _ _ _ hBase ?_
                cases hvs : stQ.2.2.1 with
                | none => exact hBase
                | some vs0 =>
                    have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt)))
                        (keptShp q (j + 1)).1 sC.2.1.1.1 := hsCUp.2.1.1.1
                    rw [hstQ] at hs
                    have hvsSat : SatE fsSendStT ((1, 256), natCap (j + 1)) vs0 := by
                      have h1 := hs.2.2.1; rw [hvs] at h1; exact h1
                    exact hCons vs0 hvsSat
          · simp only [↓reduceIte]
            cases hstQ : sC.2.1.2.1 with
            | none => exact hBase
            | some stQ =>
                refine hiteS _ _ _ hBase ?_
                cases hvs : stQ.2.2.1 with
                | none => exact hBase
                | some vs0 =>
                    have hs : SatE (.opt (fig8StT (ℓ := ℓ) (Pt := Pt)))
                        (keptShp q (j + 1)).1 sC.2.1.2.1 := hsCUp.2.1.2.1
                    rw [hstQ] at hs
                    have hvsSat : SatE fsSendStT ((1, 256), natCap (j + 1)) vs0 := by
                      have h1 := hs.2.2.1; rw [hvs] at h1; exact h1
                    exact hCons vs0 hvsSat
      exact hsentMain (simFullShp ℓ q (j + 1)).2.2.1 hsCUp.2.2.1 hsentCons
  let PostSc : (Ty.prod (B 32) (simFullT ℓ Pt)).denote → Prop := fun out =>
    (sEnc (.bytes 32) out.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 ∧
    SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) out.2 ∧
    RawSnapsWF out.2.2.2.2
  exact sessOK_monoB (B := 0 + (2 ^ 32 + ((2 ^ 39 + 2 ^ 30) + 0))) (by norm_num)
    (liftSessReE_letE_sessOK (Qb := fun _ out => PostSc out) hArgs
      (liftSessReE_letE_sessOK (Qb := fun _ out => PostSc out) hWire
        (liftSessReE_letE_sessOK (Qb := fun _ out => PostSc out) hKept hBody)))

/-! ### §3.3 `MkPubF8SessOK`, `mEpMgmtE`, `simSendQueryC`, `simFig8HaltedStepSendC`, & Send+Corrupt Dispatch -/

/-- Interface contract for `OuterDFSimCryptoSOK.mkPubAtomicC_sessOK` on `fig8SmIface ℓ Pt`,
discharged in 1 line by `(mkPubAtomicC_sessOK hw64 hw192 hPt hℓ idA idB A qc hCrypto …).conseq`. -/

@[expose] def MkPubF8SessOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) (w : ℕ) (hw0 : 0 < w) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) : Prop :=
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (sBaseE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simBaseT ℓ Pt))
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (rqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV512)
    (pnE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ U32),
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 sBaseE)
      (fun _ sb => sb.2.1.1.length ≤ 3000000 ∧ sb.2.1.2.length ≤ 3000000) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 qBE)
      (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 rqE)
      (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 pnE)
      (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (mkPubAtomicC (fig8SmIface ℓ Pt) idA idB sBaseE qBE rqE pnE))
      (fun _ y => ∀ out, y = some out → Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (2 ^ 40)



end AutoVars

section AutoVars

variable {ℓ : ℕ} {w : ℕ}

local notation "WD16" => spqrSiteD1600 (w := w)

theorem simSendQueryC_f8_sessOK {nc : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnc : fig8CapNat ≤ nc)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 (capTag : SMTag → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
 {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
 {pubVE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (lpubT (ℓ := ℓ) (Pt := Pt))}
 {m0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PlainT}
 {chalE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt PlainT)}
 {rcOptE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt BV256)}
 (hqB : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) qBE)
 (fun _ _ => True) 0)
 (hpub : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) pubVE)
 (fun _ pub =>
 Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) pub) 0)
 (hm0 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) m0E)
 (fun _ m0 => Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) m0) 0)
 (hchal : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) chalE)
 (fun _ ch => Sat (aEnc ℓ Pt) (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) ch) 0)
 (hrc : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) rcOptE)
 (fun _ rc => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) rc) 0) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (simSendQueryC qBE pubVE m0E chalE rcOptE))
      (fun _ y => ∀ c, y = some c → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) c ∧
        (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
      (8192 * ℓ + 2 ^ 33) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hHonCap : 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 9 * L_honest ℓ + 1 := by
    dsimp only [L_honest]
    have h1 : 48 * ℓ ≤ 9 * (6 * ℓ) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right ℓ (by decide)
    have h2 : 2 ^ 25 + 2 ^ 16 ≤ 9 * 2 ^ 22 + 1 := by norm_num
    calc 48 * ℓ + 2 ^ 25 + 2 ^ 16 = 48 * ℓ + (2 ^ 25 + 2 ^ 16) := by ring
      _ ≤ 9 * (6 * ℓ) + (9 * 2 ^ 22 + 1) := Nat.add_le_add h1 h2
      _ = 9 * (6 * ℓ + 2 ^ 22) + 1 := by rw [Nat.left_distrib, Nat.add_assoc]
  have hAnsTr : ∀ (y : ((fig8SmIface ℓ Pt).cod .tr).denote), Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .tr)
        (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr .tr))) y →
      ∀ c, y = some c → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) c ∧
        (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    rintro y hy c rfl
    dsimp only [f8AnsShp, primAnsShp, fig8SmIface] at hy
    have hcEnc : (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 :=
      hy.2.2.1.1.2.trans hCapSend.1
    exact ⟨⟨⟨hy.1.1.trans hnc, hy.1.2⟩, hy.2.1.trans hnc, ⟨sat_honestBytesShp_of_enc_le
        (sb := (capTag .tr / 9 + 1)) (se := 48 * ℓ + 2 ^ 25 + 2 ^ 16)
        ⟨hy.2.2.1.1.1, hcEnc⟩ hHonCap, hy.2.2.1.2⟩, hy.2.2.2⟩, hcEnc⟩
  have hAnsCh : ∀ (y : ((fig8SmIface ℓ Pt).cod .ch).denote), Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .ch)
        (f8AnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr .ch))) y →
      ∀ c, y = some c → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) c ∧
        (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    rintro y hy c rfl
    dsimp only [f8AnsShp, primAnsShp, fig8SmIface] at hy
    have hcEnc : (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 :=
      hy.2.2.1.1.2.trans hCapSend.2
    exact ⟨⟨⟨hy.1.1.trans hnc, hy.1.2⟩, hy.2.1.trans hnc, ⟨sat_honestBytesShp_of_enc_le
        (sb := (capTag .ch / 9 + 1)) (se := 48 * ℓ + 2 ^ 25 + 2 ^ 16)
        ⟨hy.2.2.1.1.1, hcEnc⟩ hHonCap, hy.2.2.1.2⟩, hy.2.2.2⟩, hcEnc⟩
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  let tupT : Ty (atomicSig ℓ Pt) := .prod (.opt PlainT) (.prod .bool (.prod lpubT (.prod PlainT (.opt BV256))))
  dsimp only [simSendQueryC]
  rw [liftSessReC_bind]
  have hTup := liftSessReE_pair_sessOK hchal
    (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hpub (liftSessReE_pair_sessOK hm0 hrc)))
  let P₀ : Env (tupT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧
      (Sat (aEnc ℓ Pt) (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).1 ∧ True ∧
       Sat (aEnc ℓ Pt) lpubT lpubShp (envHd ρ₀).2.2.1 ∧
       Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).2.2.2.1 ∧
       Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (envHd ρ₀).2.2.2.2)
  have hChal0 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₀
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.fst .v0))
      (fun _ y => ∀ m1, y = some m1 → Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) m1) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₀ hp₀ _ m1 hm1 => by
      rcases ρ₀ with (_ | ⟨⟨ch, _⟩, _⟩)
      have hs := hp₀.2.1
      dsimp only [Expr.eval, Expr.v0, Env.get, env_get_zero] at hm1
      rw [hm1] at hs; exact hs
  let shTr : Shp ((fig8SmIface ℓ Pt).dom .tr) := ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)))
  have hTrArg : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₀
      (.ret (let r := Expr.snd (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
             .pair (.fst r) (.pair (.pair (.fst (.snd r)) (.fst (.snd (.snd r)))) (.snd (.snd (.snd r))))))
      (fun _ ve => Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).dom .tr) shTr ve) 0 := by
    have hp := sessOK_poly_pure (A := A) (qc := qc) (P := P₀) (B := 0) hw64 h10
      (e := let r := Expr.snd (.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
            .pair (.fst r) (.pair (.pair (.fst (.snd r)) (.fst (.snd (.snd r)))) (.snd (.snd (.snd r)))))
      (Q := fun _ ve => Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).dom .tr) shTr ve)
      ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
      (fun ρ₀ hp₀ _ => by
        rcases ρ₀ with (_ | ⟨⟨_, _, pub, m0, rc⟩, _⟩)
        exact ⟨trivial, ⟨hp₀.2.2.2.1, hp₀.2.2.2.2.1⟩, hp₀.2.2.2.2.2⟩)
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) _ rfl] at hp
    exact hp
  have hTrQ := (liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .tr shTr rfl hTrArg).conseq
    (Q' := fun _ y => ∀ c, y = some c → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) c ∧
      (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (B' := 8192 * ℓ + 2 ^ 33)
    (fun _ hp => hp) (fun _ y _ hy => hAnsTr y hy) (by
      have hwgt : f8TightChalWeight w capTag .tr = 68 * capTag .tr + w + 6000 := rfl
      have htb : tyDomBits ((fig8SmIface ℓ Pt).dom .tr) shTr =
          1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256)) := rfl
      rw [hwgt, htb]
      have hcap68 := Nat.mul_le_mul_left 68 hCapSend.1
      calc 0 + 97 * (24 + (1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256)))) +
            (68 * capTag .tr + w + 6000)
          ≤ 97 * (2013 + 8 * ℓ) + (68 * (48 * ℓ + 2 ^ 25 + 2 ^ 16) + 192 + 6000) :=
            Nat.add_le_add (by rw [Nat.zero_add]; exact le_of_eq (by ring))
              (Nat.add_le_add_right (Nat.add_le_add hcap68 hw192) 6000)
        _ = 4040 * ℓ + (97 * 2013 + (68 * (2 ^ 25 + 2 ^ 16) + 192 + 6000)) := by ring
        _ ≤ 8192 * ℓ + 2 ^ 33 :=
            Nat.add_le_add (Nat.mul_le_mul_right ℓ (by norm_num)) (by norm_num))
  let P₁ : Env (PlainT :: tupT :: Γ) → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧ Sat (aEnc ℓ Pt) PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₁)
  let shCh : Shp ((fig8SmIface ℓ Pt).dom .ch) :=
    ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))))
  have hChArg : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₁
      (.ret (let r := Expr.snd (.v1 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
             .pair (.fst r)
               (.pair (.pair (.fst (.snd r)) (.fst (.snd (.snd r))))
                 (.pair (.pair (.fst (.snd r)) .v0) (.snd (.snd (.snd r)))))))
      (fun _ ve => Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).dom .ch) shCh ve) 0 := by
    have hp := sessOK_poly_pure (A := A) (qc := qc) (P := P₁) (B := 0) hw64 h10
      (e := let r := Expr.snd (.v1 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
            .pair (.fst r)
              (.pair (.pair (.fst (.snd r)) (.fst (.snd (.snd r))))
                (.pair (.pair (.fst (.snd r)) .v0) (.snd (.snd (.snd r))))))
      (Q := fun _ ve => Sat (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).dom .ch) shCh ve)
      ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨m1, _ | ⟨⟨_, _, pub, m0, rc⟩, _⟩⟩)
        exact ⟨trivial, ⟨hp₁.1.2.2.2.1, hp₁.1.2.2.2.2.1⟩, ⟨hp₁.1.2.2.2.1, hp₁.2⟩, hp₁.1.2.2.2.2.2⟩)
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) _ rfl] at hp
    exact hp
  have hChQ := (liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .ch shCh rfl hChArg).conseq
    (Q' := fun _ y => ∀ c, y = some c → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) c ∧
      (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (B' := 8192 * ℓ + 2 ^ 33)
    (fun _ hp => hp) (fun _ y _ hy => hAnsCh y hy) (by
      have hwgt : f8TightChalWeight w capTag .ch = 68 * capTag .ch + w + 6000 := rfl
      have htb : tyDomBits ((fig8SmIface ℓ Pt).dom .ch) shCh = 1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) +
            (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256))) := rfl
      rw [hwgt, htb]
      have hcap68 := Nat.mul_le_mul_left 68 hCapSend.2
      calc 0 + 97 * (24 + (1 + (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) +
              (((32 + (865 + (256 + (1 + 577)))) + 8 * ℓ) + (1 + 256))))) +
            (68 * capTag .ch + w + 6000)
          ≤ 97 * (3744 + 16 * ℓ) + (68 * (48 * ℓ + 2 ^ 25 + 2 ^ 16) + 192 + 6000) :=
            Nat.add_le_add (by rw [Nat.zero_add]; exact le_of_eq (by ring))
              (Nat.add_le_add_right (Nat.add_le_add hcap68 hw192) 6000)
        _ = 4816 * ℓ + (97 * 3744 + (68 * (2 ^ 25 + 2 ^ 16) + 192 + 6000)) := by ring
        _ ≤ 8192 * ℓ + 2 ^ 33 :=
            Nat.add_le_add (Nat.mul_le_mul_right ℓ (by norm_num)) (by norm_num))
  exact sessOK_monoB (by rw [Nat.zero_add, Nat.zero_add])
    (SessOK.bind hTup (liftSessReC_caseOpt_sessOK hChal0 hTrQ hChQ))

/-- **`SessOK` certificate for `simFig8HaltedSendHookC`** (`≤ 8192 * ℓ + 2 ^ 41 + 2 ^ 40`). -/
theorem simFig8HaltedSendHookC_sessOK {qep q k : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
 (hqep : Fits w qep)
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 (idA idB : IdentityKey) (capTag : SMTag → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w (by omega) A qc)
 {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
 {stE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simHaltedT ℓ Pt)}
 {qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
 {m0E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PlainT}
 {chalE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt PlainT)}
 {rE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt BV512)}
 (hst : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) stE)
 (fun _ st => F8Reach ℓ q k st) 0)
 (hqB : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) qBE)
 (fun _ _ => True) 0)
 (hm0 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) m0E)
 (fun _ _ => True) 0)
 (hchal : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) chalE)
 (fun _ _ => True) 0)
 (hr : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
 (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) rE)
 (fun _ _ => True) 0) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (simFig8HaltedSendHookC idA idB qep q stE qBE m0E chalE rE))
      (fun _ out =>
        (∀ w0, out.1 = some w0 → (aEnc ℓ Pt (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72) ∧
        F8Reach ℓ q (k - 1) out.2)
      (8192 * ℓ + 2 ^ 41 + 2 ^ 40) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  let j := q - k
  have hj : j < q := by dsimp only [j]; omega
  have hjEq : q - (k - 1) = j + 1 := by dsimp only [j]; omega
  have hncjLt61 : natCap j < 2 ^ 61 := by
    dsimp only [natCap]
    have hjm : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hjm _) (by norm_num)
  have hncjLt62 : natCap j < 2 ^ 62 := lt_trans hncjLt61 (by norm_num)
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
    dsimp only [outerPrimCap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _
  have hReachNoop : ∀ st : (simHaltedT ℓ Pt).denote, F8Reach ℓ q k st → F8Reach ℓ q (k - 1) st :=
    fun st hR =>
      ⟨by rw [hjEq]
          exact sat_mono (aEnc ℓ Pt) _ (f8ReachShp ℓ q j) (f8ReachShp ℓ q (j + 1)) st
            (f8ReachShp_mono (Nat.le_succ j)) hR.1,
       hR.2⟩
  have hReachCand : ∀ (sC : (simFullT ℓ Pt).denote) (tr' : (kemTrackT ℓ Pt).denote),
      Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) sC → RawSnapsWF sC.2.2.2 →
      Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr' →
      F8Reach ℓ q (k - 1) (sC, tr') := fun sC tr' hsC hwf htr' =>
    ⟨by rw [hjEq]
        exact ⟨sat_mono (aEnc ℓ Pt) _ _ _ sC
          (f8ReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).1 hsC, htr'⟩,
     hwf⟩
  let PostOut : (Option Bytes × (simHaltedT ℓ Pt).denote) → Prop := fun out =>
    (∀ w0, out.1 = some w0 → (aEnc ℓ Pt (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72) ∧
    F8Reach ℓ q (k - 1) out.2
  dsimp only [simFig8HaltedSendHookC]
  rw [liftSessReC_bind]
  have hInp0 := (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB
      (liftSessReE_pair_sessOK hm0 (liftSessReE_pair_sessOK hchal hr)))).conseq
    (Q' := fun _ (inp : (haltedSendInpT ℓ Pt).denote) => F8Reach ℓ q k inp.1)
    (B' := 0) (fun _ hp => hp) (fun _ _ _ h => h.1) le_rfl
  let P₀ : Env (haltedSendInpT ℓ Pt :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧ F8Reach ℓ q k (envHd ρ₀).1
  have hGuard0 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₀
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (orE (orE (ssStopped (scBase (.fst (.fst .v0)))) (mWin (ssMir (scBase (.fst (.fst .v0))))))
          (.not (mNoBobEpoch0E (ssMir (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))))))
      (fun _ _ => True) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial
  have hRetSt0 : ∀ (B0 : ℕ), SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₀
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (.pair (.none : Expr _ _ (.opt (B 32))) (.fst .v0)))
        (fun _ out => PostOut out) B0 := fun B0 =>
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial⟩ fun ρ₀ hp₀ _ => by
      rcases ρ₀ with (_ | ⟨inp, _⟩)
      exact ⟨(fun _ h => nomatch h), hReachNoop inp.1 hp₀.2⟩
  have hEpMgmt := mEpMgmtE_poly_sessOK hw64 hq32 hj hqep A qc (P := P₀) (ssMir (scBase (.fst (.fst .v0))))
    (.fst (.snd .v0)) (isSomeE (.snd (.snd (.snd (.snd .v0)))))
    rfl rfl rfl
    fun ρ₀ hp₀ => by
      rcases ρ₀ with (_ | ⟨inp, _⟩)
      exact hp₀.2.1.1.1.1
  let P₁ : Env (simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) → Prop := fun ρ₁ =>
    P₀ (envTl ρ₁) ∧ Sat (aEnc ℓ Pt) (simMirT ℓ Pt) (simMirMidShp ℓ q j) (envHd ρ₁)
  have hUnsafeCh : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₁
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (.and (isSomeE (.fst (.snd (.snd (.snd .v1))))) (.not (mSafeChE .v0 (.fst (.snd .v1))))))
      (fun _ _ => True) 0 := by
    let uChE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) .bool :=
      .and (isSomeE (.fst (.snd (.snd (.snd .v1))))) (.not (mSafeChE .v0 (.fst (.snd .v1))))
    have hno : exprNoOp uChE = true := rfl
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) uChE
      (qFree_of_exprNoOp _ _ hno)]
    exact SessOK.ret A _
      (fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨s1, _ | ⟨inp, tl⟩⟩)
        exact ⟨⟨trivial, by
            dsimp only [Expr.eval, Expr.v1, Env.get, env_get_zero, env_get_succ]
            cases inp.2.2.2.1 <;> exact trivial⟩,
          mSafeChE_fits_poly hw64 .v0 (.fst (.snd .v1)) (.cons s1 (.cons inp tl))
            trivial trivial fun v hv => by
              have ht : Sat (aEnc ℓ Pt) (.opt .nat) (natCap j + 1) s1.2.2.2.2.1 := hp₁.2.2.2.2.2.1
              dsimp only [Expr.eval, Expr.v0, Env.get, env_get_zero] at hv
              rw [hv] at ht
              exact lt_of_le_of_lt ht (lt_trans (Nat.add_lt_add_right hncjLt61 1) (by norm_num))⟩)
      (fun _ _ _ => trivial)
      (fun ρ₁ _ _ => by rw [exprWork_of_exprNoOp _ uChE hno ρ₁])
  have hRetSt1 : ∀ (B0 : ℕ), SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₁
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (.pair (.none : Expr _ _ (.opt (B 32))) (.fst .v1)))
        (fun _ out => PostOut out) B0 := fun B0 =>
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial⟩ fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _ | ⟨inp, _⟩⟩)
      exact ⟨(fun _ h => nomatch h), hReachNoop inp.1 hp₁.1.2⟩
  have hDrawRq : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₁
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (.caseOpt (.snd (.snd (.snd (.snd .v1))))
          (Comp.sample (I := fig8SmIface ℓ Pt) (UniformSamplerTag.base .bv512) .unit)
          (.ret .v0)))
      (fun _ rq => Sat (aEnc ℓ Pt) BV512 (2, 512) rq) 16 := by
    have hrOpt1 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₁
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.snd (.snd (.snd (.snd .v1)))))
        (fun _ y => ∀ rq : BitVec 512, y = some rq → Sat (aEnc ℓ Pt) BV512 (2, 512) rq) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ rq _ =>
        ⟨le_rfl, by show (BitCodec.encode rq).length ≤ 512; rw [encode_bv_length]⟩
    have hSomeRq : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ' : Env (BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) =>
          P₁ (envTl ρ') ∧ Sat (aEnc ℓ Pt) BV512 (2, 512) (envHd ρ'))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) .v0)
        (fun _ rq => Sat (aEnc ℓ Pt) BV512 (2, 512) rq) 16 :=
      sessOK_poly_pure hw64 h10 trivial fun ρ' hp' _ => by
        rcases ρ' with (_ | ⟨_, _⟩); exact hp'.2
    exact sessOK_monoB (Nat.zero_add _).le
      (liftSessReC_caseOpt_sessOK hrOpt1
        (liftSessReC_draw512_f8_sessOK hw64 C K Dh encPt encT decT lam A qc) hSomeRq)
  let P₂ : Env (BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) → Prop := fun ρ₂ =>
    P₁ (envTl ρ₂) ∧ Sat (aEnc ℓ Pt) BV512 (2, 512) (envHd ρ₂)
  have hKemStep := stepKemFailSendFig8C_sessOK (j := j) hw64 hw192 hPt hℓ hq32 hj capTag A qc hSuite (P := P₂)
    (trE := .snd (.fst .v2)) (qBE := .fst (.snd .v2)) (rqE := .v0)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩); exact hp₂.1.1.2.1.2)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₂ hp₂ _ => by
      rcases ρ₂ with (_ | ⟨_, _⟩); exact hp₂.2)
  let trPairT : Ty (atomicSig ℓ Pt) := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)
  let P₃ : Env (trPairT :: BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) → Prop := fun ρ₃ =>
    P₂ (envTl ρ₃) ∧
      (Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) (envHd ρ₃).1 ∧
       Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) (envHd ρ₃).2)
  have hIsCand : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₃
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (isSomeE (trE_cand (.fst .v0))))
      (fun _ _ => True) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial
  have hRetCandHit : ∀ (B0 : ℕ), SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₃
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (.pair (.none : Expr _ _ (.opt (B 32))) (.pair (.fst (.fst .v3)) (.snd .v0))))
        (fun _ out => PostOut out) B0 := fun B0 =>
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial, trivial⟩ fun ρ₃ hp₃ _ => by
      rcases ρ₃ with (_ | ⟨trP, _ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩⟩)
      exact ⟨(fun _ h => nomatch h), hReachCand inp.1.1 trP.2 hp₃.1.1.1.2.1.1 hp₃.1.1.1.2.2 hp₃.2.2⟩
  have hDrawRc : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₃
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (.caseOpt (.snd (.snd (.snd (.snd .v3)))) (.ret .none)
          (.bind (Comp.sample (I := fig8SmIface ℓ Pt) (UniformSamplerTag.base .bv256) .unit) (.ret (.some .v0)))))
      (fun _ rc => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) rc) 16 := by
    have hrOpt3 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₃
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.snd (.snd (.snd (.snd .v3)))))
        (fun _ y => ∀ r : BitVec 512, y = some r → True) 0 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ _ _ => trivial
    have hNoneRc : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₃
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) .none)
        (fun _ rc => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) rc) 16 :=
      sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial
    let P₃S : Env (BV512 :: trPairT :: BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) → Prop :=
      fun ρ' => P₃ (envTl ρ') ∧ True
    have hSomeRc : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₃S
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (.bind (Comp.sample (I := fig8SmIface ℓ Pt) (UniformSamplerTag.base .bv256) .unit) (.ret (.some .v0))))
        (fun _ rc => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) rc) 16 := by
      rw [liftSessReC_bind]
      have hSome0 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
          (fun ρ'' : Env (BV256 :: BV512 :: trPairT :: BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) =>
            P₃S (envTl ρ'') ∧ Sat (aEnc ℓ Pt) BV256 (1, 256) (envHd ρ''))
          (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.some .v0))
          (fun _ rc => Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) rc) 0 :=
        sessOK_poly_pure hw64 h10 trivial fun ρ'' hp'' _ => by
          rcases ρ'' with (_ | ⟨_, _⟩); exact hp''.2
      exact sessOK_monoB (Nat.add_zero _).le
        (SessOK.bind (liftSessReC_draw256_f8_sessOK hw64 C K Dh encPt encT decT lam A qc) hSome0)
    exact sessOK_monoB (Nat.zero_add _).le (liftSessReC_caseOpt_sessOK hrOpt3 hNoneRc hSomeRc)
  let P₄ : Env (.opt BV256 :: trPairT :: BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₄ => P₃ (envTl ρ₄) ∧ Sat (aEnc ℓ Pt) (.opt BV256) (1, 256) (envHd ρ₄)
  have hPn4 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₄
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (let v4 : Expr _ _ (haltedSendInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ .zero))))
         let b4 := scBase (.fst (.fst v4))
         let mir4 := ssMir b4
         let q4 : Expr _ _ .bool := .fst (.snd v4)
         Expr.ite (.not (.eqN (pGet (mEpoch .v3) q4) (pGet (mEpoch mir4) q4)))
           (sOpPure .u32OfNat (.sub (pGet (mIdx mir4) q4) (.nat 1)))
           (pGet (ssPn b4) q4)))
      (fun _ pn => Sat (aEnc ℓ Pt) U32 (1, 32) pn) (2 ^ 18) := by
    let v4 : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (.opt BV256 :: trPairT :: BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ)
        (haltedSendInpT ℓ Pt) :=
      .var (.succ (.succ (.succ (.succ .zero))))
    have hCondPn : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₄
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (.not (.eqN (pGet (mEpoch .v3) (.fst (.snd v4)))
            (pGet (mEpoch (ssMir (scBase (.fst (.fst v4))))) (.fst (.snd v4))))))
        (fun _ _ => True) 0 :=
      sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial
    have hSubIdx : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₄
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (.sub (pGet (mIdx (ssMir (scBase (.fst (.fst v4))))) (.fst (.snd v4))) (.nat 1)))
        (fun _ n => n < 2 ^ 62) 0 :=
      sessOK_poly_pureB hw64 h10 rfl fun ρ₄ hp₄ _ => by
        rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨st, qB, _⟩, _⟩⟩⟩⟩⟩)
        have hi : (if qB then st.1.1.1.2.2.2.1.2 else st.1.1.1.2.2.2.1.1) ≤ natCap j := by
          cases qB
          · exact hp₄.1.1.1.1.2.1.1.1.1.2.2.2.1.1
          · exact hp₄.1.1.1.1.2.1.1.1.1.2.2.2.1.2
        dsimp only [pGet, mIdx, ssMir, scBase, v4, Expr.eval, Env.get, env_get_zero, env_get_succ]
        exact lt_of_le_of_lt ((Nat.sub_le _ 1).trans hi) hncjLt62
    have hTruePn := (u32OfNat_poly_sessOK hw64 hw192 A qc hSubIdx).conseq
      (B' := 2 ^ 18) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
    have hFalsePn : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₄
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (pGet (ssPn (scBase (.fst (.fst v4)))) (.fst (.snd v4))))
        (fun _ pn => Sat (aEnc ℓ Pt) U32 (1, 32) pn) (2 ^ 18) :=
      sessOK_poly_pureB hw64 h10 rfl fun ρ₄ hp₄ _ => by
        rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨st, qB, _⟩, _⟩⟩⟩⟩⟩)
        cases qB
        · exact hp₄.1.1.1.1.2.1.1.1.2.2.1.1
        · exact hp₄.1.1.1.1.2.1.1.1.2.2.1.2
    exact (liftSessReE_ite_sessOK hCondPn hTruePn hFalsePn) <~ (Nat.zero_add _).le
  let P₅ : Env (U32 :: .opt BV256 :: trPairT :: BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₅ => P₄ (envTl ρ₅) ∧ Sat (aEnc ℓ Pt) U32 (1, 32) (envHd ρ₅)
  have hMkPubCall : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₅
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (let v5 : Expr _ _ (haltedSendInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
         mkPubAtomicC (fig8SmIface ℓ Pt) idA idB (scBase (.fst (.fst v5))) (.fst (.snd v5)) .v3 .v0))
      (fun _ y => ∀ out, y = some out → Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
          Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (2 ^ 40) :=
    hMkPub _ _ _ _
      (sessOK_poly_pure hw64 h10 trivial fun ρ₅ hp₅ _ => by
        rcases ρ₅ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩⟩⟩⟩)
        have h1 : inp.1.1.1.2.1.1.length ≤ 3000000 :=
          (bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.2.1.1).trans
            ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num))
        have h2 : inp.1.1.1.2.1.2.length ≤ 3000000 :=
          (bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.2.1.2).trans
            ((Nat.div_le_div_right (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num))
        exact ⟨h1, h2⟩)
      (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
      (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
      (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
  let pubOutT : Ty (atomicSig ℓ Pt) := .prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt))
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
  let P₆ : Env (.opt pubOutT :: U32 :: .opt BV256 :: trPairT :: BV512 :: simMirT ℓ Pt ::
      haltedSendInpT ℓ Pt :: Γ) → Prop := fun ρ₆ =>
    P₅ (envTl ρ₆) ∧
      (∀ out, envHd ρ₆ = some out → Sat (aEnc ℓ Pt) (B 32) pqShp out.1 ∧ Sat (aEnc ℓ Pt) lpubT lpubShp out.2)
  have hPubOpt6 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₆
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) .v0)
      (fun _ y => ∀ out, y = some out →
        Sat (aEnc ℓ Pt) (B 32) pqShp out.1 ∧ Sat (aEnc ℓ Pt) lpubT lpubShp out.2) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₆ hp₆ _ => by
      rcases ρ₆ with (_ | ⟨_, _⟩); exact hp₆.2
  have hNonePub : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₆
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (let v6 : Expr _ _ (haltedSendInpT ℓ Pt) := .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
         .pair (.none : Expr _ _ (.opt (B 32))) (.pair (.fst (.fst v6)) (.snd .v3))))
      (fun _ out => PostOut out)
      (8192 * ℓ + 2 ^ 33 + (2 ^ 39 + 2 ^ 35)) :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial, trivial⟩ fun ρ₆ hp₆ _ => by
      rcases ρ₆ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨trP, _ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩⟩⟩⟩⟩)
      exact ⟨(fun _ h => nomatch h),
        hReachCand inp.1.1 trP.2 hp₆.1.1.1.1.1.1.2.1.1 hp₆.1.1.1.1.1.1.2.2 hp₆.1.1.1.2.2⟩
  let P₇ : Env (pubOutT :: .opt pubOutT :: U32 :: .opt BV256 :: trPairT :: BV512 :: simMirT ℓ Pt ::
      haltedSendInpT ℓ Pt :: Γ) → Prop := fun ρ₇ =>
    P₆ (envTl ρ₇) ∧ (Sat (aEnc ℓ Pt) (B 32) pqShp (envHd ρ₇).1 ∧ Sat (aEnc ℓ Pt) lpubT lpubShp (envHd ρ₇).2)
  have hncGeCap : fig8CapNat ≤ natCap (j + 1) := by
    dsimp only [fig8CapNat, natCap]
    exact le_trans (by norm_num : 2 ^ 60 - 1 ≤ 2 ^ 60) (Nat.le_add_right _ _)
  have hSendQ := simSendQueryC_f8_sessOK hw64 hw192 hncGeCap hPt hℓ capTag hcapTag hCapSend A qc hSuite (P := P₇)
    (qBE := .fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (pubVE := .snd .v0)
    (m0E := .fst (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (chalE := .fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (rcOptE := .v3)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₇ hp₇ _ => by
      rcases ρ₇ with (_ | ⟨_, _⟩); exact hp₇.2.2)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₇ _ _ => by
      rcases ρ₇ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩⟩⟩⟩⟩⟩)
      exact ⟨le_rfl, (encode_plain_len ℓ inp.2.2.1).le⟩)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₇ _ _ => by
      rcases ρ₇ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩⟩⟩⟩⟩⟩)
      dsimp only [Expr.eval, Env.get, env_get_zero, env_get_succ]
      cases inp.2.2.2.1 with
      | none => exact trivial
      | some m1 => exact ⟨le_rfl, (encode_plain_len ℓ m1).le⟩)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₇ hp₇ _ => by
      rcases ρ₇ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); exact hp₇.1.1.1.2)
  let P₈ : Env (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: pubOutT :: .opt pubOutT :: U32 ::
      .opt BV256 :: trPairT :: BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) → Prop :=
    fun ρ₈ => P₇ (envTl ρ₈) ∧
      (∀ c, envHd ρ₈ = some c →
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
  have hCtOpt8 : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₈
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) .v0)
      (fun _ y => ∀ c, y = some c →
        Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0 :=
    sessOK_poly_pure hw64 h10 trivial fun ρ₈ hp₈ _ => by
      rcases ρ₈ with (_ | ⟨_, _⟩); exact hp₈.2
  have hNoneCt : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₈
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (let v5_tr : Expr _ _ trPairT := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
         let v8 : Expr _ _ (haltedSendInpT ℓ Pt) :=
           .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
         .pair (.none : Expr _ _ (.opt (B 32))) (.pair (.fst (.fst v8)) (.snd v5_tr))))
      (fun _ out => PostOut out)
      (2 ^ 39 + 2 ^ 35) :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial, trivial⟩ fun ρ₈ hp₈ _ => by
      rcases ρ₈ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨trP, _ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
      exact ⟨(fun _ h => nomatch h), hReachCand inp.1.1 trP.2 hp₈.1.1.1.1.1.1.1.1.2.1.1 hp₈.1.1.1.1.1.1.1.1.2.2
          hp₈.1.1.1.1.1.2.2⟩
  let P₉ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: pubOutT ::
      .opt pubOutT :: U32 :: .opt BV256 :: trPairT :: BV512 :: simMirT ℓ Pt ::
      haltedSendInpT ℓ Pt :: Γ) → Prop := fun ρ₉ =>
    P₈ (envTl ρ₉) ∧
      (Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₉) ∧
       (aEnc ℓ Pt (.bytes 32) (envHd ρ₉).2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
  have hPostSend := scPostSendAtomicE_f8_sessOK hw64 hw192 hPt hℓ hq32 hj idA idB capTag A qc hSuite (P := P₉)
    (sCE := .fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (s1E := .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (qBE := .fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (m0E := .fst (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    (chBE := isSomeE (.fst (.snd (.snd (.snd
      (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
    (pq'E := .fst .v2)
    (pnE := .var (.succ (.succ (.succ (.succ .zero)))))
    (cVE := .v0)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      rcases ρ₉ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
      exact ⟨hp₉.1.1.1.1.1.1.1.1.1.2.1.1, hp₉.1.1.1.1.1.1.1.1.1.2.2⟩)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      rcases ρ₉ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨s1, _⟩⟩⟩⟩⟩⟩⟩⟩⟩)
      exact hp₉.1.1.1.1.1.1.1.1.2)
    (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₉ _ _ => by
      rcases ρ₉ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨inp, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
      exact ⟨le_rfl, (encode_plain_len ℓ inp.2.2.1).le⟩)
    (sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial) (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      rcases ρ₉ with (_ | ⟨_, _ | ⟨_, _ | ⟨pubOut, _⟩⟩⟩)
      exact hp₉.1.1.2.1)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      rcases ρ₉ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pn, _⟩⟩⟩⟩⟩)
      exact hp₉.1.1.1.1.2)
    (sessOK_poly_pure hw64 h10 trivial fun ρ₉ hp₉ _ => by
      rcases ρ₉ with (_ | ⟨_, _⟩); exact hp₉.2)
  have hPackFinal : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
      (fun ρ₁₀ : Env (.prod (B 32) (simFullT ℓ Pt) :: fig8CtT (ℓ := ℓ) (Pt := Pt) ::
          .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: pubOutT :: .opt pubOutT :: U32 :: .opt BV256 ::
          trPairT :: BV512 :: simMirT ℓ Pt :: haltedSendInpT ℓ Pt :: Γ) =>
        P₉ (envTl ρ₁₀) ∧
          ((aEnc ℓ Pt (.bytes 32) (envHd ρ₁₀).1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 ∧
           Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) (envHd ρ₁₀).2 ∧
           RawSnapsWF (envHd ρ₁₀).2.2.2.2))
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by
          omega) (.pair (.some (.fst .v0))
          (.pair (.snd .v0) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (fun _ (out : (Ty.prod (.opt (B 32)) (simHaltedT ℓ Pt)).denote) => PostOut out) 0 :=
    sessOK_poly_pure hw64 h10 ⟨trivial, trivial, trivial⟩ fun ρ₁₀ hp₁₀ _ => by
      rcases ρ₁₀ with (_ | ⟨⟨w0, sC'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨trP, _⟩⟩⟩⟩⟩⟩⟩⟩)
      refine ⟨fun w' hw' => by injection hw' with h'; subst h'; exact hp₁₀.2.1, ?_⟩
      exact ⟨by rw [hjEq]; exact ⟨hp₁₀.2.2.1, hp₁₀.1.1.1.1.1.1.1.2.1⟩, hp₁₀.2.2.2⟩
  have hSomeCtLet := liftSessReE_letE_sessOK (t := .prod (.opt (B 32)) (simHaltedT ℓ Pt))
    (Qb := fun _ (out : (Ty.prod (.opt (B 32)) (simHaltedT ℓ Pt)).denote) => PostOut out)
    hPostSend hPackFinal
  have hSomeCt := hSomeCtLet.conseq (B' := 2 ^ 39 + 2 ^ 35) (fun _ hp => hp) (fun _ _ _ h => h) (by norm_num)
  have hCaseCt : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₈
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by
            omega) (.caseOpt .v0 (.ret (.pair .none (.pair
            (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
            (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          (.ret (eLet (scPostSendAtomicE idA idB
              (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
              (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
              (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
              (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
              (isSomeE (.fst (.snd (.snd (.snd
                (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
              (.fst .v2) (.var (.succ (.succ (.succ (.succ .zero))))) .v0)
            (.pair (.some (.fst .v0)) (.pair (.snd .v0)
                (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
      (fun _ out => PostOut out)
      (2 ^ 39 + 2 ^ 35) :=
    sessOK_monoB (Nat.zero_add _).le (liftSessReC_caseOpt_sessOK hCtOpt8 hNoneCt hSomeCt)
  let outSendT : Ty (atomicSig ℓ Pt) := .prod (.opt (B 32)) (simHaltedT ℓ Pt)
  have hBindC : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
      {Px : Env Δ → Prop} {Qx : Env Δ → a.denote → Prop} {B1 B2 : ℕ}
      {c1 : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (fig8SmIface ℓ Pt)) Δ a}
      {c2 : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (fig8SmIface ℓ Pt)) (a :: Δ) outSendT},
      SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) Px
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) c1) Qx B1 →
      SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) (fun ρ' => Px (envTl ρ') ∧ Qx (envTl ρ') (envHd ρ'))
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) c2)
        (fun _ (out : outSendT.denote) => PostOut out) B2 →
      SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) Px
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (.bind c1 c2))
        (fun _ (out : outSendT.denote) => PostOut out) (B1 + B2) :=
    fun hc1 hc2 => by rw [liftSessReC_bind]; exact SessOK.bind hc1 hc2
  have hSomePub := hBindC hSendQ hCaseCt
  have hCasePub := sessOK_monoB (Nat.zero_add _).le (liftSessReC_caseOpt_sessOK hPubOpt6 hNonePub hSomePub)
  have hAfterPn := hBindC hMkPubCall hCasePub
  have hAfterRc := hBindC hPn4 hAfterPn
  have hCandFalse := hBindC hDrawRc hAfterRc
  have hAfterKem := (liftSessReC_ite_sessOK hIsCand
      (hRetCandHit (16 + (2 ^ 18 + (2 ^ 40 + (8192 * ℓ + 2 ^ 33 + (2 ^ 39 + 2 ^ 35))))))
      hCandFalse).conseq
    (B' := 8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36)
    (fun _ hp => hp) (fun _ _ _ h => h) (by
      calc 0 + (16 + (2 ^ 18 + (2 ^ 40 + (8192 * ℓ + 2 ^ 33 + (2 ^ 39 + 2 ^ 35)))))
          = 8192 * ℓ + (16 + 2 ^ 18 + 2 ^ 40 + 2 ^ 33 + 2 ^ 39 + 2 ^ 35) := by ring
        _ ≤ 8192 * ℓ + (2 ^ 40 + 2 ^ 39 + 2 ^ 36) := Nat.add_le_add_left (by norm_num) (8192 * ℓ)
        _ = 8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36 := by ring)
  have hAfterRq := hBindC hKemStep hAfterKem
  have hSafeFalse := hBindC hDrawRq hAfterRq
  have hSomeEp := liftSessReC_ite_sessOK hUnsafeCh
    (hRetSt1 (16 + (2 ^ 40 + (8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36)))) hSafeFalse
  have hCaseEp := liftSessReC_caseOpt_sessOK hEpMgmt
    (hRetSt0 (0 + (16 + (2 ^ 40 + (8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36))))) hSomeEp
  have hTopIte := liftSessReC_ite_sessOK hGuard0
    (hRetSt0 (0 + (0 + (16 + (2 ^ 40 + (8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36)))))) hCaseEp
  exact sessOK_monoB
    (by
      calc 0 + (0 + (0 + (0 + (16 + (2 ^ 40 + (8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36))))))
          = 8192 * ℓ + (16 + 2 ^ 40 + 2 ^ 40 + 2 ^ 39 + 2 ^ 36) := by ring
        _ ≤ 8192 * ℓ + (2 ^ 41 + 2 ^ 40) := Nat.add_le_add_left (by norm_num) (8192 * ℓ)
        _ = 8192 * ℓ + 2 ^ 41 + 2 ^ 40 := by ring)
    (SessOK.bind hInp0 hTopIte)

/-- **`SessOK` certificate for `simFig8HaltedStepSendC`** (`≤ 8192 * ℓ + 2 ^ 41 + 2 ^ 40`). -/
theorem simFig8HaltedStepSendC_sessOK {qep q k : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
 (hqep : Fits w qep)
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 (idA idB : IdentityKey) (capTag : SMTag → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w (by omega) A qc)
 (inp : (SessG ℓ).Domain)
 {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
 (hP : ∀ ρ, P ρ → F8Reach ℓ q k (envHd ρ)) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (simFig8HaltedStepSendC idA idB qep q))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (8192 * ℓ + 2 ^ 41 + 2 ^ 40) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  dsimp only [simFig8HaltedStepSendC]
  let sendArgsT : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512)))
  have hUnpack : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega) (unpackSendQE .v1))
      (fun _ y => ∀ x : sendArgsT.denote, y = some x → True) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun _ _ _ _ _ => trivial
  have hNoneBr : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (.pair (.pair .none (.pair .none .none)) .v0))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (8192 * ℓ + 2 ^ 41 + 2 ^ 40) :=
    sessOK_poly_pure hw64 h10 ⟨⟨trivial, trivial, trivial⟩, trivial⟩ fun ρ hp _ => by
      rcases ρ with (_ | ⟨st, _⟩)
      have hR := hP _ hp
      exact ⟨⟨by rw [hjEq]
                 exact sat_mono (aEnc ℓ Pt) _ (f8ReachShp ℓ q (q - k))
                   (f8ReachShp ℓ q ((q - k) + 1)) st (f8ReachShp_mono (Nat.le_succ _)) hR.1,
              hR.2⟩,
             smRTFitsTS_none Pt inp⟩
  let P₁ : Env (sendArgsT :: simHaltedT ℓ Pt :: smQT (ℓ := ℓ) (Pt := Pt) :: []) → Prop :=
    fun ρ₁ => P (envTl ρ₁) ∧ True
  have hSomeBr : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P₁
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (.bind (simFig8HaltedSendHookC idA idB qep q
            .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
          (.ret (.pair (.pair (.fst .v0) (.pair .none .none)) (.snd .v0)))))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (8192 * ℓ + 2 ^ 41 + 2 ^ 40) := by
    rw [liftSessReC_bind]
    have hHook := simFig8HaltedSendHookC_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq hqep idA idB
      capTag hcapTag hCapSend A qc hSuite hMkPub (P := P₁)
      (stE := .v1) (qBE := .fst .v0) (m0E := .fst (.snd .v0))
      (chalE := .fst (.snd (.snd .v0))) (rE := .snd (.snd (.snd .v0)))
      (sessOK_poly_pure hw64 h10 trivial fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨st, _⟩⟩); exact hP _ hp₁.1)
      (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
      (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
      (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
      (sessOK_poly_pure hw64 h10 trivial fun _ _ _ => trivial)
    have hWrap : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc)
        (fun ρ₂ : Env (.prod (.opt (B 32)) (simHaltedT ℓ Pt) :: sendArgsT :: simHaltedT ℓ Pt ::
            smQT (ℓ := ℓ) (Pt := Pt) :: []) =>
          P₁ (envTl ρ₂) ∧
            ((∀ w0, (envHd ρ₂).1 = some w0 → (aEnc ℓ Pt (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72) ∧
             F8Reach ℓ q (k - 1) (envHd ρ₂).2))
        (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
          (.pair (.pair (.fst .v0) (.pair .none .none)) (.snd .v0)))
        (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1) 0 :=
      sessOK_poly_pure hw64 h10 ⟨⟨trivial, trivial, trivial⟩, trivial⟩ fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨⟨wOpt, st'⟩, _⟩)
        refine ⟨hp₂.2.2, smRTFitsTS_of_arms_lt1M hℓ inp (wOpt, (none, none)) ?_ ?_ ?_⟩
        · cases hw : wOpt with
          | none =>
              have hlen1 : (BitCodec.encode (none : Option Bytes)).length = 1 := rfl
              rw [hlen1]; exact le_trans (by decide : 1 ≤ 2 ^ 17) (Nat.le_add_left _ _)
          | some w0 =>
              have hw0 := hp₂.2.1 w0 hw
              change (true :: BitCodec.encode w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17
              rw [List.length_cons]
              have hae : (BitCodec.encode w0).length = (aEnc ℓ Pt (.bytes 32) w0).length := rfl
              rw [hae]
              exact (Nat.add_le_add_right hw0 1).trans
                (by
                  calc 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 + 1
                      = (48 * ℓ + 2 ^ 25) + (2 ^ 16 + 73) := by ring
                    _ ≤ (48 * ℓ + 2 ^ 25) + 2 ^ 17 :=
                        Nat.add_le_add_left (by norm_num) _)
        · have hlen1 : (BitCodec.encode (Option.map recvResultDec
              (none : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote))).length = 1 := rfl
          dsimp only; rw [hlen1]; exact le_trans (by decide : 1 ≤ 1024) (Nat.le_add_left _ _)
        · have hlen1 : (BitCodec.encode (none : Option (GhostState Bytes))).length = 1 := rfl
          dsimp only; rw [hlen1]; decide
    exact sessOK_monoB (Nat.add_zero _).le (SessOK.bind hHook hWrap)
  exact sessOK_monoB (Nat.zero_add _).le (liftSessReC_caseOpt_sessOK hUnpack hNoneBr hSomeBr)

/-- **Combined `Send` + `Corrupt` `SessOK` certificate on `simHaltedStepDispatchC`'s
`extractHaltedRecvOptE = none` branch** (`≤ outerSessXS ℓ n q`). -/
theorem simHaltedStepDispatchC_sendCorr_sessOK {n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
 [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
 (hqep : Fits w qep)
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 (idA idB : IdentityKey) (capTag : SMTag → ℕ)
 (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
 (hCapCr : capTag .cr ≤ skCap q)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
 (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
 (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
 (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w (by omega) A qc)
 (inp : (SessG ℓ).Domain)
 {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
 (hP : ∀ ρ, P ρ → F8Reach ℓ q k (envHd ρ)) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (.ite (isHaltedSendOrChallE (ℓ := ℓ) (Pt := Pt)) (simFig8HaltedStepSendC idA idB qep q)
          (.bind (callSub2C (simFig8StepCorrC idA idB q) (.fst .v0) .v1)
            (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have h10 : Fits w 10 := lt_of_lt_of_le (by norm_num) h2pow
  have hCond : SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (by omega)
        (isHaltedSendOrChallE (ℓ := ℓ) (Pt := Pt)))
      (fun _ _ => True) 0 :=
    sessOK_poly_pureB hw64 h10 rfl fun _ _ _ => trivial
  have hSend := (simFig8HaltedStepSendC_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq hqep idA idB
    capTag hcapTag hCapSend A qc hSuite hMkPub inp hP).conseq
    (B' := outerSessXS ℓ n q) (fun _ hp => hp) (fun _ _ _ h => h)
    (by
      dsimp only [outerSessXS]
      have h1 : 8192 * ℓ ≤ 2 ^ 20 * ℓ := Nat.mul_le_mul_right ℓ (by norm_num)
      have h2 : 2 ^ 41 + 2 ^ 40 ≤ 2 ^ 42 * (q + 2) :=
        le_trans (by norm_num : 2 ^ 41 + 2 ^ 40 ≤ 2 ^ 42 * 2) (Nat.mul_le_mul_left (2 ^ 42) (Nat.le_add_left 2 q))
      calc 8192 * ℓ + 2 ^ 41 + 2 ^ 40
          = 8192 * ℓ + (2 ^ 41 + 2 ^ 40) := by ring
        _ ≤ 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) := Nat.add_le_add h1 h2
        _ ≤ 940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) :=
            Nat.add_le_add_right (Nat.le_add_left _ _) _)
  have hCorr := (simHaltedStepDispatchC_corr_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq idA idB
    capTag hcapTag hCapCr A qc hSuite inp hP).conseq
    (B' := outerSessXS ℓ n q) (fun _ hp => hp) (fun _ _ _ h => h)
    (by
      dsimp only [outerSessXS]
      have hwgt : f8TightChalWeight w capTag .cr = 8700 * capTag .cr + w + 60000 := rfl
      rw [hwgt]
      have hcrBnd : 8700 * capTag .cr ≤ 8700 * (2 ^ 28 * (q + 2) + 50000 * q + 25000) :=
        Nat.mul_le_mul_left 8700 hCapCr
      have hskLe : 2 ^ 28 * (q + 2) + 50000 * q + 25000 ≤ (2 ^ 28 + 50000) * (q + 2) := by
        calc 2 ^ 28 * (q + 2) + 50000 * q + 25000
            = 2 ^ 28 * (q + 2) + (50000 * q + 25000) := by ring
          _ ≤ 2 ^ 28 * (q + 2) + 50000 * (q + 2) :=
              Nat.add_le_add_left (by rw [Nat.left_distrib]; exact Nat.add_le_add_left (by norm_num) _) _
          _ = (2 ^ 28 + 50000) * (q + 2) := (Nat.right_distrib _ _ _).symm
      have hm1 : 8700 * capTag .cr ≤ (8700 * (2 ^ 28 + 50000)) * (q + 2) := by
        rw [Nat.mul_assoc]; exact hcrBnd.trans (Nat.mul_le_mul_left 8700 hskLe)
      have hm2 : 2 ^ 37 + (8700 * (2 ^ 28 + 50000)) * (q + 2) + 192 + 60000 ≤ 2 ^ 42 * (q + 2) := by
        have hconst : 2 ^ 37 + 192 + 60000 ≤ 2 ^ 38 * (q + 2) :=
          le_trans (by norm_num : 2 ^ 37 + 192 + 60000 ≤ 2 ^ 38 * 2)
            (Nat.mul_le_mul_left (2 ^ 38) (Nat.le_add_left 2 q))
        have hsum : (8700 * (2 ^ 28 + 50000)) * (q + 2) + 2 ^ 38 * (q + 2) =
            (8700 * (2 ^ 28 + 50000) + 2 ^ 38) * (q + 2) := (Nat.right_distrib _ _ _).symm
        have hcoef : 8700 * (2 ^ 28 + 50000) + 2 ^ 38 ≤ 2 ^ 42 := by norm_num
        calc 2 ^ 37 + (8700 * (2 ^ 28 + 50000)) * (q + 2) + 192 + 60000
            = (8700 * (2 ^ 28 + 50000)) * (q + 2) + (2 ^ 37 + 192 + 60000) := by ring
          _ ≤ (8700 * (2 ^ 28 + 50000)) * (q + 2) + 2 ^ 38 * (q + 2) := Nat.add_le_add_left hconst _
          _ = (8700 * (2 ^ 28 + 50000) + 2 ^ 38) * (q + 2) := hsum
          _ ≤ 2 ^ 42 * (q + 2) := Nat.mul_le_mul_right (q + 2) hcoef
      have htot : 2 ^ 37 + (8700 * capTag .cr + w + 60000) ≤ 2 ^ 42 * (q + 2) := by
        calc 2 ^ 37 + (8700 * capTag .cr + w + 60000)
            ≤ 2 ^ 37 + ((8700 * (2 ^ 28 + 50000)) * (q + 2) + 192 + 60000) :=
              Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add hm1 hw192) 60000) _
          _ = 2 ^ 37 + (8700 * (2 ^ 28 + 50000)) * (q + 2) + 192 + 60000 := by ring
          _ ≤ 2 ^ 42 * (q + 2) := hm2
      exact htot.trans (Nat.le_add_left _ _))
  exact sessOK_monoB (Nat.zero_add _).le (liftSessReC_ite_sessOK hCond hSend hCorr)





end AutoVars

end F8SendCorr

export AutoSessOuterdfSimPolyBase (exprNoOpArithCons)
abbrev sessOK_liftSessReE_noOpArithCons := @AutoSessOuterdfSimPolyBase.sessOK_liftSessReE_noOpArithCons

end Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr
