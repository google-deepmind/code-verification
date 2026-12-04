/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimPosts  -- proof-setup: allow-public-import Fig8ROutBound appears in exported statements
public import Computational.Proofs.WordRAM.Session.ChallSimHandlerLib  -- proof-setup: allow-public-import SmMirrorRegime and SrcOK/MirrorReach appear in exported statements
public import Computational.Proofs.WordRAM.Session.ChallSimEqCt  -- proof-setup: allow-public-import LctEqOK and ptEqTag appear in exported statements
import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts

/-!
# Parametric `SrcOK` derivations for `challSimProg` / `privRedBProg` (`ChallSimHandlers`, C7B)

**Not trusted.** Discharges every phase and handler of the non-DF Theorem 1 simulator
`simHandleC q 3 qep realEpoch` (`realEpoch = none` → `challSim` `#40`; `some i` → `privRedB i` `#41`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (Pos Record SMOp SMSamp SMTag boolEq isSomeE mAcceptE mAcceptE_eval_trunc
  mAfterCorrE mAfterCorrE_eval mChallContainsE mChallContainsE_eval mDeleteE mEpMgmtE
  mEpMgmtE_eval mEpoch mIdx mLeakE mMk mRecordE mRecordE_eval mSafeChE mSafeChE_eval mB
  mirrorEnc mirrorTy otherE partyDec partyEnc partyEnc_other partyEnc_partyDec pGet pSet posEnc
  posTy recEnc recPos recTy simChallC simCorrC simDeliverC simHandleC simInitC simInjectC simSendC
  simTransmitC smIface smQ smR smRrTy smSig)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp Comp Env Expr Ops Sig Ty UniformSamplerTag atomicFig8Ops
  atomicSessionOps atomicSig fig8CtV fig8SmIface fig8StV IdKey)

namespace Computational.Proofs.WordRAM.Session.ChallSimHandlers

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapEnvAux mapTy toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smOpMacro
  smPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (fits_mono' srcFitsW_boolEq
  srcFitsW_pGet)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (LeafKit SrcInv SrcLeaf SrcPost
  envTl_mapEnvAux srcInv_cons srcPost_tl)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (liftQFree_compilePureAuxExpr_of
  opsAll smLiftQFreeOp)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (sessOK_callQueryVar)
open Computational.Proofs.WordRAM.Session.ChallSimEqCt (LctEqOK SmSrcSig ptEqTag
  srcOK_caseOpt_mInTransitE)
open Computational.Proofs.WordRAM.Session.ChallSimHandlerLib (SmMirrorRegime
  exprWork_eq_zero_of_opFree smBlankExpr_fits smBlankExpr_work srcFitsW_mAcceptE_sm
  srcFitsW_mAfterCorrE_sm srcFitsW_mChallContainsE_sm srcFitsW_mEpMgmtE_sm srcFitsW_mRecordE_sm
  srcFitsW_mSafeChE_sm srcLeaf_opFree srcOK_caseSum_src srcOK_sample_smBit toVal_surj_sm)
open Computational.Proofs.WordRAM.Session.ChallSimLeafKit (liftQFree_sm smLeafKit)
open Computational.Proofs.WordRAM.Session.ChallSimPosts (fig8ROutBound_arm1_mask
  fig8ROutBound_arm1_rejected)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree SrcOK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8ROutBound_inl_none
  fig8ROutBound_inr_inl_none fig8ROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (macroWork srcFitsW)

/-- Shorthand for the source `smIface` of the non-DF `challSim` / `privRedB` simulators. -/
@[expose, reducible] def SmSrcIface (ℓ : ℕ) (Pt : Type) :=
  smIface Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Shorthand for the source `smQ` type. -/
@[expose, reducible] def SmSQ (ℓ : ℕ) (Pt : Type) : Ty (SmSrcSig ℓ Pt) :=
  smQ Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Shorthand for the source `smR` type. -/
@[expose, reducible] def SmSR (ℓ : ℕ) (Pt : Type) : Ty (SmSrcSig ℓ Pt) :=
  smR Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Shorthand for the source `smRrTy` type. -/
@[expose, reducible] def SmRrT (ℓ : ℕ) (Pt : Type) : Ty (SmSrcSig ℓ Pt) :=
  smRrTy Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)

/-- Shorthand for `IdKey × IdKey`. -/
@[expose, reducible] def SmAuxT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod IdKey IdKey

/-! ## 1. `opsAll` proofs (op-freedom) for all Theorem 1 mirror expressions -/

section OpFreeLemmas

variable {Key St St₂ Msg Coins RCoins C : Type}
  {O' : Ops (smSig Key St St₂ Msg Coins RCoins C)}

private theorem opsAll_pGet {Γ} {t : Ty _} (p : O'.Op → Bool)
    (m : Expr O' Γ (.prod t t)) (q : Expr O' Γ .bool)
    (hm : opsAll p m = true) (hq : opsAll p q = true) : opsAll p (pGet m q) = true := by
  simp [pGet, opsAll, Expr.v0, hm, hq]

private theorem opsAll_boolEq {Γ} (p : O'.Op → Bool) (a b : Expr O' Γ .bool)
    (ha : opsAll p a = true) (hb : opsAll p b = true) : opsAll p (boolEq a b) = true := by
  simp [boolEq, opsAll, ha, hb]

private theorem opsAll_isSomeE {Γ} {a : Ty _} (p : O'.Op → Bool) (e : Expr O' Γ (.opt a))
    (he : opsAll p e = true) : opsAll p (isSomeE e) = true := by
  simp [isSomeE, opsAll, he]

private theorem opsAll_mSafeChE {Γ} (p : O'.Op → Bool) (Δ : ℕ) (s : Expr O' Γ mirrorTy)
    (q : Expr O' Γ .bool) (hs : opsAll p s = true) (hq : opsAll p q = true) :
    opsAll p (mSafeChE Δ s q) = true := by
  simp [mSafeChE, CryptoGames.SM.healedByE, CryptoGames.SM.mEpoch, CryptoGames.SM.mTL,
    pGet, CryptoGames.SM.leN, opsAll, Expr.v0, Expr.v1, hs, hq]

private theorem opsAll_mEpMgmtE {Γ} (p : O'.Op → Bool) (Δ qep : ℕ) (s : Expr O' Γ mirrorTy)
    (q bad : Expr O' Γ .bool) (hs : opsAll p s = true) (hq : opsAll p q = true)
    (hb : opsAll p bad = true) : opsAll p (mEpMgmtE Δ qep s q bad) = true := by
  simp [mEpMgmtE, CryptoGames.SM.sendsInE, mSafeChE, mLeakE, CryptoGames.SM.healedByE,
    CryptoGames.SM.maxOptE, CryptoGames.SM.maxN, CryptoGames.SM.leN, mMk, CryptoGames.SM.mSt, mB,
    CryptoGames.SM.mWin, mEpoch, mIdx, CryptoGames.SM.mTL, CryptoGames.SM.mTrans,
    CryptoGames.SM.mChall, CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc, CryptoGames.SM.mLeaks,
    CryptoGames.SM.mCorrs, pGet, pSet, opsAll, Expr.v0, Expr.v1, hs, hq, hb]

private theorem opsAll_mRecordE {Γ} (p : O'.Op → Bool) (Δ : ℕ) (s : Expr O' Γ mirrorTy)
    (q : Expr O' Γ .bool) (r : Expr O' Γ recTy) (isChall : Expr O' Γ .bool)
    (hs : opsAll p s = true) (hq : opsAll p q = true) (hr : opsAll p r = true)
    (hc : opsAll p isChall = true) : opsAll p (mRecordE Δ s q r isChall) = true := by
  simp [mRecordE, mSafeChE, CryptoGames.SM.healedByE, CryptoGames.SM.leN, mMk, CryptoGames.SM.mSt,
    mB, CryptoGames.SM.mWin, mEpoch, mIdx, CryptoGames.SM.mTL, CryptoGames.SM.mTrans,
    CryptoGames.SM.mChall, CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc, CryptoGames.SM.mLeaks,
    CryptoGames.SM.mCorrs, recPos, CryptoGames.SM.posIdx, pSet, pGet, opsAll, Expr.v0, Expr.v1,
    hs, hq, hr, hc]

private theorem opsAll_mAcceptE {Γ} (p : O'.Op → Bool) (Kc : ℕ) (s : Expr O' Γ mirrorTy)
    (q : Expr O' Γ .bool) (pos : Expr O' Γ posTy)
    (hs : opsAll p s = true) (hq : opsAll p q = true) (hp : opsAll p pos = true) :
    opsAll p (mAcceptE Kc s q pos) = true := by
  simp [mAcceptE, mDeleteE, mMk, CryptoGames.SM.mSt, mB, CryptoGames.SM.mWin, mEpoch, mIdx,
    CryptoGames.SM.mTL, CryptoGames.SM.mTrans, CryptoGames.SM.mChall, CryptoGames.SM.mComp,
    CryptoGames.SM.mMaxAcc, CryptoGames.SM.mLeaks, CryptoGames.SM.mCorrs,
    CryptoGames.SM.maxAccGet, CryptoGames.SM.maxAccSet, CryptoGames.SM.maxN, CryptoGames.SM.leN,
    recPos, CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
    CryptoGames.SM.posIdx, boolEq, pGet, pSet, opsAll, Expr.v0, Expr.v1, Expr.v2, hs, hq, hp]

private theorem opsAll_mChallContainsE {Γ} (p : O'.Op → Bool) (Kc : ℕ)
    (s : Expr O' Γ mirrorTy) (pos : Expr O' Γ posTy)
    (hs : opsAll p s = true) (hp : opsAll p pos = true) :
    opsAll p (mChallContainsE Kc s pos) = true := by
  simp [mChallContainsE, CryptoGames.SM.mChall, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
    CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, boolEq, opsAll, Expr.v0, Expr.v1, hs, hp]

private theorem opsAll_mAfterCorrE {Γ} (p : O'.Op → Bool) (Kc : ℕ)
    (s : Expr O' Γ mirrorTy) (q : Expr O' Γ .bool)
    (hs : opsAll p s = true) (hq : opsAll p q = true) :
    opsAll p (mAfterCorrE Kc s q) = true := by
  simp [mAfterCorrE, mLeakE, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN, CryptoGames.SM.leN, mMk,
    CryptoGames.SM.mSt, mB, CryptoGames.SM.mWin, mEpoch, mIdx, CryptoGames.SM.mTL,
    CryptoGames.SM.mTrans, CryptoGames.SM.mChall, CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc,
    CryptoGames.SM.mLeaks, CryptoGames.SM.mCorrs, recPos, CryptoGames.SM.posSender, otherE,
    boolEq, pGet, opsAll, Expr.v0, Expr.v1, Expr.v2, hs, hq]

end OpFreeLemmas

/-! ## 2. Output contract, `LeafKit`, and parametric `SmHandlerCerts` bundle -/

/-- Source-level output predicate matching `Fig8ROutBound` (plus the `tcur` tail condition on `.cr`
needed for `Fig8RMatch`). Preserved directly by `fig8AdaptR`. -/
@[expose] def SmSrcOutOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ)
    (sq : (SmSQ ℓ Pt).denote) (sr : (SmSR ℓ Pt).denote) : Prop :=
  match sq, sr with
  | .inl (.inl (.inl (.inl _))), .inl (.inl (.inl (.inl ct?))) =>
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (ct?.map (fig8CtV (ℓ := ℓ) (Pt := Pt))))
  | .inl (.inl (.inl (.inr _))), .inl (.inl (.inl (.inr ct?))) =>
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (ct?.map (fig8CtV (ℓ := ℓ) (Pt := Pt))))
  | .inl (.inl (.inr _)), .inl (.inl (.inr rr?)) =>
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q
        (.inr (.inl (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) (.opt (SmRrT ℓ Pt)) rr?)))
  | .inl (.inr _), .inl (.inr rr?) =>
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q
        (.inr (.inl (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) (.opt (SmRrT ℓ Pt)) rr?)))
  | .inr _, .inr st? =>
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (st?.map (fig8StV (ℓ := ℓ))))) ∧
        ∀ p rk vs? vrTbl γv cur? tc,
          st?.map (fig8StV (ℓ := ℓ)) = some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
          ∀ k > tc, vrTbl k = none
  | _, _ => False

/-- Dynamic-work budget of `simSendC` (`realEpoch = none` uses only `.tr`; `some i` may invoke
`SMOp.blank` once and either `.ch` or `.tr`). -/
@[expose] def smSendBudget (Btr Bch Bblank : ℕ) : Option ℕ → ℕ
  | none => Btr
  | some _ => Bblank + max Bch Btr

/-- Dynamic-work budget of `simHandleC` (the maximum across all 5 query arms). -/
@[expose] def smHandleBudget (q Btr Bch Bdl Bij Bcr BptEq Blct Bblank : ℕ)
    (realEpoch : Option ℕ) : ℕ :=
  max (max (max Btr (smSendBudget Btr Bch Bblank realEpoch)) (Bdl + q * (BptEq + Blct)))
    (max Bij Bcr)

/-- Admissibility of `SMOp.blank` inside `smLeafKit` (fits unconditionally whenever `64 ≤ w ≤ 192`
and `ℓ < 10 ^ 6`). -/
@[expose] def smBlankLeafKit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    LeafKit (I := withAtomicSmp (fig8SmIface ℓ Pt)) w (aEnc ℓ Pt)
      (smPureAuxBundle ℓ Pt C Dh encPt encT lam) (toDenSM ℓ Pt) :=
  smLeafKit w (aEnc ℓ Pt) idOf (fun _ o _ => o = SMOp.blank) fun aux o x ho => by
    subst ho
    exact smBlankExpr_fits hw64 hw192 hℓ (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) _ x) aux

/-- Full **interface-parametric, budget-parametric** certificate bundle for the non-DF Theorem 1
simulator handlers (`challSim` and `privRedB`). Holds zero frozen constant references. -/
structure SmHandlerCerts {ℓ w n q qep B₀ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (idOf : Party → IdentityKey)
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop)
    (QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256) → Prop)
    (QDlOk QIjOk : Bool × Fig8C Pt → Prop) (QCrOk : Bool → Prop)
    (Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp : ℕ) : Prop where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hℓ : ℓ < 10 ^ 6
  reg : SmMirrorRegime w q qep B₀
  hBit : Wd.s UniformSamplerTag.bool () ≤ Bsmp
  hBlankW : Wd.f (.inl (.inl (.inl (.inl AtomicPureOp.plainDefault)))) () ≤ Bblank
  hPtEq : ∀ x : Pt × Pt,
    Wd.q (ptEqTag (W := Fig8G Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt)) x ≤ BptEq
  hMsgTr : ∀ p m r, QTrOk (p, m, r) → MsgOK m
  hMsgCh : ∀ p m₀ m₁ r, QChOk (p, m₀, m₁, r) → MsgOK m₀ ∧ MsgOK m₁
  hBlankTr : ∀ p m₀ m₁ r (b : Bool), QChOk (p, m₀, m₁, r) →
    QTrOk (p, (if b then m₁ else m₀), r) ∧
      QTrOk (p, lBlank ℓ (if b then m₁ else m₀), r)
  hBlankCh : ∀ p m₀ m₁ r (b : Bool), QChOk (p, m₀, m₁, r) →
    QChOk (p, lBlank ℓ (if b then m₁ else m₀), (if b then m₁ else m₀), r)
  hTrQ : ∀ p m r, QTrOk (p, m, r) →
    Wd.q (.inr (.inr ReductionDsl.SMTag.tr))
      (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .tr) (p, m, r)) ≤ Btr
  hTrA : ∀ p m r y, QTrOk (p, m, r) →
    A (.inr (.inr ReductionDsl.SMTag.tr))
      (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmSrcIface ℓ Pt).dom .tr) (p, m, r)) y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .tr) y ∧
      (∀ c, y = some (fig8CtV c) → CtOK c) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y)
  hChQ : ∀ p m₀ m₁ r, QChOk (p, m₀, m₁, r) →
    Wd.q (.inr (.inr ReductionDsl.SMTag.ch))
      (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        ((SmSrcIface ℓ Pt).dom .ch) (p, m₀, m₁, r)) ≤ Bch
  hChA : ∀ p m₀ m₁ r y, QChOk (p, m₀, m₁, r) →
    A (.inr (.inr ReductionDsl.SMTag.ch))
      (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmSrcIface ℓ Pt).dom .ch) (p, m₀, m₁, r)) y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .ch) y ∧
      (∀ c, y = some (fig8CtV c) → CtOK c) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y)
  hDlQ : ∀ p c, QDlOk (p, c) →
    Wd.q (.inr (.inr ReductionDsl.SMTag.dl))
      (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmSrcIface ℓ Pt).dom .dl) (p, c)) ≤ Bdl
  hDlA : ∀ p c y, QDlOk (p, c) →
    A (.inr (.inr ReductionDsl.SMTag.dl))
      (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmSrcIface ℓ Pt).dom .dl) (p, c)) y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .dl) y ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y))
  hLctEq : ∀ c₁ c₂, CtOK c₁ → (∃ p, QDlOk (p, c₂)) →
    LctEqOK hw0 Wd (toDenSM ℓ Pt CryptoGames.SM.SMSort.ct c₁) (toDenSM ℓ Pt CryptoGames.SM.SMSort.ct c₂) Blct
  hIjQ : ∀ p c, QIjOk (p, c) →
    Wd.q (.inr (.inr ReductionDsl.SMTag.ij))
      (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmSrcIface ℓ Pt).dom .ij) (p, c)) ≤ Bij
  hIjA : ∀ p c y, QIjOk (p, c) →
    A (.inr (.inr ReductionDsl.SMTag.ij))
      (toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((SmSrcIface ℓ Pt).dom .ij) (p, c)) y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .ij) y ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) ∧
      ∀ t' i' m, y = some (.inr (t', i', m)) → t' ≤ B₀ ∧ i' ≤ B₀
  hCrQ : ∀ p, QCrOk p →
    Wd.q (.inr (.inr ReductionDsl.SMTag.cr)) p ≤ Bcr
  hCrA : ∀ p y, QCrOk p →
    A (.inr (.inr ReductionDsl.SMTag.cr)) p y →
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod .cr) y ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr y)) ∧
      ∀ pr rk vs? vrTbl γv cur? tc,
        y = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
        ∀ k > tc, vrTbl k = none

/-- Incoming source query admissibility relation matching the 5 `SQ` arms. -/
@[expose] def SmQOk {ℓ : ℕ} {Pt : Type}
    (QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop)
    (QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256) → Prop)
    (QDlOk QIjOk : Bool × Fig8C Pt → Prop) (QCrOk : Bool → Prop)
    (sq : (SmSQ ℓ Pt).denote) : Prop :=
  match sq with
  | .inl (.inl (.inl (.inl qTr))) => QTrOk qTr
  | .inl (.inl (.inl (.inr qCh))) => QChOk qCh
  | .inl (.inl (.inr qDl)) => QDlOk qDl
  | .inl (.inr qIj) => QIjOk qIj
  | .inr p => QCrOk p

/-! ## 3. Local `SrcLeaf`, query, and mirror helpers -/

section Handlers

variable {ℓ w n q qep B₀ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))}
  {idOf : Party → IdentityKey}
  {MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop} {CtOK : Fig8C Pt → Prop}
  {QTrOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256) → Prop}
  {QChOk : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
    Option (BitVec 256) → Prop}
  {QDlOk QIjOk : Bool × Fig8C Pt → Prop} {QCrOk : Bool → Prop}
  {Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp : ℕ}

local notation "TOVAL" => toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
local notation "SINV" => SrcInv (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
local notation "SPOST" => SrcPost (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt) (fSortSM ℓ Pt) (toDenSM ℓ Pt)
local notation "SOK" => SrcOK K decT hw0 (aEnc ℓ Pt) A Wd (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
local notation "HC" => SmHandlerCerts (n := n) (q := q) (qep := qep) (B₀ := B₀) hw0 A Wd idOf MsgOK
  CtOK QTrOk QChOk QDlOk QIjOk QCrOk Btr Bch Bdl Bij Bcr BptEq Blct Bblank Bsmp
local notation "Mty" => mirrorTy (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
  (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit) (C := Fig8C Pt)
local notation "KIT" hc:max => smBlankLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
  (lam := lam) idOf (SmHandlerCerts.hw64 hc) (SmHandlerCerts.hw192 hc) (SmHandlerCerts.hℓ hc)

omit [BitCodec Pt] in
private theorem liftQFree_of_opFree {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
    (e : Expr (fig8SmOpsShallow ℓ Pt) Γ t) (hfree : opsAll (fun _ => false) e = true) :
    LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) e) :=
  liftQFree_compilePureAuxExpr_of (W := Fig8G Pt ℓ) (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (fun _ => false) (fun _ h => by cases h) e hfree

private theorem get_zero_eq {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl

private theorem get_succ_eq {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (v : ReductionDsl.Var Γ b) (ρ : Env (a :: Γ)) :
    ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl

private theorem srcFitsW_isSomeE {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    {w : ℕ} {OpOK : (o : O.Op) → (O.dom o).denote → Prop}
    (e : Expr O Γ (.opt t)) (ρ : Env Γ) (h : srcFitsW w OpOK e ρ) :
    srcFitsW w OpOK (isSomeE e) ρ :=
  ⟨h, by cases e.eval ρ <;> trivial⟩

attribute [local simp] get_zero_eq get_succ_eq

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem toVal_optCt_eq (ct? : Option (Fig8C Pt)) :
    TOVAL (.opt (.base CryptoGames.SM.SMSort.ct)) ct? = ct?.map (fig8CtV (Pt := Pt)) := by
  cases ct? <;> rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem toVal_optSt_eq (st? : Option (Fig8St Pt)) :
    TOVAL (.opt (.base CryptoGames.SM.SMSort.st)) st? = st?.map (fig8StV (ℓ := ℓ)) := by
  cases st? <;> rfl

private theorem macroWork_blank_le (hc : HC) (aux : (SmAuxT ℓ Pt).denote)
    (m : LibsignalMsgPublicPart × Plain ℓ) :
    macroWork (smPureAuxBundle ℓ Pt C Dh encPt encT lam) (toDenSM ℓ Pt) aux
      (fun o x => Wd.f (.inl (.inl o)) x) SMOp.blank m ≤ Bblank := by
  change exprWork (fun o x => Wd.f (.inl (.inl o)) x) (smOpMacro ℓ Pt C Dh encPt encT lam SMOp.blank)
    (.cons (TOVAL (.base CryptoGames.SM.SMSort.msg) m) (.cons aux .nil)) ≤ Bblank
  rw [smBlankExpr_work]; exact hc.hBlankW

private theorem leaf0 (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {e : Expr (fig8SmOpsShallow ℓ Pt) Γ t}
    (hfree : opsAll (fun _ => false) e = true)
    (hfit : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ srcFitsW w (fun o _ => o = SMOp.blank) e ρs) :
    SrcLeaf K decT hw0 Wd (KIT hc) R e 0 :=
  srcLeaf_opFree (KIT hc) (liftQFree_of_opFree e hfree) hfree hfit

private theorem ret_src0 (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop} {S : (SmAuxT ℓ Pt).denote → Env Γ → t.denote → Prop}
    {e : Expr (fig8SmOpsShallow ℓ Pt) Γ t} (hfree : opsAll (fun _ => false) e = true)
    (hfit : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ srcFitsW w (fun o _ => o = SMOp.blank) e ρs)
    (hpost : ∀ aux ρs, R aux ρs → S aux ρs (e.eval ρs)) :
    SOK (SINV R) (.ret (I := SmSrcIface ℓ Pt) e) (SPOST R S) 0 :=
  ChallSimDFHandlerSrcOK.SrcOK.ret_src (KIT hc) (leaf0 hc hfree hfit) hpost

private theorem query_tr_src (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {e : Expr (fig8SmOpsShallow ℓ Pt) Γ ((SmSrcIface ℓ Pt).dom SMTag.tr)} {Be : ℕ}
    (hL : SrcLeaf K decT hw0 Wd (KIT hc) R e Be) (hpre : ∀ aux ρs, R aux ρs → QTrOk (e.eval ρs)) :
    SOK (SINV R) (.query (I := SmSrcIface ℓ Pt) SMTag.tr e)
      (SPOST R (fun _ _ (ct? : Option (Fig8C Pt)) => (∀ c, ct? = some c → CtOK c) ∧
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (ct?.map (fig8CtV (Pt := Pt)))))) (Be + Btr) :=
  ChallSimDFHandlerSrcOK.SrcOK.query_src (KIT hc) SMTag.tr (e := e)
    (QPre := fun x _ => ∃ d, x = TOVAL ((SmSrcIface ℓ Pt).dom SMTag.tr) d ∧ QTrOk d)
    (QPost := fun _ _ y => (∀ c, y = some (fig8CtV c) → CtOK c) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y)) hL
    (sessOK_callQueryVar (W := Fig8G Pt ℓ) (I := withAtomicSmp (fig8SmIface ℓ Pt))
      (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ ReductionDsl.SMTag.tr
      (QPre := fun x _ => ∃ d, x = TOVAL ((SmSrcIface ℓ Pt).dom SMTag.tr) d ∧ QTrOk d)
      (QPost := fun _ _ y => (∀ c, y = some (fig8CtV c) → CtOK c) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y))
      (fun _ _ ⟨⟨p, m, r⟩, hx, hd⟩ => hx ▸ hc.hTrQ p m r hd)
      (fun _ _ y ⟨⟨p, m, r⟩, hx, hd⟩ hy => hc.hTrA p m r y hd (hx ▸ hy)))
    (fun aux ρs hR => ⟨e.eval ρs, rfl, hpre aux ρs hR⟩)
    (fun _ _ y _ hy => by
      obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmSrcIface ℓ Pt).cod SMTag.tr) y
      rw [toVal_optCt_eq] at hy
      exact ⟨v, rfl, fun c h => hy.1 c (by subst h; rfl), hy.2⟩)

private theorem query_ch_src (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {e : Expr (fig8SmOpsShallow ℓ Pt) Γ ((SmSrcIface ℓ Pt).dom SMTag.ch)} {Be : ℕ}
    (hL : SrcLeaf K decT hw0 Wd (KIT hc) R e Be) (hpre : ∀ aux ρs, R aux ρs → QChOk (e.eval ρs)) :
    SOK (SINV R) (.query (I := SmSrcIface ℓ Pt) SMTag.ch e)
      (SPOST R (fun _ _ (ct? : Option (Fig8C Pt)) => (∀ c, ct? = some c → CtOK c) ∧
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (ct?.map (fig8CtV (Pt := Pt)))))) (Be + Bch) :=
  ChallSimDFHandlerSrcOK.SrcOK.query_src (KIT hc) SMTag.ch (e := e)
    (QPre := fun x _ => ∃ d, x = TOVAL ((SmSrcIface ℓ Pt).dom SMTag.ch) d ∧ QChOk d)
    (QPost := fun _ _ y => (∀ c, y = some (fig8CtV c) → CtOK c) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y)) hL
    (sessOK_callQueryVar (W := Fig8G Pt ℓ) (I := withAtomicSmp (fig8SmIface ℓ Pt))
      (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ ReductionDsl.SMTag.ch
      (QPre := fun x _ => ∃ d, x = TOVAL ((SmSrcIface ℓ Pt).dom SMTag.ch) d ∧ QChOk d)
      (QPost := fun _ _ y => (∀ c, y = some (fig8CtV c) → CtOK c) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl y))
      (fun _ _ ⟨⟨p, m₀, m₁, r⟩, hx, hd⟩ => hx ▸ hc.hChQ p m₀ m₁ r hd)
      (fun _ _ y ⟨⟨p, m₀, m₁, r⟩, hx, hd⟩ hy => hc.hChA p m₀ m₁ r y hd (hx ▸ hy)))
    (fun aux ρs hR => ⟨e.eval ρs, rfl, hpre aux ρs hR⟩)
    (fun _ _ y _ hy => by
      obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmSrcIface ℓ Pt).cod SMTag.ch) y
      rw [toVal_optCt_eq] at hy
      exact ⟨v, rfl, fun c h => hy.1 c (by subst h; rfl), hy.2⟩)

private theorem query_dl_src (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {e : Expr (fig8SmOpsShallow ℓ Pt) Γ ((SmSrcIface ℓ Pt).dom SMTag.dl)} {Be : ℕ}
    (hL : SrcLeaf K decT hw0 Wd (KIT hc) R e Be) (hpre : ∀ aux ρs, R aux ρs → QDlOk (e.eval ρs)) :
    SOK (SINV R) (.query (I := SmSrcIface ℓ Pt) SMTag.dl e)
      (SPOST R (fun _ _ (rr? : (SmRrT ℓ Pt).opt.denote) =>
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) rr?))))) (Be + Bdl) :=
  ChallSimDFHandlerSrcOK.SrcOK.query_src (KIT hc) SMTag.dl (e := e)
    (QPre := fun x _ => ∃ d, x = TOVAL ((SmSrcIface ℓ Pt).dom SMTag.dl) d ∧ QDlOk d)
    (QPost := fun _ _ y => Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y))) hL
    (sessOK_callQueryVar (W := Fig8G Pt ℓ) (I := withAtomicSmp (fig8SmIface ℓ Pt))
      (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ ReductionDsl.SMTag.dl
      (QPre := fun x _ => ∃ d, x = TOVAL ((SmSrcIface ℓ Pt).dom SMTag.dl) d ∧ QDlOk d)
      (QPost := fun _ _ y => Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)))
      (fun _ _ ⟨⟨p, c⟩, hx, hd⟩ => hx ▸ hc.hDlQ p c hd)
      (fun _ _ y ⟨⟨p, c⟩, hx, hd⟩ hy => hc.hDlA p c y hd (hx ▸ hy)))
    (fun aux ρs hR => ⟨e.eval ρs, rfl, hpre aux ρs hR⟩)
    (fun _ _ y _ hy => by
      obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmSrcIface ℓ Pt).cod SMTag.dl) y
      exact ⟨v, rfl, hy⟩)

private theorem query_ij_src (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {e : Expr (fig8SmOpsShallow ℓ Pt) Γ ((SmSrcIface ℓ Pt).dom SMTag.ij)} {Be : ℕ}
    (hL : SrcLeaf K decT hw0 Wd (KIT hc) R e Be) (hpre : ∀ aux ρs, R aux ρs → QIjOk (e.eval ρs)) :
    SOK (SINV R) (.query (I := SmSrcIface ℓ Pt) SMTag.ij e)
      (SPOST R (fun _ _ (rr? : (SmRrT ℓ Pt).opt.denote) =>
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) rr?))) ∧
        ∀ t' i' m, TOVAL (.opt (SmRrT ℓ Pt)) rr? = some (.inr (t', i', m)) → t' ≤ B₀ ∧ i' ≤ B₀)) (Be + Bij) :=
  ChallSimDFHandlerSrcOK.SrcOK.query_src (KIT hc) SMTag.ij (e := e)
    (QPre := fun x _ => ∃ d, x = TOVAL ((SmSrcIface ℓ Pt).dom SMTag.ij) d ∧ QIjOk d)
    (QPost := fun _ _ y => Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) ∧
      ∀ t' i' m, y = some (.inr (t', i', m)) → t' ≤ B₀ ∧ i' ≤ B₀) hL
    (sessOK_callQueryVar (W := Fig8G Pt ℓ) (I := withAtomicSmp (fig8SmIface ℓ Pt))
      (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ ReductionDsl.SMTag.ij
      (QPre := fun x _ => ∃ d, x = TOVAL ((SmSrcIface ℓ Pt).dom SMTag.ij) d ∧ QIjOk d)
      (QPost := fun _ _ y => Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y)) ∧
        ∀ t' i' m, y = some (.inr (t', i', m)) → t' ≤ B₀ ∧ i' ≤ B₀)
      (fun _ _ ⟨⟨p, c⟩, hx, hd⟩ => hx ▸ hc.hIjQ p c hd)
      (fun _ _ y ⟨⟨p, c⟩, hx, hd⟩ hy => hc.hIjA p c y hd (hx ▸ hy)))
    (fun aux ρs hR => ⟨e.eval ρs, rfl, hpre aux ρs hR⟩)
    (fun _ _ y _ hy => by
      obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmSrcIface ℓ Pt).cod SMTag.ij) y
      exact ⟨v, rfl, hy⟩)

private theorem query_cr_src (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {e : Expr (fig8SmOpsShallow ℓ Pt) Γ ((SmSrcIface ℓ Pt).dom SMTag.cr)} {Be : ℕ}
    (hL : SrcLeaf K decT hw0 Wd (KIT hc) R e Be) (hpre : ∀ aux ρs, R aux ρs → QCrOk (e.eval ρs)) :
    SOK (SINV R) (.query (I := SmSrcIface ℓ Pt) SMTag.cr e)
      (SPOST R (fun _ _ (st? : Option (Fig8St Pt)) =>
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (st?.map (fig8StV (ℓ := ℓ))))) ∧
        ∀ pr rk vs? vrTbl γv cur? tc,
          st?.map (fig8StV (ℓ := ℓ)) = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
          ∀ k > tc, vrTbl k = none)) (Be + Bcr) :=
  ChallSimDFHandlerSrcOK.SrcOK.query_src (KIT hc) SMTag.cr (e := e)
    (QPre := fun x _ => QCrOk x)
    (QPost := fun _ _ y => Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr y)) ∧
      ∀ pr rk vs? vrTbl γv cur? tc,
        y = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) → ∀ k > tc, vrTbl k = none) hL
    (sessOK_callQueryVar (W := Fig8G Pt ℓ) (I := withAtomicSmp (fig8SmIface ℓ Pt))
      (fSortSM ℓ Pt) (SmAuxT ℓ Pt) Γ ReductionDsl.SMTag.cr
      (QPre := fun x _ => QCrOk x)
      (QPost := fun _ _ y => Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr y)) ∧
        ∀ pr rk vs? vrTbl γv cur? tc,
          y = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) → ∀ k > tc, vrTbl k = none)
      (fun x _ hd => hc.hCrQ x hd)
      (fun x _ y hd hy => hc.hCrA x y hd hy))
    (fun aux ρs hR => hpre aux ρs hR)
    (fun _ _ y _ hy => by
      obtain ⟨v, rfl⟩ := toVal_surj_sm ((SmSrcIface ℓ Pt).cod SMTag.cr) y
      rw [toVal_optSt_eq] at hy
      exact ⟨v, rfl, hy⟩)

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
private theorem epMgmt_of_eval {Γ : List (Ty (SmSrcSig ℓ Pt))} {a : Ty (SmSrcSig ℓ Pt)}
    {st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {eS : Expr (fig8SmOpsShallow ℓ Pt) Γ Mty} {eP : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool}
    {eOpt : Expr (fig8SmOpsShallow ℓ Pt) Γ (.opt a)} {ρs : Env Γ} {v : (Mty).denote}
    (hs : eS.eval ρs = mirrorEnc st)
    (hep : (mEpMgmtE 3 qep eS eP (isSomeE eOpt)).eval ρs = some v) :
    ∃ s₁, st.epMgmt 3 qep (partyDec (eP.eval ρs)) (eOpt.eval ρs).isSome = some s₁ ∧
      mirrorEnc s₁ = v := by
  have hbad : (isSomeE eOpt).eval ρs = (eOpt.eval ρs).isSome := by
    cases h : eOpt.eval ρs <;> simp [isSomeE, Expr.eval, h]
  have hev := mEpMgmtE_eval 3 qep eS eP (isSomeE eOpt) ρs st (partyDec (eP.eval ρs)) hs
    (partyEnc_partyDec _).symm
  rw [hbad] at hev
  exact Option.map_eq_some_iff.mp (hev.symm.trans hep)

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
private theorem mIdx_pGet_eval {Γ : List (Ty (SmSrcSig ℓ Pt))}
    {s₁ : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {eS : Expr (fig8SmOpsShallow ℓ Pt) Γ Mty} {eP : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool}
    {ρs : Env Γ} (hs : eS.eval ρs = mirrorEnc s₁) :
    (pGet (mIdx eS) eP).eval ρs = s₁.idx (partyDec (eP.eval ρs)) := by
  have hp : eP.eval ρs = partyEnc (partyDec (eP.eval ρs)) := (partyEnc_partyDec _).symm
  simp only [pGet, mIdx, Expr.eval, Expr.v0, get_zero_eq, envHd]
  rw [hs, hp]
  cases partyDec (eP.eval ρs) <;> rfl

private theorem bind_pair_sa (hc : HC) {Γ : List (Ty (SmSrcSig ℓ Pt))} {a t : Ty (SmSrcSig ℓ Pt)}
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    {S : (SmAuxT ℓ Pt).denote → Env Γ → t.denote → Prop} {B : ℕ}
    {s : Expr (fig8SmOpsShallow ℓ Pt) Γ Mty} {arg : Expr (fig8SmOpsShallow ℓ Pt) Γ a}
    {k : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt) (.prod Mty a :: Γ) t}
    (hs0 : opsAll (fun _ => false) s = true) (ha0 : opsAll (fun _ => false) arg = true)
    (hfit : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      srcFitsW w (fun o _ => o = SMOp.blank) s ρs ∧ srcFitsW w (fun o _ => o = SMOp.blank) arg ρs)
    (hk : SOK (SINV (fun aux ρ' => R aux (envTl ρ') ∧ envHd ρ' = (s.eval (envTl ρ'), arg.eval (envTl ρ'))))
      k (SPOST (fun aux ρ' => R aux (envTl ρ') ∧ envHd ρ' = (s.eval (envTl ρ'), arg.eval (envTl ρ')))
        (fun aux ρ' v => S aux (envTl ρ') v)) B) :
    SOK (SINV R) (.bind (.ret (.pair s arg)) k) (SPOST R S) B :=
  (ChallSimDFHandlerSrcOK.SrcOK.bind_src
    (ret_src0 hc (e := .pair s arg) (S := fun _ ρs v => v = (s.eval ρs, arg.eval ρs))
      (by dsimp only [opsAll]; rw [hs0, ha0]; rfl) hfit (fun _ _ _ => rfl)) hk).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-! ## 4. Individual handler `SrcOK` derivations -/

/-- **`simInitC`** (`SMSamp.bit` followed by returning the initial mirror state at fuel `q`). -/
theorem simInitC_srcOK (hc : HC) :
    SOK (SINV (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B)))
      (simInitC (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none))
      (SPOST (fun aux (_ : Env [.unit]) => aux = (idOf .A, idOf .B))
        (fun _ _ (v : Unit × (Mty).denote) => ∃ st, v.2 = mirrorEnc st ∧
          MirrorReach MsgOK CtOK B₀ qep q q st)) Bsmp := by
  have h0 : Fits w 0 := fits_mono' (Nat.zero_le _) hc.reg.h2
  unfold simInitC
  refine (ChallSimDFHandlerSrcOK.SrcOK.bind_src
    (srcOK_sample_smBit (A := A) (Wd := Wd) (enc := aEnc ℓ Pt) hc.hBit)
    (ret_src0 hc (by simp [mMk, opsAll, Expr.v0])
      (fun _ _ ⟨haux, _⟩ => ⟨haux, by simp [srcFitsW, mMk, h0, Expr.v0]⟩)
      (fun _ ρs _ => by cases ρs with | cons b tl => exact ⟨{ st := fun _ => (), b := b }, rfl, MirrorReach.init b⟩))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`simSendC`**, parametric in `realEpoch : Option ℕ`:
* `none` (`challSim`, `#40`): issues `SMTag.tr (p, mb, r)`, budget `Btr`.
* `some i` (`privRedB i`, `#41`): branches on `ep == i` (`SMTag.ch` vs `SMTag.tr` using
  `SMOp.blank`), budget `Bblank + max Bch Btr`. -/
theorem simSendC_srcOK (hc : HC)
    (realEpoch : Option ℕ) (hEp : ∀ i, realEpoch = some i → Fits w i)
    {Γ : List (Ty (SmSrcSig ℓ Pt))}
    (p : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool) (ep : Expr (fig8SmOpsShallow ℓ Pt) Γ .nat)
    (mb : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base CryptoGames.SM.SMSort.msg)) (r : Expr (fig8SmOpsShallow ℓ Pt) Γ (.opt (.base CryptoGames.SM.SMSort.coins)))
    (hp0 : opsAll (fun _ => false) p = true) (hep0 : opsAll (fun _ => false) ep = true)
    (hmb0 : opsAll (fun _ => false) mb = true) (hr0 : opsAll (fun _ => false) r = true)
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hRaux : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      srcFitsW w (fun o _ => o = SMOp.blank) p ρs ∧ srcFitsW w (fun o _ => o = SMOp.blank) ep ρs ∧
      srcFitsW w (fun o _ => o = SMOp.blank) mb ρs ∧ srcFitsW w (fun o _ => o = SMOp.blank) r ρs)
    (hQtr : ∀ aux ρs, R aux ρs →
      QTrOk (p.eval ρs, mb.eval ρs, r.eval ρs) ∧
      (realEpoch.isSome → QTrOk (p.eval ρs, lBlank ℓ (mb.eval ρs), r.eval ρs) ∧
        QChOk (p.eval ρs, lBlank ℓ (mb.eval ρs), mb.eval ρs, r.eval ρs))) :
    SOK (SINV R)
      (simSendC (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
        realEpoch p ep mb r)
      (SPOST R (fun _ _ (ct? : Option (Fig8C Pt)) =>
        (∀ c, ct? = some c → CtOK c) ∧
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (ct?.map (fig8CtV (ℓ := ℓ) (Pt := Pt))))))
      (smSendBudget Btr Bch Bblank realEpoch) := by
  have hFreeSub : ∀ {Γ' : List (Ty (SmSrcSig ℓ Pt))} {t : Ty (SmSrcSig ℓ Pt)}
      (e : Expr (fig8SmOpsShallow ℓ Pt) Γ' t),
      opsAll (fun _ => false) e = true → opsAll smLiftQFreeOp e = true := by
    intro Γ' t e he
    induction e with
    | op _ _ _ => simp only [opsAll, Bool.false_and, Bool.false_eq_true] at he
    | var _ | unit | bool _ | nat _ | none | nil => rfl
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
    | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
    | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
    | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
    | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
    | mapB _ _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
        simp only [opsAll, Bool.and_eq_true] at he ⊢; exact ⟨iha he.1, ihb he.2⟩
    | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
    | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
        simp only [opsAll, Bool.and_eq_true] at he ⊢; exact ⟨⟨iha he.1.1, ihb he.1.2⟩, ihc he.2⟩
  cases realEpoch with
  | none =>
      unfold simSendC smSendBudget
      exact (query_tr_src hc (e := .pair p (.pair mb r))
        (leaf0 hc (by simp [opsAll, hp0, hmb0, hr0]) fun aux ρs hR =>
          ⟨(hRaux aux ρs hR).1, ⟨(hRaux aux ρs hR).2.1, (hRaux aux ρs hR).2.2.2.1, (hRaux aux ρs hR).2.2.2.2⟩⟩)
        (fun aux ρs hR => (hQtr aux ρs hR).1)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  | some i =>
      have hiF : Fits w i := hEp i rfl
      unfold simSendC smSendBudget
      refine (ChallSimDFHandlerSrcOK.SrcOK.ite_src (KIT hc)
        (leaf0 hc (e := .eqN ep (.nat i)) (by simp [opsAll, hep0]) fun aux ρs hR => ⟨(hRaux aux ρs hR).1, ⟨(hRaux aux ρs hR).2.2.1, hiF⟩⟩)
        ((query_ch_src hc
          (⟨liftQFree_sm _ (by simp [opsAll, smLiftQFreeOp, hFreeSub _ hp0, hFreeSub _ hmb0, hFreeSub _ hr0]),
            fun aux ρs ⟨hR, _⟩ => ⟨(hRaux aux ρs hR).1,
              ⟨(hRaux aux ρs hR).2.1, ⟨(hRaux aux ρs hR).2.2.2.1, rfl⟩,
                (hRaux aux ρs hR).2.2.2.1, (hRaux aux ρs hR).2.2.2.2⟩, by
              simp only [exprWork, exprWork_eq_zero_of_opFree _ p hp0,
                exprWork_eq_zero_of_opFree _ mb hmb0, exprWork_eq_zero_of_opFree _ r hr0, zero_add, add_zero]
              exact macroWork_blank_le hc aux (mb.eval ρs)⟩⟩)
          (fun aux ρs ⟨hR, _⟩ => ((hQtr aux ρs hR).2 rfl).2)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (Nat.add_le_add_left (le_max_left _ _) _))
        ((query_tr_src hc
          (⟨liftQFree_sm _ (by simp [opsAll, smLiftQFreeOp, hFreeSub _ hp0, hFreeSub _ hep0, hFreeSub _ hmb0, hFreeSub _ hr0]),
            fun aux ρs ⟨hR, _⟩ => ⟨(hRaux aux ρs hR).1,
              ⟨(hRaux aux ρs hR).2.1,
                ⟨⟨(hRaux aux ρs hR).2.2.1, hiF⟩, by
                  split
                  · exact ⟨(hRaux aux ρs hR).2.2.2.1, rfl⟩
                  · exact (hRaux aux ρs hR).2.2.2.1⟩,
                (hRaux aux ρs hR).2.2.2.2⟩, by
              simp only [exprWork, exprWork_eq_zero_of_opFree _ p hp0, exprWork_eq_zero_of_opFree _ ep hep0,
                exprWork_eq_zero_of_opFree _ mb hmb0, exprWork_eq_zero_of_opFree _ r hr0, zero_add, add_zero]
              exact max_le (macroWork_blank_le hc aux (mb.eval ρs)) (Nat.zero_le _)⟩⟩)
          (fun aux ρs ⟨hR, _⟩ => by
            by_cases hlt : ep.eval ρs < i
            · simpa [Expr.eval, hlt, fig8SmOpsShallow, CryptoGames.SM.smOps] using ((hQtr aux ρs hR).2 rfl).1
            · simpa [Expr.eval, hlt] using (hQtr aux ρs hR).1)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (Nat.add_le_add_left (le_max_right _ _) _))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- **`simTransmitC`**, consuming fuel from `k + 1` down to `k`. -/
theorem simTransmitC_srcOK (hc : HC)
    (k : ℕ) (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hreach : MirrorReach MsgOK CtOK B₀ qep q (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))}
    (s : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (arg : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.prod (.base CryptoGames.SM.SMSort.msg) (.opt (.base CryptoGames.SM.SMSort.coins)))))
    (hs0 : opsAll (fun _ => false) s = true) (ha0 : opsAll (fun _ => false) arg = true)
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QTrOk (arg.eval ρs) ∧
      srcFitsW w (fun o _ => o = SMOp.blank) s ρs ∧ srcFitsW w (fun o _ => o = SMOp.blank) arg ρs) :
    SOK (SINV R)
      (simTransmitC (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
        3 qep s arg)
      (SPOST R (fun _ _ (v : Option (Fig8C Pt) × (Mty).denote) =>
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (v.1.map (fig8CtV (Pt := Pt)))) ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st')) Btr := by
  unfold simTransmitC
  refine bind_pair_sa hc hs0 ha0 (fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2.2.2⟩) ?_
  refine (ChallSimDFHandlerSrcOK.SrcOK.bind_src (Bk := 0)
    (query_tr_src hc (e := .snd .v0)
      (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨h, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (fun aux ρs' ⟨h, heq⟩ => by cases ρs'; simp only [Expr.eval, Expr.v0, envHd, envTl, get_zero_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.2.1))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine (ChallSimDFHandlerSrcOK.SrcOK.caseOpt_src (KIT hc) (Bb := 0)
    (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ hp => by rcases hp with ⟨⟨h, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
    (ret_src0 hc (by simp [opsAll, Expr.v1])
      (fun aux _ hp => by rcases hp with ⟨⟨⟨h, _⟩, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v1]⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨h, heq⟩, _⟩, _⟩
        exact ⟨fig8ROutBound_inl_none w n q, st,
          by simpa [Expr.eval, Expr.v1] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl ρs')).1 = mirrorEnc st),
          hreach.mono (Nat.le_succ k)⟩)) ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine (ChallSimDFHandlerSrcOK.SrcOK.caseOpt_src (KIT hc) (Bb := 0)
    (leaf0 hc
      (opsAll_mEpMgmtE _ 3 qep _ _ _ (by simp [opsAll, Expr.v2]) (by simp [opsAll, Expr.v2]) (opsAll_isSomeE _ _ (by simp [opsAll, Expr.v2])))
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨h, heq⟩, _⟩, _⟩
        exact ⟨(hR aux _ h).1,
          srcFitsW_mEpMgmtE_sm hc.reg hreach
            (by rcases ρs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; simp only [Expr.eval, Expr.v2, envHd, envTl, get_zero_eq, get_succ_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1)
            (by simp [srcFitsW, Expr.v2]) (by simp [srcFitsW, Expr.v2]) (srcFitsW_isSomeE _ _ (by simp [srcFitsW, Expr.v2]))⟩))
    (ret_src0 hc (by simp [opsAll, Expr.v0, Expr.v2])
      (fun aux _ hp => by rcases hp with ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0, Expr.v2]⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, _⟩
        have hct : envHd (envTl ρs') = some (envHd ρs') := by simpa [Expr.eval, Expr.v0] using hsome
        have hbd := hres.2; rw [hct] at hbd
        exact ⟨by simpa [Expr.eval, Expr.v0] using hbd, st,
          by simpa [Expr.eval, Expr.v2] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl (envTl ρs'))).1 = mirrorEnc st),
          hreach.mono (Nat.le_succ k)⟩))
    (ret_src0 hc
      (by
        simp only [opsAll, Bool.and_eq_true]
        exact ⟨by simp [opsAll, Expr.v1],
          opsAll_mRecordE _ 3 _ _ _ _ (by simp [opsAll, Expr.v0]) (by simp [opsAll, Expr.v3])
            (by simp [opsAll, pGet, mEpoch, mIdx, Expr.v0, Expr.v1, Expr.v3]) (by simp [opsAll])⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, hep⟩
        obtain ⟨s₁, hs₁, hs₁Enc⟩ := epMgmt_of_eval (st := st) (qep := qep)
          (by simpa [Expr.eval, Expr.v2] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl (envTl (envTl ρs')))).1 = mirrorEnc st)) hep
        have hreach1 := hreach.epMgmt hs₁
        refine ⟨(hR aux _ h).1, trivial, srcFitsW_mRecordE_sm hc.reg hreach1 (by simpa [Expr.eval, Expr.v0] using hs₁Enc.symm)
          (by simp [srcFitsW, Expr.v0]) (by simp [srcFitsW, Expr.v3])
          ⟨⟨trivial, srcFitsW_pGet (by simp [srcFitsW, mEpoch, Expr.v0]) (by simp [srcFitsW, Expr.v3]),
            ⟨srcFitsW_pGet (by simp [srcFitsW, mIdx, Expr.v0]) (by simp [srcFitsW, Expr.v3]),
              fits_mono' (by omega) hc.reg.h2, ?_⟩⟩, trivial, trivial⟩ (by simp [srcFitsW])⟩
        change Fits w ((pGet (mIdx (.v0 (O := fig8SmOpsShallow ℓ Pt))) (.fst (.snd .v3))).eval ρs' + 1)
        rw [mIdx_pGet_eval (by simpa [Expr.eval, Expr.v0] using hs₁Enc.symm)]
        have := hreach1.idx_le (partyDec ((Expr.fst (.snd (.v3 (O := fig8SmOpsShallow ℓ Pt)))).eval ρs'))
        exact fits_mono' (by omega) hc.reg.hD)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, hep⟩
        have hct : envHd (envTl (envTl ρs')) = some (envHd (envTl ρs')) := by simpa [Expr.eval, Expr.v0] using hsome
        have hbd := hres.2; rw [hct] at hbd
        obtain ⟨s₁, hs₁, hs₁Enc⟩ := epMgmt_of_eval (st := st) (qep := qep)
          (by simpa [Expr.eval, Expr.v2] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl (envTl (envTl ρs')))).1 = mirrorEnc st)) hep
        set P := partyDec (envHd (envTl (envTl (envTl ρs')))).2.1
        have hs₁' : st.epMgmt 3 qep P ((envHd (envTl (envTl (envTl ρs')))).2.2.2).isSome = some s₁ := by
          simpa [P, Expr.eval, Expr.v2, get_zero_eq, get_succ_eq] using hs₁
        have hpE : (envHd (envTl (envTl (envTl ρs')))).2.1 = partyEnc P := (partyEnc_partyDec _).symm
        let r_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
          ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, (envHd (envTl (envTl (envTl ρs')))).2.2.1, envHd (envTl ρs')⟩
        have hqtr : QTrOk (envHd (envTl (envTl (envTl ρs')))).2 := by rw [heq]; exact (hR aux _ h).2.2.1
        refine ⟨by simpa [Expr.eval, Expr.v1] using hbd, s₁.record 3 P () r_ false, ?_,
          hreach.record hs₁' (hc.hMsgTr _ _ _ hqtr) (hres.1 _ hct)⟩
        refine mRecordE_eval 3 (.v0 (O := fig8SmOpsShallow ℓ Pt)) (.fst (.snd .v3)) _ (.bool false) ρs' s₁ P r_
          (by simpa [Expr.eval, Expr.v0] using hs₁Enc.symm) (by simpa [Expr.eval, Expr.v3] using hpE) ?_
        simp only [r_, recEnc, posEnc, mEpoch, mIdx, pGet, Expr.eval, Expr.v0, Expr.v1, Expr.v3, get_zero_eq, get_succ_eq]
        rw [← hs₁Enc, hpE]; cases P <;> simp [mirrorEnc, CryptoGames.SM.gsEnc, partyEnc]))).conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl

/-- **`simChallC`**, parametric in `realEpoch : Option ℕ` (covers BOTH `challSim` and
`privRedB i`!). -/
theorem simChallC_srcOK (hc : HC)
    (realEpoch : Option ℕ) (hEp : ∀ i, realEpoch = some i → Fits w i)
    (k : ℕ) (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hreach : MirrorReach MsgOK CtOK B₀ qep q (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))}
    (s : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (arg : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.prod (.base CryptoGames.SM.SMSort.msg) (.prod (.base CryptoGames.SM.SMSort.msg) (.opt (.base CryptoGames.SM.SMSort.coins))))))
    (hs0 : opsAll (fun _ => false) s = true) (ha0 : opsAll (fun _ => false) arg = true)
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QChOk (arg.eval ρs) ∧
      srcFitsW w (fun o _ => o = SMOp.blank) s ρs ∧ srcFitsW w (fun o _ => o = SMOp.blank) arg ρs) :
    SOK (SINV R)
      (simChallC (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
        3 qep realEpoch s arg)
      (SPOST R (fun _ _ (v : Option (Fig8C Pt) × (Mty).denote) =>
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (v.1.map (fig8CtV (Pt := Pt)))) ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st'))
      (smSendBudget Btr Bch Bblank realEpoch) := by
  unfold simChallC
  refine bind_pair_sa hc hs0 ha0 (fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2.2.2⟩) ?_
  refine (ChallSimDFHandlerSrcOK.SrcOK.caseOpt_src (KIT hc) (Bb := smSendBudget Btr Bch Bblank realEpoch)
    (leaf0 hc
      (opsAll_mEpMgmtE _ 3 qep _ _ _ (by simp [opsAll, Expr.v0]) (by simp [opsAll, Expr.v0]) (opsAll_isSomeE _ _ (by simp [opsAll, Expr.v0])))
      (fun aux ρs' ⟨h, heq⟩ => ⟨(hR aux _ h).1,
        srcFitsW_mEpMgmtE_sm hc.reg hreach
          (by cases ρs'; simp only [Expr.eval, Expr.v0, envHd, envTl, get_zero_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1)
          (by simp [srcFitsW, Expr.v0]) (by simp [srcFitsW, Expr.v0]) (srcFitsW_isSomeE _ _ (by simp [srcFitsW, Expr.v0]))⟩))
    ((ret_src0 hc (by simp [opsAll, Expr.v0])
      (fun aux _ ⟨⟨h, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (fun aux ρs' ⟨⟨h, heq⟩, _⟩ => ⟨fig8ROutBound_inl_none w n q, st,
        by cases ρs'; simp only [Expr.eval, Expr.v0, envHd, envTl, get_zero_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1,
        hreach.mono (Nat.le_succ k)⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine (ChallSimDFHandlerSrcOK.SrcOK.ite_src (KIT hc) (Bbody := smSendBudget Btr Bch Bblank realEpoch)
    (b := .not (mSafeChE 3 .v0 (.fst (.snd .v1))))
    (leaf0 hc (opsAll_mSafeChE _ 3 _ _ (by simp [opsAll, Expr.v0]) (by simp [opsAll, Expr.v1]))
      (fun aux ρs' ⟨⟨h, heq⟩, hep⟩ => by
        obtain ⟨s₁, hs₁, hs₁Enc⟩ := epMgmt_of_eval (st := st) (qep := qep)
          (by simpa [Expr.eval, Expr.v0] using (heq ▸ (hR aux _ h).2.1 : (envHd (envTl ρs')).1 = mirrorEnc st)) hep
        exact ⟨(hR aux _ h).1, srcFitsW_mSafeChE_sm hc.reg (hreach.epMgmt hs₁)
          (by simpa [Expr.eval, Expr.v0] using hs₁Enc.symm) (by simp [srcFitsW, Expr.v0]) (by simp [srcFitsW, Expr.v1])⟩))
    ((ret_src0 hc (by simp [opsAll, Expr.v1])
      (fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v1]⟩)
      (fun aux ρs' ⟨⟨⟨h, heq⟩, _⟩, _⟩ => ⟨fig8ROutBound_inl_none w n q, st,
        by rcases ρs' with _ | ⟨_, _ | ⟨_, _⟩⟩; simp only [Expr.eval, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1,
        hreach.mono (Nat.le_succ k)⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine (ChallSimDFHandlerSrcOK.SrcOK.bind_src (Bk := 0)
    (simSendC_srcOK hc realEpoch hEp (.fst (.snd .v1)) (pGet (mEpoch .v0) (.fst (.snd .v1)))
      (.ite (mB (.fst .v1)) (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd .v1))))
      (.snd (.snd (.snd (.snd .v1))))
      (by simp [opsAll, Expr.v1])
      (opsAll_pGet _ _ _ (by simp [mEpoch, opsAll, Expr.v0]) (by simp [opsAll, Expr.v1]))
      (by simp [mB, opsAll, Expr.v1]) (by simp [opsAll, Expr.v1])
      (fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v1],
        srcFitsW_pGet (by simp [srcFitsW, mEpoch, Expr.v0]) (by simp [srcFitsW, Expr.v1]),
        by simp [srcFitsW, mB, Expr.v1], by simp [srcFitsW, Expr.v1]⟩)
      (fun aux ρs' ⟨⟨⟨h, heq⟩, _⟩, _⟩ => by
        have hch : QChOk (envHd (envTl ρs')).2 := by rw [heq]; exact (hR aux _ h).2.2.1
        rcases hcur : (envHd (envTl ρs')).2 with ⟨p0, m₀, m₁, rc⟩; rw [hcur] at hch
        have hb := hc.hBlankTr p0 m₀ m₁ rc (envHd (envTl ρs')).1.2.1 hch
        exact ⟨by simpa [Expr.eval, Expr.v1, mB, hcur] using hb.1, fun _ =>
          ⟨by simpa [Expr.eval, Expr.v1, mB, hcur] using hb.2,
           by simpa [Expr.eval, Expr.v1, mB, hcur] using hc.hBlankCh p0 m₀ m₁ rc (envHd (envTl ρs')).1.2.1 hch⟩⟩))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine (ChallSimDFHandlerSrcOK.SrcOK.caseOpt_src (KIT hc) (Bb := 0)
    (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ hp => by rcases hp with ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
    (ret_src0 hc (by simp [opsAll, Expr.v2])
      (fun aux _ hp => by rcases hp with ⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v2]⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩, _⟩
        exact ⟨fig8ROutBound_inl_none w n q, st,
          by rcases ρs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; simp only [Expr.eval, Expr.v2, envHd, envTl, get_zero_eq, get_succ_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩))
    (ret_src0 hc
      (by
        simp only [opsAll, Bool.and_eq_true]
        exact ⟨by simp [opsAll, Expr.v0],
          opsAll_mRecordE _ 3 _ _ _ _ (by simp [opsAll, Expr.v2]) (by simp [opsAll, Expr.v3])
            (by simp [opsAll, pGet, mEpoch, mIdx, mB, Expr.v0, Expr.v2, Expr.v3]) (by simp [opsAll])⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨⟨h, heq⟩, hep⟩, _⟩, _⟩, _⟩
        obtain ⟨s₁, hs₁, hs₁Enc⟩ := epMgmt_of_eval (st := st) (qep := qep)
          (by simpa [Expr.eval, Expr.v0] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl (envTl (envTl ρs')))).1 = mirrorEnc st)) hep
        have hreach1 := hreach.epMgmt hs₁
        refine ⟨(hR aux _ h).1, trivial,
          srcFitsW_mRecordE_sm hc.reg hreach1 (by simpa [Expr.eval, Expr.v2] using hs₁Enc.symm)
            (by simp [srcFitsW, Expr.v2]) (by simp [srcFitsW, Expr.v3])
            ⟨⟨trivial, srcFitsW_pGet (by simp [srcFitsW, mEpoch, Expr.v2]) (by simp [srcFitsW, Expr.v3]),
              ⟨srcFitsW_pGet (by simp [srcFitsW, mIdx, Expr.v2]) (by simp [srcFitsW, Expr.v3]),
                fits_mono' (by omega) hc.reg.h2, ?_⟩⟩,
             by simp only [srcFitsW, mB, Expr.v3]; split <;> trivial, trivial⟩ (by simp [srcFitsW])⟩
        change Fits w ((pGet (mIdx (.v2 (O := fig8SmOpsShallow ℓ Pt))) (.fst (.snd .v3))).eval ρs' + 1)
        rw [mIdx_pGet_eval (by simpa [Expr.eval, Expr.v2] using hs₁Enc.symm)]
        have := hreach1.idx_le (partyDec ((Expr.fst (.snd (.v3 (O := fig8SmOpsShallow ℓ Pt)))).eval ρs'))
        exact fits_mono' (by omega) hc.reg.hD)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨⟨h, heq⟩, hep⟩, _⟩, hres⟩, hsome⟩
        have hct : envHd (envTl ρs') = some (envHd ρs') := by simpa [Expr.eval, Expr.v0] using hsome
        have hbd := hres.2; rw [hct] at hbd
        obtain ⟨s₁, hs₁, hs₁Enc⟩ := epMgmt_of_eval (st := st) (qep := qep)
          (by simpa [Expr.eval, Expr.v0] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl (envTl (envTl ρs')))).1 = mirrorEnc st)) hep
        have hqch : QChOk (envHd (envTl (envTl (envTl ρs')))).2 := by rw [heq]; exact (hR aux _ h).2.2.1
        have ⟨hm0, hm1⟩ := hc.hMsgCh _ _ _ _ hqch
        set P := partyDec (envHd (envTl (envTl (envTl ρs')))).2.1
        have hs₁' : st.epMgmt 3 qep P ((envHd (envTl (envTl (envTl ρs')))).2.2.2.2).isSome = some s₁ := by
          simpa [P, Expr.eval, Expr.v0, get_zero_eq, get_succ_eq] using hs₁
        have hpE : (envHd (envTl (envTl (envTl ρs')))).2.1 = partyEnc P := (partyEnc_partyDec _).symm
        let mbv := if (envHd (envTl (envTl (envTl ρs')))).1.2.1
          then (envHd (envTl (envTl (envTl ρs')))).2.2.2.1 else (envHd (envTl (envTl (envTl ρs')))).2.2.1
        let r_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, mbv, envHd ρs'⟩
        refine ⟨by simpa [Expr.eval, Expr.v0] using hbd, s₁.record 3 P () r_ true, ?_,
          hreach.record hs₁' (by dsimp [mbv]; split_ifs <;> assumption) (hres.1 _ hct)⟩
        refine mRecordE_eval 3 (.v2 (O := fig8SmOpsShallow ℓ Pt)) (.fst (.snd .v3)) _ (.bool true) ρs' s₁ P r_
          (by simpa [Expr.eval, Expr.v2] using hs₁Enc.symm) (by simpa [Expr.eval, Expr.v3] using hpE) ?_
        simp only [r_, mbv, recEnc, posEnc, mEpoch, mIdx, mB, pGet, Expr.eval, Expr.v0, Expr.v2, Expr.v3, get_zero_eq, get_succ_eq]
        rw [← hs₁Enc, hpE]; cases P <;> simp [mirrorEnc, CryptoGames.SM.gsEnc, partyEnc]))).conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl

/-- **`simDeliverC`**, consuming fuel from `k + 1` down to `k` and discharging `mInTransitE` via
`ChallSimEqCt.srcOK_caseOpt_mInTransitE`. Budget: `Bdl + q * (BptEq + Blct)`. -/
theorem simDeliverC_srcOK (hc : HC)
    (k : ℕ) (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hreach : MirrorReach MsgOK CtOK B₀ qep q (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))}
    (s : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (arg : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.base CryptoGames.SM.SMSort.ct)))
    (hs0 : opsAll (fun _ => false) s = true) (ha0 : opsAll (fun _ => false) arg = true)
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QDlOk (arg.eval ρs) ∧
      srcFitsW w (fun o _ => o = SMOp.blank) s ρs ∧ srcFitsW w (fun o _ => o = SMOp.blank) arg ρs) :
    SOK (SINV R)
      (simDeliverC (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
        q s arg)
      (SPOST R (fun _ _ (v : (SmRrT ℓ Pt).opt.denote × (Mty).denote) =>
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) v.1))) ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st'))
      (Bdl + q * (BptEq + Blct)) := by
  unfold simDeliverC
  refine bind_pair_sa hc hs0 ha0 (fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2.2.2⟩) ?_
  refine (ChallSimDFHandlerSrcOK.SrcOK.bind_src (Bk := q * (BptEq + Blct))
    (query_dl_src hc (e := .snd .v0)
      (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨h, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (fun aux ρs' ⟨h, heq⟩ => by cases ρs'; simp only [Expr.eval, Expr.v0, envHd, envTl, get_zero_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.2.1))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine (ChallSimDFHandlerSrcOK.SrcOK.caseOpt_src (KIT hc) (Bb := q * (BptEq + Blct))
    (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨⟨h, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
    ((ret_src0 hc (by simp [opsAll, Expr.v1])
      (fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v1]⟩)
      (fun aux ρs' ⟨⟨⟨h, heq⟩, _⟩, _⟩ => ⟨fig8ROutBound_inr_inl_none w n q, st,
        by rcases ρs' with _ | ⟨_, _ | ⟨_, _⟩⟩; simp only [Expr.eval, Expr.v1, envHd, envTl, Env.get] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1,
        hreach.mono (Nat.le_succ k)⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine (srcOK_caseSum_src (KIT hc) (Bb := q * (BptEq + Blct))
    (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨⟨⟨h, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
    ((ret_src0 hc (by simp [opsAll, Expr.v3])
      (fun aux _ ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v3]⟩)
      (fun aux ρs' ⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩ => ⟨fig8ROutBound_arm1_rejected, st,
        by rcases ρs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; simp only [Expr.eval, Expr.v3, get_zero_eq, get_succ_eq, envHd, envTl] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1,
        hreach.mono (Nat.le_succ k)⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine (srcOK_caseOpt_mInTransitE (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt)
    (I₁ := SmSrcIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := A) (Wd := Wd)
    (smPureAuxBundle ℓ Pt C Dh encPt encT lam).sampMacro (smPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro
    (Kc := q) (M_len := q) (BptEq := BptEq) (Blct := Blct) (Bb := 0)
    (B₀ := B₀) (qep := qep) (qFuel := q) (k := k + 1) (MsgOK := MsgOK) (CtOK := CtOK)
    (.fst (.v3 (O := fig8SmOpsShallow ℓ Pt))) (otherE (.fst (.snd .v3))) (.snd (.snd .v3))
    _ _ (fun _ => st) hc.reg.hK hc.hPtEq rfl rfl rfl
    (fun aux ρs' ⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩ => by
      refine ⟨?_, by simp [Expr.v3, compilePureAuxExpr, exprFitsW], by simp [Expr.v3, compilePureAuxExpr, exprWork],
        by simp [otherE, Expr.v3, compilePureAuxExpr, exprFitsW], by simp [otherE, Expr.v3, compilePureAuxExpr, exprWork],
        by simp [Expr.v3, compilePureAuxExpr, exprFitsW], by simp [Expr.v3, compilePureAuxExpr, exprWork],
        hreach, by rw [List.length_take]; exact Nat.min_le_left _ _, fun r₀ hr₀ => ?_⟩
      · rcases ρs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x3, _⟩⟩⟩⟩
        exact congrArg (TOVAL mirrorTy) (by simp only [envHd, envTl] at heq; rw [heq]; exact (hR aux _ h).2.1 : x3.1 = mirrorEnc st)
      · have hqdl : QDlOk (envHd (envTl (envTl (envTl ρs')))).2 := by rw [heq]; exact (hR aux _ h).2.2.1
        rcases ρs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x3, _⟩⟩⟩⟩
        exact hc.hLctEq r₀.ct x3.2.2 (hreach.trans_ok r₀ hr₀).2.2.2 ⟨x3.2.1, hqdl⟩)
    (ret_src0 hc (by simp [opsAll, Expr.v0, Expr.v3])
      (fun aux _ hp => by rcases hp with ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0, Expr.v3]⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, hinr⟩
        have hrr : envHd (envTl (envTl ρs')) = some (.inr (envHd ρs')) := by
          simp only [Expr.eval, Expr.v0, get_zero_eq] at hsome hinr; rw [hsome, hinr]
        have hbd := hres; rw [hrr] at hbd
        exact ⟨by simpa [Expr.eval, Expr.v0] using hbd, st,
          by rcases ρs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; simp only [Expr.eval, Expr.v3, get_zero_eq, get_succ_eq, envHd, envTl] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩))
    (ret_src0 hc
      (by
        simp [opsAll, Expr.v0, Expr.v1, Expr.v4, recPos]
        exact ⟨opsAll_mChallContainsE _ q _ _ rfl rfl, opsAll_mAcceptE _ q _ _ _ rfl rfl rfl⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩, _⟩
        exact ⟨(hR aux _ h).1,
          ⟨trivial, trivial, srcFitsW_mChallContainsE_sm hc.reg (by simp [srcFitsW, Expr.v4]) (by simp [recPos, srcFitsW, Expr.v0]), by split <;> trivial⟩,
          srcFitsW_mAcceptE_sm hc.reg hreach
            (by simpa [Expr.eval, Expr.v4] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl (envTl (envTl (envTl ρs'))))).1 = mirrorEnc st))
            (by simp [srcFitsW, Expr.v4]) (by simp [srcFitsW, Expr.v4]) (by simp [recPos, srcFitsW, Expr.v0])⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, hinr⟩, r₀, hr₀mem, hr₀eq⟩
        have hst : (envHd (envTl (envTl (envTl (envTl ρs'))))).1 = mirrorEnc st := by rw [heq]; exact (hR aux _ h).2.1
        have hrr : envHd (envTl (envTl (envTl ρs'))) = some (.inr (envHd (envTl ρs'))) := by
          simp only [Expr.eval, Expr.v0, get_zero_eq] at hsome hinr; rw [hsome, hinr]
        have hbd := hres; rw [hrr] at hbd
        rcases hcur : envHd (envTl ρs') with ⟨t', i', m⟩; rw [hcur] at hbd
        have hOut : Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q
            (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) (some (.inr (t', i',
              if (mChallContainsE q (.fst (.v4 (O := fig8SmOpsShallow ℓ Pt))) (recPos .v0)).eval ρs' then none else m)))))) := by
          split_ifs
          · exact fig8ROutBound_arm1_mask t' i' (TOVAL (.opt (.base CryptoGames.SM.SMSort.msg)) m) hbd
          · exact hbd
        set P := partyDec (envHd (envTl (envTl (envTl (envTl ρs'))))).2.1
        have hpE : (envHd (envTl (envTl (envTl (envTl ρs'))))).2.1 = partyEnc P := (partyEnc_partyDec _).symm
        obtain ⟨hep, hidx, _, _⟩ := hreach.trans_ok r₀ hr₀mem
        refine ⟨by convert hOut using 3; simp only [Expr.eval, Expr.v1, get_zero_eq, get_succ_eq, hcur],
          { st with comp := st.comp.take q }.accept P () r₀.pos, ?_,
          hreach.accept_take P r₀.pos (le_trans hep (le_max_left _ _)) (le_trans hidx (le_max_left _ _))⟩
        refine mAcceptE_eval_trunc q (.fst (.v4 (O := fig8SmOpsShallow ℓ Pt))) (.fst (.snd .v4)) (recPos .v0) ρs' st P r₀.pos
          (by have := hreach.trans_le; omega) (by have := hreach.chall_le; omega)
          (by simpa [Expr.eval, Expr.v4] using hst) (by simpa [Expr.eval, Expr.v4] using hpE)
          (by simp only [recPos, Expr.eval, Expr.v0, get_zero_eq]; rw [hr₀eq]; rfl)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`simInjectC`**, consuming fuel from `k + 1` down to `k`. Budget: `Bij`. -/
theorem simInjectC_srcOK (hc : HC)
    (k : ℕ) (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hreach : MirrorReach MsgOK CtOK B₀ qep q (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))}
    (s : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (arg : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.base CryptoGames.SM.SMSort.ct)))
    (hs0 : opsAll (fun _ => false) s = true) (ha0 : opsAll (fun _ => false) arg = true)
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QIjOk (arg.eval ρs) ∧
      srcFitsW w (fun o _ => o = SMOp.blank) s ρs ∧ srcFitsW w (fun o _ => o = SMOp.blank) arg ρs) :
    SOK (SINV R)
      (simInjectC (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
        q s arg)
      (SPOST R (fun _ _ (v : (SmRrT ℓ Pt).opt.denote × (Mty).denote) =>
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) v.1))) ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st')) Bij := by
  unfold simInjectC
  refine bind_pair_sa hc hs0 ha0 (fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2.2.2⟩) ?_
  refine (ChallSimDFHandlerSrcOK.SrcOK.bind_src (Bk := 0)
    (query_ij_src hc (e := .snd .v0)
      (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨h, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (fun aux ρs' ⟨h, heq⟩ => by cases ρs'; simp only [Expr.eval, Expr.v0, envHd, envTl, get_zero_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.2.1))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine (ChallSimDFHandlerSrcOK.SrcOK.caseOpt_src (KIT hc)
    (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ hp => by rcases hp with ⟨⟨h, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
    (ret_src0 hc (by simp [opsAll, Expr.v1])
      (fun aux _ hp => by rcases hp with ⟨⟨⟨h, _⟩, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v1]⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨h, heq⟩, _⟩, _⟩
        exact ⟨fig8ROutBound_inr_inl_none w n q, st,
          by rcases ρs' with _ | ⟨_, _ | ⟨_, _⟩⟩; simp only [Expr.eval, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (srcOK_caseSum_src (KIT hc)
    (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ hp => by rcases hp with ⟨⟨⟨h, _⟩, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
    (ret_src0 hc (by simp [opsAll, Expr.v3])
      (fun aux _ hp => by rcases hp with ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v3]⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩
        exact ⟨fig8ROutBound_arm1_rejected, st,
          by rcases ρs' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; simp only [Expr.eval, Expr.v3, get_zero_eq, get_succ_eq, envHd, envTl] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩))
    (ret_src0 hc
      (by
        simp only [opsAll, Bool.and_eq_true]
        exact ⟨by simp [opsAll, Expr.v0],
          opsAll_mAcceptE _ q _ _ _ (by simp [opsAll, Expr.v3]) (by simp [opsAll, Expr.v3]) (by simp [otherE, opsAll, Expr.v0, Expr.v3])⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨h, heq⟩, _⟩, _⟩, _⟩
        exact ⟨(hR aux _ h).1, trivial,
          srcFitsW_mAcceptE_sm hc.reg hreach
            (by simpa [Expr.eval, Expr.v3] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl (envTl (envTl ρs')))).1 = mirrorEnc st))
            (by simp [srcFitsW, Expr.v3]) (by simp [srcFitsW, Expr.v3]) (by simp [otherE, srcFitsW, Expr.v0, Expr.v3])⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨⟨h, heq⟩, hres⟩, hsome⟩, hinr⟩
        have hrr : envHd (envTl (envTl ρs')) = some (.inr (envHd ρs')) := by
          simp only [Expr.eval, Expr.v0, get_zero_eq] at hsome hinr; rw [hsome, hinr]
        rcases hcur : envHd ρs' with ⟨t', i', m⟩
        have ⟨ht', hi'⟩ := hres.2 t' i' (TOVAL (.opt (.base CryptoGames.SM.SMSort.msg)) m) (by rw [hrr, hcur]; rfl)
        have hbd := hres.1; rw [hrr] at hbd
        set P := partyDec (envHd (envTl (envTl (envTl ρs')))).2.1
        have hpE : (envHd (envTl (envTl (envTl ρs')))).2.1 = partyEnc P := (partyEnc_partyDec _).symm
        let pos : Pos := ⟨P.other, t', i'⟩
        refine ⟨by simpa [Expr.eval, Expr.v0] using hbd, { st with comp := st.comp.take q }.accept P () pos, ?_,
          hreach.accept_take P pos (le_trans ht' (le_max_right _ _)) (le_trans hi' (le_max_right _ _))⟩
        refine mAcceptE_eval_trunc q (.fst (.v3 (O := fig8SmOpsShallow ℓ Pt))) (.fst (.snd .v3)) _ ρs' st P pos
          (by have := hreach.trans_le; omega) (by have := hreach.chall_le; omega)
          (by simpa [Expr.eval, Expr.v3] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl (envTl (envTl ρs')))).1 = mirrorEnc st))
          (by simpa [Expr.eval, Expr.v3] using hpE) ?_
        simp [pos, posEnc, otherE, Expr.eval, Expr.v0, Expr.v3, hcur, hpE, ← partyEnc_other]))).conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl

/-- **`simCorrC`**, consuming fuel from `k + 1` down to `k`. Budget: `Bcr`. -/
theorem simCorrC_srcOK (hc : HC)
    (k : ℕ) (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hreach : MirrorReach MsgOK CtOK B₀ qep q (k + 1) st)
    {Γ : List (Ty (SmSrcSig ℓ Pt))}
    (s : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy) (p : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool)
    (hs0 : opsAll (fun _ => false) s = true) (hp0 : opsAll (fun _ => false) p = true)
    {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧ s.eval ρs = mirrorEnc st ∧
      QCrOk (p.eval ρs) ∧
      srcFitsW w (fun o _ => o = SMOp.blank) s ρs ∧ srcFitsW w (fun o _ => o = SMOp.blank) p ρs) :
    SOK (SINV R)
      (simCorrC (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
        q s p)
      (SPOST R (fun _ _ (v : Option (Fig8St Pt) × (Mty).denote) =>
        Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (v.1.map (fig8StV (ℓ := ℓ))))) ∧
          (∀ pr rk vs? vrTbl γv cur? tc,
            v.1.map (fig8StV (ℓ := ℓ)) = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
            ∀ j > tc, vrTbl j = none) ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st')) Bcr := by
  unfold simCorrC
  refine bind_pair_sa hc hs0 hp0 (fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2.2.2⟩) ?_
  refine (ChallSimDFHandlerSrcOK.SrcOK.bind_src (Bk := 0)
    (query_cr_src hc (e := .snd .v0)
      (leaf0 hc (by simp [opsAll, Expr.v0]) fun aux _ ⟨h, _⟩ => ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0]⟩)
      (fun aux ρs' ⟨h, heq⟩ => by cases ρs'; simp only [Expr.eval, Expr.v0, envHd, envTl, get_zero_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.2.1))
    ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (ChallSimDFHandlerSrcOK.SrcOK.ite_src (KIT hc) (Bbody := 0)
    (leaf0 hc (opsAll_isSomeE _ _ (by simp [opsAll, Expr.v0]))
      fun aux _ ⟨⟨h, _⟩, _⟩ => ⟨(hR aux _ h).1, srcFitsW_isSomeE _ _ (by simp [srcFitsW, Expr.v0])⟩)
    (ret_src0 hc
      (by
        simp only [opsAll, Bool.and_eq_true]
        exact ⟨by simp [opsAll, Expr.v0],
          opsAll_mAfterCorrE _ q _ _ (by simp [opsAll, Expr.v1]) (by simp [opsAll, Expr.v1])⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨h, heq⟩, _⟩, _⟩
        exact ⟨(hR aux _ h).1, trivial,
          srcFitsW_mAfterCorrE_sm hc.reg hreach
            (by rcases ρs' with _ | ⟨_, _ | ⟨_, _⟩⟩; simp only [Expr.eval, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1)
            (by simp [srcFitsW, Expr.v1]) (by simp [srcFitsW, Expr.v1])⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨h, heq⟩, hres⟩, _⟩
        set P := partyDec (envHd (envTl ρs')).2
        have hpE : (envHd (envTl ρs')).2 = partyEnc P := (partyEnc_partyDec _).symm
        exact ⟨by simpa [Expr.eval, Expr.v0] using hres.1, by simpa [Expr.eval, Expr.v0] using hres.2,
          st.afterCorr P,
          mAfterCorrE_eval q (.fst (.v1 (O := fig8SmOpsShallow ℓ Pt))) (.snd .v1) ρs' st P
            (by have := hreach.trans_le; omega)
            (by simpa [Expr.eval, Expr.v1] using (by rw [heq]; exact (hR aux _ h).2.1 : (envHd (envTl ρs')).1 = mirrorEnc st))
            (by simpa [Expr.eval, Expr.v1] using hpE),
          hreach.afterCorr P⟩))
    (ret_src0 hc (by simp [opsAll, Expr.v0, Expr.v1])
      (fun aux _ hp => by rcases hp with ⟨⟨⟨h, _⟩, _⟩, _⟩; exact ⟨(hR aux _ h).1, by simp [srcFitsW, Expr.v0, Expr.v1]⟩)
      (fun aux ρs' hp => by
        rcases hp with ⟨⟨⟨h, heq⟩, hres⟩, _⟩
        exact ⟨by simpa [Expr.eval, Expr.v0] using hres.1,
          by simpa [Expr.eval, Expr.v0] using hres.2, st,
          by rcases ρs' with _ | ⟨_, _ | ⟨_, _⟩⟩; simp only [Expr.eval, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at heq ⊢; rw [heq]; exact (hR aux _ h).2.1,
          hreach.mono (Nat.le_succ k)⟩))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-! ## 5. Full `simHandleC`, `finish`, and `init` dispatch -/

/-- **`simHandleC q 3 qep realEpoch`**, dispatching all 5 `SQ` arms in source-invariant form.
Parametric in **`realEpoch : Option ℕ`**: `none` gives **`challSim` (#40)**, `some i` gives
**`privRedB i` (#41)**! -/
theorem simHandleC_srcOK (hc : HC)
    (realEpoch : Option ℕ) (hEp : ∀ i, realEpoch = some i → Fits w i)
    (k : ℕ) (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hreach : MirrorReach MsgOK CtOK B₀ qep q (k + 1) st)
    (sq : (SmSQ ℓ Pt).denote) (hsq : SmQOk QTrOk QChOk QDlOk QIjOk QCrOk sq) :
    SOK (SINV (fun aux (ρs : Env [mirrorTy, SmSQ ℓ Pt]) =>
        aux = (idOf .A, idOf .B) ∧ envHd ρs = mirrorEnc st ∧ envHd (envTl ρs) = sq))
      (simHandleC (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt) (init := fun _ _ => none) (send := fun _ _ _ => none)
        (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq _ instBEqOfDecidableEq) (eqCt := @BEq.beq _ instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none) (stSort := .st)
        (sampKey := pure none) (sampCoins := pure none) (sampRCoins := pure none)
        q 3 qep realEpoch)
      (SPOST (fun aux (ρs : Env [mirrorTy, SmSQ ℓ Pt]) =>
          aux = (idOf .A, idOf .B) ∧ envHd ρs = mirrorEnc st ∧ envHd (envTl ρs) = sq)
        (fun _ _ (v : (SmSR ℓ Pt).denote × (Mty).denote) => SmSrcOutOk w n q sq v.1 ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st'))
      (smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank realEpoch) := by
  let Bmax := smHandleBudget q Btr Bch Bdl Bij Bcr BptEq Blct Bblank realEpoch
  have hArm : ∀ {Γ : List (Ty (SmSrcSig ℓ Pt))} {a : Ty (SmSrcSig ℓ Pt)} {B : ℕ}
      {R : (SmAuxT ℓ Pt).denote → Env Γ → Prop}
      {P1 : a.denote → Prop} {c : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt) Γ (.prod a Mty)}
      (eWrap : Expr (fig8SmOpsShallow ℓ Pt) (.prod a Mty :: Γ) (.prod (SmSR ℓ Pt) Mty)),
      opsAll (fun _ => false) eWrap = true →
      (∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B)) →
      (∀ ρs, srcFitsW w (fun o _ => o = SMOp.blank) eWrap ρs) →
      SOK (SINV R) c (SPOST R (fun _ _ v => P1 v.1 ∧ ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st')) B →
      B ≤ Bmax →
      (∀ aux ρs v, R aux ρs → P1 v.1 →
        SmSrcOutOk w n q sq (eWrap.eval (.cons v ρs)).1 ∧ (eWrap.eval (.cons v ρs)).2 = v.2) →
      SOK (SINV R) (.bind c (.ret eWrap))
        (SPOST R (fun _ _ (v : (SmSR ℓ Pt).denote × (Mty).denote) => SmSrcOutOk w n q sq v.1 ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st')) Bmax :=
    fun eWrap hfree haux hfw hcC hB hmap =>
      (ChallSimDFHandlerSrcOK.SrcOK.bind_src hcC
        (ret_src0 hc hfree (fun aux ρs' ⟨hR, _⟩ => ⟨haux aux _ hR, hfw ρs'⟩)
          (fun aux ρs' ⟨hR, hp1, st', hst', hmr'⟩ => by
            rcases ρs' with _ | ⟨v, ρs⟩
            have ⟨ho, h2⟩ := hmap aux ρs v hR hp1
            exact ⟨ho, st', h2.trans hst', hmr'⟩))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hSplit : ∀ {Γ : List (Ty (SmSrcSig ℓ Pt))} {a b : Ty (SmSrcSig ℓ Pt)}
      {R : (SmAuxT ℓ Pt).denote → Env (.sum a b :: Γ) → Prop}
      {cl : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt) (a :: .sum a b :: Γ) (.prod (SmSR ℓ Pt) (Mty))}
      {cr : Comp (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt) (b :: .sum a b :: Γ) (.prod (SmSR ℓ Pt) (Mty))},
      (∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B)) →
      SOK (SINV (fun aux ρ' => R aux (envTl ρ') ∧ (Expr.v0 (O := fig8SmOpsShallow ℓ Pt)).eval (envTl ρ') = .inl (envHd ρ'))) cl
        (SPOST (fun aux ρ' => R aux (envTl ρ') ∧ (Expr.v0 (O := fig8SmOpsShallow ℓ Pt)).eval (envTl ρ') = .inl (envHd ρ'))
          (fun _ _ (v : (SmSR ℓ Pt).denote × (Mty).denote) => SmSrcOutOk w n q sq v.1 ∧
            ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st')) Bmax →
      SOK (SINV (fun aux ρ' => R aux (envTl ρ') ∧ (Expr.v0 (O := fig8SmOpsShallow ℓ Pt)).eval (envTl ρ') = .inr (envHd ρ'))) cr
        (SPOST (fun aux ρ' => R aux (envTl ρ') ∧ (Expr.v0 (O := fig8SmOpsShallow ℓ Pt)).eval (envTl ρ') = .inr (envHd ρ'))
          (fun _ _ (v : (SmSR ℓ Pt).denote × (Mty).denote) => SmSrcOutOk w n q sq v.1 ∧
            ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st')) Bmax →
      SOK (SINV R) (.caseSum .v0 cl cr)
        (SPOST R (fun _ _ (v : (SmSR ℓ Pt).denote × (Mty).denote) => SmSrcOutOk w n q sq v.1 ∧
          ∃ st', v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK B₀ qep q k st')) Bmax := by
    intro _ _ _ _ _ _ haux hl hr
    exact (srcOK_caseSum_src (KIT hc) (Bb := Bmax)
      (leaf0 hc (e := .v0) (by simp [opsAll, Expr.v0]) fun aux ρs h => ⟨haux aux ρs h, by simp [srcFitsW, Expr.v0]⟩)
      hl hr).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  let PTr : Option (Fig8C Pt) → Prop := fun ct? =>
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (ct?.map (fig8CtV (Pt := Pt))))
  let PDl : (SmRrT ℓ Pt).opt.denote → Prop := fun rr? =>
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (TOVAL (.opt (SmRrT ℓ Pt)) rr?)))
  let PCr : Option (Fig8St Pt) → Prop := fun st? =>
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (st?.map (fig8StV (ℓ := ℓ))))) ∧
      ∀ pr rk vs? vrTbl γv cur? tc,
        st?.map (fig8StV (ℓ := ℓ)) = some (pr, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) →
        ∀ j > tc, vrTbl j = none
  unfold simHandleC
  refine (srcOK_caseSum_src (KIT hc) (Bb := Bmax)
    (leaf0 hc (by simp [opsAll, Expr.v1]) fun _ _ h => ⟨h.1, by simp [srcFitsW, Expr.v1]⟩)
    ?_ ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  · refine hSplit (fun _ _ hp => hp.1.1) ?_ ?_
    · refine hSplit (fun _ _ hp => hp.1.1.1) ?_ ?_
      · refine hSplit (fun _ _ hp => hp.1.1.1.1) ?_ ?_
        · refine hArm (B := Btr) (P1 := PTr) _ (by simp [opsAll, Expr.v0]) (fun _ _ hp => hp.1.1.1.1.1)
            (fun _ => by simp [srcFitsW, Expr.v0]) ?_ ?_ ?_
          · exact simTransmitC_srcOK hc k st hreach (.v4 (O := fig8SmOpsShallow ℓ Pt)) .v0
              (by simp [opsAll, Expr.v4]) (by simp [opsAll, Expr.v0])
              (fun _ ρs' ⟨⟨⟨⟨⟨haux, hst, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩ => by
                refine ⟨haux, by simpa [Expr.eval, Expr.v4] using hst, ?_, by simp [srcFitsW, Expr.v4], by simp [srcFitsW, Expr.v0]⟩
                rcases ρs' with _ | ⟨x, _ | ⟨y3, _ | ⟨y2, _ | ⟨y1, _ | ⟨s', _ | ⟨q', _⟩⟩⟩⟩⟩⟩
                simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq h1 h2 h3 h4
                rw [← hq, h1, h2, h3, h4] at hsq; exact hsq)
          · dsimp [Bmax, smHandleBudget]; omega
          · intro _ ρs' v ⟨⟨⟨⟨⟨_, _, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩ hbd
            rcases ρs' with _ | ⟨x, _ | ⟨y3, _ | ⟨y2, _ | ⟨y1, _ | ⟨s', _ | ⟨q', _⟩⟩⟩⟩⟩⟩
            simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq h1 h2 h3 h4
            exact ⟨by rw [← hq, h1, h2, h3, h4]; exact hbd, rfl⟩
        · refine hArm (B := smSendBudget Btr Bch Bblank realEpoch) (P1 := PTr) _ (by simp [opsAll, Expr.v0])
            (fun _ _ hp => hp.1.1.1.1.1) (fun _ => by simp [srcFitsW, Expr.v0]) ?_ ?_ ?_
          · exact simChallC_srcOK hc realEpoch hEp k st hreach (.v4 (O := fig8SmOpsShallow ℓ Pt)) .v0
              (by simp [opsAll, Expr.v4]) (by simp [opsAll, Expr.v0])
              (fun _ ρs' ⟨⟨⟨⟨⟨haux, hst, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩ => by
                refine ⟨haux, by simpa [Expr.eval, Expr.v4] using hst, ?_, by simp [srcFitsW, Expr.v4], by simp [srcFitsW, Expr.v0]⟩
                rcases ρs' with _ | ⟨x, _ | ⟨y3, _ | ⟨y2, _ | ⟨y1, _ | ⟨s', _ | ⟨q', _⟩⟩⟩⟩⟩⟩
                simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq h1 h2 h3 h4
                rw [← hq, h1, h2, h3, h4] at hsq; exact hsq)
          · dsimp [Bmax, smHandleBudget]; omega
          · intro _ ρs' v ⟨⟨⟨⟨⟨_, _, hq⟩, h1⟩, h2⟩, h3⟩, h4⟩ hbd
            rcases ρs' with _ | ⟨x, _ | ⟨y3, _ | ⟨y2, _ | ⟨y1, _ | ⟨s', _ | ⟨q', _⟩⟩⟩⟩⟩⟩
            simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq h1 h2 h3 h4
            exact ⟨by rw [← hq, h1, h2, h3, h4]; exact hbd, rfl⟩
      · refine hArm (B := Bdl + q * (BptEq + Blct)) (P1 := PDl) _ (by simp [opsAll, Expr.v0])
          (fun _ _ hp => hp.1.1.1.1) (fun _ => by simp [srcFitsW, Expr.v0]) ?_ ?_ ?_
        · exact simDeliverC_srcOK hc k st hreach (.v3 (O := fig8SmOpsShallow ℓ Pt)) .v0
            (by simp [opsAll, Expr.v3]) (by simp [opsAll, Expr.v0])
            (fun _ ρs' ⟨⟨⟨⟨haux, hst, hq⟩, h1⟩, h2⟩, h3⟩ => by
              refine ⟨haux, by simpa [Expr.eval, Expr.v3] using hst, ?_, by simp [srcFitsW, Expr.v3], by simp [srcFitsW, Expr.v0]⟩
              rcases ρs' with _ | ⟨x, _ | ⟨y2, _ | ⟨y1, _ | ⟨s', _ | ⟨q', _⟩⟩⟩⟩⟩
              simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq h1 h2 h3
              rw [← hq, h1, h2, h3] at hsq; exact hsq)
        · dsimp [Bmax, smHandleBudget]; omega
        · intro _ ρs' v ⟨⟨⟨⟨_, _, hq⟩, h1⟩, h2⟩, h3⟩ hbd
          rcases ρs' with _ | ⟨x, _ | ⟨y2, _ | ⟨y1, _ | ⟨s', _ | ⟨q', _⟩⟩⟩⟩⟩
          simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq h1 h2 h3
          exact ⟨by rw [← hq, h1, h2, h3]; exact hbd, rfl⟩
    · refine hArm (B := Bij) (P1 := PDl) _ (by simp [opsAll, Expr.v0]) (fun _ _ hp => hp.1.1.1)
        (fun _ => by simp [srcFitsW, Expr.v0]) ?_ ?_ ?_
      · exact simInjectC_srcOK hc k st hreach (.v2 (O := fig8SmOpsShallow ℓ Pt)) .v0
          (by simp [opsAll, Expr.v2]) (by simp [opsAll, Expr.v0])
          (fun _ ρs' ⟨⟨⟨haux, hst, hq⟩, h1⟩, h2⟩ => by
            refine ⟨haux, by simpa [Expr.eval, Expr.v2] using hst, ?_, by simp [srcFitsW, Expr.v2], by simp [srcFitsW, Expr.v0]⟩
            rcases ρs' with _ | ⟨x, _ | ⟨y1, _ | ⟨s', _ | ⟨q', _⟩⟩⟩⟩
            simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq h1 h2
            rw [← hq, h1, h2] at hsq; exact hsq)
      · dsimp [Bmax, smHandleBudget]; omega
      · intro _ ρs' v ⟨⟨⟨_, _, hq⟩, h1⟩, h2⟩ hbd
        rcases ρs' with _ | ⟨x, _ | ⟨y1, _ | ⟨s', _ | ⟨q', _⟩⟩⟩⟩
        simp only [Expr.eval, Expr.v0, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq h1 h2
        exact ⟨by rw [← hq, h1, h2]; exact hbd, rfl⟩
  · refine hArm (B := Bcr) (P1 := PCr) _ (by simp [opsAll, Expr.v0]) (fun _ _ hp => hp.1.1)
      (fun _ => by simp [srcFitsW, Expr.v0]) ?_ ?_ ?_
    · exact (simCorrC_srcOK hc k st hreach (.v1 (O := fig8SmOpsShallow ℓ Pt)) .v0
        (by simp [opsAll, Expr.v1]) (by simp [opsAll, Expr.v0])
        (fun _ ρs' ⟨⟨haux, hst, hq⟩, hsum⟩ => by
          refine ⟨haux, by simpa [Expr.eval, Expr.v1] using hst, ?_, by simp [srcFitsW, Expr.v1], by simp [srcFitsW, Expr.v0]⟩
          rcases ρs' with _ | ⟨x, _ | ⟨s', _ | ⟨q', _⟩⟩⟩
          simp only [Expr.eval, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq hsum
          rw [← hq, hsum] at hsq; exact hsq)).conseq (fun _ h => h)
        (fun _ _ _ ⟨aux, ρs, v, h1, h2, h3, ha, hb, hc⟩ => ⟨aux, ρs, v, h1, h2, h3, ⟨ha, hb⟩, hc⟩) le_rfl
    · dsimp [Bmax, smHandleBudget]; omega
    · intro _ ρs' v ⟨⟨_, _, hq⟩, hsum⟩ hbd
      rcases ρs' with _ | ⟨x, _ | ⟨s', _ | ⟨q', _⟩⟩⟩
      simp only [Expr.eval, Expr.v1, envHd, envTl, get_zero_eq, get_succ_eq] at hq hsum
      exact ⟨by rw [← hq, hsum]; exact hbd, rfl⟩

/-- **`challSimProg.finish`** (`return b'`, budget `0`). -/
theorem challSim_finish_srcOK (hc : HC) :
    SOK (SINV (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B)))
      (.ret (I := SmSrcIface ℓ Pt) (.var (.succ .zero)))
      (SPOST (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B)) (fun _ _ _ => True)) 0 :=
  ret_src0 hc (by simp [opsAll]) (fun _ _ h => ⟨h, trivial⟩) (fun _ _ _ => trivial)

/-- **`privRedBProg.finish`** (`return boolEq (mB st) b'`, budget `0`). -/
theorem privRedB_finish_srcOK (hc : HC) :
    SOK (SINV (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B)))
      (.ret (I := SmSrcIface ℓ Pt) (boolEq (mB .v0) .v1))
      (SPOST (fun aux (_ : Env [mirrorTy, .bool]) => aux = (idOf .A, idOf .B)) (fun _ _ _ => True)) 0 :=
  ret_src0 hc (opsAll_boolEq _ _ _ (by simp [mB, opsAll, Expr.v0]) (by simp [opsAll, Expr.v1]))
    (fun _ _ h => ⟨h, srcFitsW_boolEq (by simp [mB, srcFitsW, Expr.v0]) (by simp [srcFitsW, Expr.v1])⟩)
    (fun _ _ _ => trivial)

end Handlers

end Computational.Proofs.WordRAM.Session.ChallSimHandlers
