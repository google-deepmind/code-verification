/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK  -- proof-setup: allow-public-import SrcOK combinators appear in exported proofs/signatures
public import Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit  -- proof-setup: allow-public-import opsAll appears in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts  -- proof-setup: allow-public-import smDFSrcSig, smDFSrcIface, dfTightQPre and fig8DFChalAnsA appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime  -- proof-setup: allow-public-import MirrorRegime appears in exported theorems
public import Computational.Proofs.ReductionDsl.SM.DeliverForge  -- proof-setup: allow-public-import simDeliverCDF appears in exported theorems
import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerTransmit
import Computational.Proofs.WordRAM.Session.ChallSimEqCt

/-!
# Handler 3 (`simDeliverCDF`): non-`qFree` `eqCt` route & `SrcOK` (C8B)

**Not trusted.** Proves `SrcOK` for handler 3 (`simDeliverCDF qFuel (.var sv) (.var av)`), delegating
the non-`qFree` `mInTransitE` route to the interface-parametric `ChallSimEqCt.srcOK_caseOpt_mInTransitE`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var SMTagDF PtT lctT fig8CtT
  atomicFig8Ops atomicSessionOps atomicSig fig8SmIfaceDF)
open SessionPrim (sessPrimSpec)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM (SMOp GameState mirrorTy mirrorEnc mirrorDec posTy recTy posEnc recEnc
  smRrTy partyEnc partyDec partyEnc_partyDec boolEq posEq otherE pGet pSet maxN
  maxAccGet maxAccSet mMk mTrans mChall mComp mChallContainsE mDeleteE mAcceptE mInTransitE
  recPos posSender posEpoch posIdx mAcceptE_eval_trunc simDeliverCDF)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFHandlerDeliver

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lctEqBody opPure)
open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smDFPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (MirrorFits fits_mono'
  srcFitsW_mChallContainsE srcFitsW_mAcceptE)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (SrcInv SrcPost SrcLeaf LeafKit
  SrcOK.caseSum_src)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerTransmit (srcLeaf_opFree)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (opsAll opsAll_of_opFree
  smLiftQFreeOp smDFLeafKit liftQFree_smDF)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime (MirrorRegime)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (smDFSrcSig smDFSrcIface smDFAuxT
  dfTightQPre queryCert_dl_tight toVal_surj_dl)
open Computational.Proofs.WordRAM.Session.ChallSimEqCt (LctEqOK srcOK_caseOpt_mInTransitE)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SrcOK liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCode_tight
  dfTightChalWeight)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW)

/-! ## 1. Op-freedom (`opsAll`) for mirror bookkeeping helpers used by handler 3 -/

section MirrorOpsAllDeliver

variable {Key St St₂ Msg Coins RCoins C : Type}
  {O' : Ops (CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C)} {p : O'.Op → Bool}

theorem opsAll_boolEq {Γ} (a b : Expr O' Γ .bool)
    (ha : opsAll p a = true) (hb : opsAll p b = true) :
    opsAll p (boolEq a b) = true := by
  simp [boolEq, opsAll, ha, hb]

theorem opsAll_mChallContainsE {Γ} (Kc : ℕ) (s : Expr O' Γ mirrorTy)
    (pos : Expr O' Γ posTy) (hs : opsAll p s = true) (hpos : opsAll p pos = true) :
    opsAll p (mChallContainsE Kc s pos) = true := by
  simp [mChallContainsE, posEq, boolEq, posSender, posEpoch, posIdx, CryptoGames.SM.mChall,
    Expr.v0, Expr.v1, opsAll, hs, hpos]

theorem opsAll_mDeleteE {Γ} (Kc : ℕ) (s : Expr O' Γ mirrorTy) (pos : Expr O' Γ posTy)
    (hs : opsAll p s = true) (hpos : opsAll p pos = true) :
    opsAll p (mDeleteE Kc s pos) = true := by
  simp [mDeleteE, mMk, posEq, boolEq, recPos, posSender, posEpoch, posIdx,
    CryptoGames.SM.mSt, CryptoGames.SM.mB, CryptoGames.SM.mWin, CryptoGames.SM.mEpoch,
    CryptoGames.SM.mIdx, CryptoGames.SM.mTL, CryptoGames.SM.mTrans, CryptoGames.SM.mChall,
    CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc, CryptoGames.SM.mLeaks, CryptoGames.SM.mCorrs,
    Expr.v0, Expr.v1, Expr.v2, opsAll, hs, hpos]

theorem opsAll_mAcceptE {Γ} (Kc : ℕ) (s : Expr O' Γ mirrorTy) (q : Expr O' Γ .bool)
    (pos : Expr O' Γ posTy) (hs : opsAll p s = true) (hq : opsAll p q = true)
    (hpos : opsAll p pos = true) :
    opsAll p (mAcceptE Kc s q pos) = true := by
  have hd : opsAll p (mDeleteE Kc s pos) = true := opsAll_mDeleteE Kc s pos hs hpos
  simp [mAcceptE, mMk, pGet, pSet, maxN, CryptoGames.SM.leN, maxAccGet, maxAccSet,
    posEpoch, posIdx, CryptoGames.SM.mSt, CryptoGames.SM.mB, CryptoGames.SM.mWin,
    CryptoGames.SM.mEpoch, CryptoGames.SM.mIdx, CryptoGames.SM.mTL, CryptoGames.SM.mTrans,
    CryptoGames.SM.mChall, CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc,
    CryptoGames.SM.mLeaks, CryptoGames.SM.mCorrs, Expr.v0, opsAll, hd, hq, hpos]

end MirrorOpsAllDeliver

/-! ## 2. `ptEqTag` & `min`-gated `lctEqBody` work bound -/

section EqCtRoute

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)

/-- The `.ptEq` query tag in `reSampI (sessBaseIface …) (sessReSampFn …)`. -/
abbrev ptEqTag :
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag :=
  .inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩

/-- **`min`-gated dynamic work of `lctEqBody` under `sessDynKit.W.f` (`64 ≤ w ≤ 192`).** -/
theorem exprWork_lctEqBody_sessDynKit_le {hw64 : 64 ≤ w} {hw192 : w ≤ 192} (Mm : RAMMacros)
    {A' : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) A')
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (c₁ c₂ : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (aux : (ReductionDsl.IdKey.prod ReductionDsl.IdKey).denote) {Lbytes : ℕ}
    (hL : c₁.2.2.1.1.length ≤ Lbytes) :
    exprWork (sessDynKit hw64 hw192 Mm hfin qc).W.f
      (liftReX C K Dh encPt encT decT lam
        (lctEqBody ℓ Pt C Dh encPt encT lam
          (Γ := [.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)),
            ReductionDsl.IdKey.prod ReductionDsl.IdKey])
          (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
      (.cons (c₁, c₂) (.cons aux .nil)) ≤
      1377 * (Lbytes / w + 1) + 1377 * 76 := by
  let fW := (sessDynKit hw64 hw192 Mm hfin qc).W.f
  have hf_eq : ∀ (o : ReductionDsl.AtomicPureOp)
      (v : ((ReductionDsl.atomicPureOps ℓ Pt).dom o).denote),
      fW (.inl (.inl (.inl (.inl o)))) v =
        1377 * (ReductionDsl.atomicPureOps ℓ Pt).cost o +
          1377 * Compile.CompMFTable.compSz ℓ Pt w o v := fun _ _ => rfl
  have hstep :
      exprWork fW
        (liftReX C K Dh encPt encT decT lam
          (lctEqBody ℓ Pt C Dh encPt encT lam
            (Γ := [.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)),
              ReductionDsl.IdKey.prod ReductionDsl.IdKey])
            (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
        (.cons (c₁, c₂) (.cons aux .nil)) =
      0 + (fW (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (c₁.2.2.1.1, c₂.2.2.1.1) +
        (fW (.inl (.inl (.inl (.inl .u64Eq)))) (c₁.2.2.1.2, c₂.2.2.1.2) +
         fW (.inl (.inl (.inl (.inl .bv256Eq)))) (c₁.2.2.2, c₂.2.2.2))) := by
    simp only [liftReX, lctEqBody, opPure, inlOpsE, exprWork, Expr.eval, Env.get, Nat.add_zero,
      Nat.zero_add]
  change exprWork fW _ _ ≤ _; rw [hstep, hf_eq, hf_eq, hf_eq]
  have hc1 : (ReductionDsl.atomicPureOps ℓ Pt).cost (.bytesEq 32 32) = 64 := rfl
  have hc2 : (ReductionDsl.atomicPureOps ℓ Pt).cost .u64Eq = 2 := rfl
  have hc3 : (ReductionDsl.atomicPureOps ℓ Pt).cost .bv256Eq = 2 := rfl
  have hs1 : Compile.CompMFTable.compSz ℓ Pt w (.bytesEq 32 32) (c₁.2.2.1.1, c₂.2.2.1.1) =
      min c₁.2.2.1.1.length c₂.2.2.1.1.length / w + 1 := rfl
  have hs2 : Compile.CompMFTable.compSz ℓ Pt w .u64Eq (c₁.2.2.1.2, c₂.2.2.1.2) = 4 := rfl
  have hs3 : Compile.CompMFTable.compSz ℓ Pt w .bv256Eq (c₁.2.2.2, c₂.2.2.2) = 4 := rfl
  have hm : min c₁.2.2.1.1.length c₂.2.2.1.1.length / w ≤ Lbytes / w :=
    Nat.div_le_div_right ((Nat.min_le_left _ _).trans hL)
  rw [hc1, hc2, hc3, hs1, hs2, hs3]; omega

end EqCtRoute

/-! ## 3. Handler 3 (`simDeliverCDF`) `SrcOK`, parametric in `qFuel ≤ q + 2` -/

section Deliver

@[expose] def deliverPre {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (idOf : Party → IdentityKey)
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (capNat qep qFuel n Lq : ℕ) {Γ : List (Ty (smDFSrcSig ℓ Pt))}
    (sv : Var Γ mirrorTy)
    (av : Var Γ (.prod .bool (.base .ct)))
    (aux : (smDFAuxT ℓ Pt).denote) (ρs : Env Γ) : Prop :=
  aux = (idOf .A, idOf .B) ∧
    (∃ st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt),
      ρs.get sv = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (n + 1) st) ∧
    dfTightQPre Lq .dl
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .dl) (ρs.get av)) aux

@[expose] def deliverPost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (capNat qep qFuel n : ℕ) {Γ : List (Ty (smDFSrcSig ℓ Pt))}
    (av : Var Γ (.prod .bool (.base .ct)))
    (_aux : (smDFAuxT ℓ Pt).denote) (ρs : Env Γ)
    (v : ((.prod (.opt (smRrTy Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) Unit (Fig8C Pt))) mirrorTy : Ty (smDFSrcSig ℓ Pt))).denote) : Prop :=
  (∃ st' : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt),
    v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK capNat qep qFuel n st') ∧
    ∃ rr₀ : ((smDFSrcIface ℓ Pt).cod .dl).denote,
      let y₀ : ((fig8SmIfaceDF ℓ Pt).cod .dl).denote :=
        toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .dl) rr₀
      A (.inr (.inr SMTagDF.dl))
        (((ρs.get av).1, toDenSM ℓ Pt .ct (ρs.get av).2) :
          ((fig8SmIfaceDF ℓ Pt).dom .dl).denote) y₀ ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .dl) y₀ ∧
      (v.1 = rr₀ ∨
        ∃ t' i' m, rr₀ = some (.inr (t', i', m)) ∧ v.1 = some (.inr (t', i', none)))

private theorem smDFLeaf_opFree_dl {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} (idOf : Party → IdentityKey)
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} {t : Ty (smDFSrcSig ℓ Pt)}
    {R : (smDFAuxT ℓ Pt).denote → Env Γ → Prop}
    (e : Expr (fig8SmOpsShallow ℓ Pt) Γ t)
    (hfree : opsAll (fun _ => false) e = true)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      srcFitsW w (fun _ _ => False) e ρs) :
    SrcLeaf K decT hw0 Wd
      (smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w
        (aEnc ℓ Pt) idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) :
        LeafKit (I := fig8SmIfaceDF ℓ Pt) w (aEnc ℓ Pt)
          (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) (toDenSM ℓ Pt)) R e 0 :=
  srcLeaf_opFree _ (liftQFree_smDF e (opsAll_of_opFree smLiftQFreeOp e hfree)) hfree hR

private theorem mirrorFits_of_le {w q qep B₀ qFuel k : ℕ}
    {Msg C : Type} {MsgOK : Msg → Prop} {CtOK : C → Prop}
    {st : CryptoGames.SM.Thm1.Mirror Msg C} (hqF : qFuel ≤ q + 2)
    (hReg : MirrorRegime w q qep B₀) (hreach : MirrorReach MsgOK CtOK B₀ qep qFuel k st) :
    MirrorFits w 3 st :=
  MirrorFits.of_reach hreach (fits_mono' (by nlinarith) hReg.hD)

/-- **Handler 3 (`simDeliverCDF`) `SrcOK`, parametric in `qFuel ≤ q + 2`.** -/
theorem srcOK_simDeliverCDF {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (Mm : RAMMacros)
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) A)
    (capPrim : ℕ) (capTag : SMTagDF → ℕ) {cap : ℕ} (capNat : ℕ)
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.dl)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.dl)) x y)
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    {q qep qFuel n Lq Bpt Blct : ℕ} (hqF : qFuel ≤ q + 2)
    (hReg : MirrorRegime w q qep capNat)
    (hBpt : ∀ p₁ p₂ : Pt,
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W.q
        (ptEqTag C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0) (p₁, p₂) ≤ Bpt)
    (hLct : ∀ (rCt c : Fig8C Pt) aux, CtOK rCt →
      exprWork (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W.f
        (liftReX C K Dh encPt encT decT lam
          (lctEqBody ℓ Pt C Dh encPt encT lam
            (Γ := [.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)),
              ReductionDsl.IdKey.prod ReductionDsl.IdKey])
            (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
        (Env.cons (t := .prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)))
          (toDenSM ℓ Pt .ct rCt, toDenSM ℓ Pt .ct c)
          (Env.cons (t := ReductionDsl.IdKey.prod ReductionDsl.IdKey) aux .nil)) ≤ Blct)
    (hLctFit : ∀ (rCt c : Fig8C Pt) (p : Bool), CtOK rCt →
      dfTightQPre Lq .dl (p, toDenSM ℓ Pt .ct c) () →
      Fits w (16 * w *
        (((toDenSM ℓ Pt .ct rCt).2.2.1.1.length + 31) / 32 +
          ((toDenSM ℓ Pt .ct c).2.2.1.1.length + 31) / 32 + 5)))
    {Γ : List (Ty (smDFSrcSig ℓ Pt))}
    (sv : Var Γ mirrorTy)
    (av : Var Γ (.prod .bool (.base .ct))) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (deliverPre idOf MsgOK CtOK capNat qep qFuel n Lq sv av))
      (simDeliverCDF
        (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt)
        (init := fun _ _ => none) (send := fun _ _ _ => none) (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq (LibsignalMsgPublicPart × Plain ℓ) instBEqOfDecidableEq)
        (eqCt := @BEq.beq (Fig8C Pt) instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none)
        qFuel
        (.var sv : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
        (.var av : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.base .ct))))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (deliverPre idOf MsgOK CtOK capNat qep qFuel n Lq sv av)
        (deliverPost A MsgOK CtOK capNat qep qFuel n av))
      (97 * Lq + dfTightChalWeight w capTag .dl + qFuel * (Bpt + Blct)) := by
  let L : LeafKit (I := fig8SmIfaceDF ℓ Pt) w (aEnc ℓ Pt)
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) (toDenSM ℓ Pt) :=
    smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      w (aEnc ℓ Pt) idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim)
  let Bq : ℕ := 97 * Lq + dfTightChalWeight w capTag .dl
  let Bs : ℕ := qFuel * (Bpt + Blct)
  have hKq : Fits w qFuel := fits_mono' hqF hReg.hK
  let pairTy : Ty (smDFSrcSig ℓ Pt) := .prod mirrorTy (.prod .bool (.base .ct))
  let rrTy : Ty (smDFSrcSig ℓ Pt) :=
    smRrTy Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)
  let timTy : Ty (smDFSrcSig ℓ Pt) := .prod .nat (.prod .nat (.opt (.base .msg)))
  unfold simDeliverCDF
  refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.conseq_src
    ?_ (fun _ _ h => h) (fun _ _ _ _ h => h)
    (show 0 + ((0 + Bq) + (0 + (0 + (Bs + 0)))) ≤ Bq + Bs by omega)
  refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.bind_src
    (a := pairTy) (Sa := fun _ ρs x => x = (ρs.get sv, ρs.get av))
    (Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.ret_src L
      (smDFLeaf_opFree_dl idOf _ rfl fun _ _ hR => ⟨hR.1, ⟨trivial, trivial⟩⟩)
      fun _ _ _ => rfl) ?_
  refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.bind_src
    (a := (.opt rrTy : Ty (smDFSrcSig ℓ Pt)))
    (Sa := fun _ (ρs₁ : Env (pairTy :: Γ)) (y : ((.opt rrTy : Ty (smDFSrcSig ℓ Pt))).denote) =>
      let y₀ : ((fig8SmIfaceDF ℓ Pt).cod .dl).denote :=
        toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .dl) y
      A (.inr (.inr SMTagDF.dl))
        (((envHd ρs₁).2.1, toDenSM ℓ Pt .ct (envHd ρs₁).2.2) :
          ((fig8SmIfaceDF ℓ Pt).dom .dl).denote) y₀ ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .dl) y₀) ?_ ?_
  · refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.query_src
      (I := fig8SmIfaceDF ℓ Pt) (QPre := dfTightQPre Lq .dl)
      (QPost := fun x _ y => A (.inr (.inr SMTagDF.dl)) x y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .dl) y)
      L CryptoGames.SM.SMTagDF.dl
      (smDFLeaf_opFree_dl idOf _ rfl fun _ _ hR => ⟨hR.1.1, trivial⟩)
      (queryCert_dl_tight hw64 hw192 hw0 Mm hfin capPrim capTag capNat hAimp (pairTy :: Γ) Lq)
      (fun _ ρs₁ hR => by
        rcases ρs₁ with _ | ⟨x₀, ρs⟩
        obtain ⟨hR0, hpair⟩ := hR; change x₀ = (ρs.get sv, ρs.get av) at hpair; subst hpair
        exact hR0.2.2)
      (fun _ ρs₁ y _ hq => by
        rcases ρs₁ with _ | ⟨x₀, ρs⟩
        obtain ⟨v, rfl⟩ := toVal_surj_dl (ℓ := ℓ) (Pt := Pt) y; exact ⟨v, rfl, hq.1, hq.2⟩)
  refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.caseOpt_src
    (Bb := 0 + (Bs + 0)) L
    (smDFLeaf_opFree_dl idOf _ rfl fun _ _ hR => ⟨hR.1.1.1, trivial⟩) ?_ ?_
  · refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.conseq_src
      (Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.ret_src L
        (smDFLeaf_opFree_dl idOf _ rfl fun _ _ hR => ⟨hR.1.1.1.1, ⟨trivial, trivial⟩⟩)
        fun _ ρs₂ hR => by
          rcases ρs₂ with _ | ⟨optRr, _ | ⟨x₀, ρs⟩⟩
          obtain ⟨⟨⟨hR0, hpair⟩, hA, hfit⟩, hnone⟩ := hR
          change x₀ = (ρs.get sv, ρs.get av) at hpair; change optRr = none at hnone
          subst hpair; subst hnone; obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR0
          exact ⟨⟨st, hst, hreach.mono (Nat.le_succ n)⟩, none, hA, hfit, Or.inl rfl⟩)
      (fun _ _ h => h) (fun _ _ _ _ h => h) (Nat.zero_le _)
  · refine SrcOK.caseSum_src (Be := 0) (Bb := Bs + 0) L
      (smDFLeaf_opFree_dl idOf _ rfl fun _ _ hR => ⟨hR.1.1.1.1, trivial⟩) ?_ ?_
    · refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.conseq_src
        (Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.ret_src L
          (smDFLeaf_opFree_dl idOf _ rfl fun _ _ hR => ⟨hR.1.1.1.1.1, ⟨trivial, trivial⟩⟩)
          fun _ ρs₄ hR => by
            rcases ρs₄ with _ | ⟨u, _ | ⟨rr, _ | ⟨optRr, _ | ⟨x₀, ρs⟩⟩⟩⟩
            obtain ⟨⟨⟨⟨hR0, hpair⟩, hA, hfit⟩, hsome⟩, hrr⟩ := hR
            change x₀ = (ρs.get sv, ρs.get av) at hpair
            change optRr = some rr at hsome; change rr = .inl u at hrr
            cases u; subst hpair; subst hsome; subst hrr; obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR0
            exact ⟨⟨st, hst, hreach.mono (Nat.le_succ n)⟩, some (.inl ()), hA, hfit, Or.inl rfl⟩)
        (fun _ _ h => h) (fun _ _ _ _ h => h) (Nat.zero_le _)
    · let vPair : Expr (fig8SmOpsShallow ℓ Pt) (timTy :: rrTy :: .opt rrTy :: pairTy :: Γ) pairTy :=
        .var (.succ (.succ (.succ .zero)))
      let stOf : Env (timTy :: rrTy :: .opt rrTy :: pairTy :: Γ) →
          CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
        fun ρs₄ => mirrorDec (ρs₄.get (.succ (.succ (.succ .zero)))).1
      have hConstFit : Fits w (16 * w * (4 + 1)) := by
        change 16 * w * (4 + 1) < 2 ^ w
        calc 16 * w * (4 + 1) ≤ 16 * 192 * 5 := by omega
          _ < 2 ^ 64 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw64
      refine srcOK_caseOpt_mInTransitE (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt)
        (I₁ := smDFSrcIface ℓ Pt) (hw0 := hw0) (enc := aEnc ℓ Pt) (A := A)
        (Wd := (sessDynKit hw64 hw192 Mm hfin
          (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W)
        (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).sampMacro
        (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam).queryMacro
        (Kc := qFuel) (M_len := qFuel) (BptEq := Bpt) (Blct := Blct) (Bb := 0)
        (B₀ := capNat) (qep := qep) (qFuel := qFuel) (k := n + 1)
        (MsgOK := MsgOK) (CtOK := CtOK)
        (.fst vPair) (otherE (.fst (.snd vPair))) (.snd (.snd vPair)) _ _ stOf hKq
        (fun ⟨p₁, p₂⟩ => hBpt p₁ p₂) rfl rfl rfl ?_ ?_ ?_
      · intro aux ρs₄ hR
        rcases ρs₄ with _ | ⟨tim, _ | ⟨rr, _ | ⟨optRr, _ | ⟨x₀, ρs⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨hR0, hpair⟩, _⟩, _⟩, _⟩ := hR
        change deliverPre idOf MsgOK CtOK capNat qep qFuel n Lq sv av aux ρs at hR0
        change x₀ = (ρs.get sv, ρs.get av) at hpair; subst hpair
        obtain ⟨_, ⟨st, hst, hreach⟩, hqpre⟩ := hR0
        have hstOf : stOf (.cons tim (.cons rr (.cons optRr (.cons (ρs.get sv, ρs.get av) ρs)))) = st := by
          dsimp only [stOf, Env.get]; rw [hst]; simp
        rw [hstOf]
        refine ⟨by rw [← hst]; rfl,
          by simp [vPair, compilePureAuxExpr, exprFitsW],
          by simp [vPair, compilePureAuxExpr, exprWork],
          by simp [otherE, vPair, compilePureAuxExpr, exprFitsW],
          by simp [otherE, vPair, compilePureAuxExpr, exprWork],
          by simp [vPair, compilePureAuxExpr, exprFitsW],
          by simp [vPair, compilePureAuxExpr, exprWork],
          hreach, by rw [List.length_take]; exact Nat.min_le_left _ _, fun r₀ hr₀ => ?_⟩
        have hct : CtOK r₀.ct := (hreach.trans_ok r₀ hr₀).2.2.2
        have hfitB := hLctFit r₀.ct (ρs.get av).2 (ρs.get av).1 hct hqpre
        have hwork := hLct r₀.ct (ρs.get av).2 aux hct
        simp only [liftReX, lctEqBody, opPure, inlOpsE, exprWork, Expr.eval, Env.get,
          Nat.add_zero, Nat.zero_add] at hwork
        change LctEqOK hw0 _ (toDenSM ℓ Pt .ct r₀.ct) (toDenSM ℓ Pt .ct (ρs.get av).2) Blct
        refine ⟨?_, hConstFit, hConstFit, by omega⟩
        change 16 * w * ((1 + (((toDenSM ℓ Pt .ct r₀.ct).2.2.1.1.length + 31) / 32 + 1) +
          (((toDenSM ℓ Pt .ct (ρs.get av).2).2.2.1.1.length + 31) / 32 + 1)) + 1 + 1) < 2 ^ w
        exact fits_mono' (Nat.mul_le_mul_left (16 * w) (by omega)) hfitB
      · refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.ret_src L
          (smDFLeaf_opFree_dl idOf _ rfl fun _ _ hR => ⟨hR.1.1.1.1.1, ⟨trivial, trivial⟩⟩)
          fun _ ρs₄ hR => by
            rcases ρs₄ with _ | ⟨tim, _ | ⟨rr, _ | ⟨optRr, _ | ⟨x₀, ρs⟩⟩⟩⟩
            obtain ⟨⟨⟨⟨hR0, hpair⟩, hA, hfit⟩, hsome⟩, hrr⟩ := hR
            change x₀ = (ρs.get sv, ρs.get av) at hpair
            change optRr = some rr at hsome; change rr = .inr tim at hrr
            subst hpair; subst hsome; subst hrr; obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR0
            exact ⟨⟨st, hst, hreach.mono (Nat.le_succ n)⟩, some (.inr tim), hA, hfit, Or.inl rfl⟩
      · refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.ret_src L ?_ ?_
        · refine smDFLeaf_opFree_dl idOf _ ?_ ?_
          · simp only [opsAll, Bool.and_eq_true, Bool.and_true]
            exact ⟨⟨rfl, rfl, opsAll_mChallContainsE qFuel _ _ rfl rfl, rfl⟩,
              opsAll_mAcceptE qFuel _ _ _ rfl rfl rfl⟩
          · intro aux ρs₅ hR
            rcases ρs₅ with _ | ⟨rEnc, _ | ⟨tim, _ | ⟨rr, _ | ⟨optRr, _ | ⟨x₀, ρs⟩⟩⟩⟩⟩
            obtain ⟨⟨⟨⟨⟨hR0, hpair⟩, _⟩, _⟩, _⟩, _⟩ := hR
            change deliverPre idOf MsgOK CtOK capNat qep qFuel n Lq sv av aux ρs at hR0
            change x₀ = (ρs.get sv, ρs.get av) at hpair; subst hpair
            obtain ⟨haux, ⟨st, hst, hreach⟩, _⟩ := hR0
            have hF : MirrorFits w 3 st := mirrorFits_of_le hqF hReg hreach
            exact ⟨haux, ⟨trivial, trivial, srcFitsW_mChallContainsE hKq trivial trivial,
              by split <;> trivial⟩, srcFitsW_mAcceptE hst hF hKq trivial trivial trivial⟩
        · intro aux ρs₅ hR
          rcases ρs₅ with _ | ⟨rEnc, _ | ⟨tim, _ | ⟨rr, _ | ⟨optRr, _ | ⟨x₀, ρs⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨⟨hR0, hpair⟩, hA, hfit⟩, hsome⟩, hrr⟩, ⟨r, hrMem, hrEq⟩⟩ := hR
          change deliverPre idOf MsgOK CtOK capNat qep qFuel n Lq sv av aux ρs at hR0
          change x₀ = (ρs.get sv, ρs.get av) at hpair
          change optRr = some rr at hsome; change rr = .inr tim at hrr
          subst hpair; subst hsome; subst hrr; subst hrEq
          obtain ⟨_, ⟨st, hst, hreach⟩, _⟩ := hR0
          have hstOf : stOf (.cons tim (.cons (.inr tim) (.cons (some (.inr tim))
              (.cons (ρs.get sv, ρs.get av) ρs)))) = st := by
            dsimp only [stOf, Env.get]; rw [hst]; simp
          change r ∈ (stOf (.cons tim (.cons (.inr tim) (.cons (some (.inr tim))
            (.cons (ρs.get sv, ρs.get av) ρs))))).trans at hrMem
          rw [hstOf] at hrMem
          have htr : st.trans.length ≤ qFuel := by have := hreach.trans_le; omega
          have hch : st.chall.length ≤ qFuel := by have := hreach.chall_le; omega
          set P : Party := partyDec (ρs.get av).1
          have hp : (ρs.get av).1 = partyEnc P := (partyEnc_partyDec _).symm
          have hrOK := hreach.trans_ok r hrMem
          refine ⟨⟨{ st with comp := st.comp.take qFuel }.accept P () r.pos, ?_,
            MirrorReach.accept_take hreach P r.pos
              (le_trans hrOK.1 (le_max_left _ _)) (le_trans hrOK.2.1 (le_max_left _ _))⟩,
            some (.inr tim), hA, hfit, ?_⟩
          · exact mAcceptE_eval_trunc qFuel _ _ _ _ st P r.pos htr hch hst hp rfl
          dsimp only [Expr.eval, Expr.v1, Expr.v4, Env.get, recPos]
          split
          · right; exact ⟨tim.1, tim.2.1, tim.2.2, rfl, rfl⟩
          · left; rfl

end Deliver

end Computational.Proofs.WordRAM.Session.ChallSimDFHandlerDeliver
