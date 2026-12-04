/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit  -- proof-setup: allow-public-import opsAll and smDFLeafKit appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts  -- proof-setup: allow-public-import smDFSrcSig, smDFSrcIface, dfTightQPre and fig8DFChalAnsA appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime  -- proof-setup: allow-public-import MirrorRegime appears in exported theorems
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim  -- proof-setup: allow-public-import simTransmitC'DFPaper appears in exported theorems

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var SMTagDF atomicFig8Ops atomicSessionOps
  atomicSig fig8CtT fig8SmIfaceDF)
open _root_.MainSecurity (RAMMacros)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM (SMOp GameState mirrorTy mirrorEnc posTy recTy partyEnc partyDec
  partyEnc_partyDec pGet pSet boolEq maxN sendsInE healedByE maxOptE mMk mEpoch mIdx mSafeChE
  mLeakE mEpMgmtE mRecordE mEpMgmtE_eval mRecordE_eval simTransmitC'DFPaper)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFHandlerTransmit

open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy toVal)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SrcOK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCode_tight
  dfTightChalWeight)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smDFPureAuxBundle
  smOpMacro)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (SrcInv SrcPost SrcLeaf LeafKit)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (opsAll opsAll_of_opFree
  exprWork_eq_zero_of_opFree smLiftQFreeOp smDFLeafKit liftQFree_smDF srcLeaf_noOps)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (smDFSrcSig smDFSrcIface smDFAuxT
 dfTightQPre queryCert_tr_tight toVal_surj_tr)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime (MirrorRegime)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (MirrorFits fits_mono' srcFitsW_pGet
  srcFitsW_mEpMgmtE srcFitsW_mRecordE)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)

/-! ## 1. Mirror `opsAll` helpers -/

section MirrorOpsAll

variable {Key St St₂ Msg Coins RCoins C : Type}
  {O' : Ops (CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C)} {p : O'.Op → Bool}

theorem opsAll_pGet {Γ} {t} (m : Expr O' Γ (.prod t t)) (b : Expr O' Γ .bool)
    (hm : opsAll p m = true) (hb : opsAll p b = true) : opsAll p (pGet m b) = true := by
  simp [pGet, Expr.v0, opsAll, hm, hb]

theorem opsAll_mSafeChE {Γ} (Δ : ℕ) (s : Expr O' Γ mirrorTy) (b : Expr O' Γ .bool)
    (hs : opsAll p s = true) (hb : opsAll p b = true) :
    opsAll p (mSafeChE Δ s b) = true := by
  simp [mSafeChE, healedByE, pGet, CryptoGames.SM.leN, CryptoGames.SM.mTL, CryptoGames.SM.mEpoch,
    Expr.v0, Expr.v1, opsAll, hs, hb]

theorem opsAll_mEpMgmtE {Γ} (Δ qep : ℕ) (s : Expr O' Γ mirrorTy)
    (b bad : Expr O' Γ .bool) (hs : opsAll p s = true) (hb : opsAll p b = true)
    (hbad : opsAll p bad = true) :
    opsAll p (mEpMgmtE Δ qep s b bad) = true := by
  simp [mEpMgmtE, mLeakE, mSafeChE, healedByE, sendsInE, maxOptE, maxN, CryptoGames.SM.leN,
    mMk, pGet, pSet, CryptoGames.SM.mSt, CryptoGames.SM.mB, CryptoGames.SM.mWin,
    CryptoGames.SM.mEpoch, CryptoGames.SM.mIdx, CryptoGames.SM.mTL, CryptoGames.SM.mTrans,
    CryptoGames.SM.mChall, CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc, CryptoGames.SM.mLeaks,
    CryptoGames.SM.mCorrs, Expr.v0, Expr.v1, opsAll, hs, hb, hbad]

theorem opsAll_mRecordE {Γ} (Δ : ℕ) (s : Expr O' Γ mirrorTy) (b : Expr O' Γ .bool)
    (r : Expr O' Γ recTy) (isChall : Expr O' Γ .bool)
    (hs : opsAll p s = true) (hb : opsAll p b = true) (hr : opsAll p r = true)
    (hc : opsAll p isChall = true) :
    opsAll p (mRecordE Δ s b r isChall) = true := by
  simp [mRecordE, mSafeChE, healedByE, CryptoGames.SM.leN, mMk, pGet, pSet,
    CryptoGames.SM.mSt, CryptoGames.SM.mB, CryptoGames.SM.mWin, CryptoGames.SM.mEpoch,
    CryptoGames.SM.mIdx, CryptoGames.SM.mTL, CryptoGames.SM.mTrans, CryptoGames.SM.mChall,
    CryptoGames.SM.mComp, CryptoGames.SM.mMaxAcc, CryptoGames.SM.mLeaks, CryptoGames.SM.mCorrs,
    CryptoGames.SM.recPos, CryptoGames.SM.posIdx, Expr.v0, Expr.v1, opsAll, hs, hb, hr, hc]

end MirrorOpsAll

/-! ## 2. Generic op-free leaf pattern

Every leaf of handlers 1, 2, 4, 5, 6 (the mirror updates `mEpMgmtE`, `mRecordE`, tuple
projections, `return`s) is op-free, hence costs 0 source work. `srcLeaf_opFree` turns the two
syntactic checks plus the per-environment `AuxOK`/`srcFitsW` facts into a `SrcLeaf` at bound 0.
Instantiate `L := smDFLeafKit w (aEnc ℓ Pt) idOf OpOK hOp` and `hq := liftQFree_smDF e _`. -/

section LeafPattern

open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    I₁ (withAtomicSmp I) auxT}
  {toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote}

/-- **Leaf pattern.** An op-free, `LiftQFree` source expression is a `SrcLeaf` at bound `0`
as soon as the invariant gives `AuxOK` and the source fits. -/
theorem srcLeaf_opFree (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {e : Expr O₁ Γ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M e))
    (hfree : opsAll (fun _ => false) e = true)
    (hR : ∀ aux ρs, R aux ρs → L.AuxOK aux ∧ srcFitsW w (L.OpOK aux) e ρs) :
    SrcLeaf K decT hw0 Wd L R e 0 :=
  ⟨hq, fun aux ρs h => ⟨(hR aux ρs h).1, (hR aux ρs h).2,
    (exprWork_eq_zero_of_opFree _ e hfree ρs).le⟩⟩

end LeafPattern

/-! ## 3. Handler 1 (`simTransmitC'DFPaper`) `SrcOK`

`simTransmitC'DFPaper 3 qep (.var sv) (.var av)` sends the coin-stripped `.tr` query `(p, m, none)`
and updates the mirror via `mEpMgmtE` and `mRecordE`. All its leaves are op-free, so the dynamic
bound equals the single tight `.tr` query-cert weight: `97 * Lq + dfTightChalWeight w capTag .tr`.
Because the handler uses no `SMOp`, its statement carries **no** `OpOK` / `hOp` hypothesis. -/

section Transmit

/-- Source precondition for handler 1 (`simTransmitC'DFPaper`), parametric in `qFuel`. Pins
`aux = (idOf .A, idOf .B)`, gives a `MirrorReach` state at fuel `n + 1` (with `B₀ := capNat`,
total budget `qFuel`), `MsgOK` on the incoming message `m`, and wire length `≤ Lq` for the
coin-stripped `.tr` query `(p, m, none)`. -/
@[expose] def transmitPre_qFuel {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (idOf : Party → IdentityKey)
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (capNat qep qFuel n Lq : ℕ) {Γ : List (Ty (smDFSrcSig ℓ Pt))}
    (sv : Var Γ mirrorTy)
    (av : Var Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins)))))
    (aux : (smDFAuxT ℓ Pt).denote) (ρs : Env Γ) : Prop :=
  aux = (idOf .A, idOf .B) ∧
    (∃ st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt),
      ρs.get sv = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (n + 1) st) ∧
    MsgOK (ρs.get av).2.1 ∧
    dfTightQPre Lq .tr
      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .tr)
        ((ρs.get av).1, (ρs.get av).2.1, none)) aux

/-- Source postcondition for handler 1 (`simTransmitC'DFPaper`), parametric in `qFuel`. Provides
`MirrorReach` at fuel `n` for the resulting mirror, plus `A`-admissibility, `ValFitsW`, and `CtOK`
on the returned ciphertext option `v.1`. -/
@[expose] def transmitPost_qFuel {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (capNat qep qFuel n : ℕ) {Γ : List (Ty (smDFSrcSig ℓ Pt))}
    (av : Var Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins)))))
    (_aux : (smDFAuxT ℓ Pt).denote) (ρs : Env Γ)
    (v : ((.prod (.opt (.base .ct)) mirrorTy : Ty (smDFSrcSig ℓ Pt))).denote) : Prop :=
  (∃ st' : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt),
    v.2 = mirrorEnc st' ∧ MirrorReach MsgOK CtOK capNat qep qFuel n st') ∧
    A (.inr (.inr SMTagDF.tr))
      (((ρs.get av).1, toDenSM ℓ Pt .msg (ρs.get av).2.1, none) :
        ((fig8SmIfaceDF ℓ Pt).dom .tr).denote)
      (v.1.map (toDenSM ℓ Pt .ct) : ((fig8SmIfaceDF ℓ Pt).cod .tr).denote) ∧
    ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .tr)
      (v.1.map (toDenSM ℓ Pt .ct)) ∧
    (∀ c, v.1 = some c → CtOK c)

private theorem mirrorFits_of_le {w q qep B₀ qFuel k : ℕ}
    {Msg C : Type} {MsgOK : Msg → Prop} {CtOK : C → Prop}
    {st : CryptoGames.SM.Thm1.Mirror Msg C} (hqF : qFuel ≤ q + 2)
    (hReg : MirrorRegime w q qep B₀) (hreach : MirrorReach MsgOK CtOK B₀ qep qFuel k st) :
    MirrorFits w 3 st :=
  MirrorFits.of_reach hreach (fits_mono' (by nlinarith) hReg.hD)

/-- **Handler 1 (`simTransmitC'DFPaper`) `SrcOK`, parametric in `qFuel ≤ q + 2` and `CtOK`.**
Covers both `qFuel = q` (`challSimDF'PaperAtomicProg`) and `qFuel = q + 2`. Dynamic work bound:
`97 * Lq + dfTightChalWeight w capTag .tr` (all mirror leaves are op-free and cost `0`). -/
theorem srcOK_simTransmitC'DFPaper_qFuel {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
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
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.tr)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.tr)) x y)
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (hCt : ∀ x c, A (.inr (.inr SMTagDF.tr)) x (some (toDenSM ℓ Pt .ct c)) → CtOK c)
    {q qep qFuel n Lq : ℕ} (hqF : qFuel ≤ q + 2) (hReg : MirrorRegime w q qep capNat)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))}
    (sv : Var Γ mirrorTy)
    (av : Var Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins))))) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (transmitPre_qFuel idOf MsgOK CtOK capNat qep qFuel n Lq sv av))
      (simTransmitC'DFPaper
        (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt)
        (init := fun _ _ => none) (send := fun _ _ _ => none) (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq (LibsignalMsgPublicPart × Plain ℓ) instBEqOfDecidableEq)
        (eqCt := @BEq.beq (Fig8C Pt) instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none)
        3 qep
        (.var sv : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
        (.var av : Expr (fig8SmOpsShallow ℓ Pt) Γ
          (.prod .bool (.prod (.base .msg) (.opt (.base .coins))))))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (transmitPre_qFuel idOf MsgOK CtOK capNat qep qFuel n Lq sv av)
        (transmitPost_qFuel A MsgOK CtOK capNat qep qFuel n av))
      (97 * Lq + dfTightChalWeight w capTag .tr) := by
  let L : LeafKit (I := fig8SmIfaceDF ℓ Pt) w (aEnc ℓ Pt)
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) (toDenSM ℓ Pt) :=
    smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      w (aEnc ℓ Pt) idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim)
  let Bq : ℕ := 97 * Lq + dfTightChalWeight w capTag .tr
  unfold simTransmitC'DFPaper
  refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.conseq_src
    ?_ (fun _ _ h => h) (fun _ _ _ _ h => h)
    (show 0 + ((0 + Bq) + (0 + 0)) ≤ Bq by omega)
  -- Step 1: `(s0, p, m, _) ← return (s, arg)`
  let pairTy : Ty (smDFSrcSig ℓ Pt) :=
    .prod mirrorTy (.prod .bool (.prod (.base .msg) (.opt (.base .coins))))
  refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.bind_src
    (a := pairTy)
    (Sa := fun _ ρs x => x = (ρs.get sv, ρs.get av))
    (Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.ret_src L
      (srcLeaf_noOps idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) _ rfl
        (fun _ _ hR => hR.1) fun _ _ _ => ⟨trivial, trivial⟩)
      fun _ _ _ => rfl)
    ?_
  -- Step 2: `optC ← query SMTagDF.tr (p, m, none)`
  refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.bind_src
    (a := (.opt (.base .ct) : Ty (smDFSrcSig ℓ Pt)))
    (Sa := fun _ (ρs₁ : Env (pairTy :: Γ)) (y : Option (Fig8C Pt)) =>
      A (.inr (.inr SMTagDF.tr))
        (((envHd ρs₁).2.1, toDenSM ℓ Pt .msg (envHd ρs₁).2.2.1, none) :
          ((fig8SmIfaceDF ℓ Pt).dom .tr).denote)
        (y.map (toDenSM ℓ Pt .ct) : ((fig8SmIfaceDF ℓ Pt).cod .tr).denote) ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .tr)
        (y.map (toDenSM ℓ Pt .ct)))
    ?_ ?_
  · refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.query_src
      (I := fig8SmIfaceDF ℓ Pt)
      (QPre := dfTightQPre Lq .tr)
      (QPost := fun x _ y => A (.inr (.inr SMTagDF.tr)) x y ∧
        ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .tr) y)
      L CryptoGames.SM.SMTagDF.tr ?_
      (queryCert_tr_tight hw64 hw192 hw0 Mm hfin capPrim capTag capNat hAimp (pairTy :: Γ) Lq)
      ?_ ?_
    · exact srcLeaf_noOps idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) _ rfl
        (fun _ _ hR => hR.1.1) fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩
    · intro aux ρs₁ hR
      cases ρs₁ with
      | cons x₀ ρs =>
        obtain ⟨hR0, hpair⟩ := hR
        change transmitPre_qFuel idOf MsgOK CtOK capNat qep qFuel n Lq sv av aux ρs at hR0
        change x₀ = (ρs.get sv, ρs.get av) at hpair
        subst hpair
        exact hR0.2.2.2
    · intro aux ρs₁ y hR hq
      cases ρs₁ with
      | cons x₀ ρs =>
        obtain ⟨v, rfl⟩ := toVal_surj_tr (ℓ := ℓ) (Pt := Pt) y
        exact ⟨v, rfl, hq.1, hq.2⟩
  -- Step 3: `match optC with | none => ... | some ct => ...`
  refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.caseOpt_src
    (Bb := 0 + 0) L ?_ ?_ ?_
  · exact srcLeaf_noOps idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) _ rfl
      (fun _ _ hR => hR.1.1.1) fun _ _ _ => trivial
  · -- Branch `optC = none`: `return (none, s0)`
    refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.ret_src (B := 0) L ?_ ?_
    · exact srcLeaf_noOps idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) _ rfl
        (fun _ _ hR => hR.1.1.1.1) fun _ _ _ => ⟨trivial, trivial⟩
    · intro aux ρs₂ hR
      cases ρs₂ with
      | cons optC ρs₁ =>
        cases ρs₁ with
        | cons x₀ ρs =>
          obtain ⟨⟨⟨hR0, hpair⟩, hA, hfit⟩, hnone⟩ := hR
          change transmitPre_qFuel idOf MsgOK CtOK capNat qep qFuel n Lq sv av aux ρs at hR0
          change x₀ = (ρs.get sv, ρs.get av) at hpair
          change optC = none at hnone
          subst hpair; subst hnone
          obtain ⟨_, ⟨st, hst, hreach⟩, _, _⟩ := hR0
          refine ⟨⟨st, hst, hreach.mono (Nat.le_succ n)⟩, hA, hfit, fun c hc => ?_⟩
          cases hc
  · -- Branch `optC = some ct`: `match mEpMgmtE 3 qep s0 p false with ...`
    refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.caseOpt_src
      (Be := 0) (Bb := 0) L ?_ ?_ ?_
    · refine srcLeaf_noOps idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) _
        (opsAll_mEpMgmtE 3 qep _ _ _ rfl rfl rfl) (fun _ _ hR => hR.1.1.1.1) ?_
      intro aux ρs₃ hR
      cases ρs₃ with
      | cons ct ρs₂ =>
        cases ρs₂ with
        | cons optC ρs₁ =>
          cases ρs₁ with
          | cons x₀ ρs =>
            obtain ⟨⟨⟨hR0, hpair⟩, _⟩, _⟩ := hR
            change transmitPre_qFuel idOf MsgOK CtOK capNat qep qFuel n Lq sv av aux ρs at hR0
            change x₀ = (ρs.get sv, ρs.get av) at hpair
            subst hpair
            obtain ⟨_, ⟨st, hst, hreach⟩, _, _⟩ := hR0
            exact srcFitsW_mEpMgmtE hst (mirrorFits_of_le hqF hReg hreach)
              hReg.hΔ hReg.h2 hReg.hqep trivial trivial trivial
    · -- `mEpMgmtE = none`: `return (some ct, s0)`
      refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.ret_src L ?_ ?_
      · exact srcLeaf_noOps idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) _ rfl
          (fun _ _ hR => hR.1.1.1.1.1) fun _ _ _ => ⟨trivial, trivial⟩
      · intro aux ρs₃ hR
        cases ρs₃ with
        | cons ct ρs₂ =>
          cases ρs₂ with
          | cons optC ρs₁ =>
            cases ρs₁ with
            | cons x₀ ρs =>
              obtain ⟨⟨⟨⟨hR0, hpair⟩, hA, hfit⟩, hsome⟩, _⟩ := hR
              change transmitPre_qFuel idOf MsgOK CtOK capNat qep qFuel n Lq sv av aux ρs at hR0
              change x₀ = (ρs.get sv, ρs.get av) at hpair
              change optC = some ct at hsome
              subst hpair; subst hsome
              obtain ⟨_, ⟨st, hst, hreach⟩, _, _⟩ := hR0
              refine ⟨⟨st, hst, hreach.mono (Nat.le_succ n)⟩, hA, hfit, fun c hc => ?_⟩
              cases hc
              exact hCt _ ct hA
    · -- `mEpMgmtE = some s₁`: `return (some ct, mRecordE 3 s₁ p rec_ false)`
      refine Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK.SrcOK.ret_src L ?_ ?_
      · refine srcLeaf_noOps idOf (fun _ _ _ => False) (fun _ _ _ h => h.elim) _ ?_
          (fun _ _ hR => hR.1.1.1.1.1) ?_
        · simp only [opsAll, Bool.and_eq_true]
          refine ⟨rfl, opsAll_mRecordE 3 _ _ _ _ rfl rfl ?_ rfl⟩
          simp only [opsAll, Bool.and_eq_true]
          exact ⟨⟨rfl, opsAll_pGet _ _ rfl rfl, opsAll_pGet _ _ rfl rfl, trivial⟩, rfl, rfl⟩
        · intro aux ρs₄ hR
          cases ρs₄ with
          | cons v₁ ρs₃ =>
            cases ρs₃ with
            | cons ct ρs₂ =>
              cases ρs₂ with
              | cons optC ρs₁ =>
                cases ρs₁ with
                | cons x₀ ρs =>
                  obtain ⟨⟨⟨⟨hR0, hpair⟩, hA, _⟩, hsome⟩, hepE⟩ := hR
                  change transmitPre_qFuel idOf MsgOK CtOK capNat qep qFuel n Lq sv av aux ρs at hR0
                  change x₀ = (ρs.get sv, ρs.get av) at hpair
                  change optC = some ct at hsome
                  subst hpair; subst hsome
                  obtain ⟨_, ⟨st, hst, hreach⟩, hm, _⟩ := hR0
                  set P : Party := partyDec (ρs.get av).1
                  have hp : (ρs.get av).1 = partyEnc P := (partyEnc_partyDec _).symm
                  let ρ₂ : Env ((.base .ct : Ty (smDFSrcSig ℓ Pt)) ::
                      (.opt (.base .ct) : Ty (smDFSrcSig ℓ Pt)) :: pairTy :: Γ) :=
                    .cons ct (.cons (some ct) (.cons (ρs.get sv, ρs.get av) ρs))
                  have hepEval : (mEpMgmtE (O' := fig8SmOpsShallow ℓ Pt) 3 qep
                      (.fst .v2) (.fst (.snd .v2)) (.bool false)).eval ρ₂ =
                      (st.epMgmt 3 qep P false).map mirrorEnc :=
                    mEpMgmtE_eval 3 qep
                      (.fst (Expr.v2 (O := fig8SmOpsShallow ℓ Pt)))
                      (.fst (.snd (Expr.v2 (O := fig8SmOpsShallow ℓ Pt))))
                      (.bool false) ρ₂ st P hst hp
                  change (mEpMgmtE (O' := fig8SmOpsShallow ℓ Pt) 3 qep
                    (.fst .v2) (.fst (.snd .v2)) (.bool false)).eval ρ₂ = some v₁ at hepE
                  rw [hepEval] at hepE
                  obtain ⟨st₁, hep, rfl⟩ := Option.map_eq_some_iff.mp hepE
                  have hreach₁ : MirrorReach MsgOK CtOK capNat qep qFuel n st₁ :=
                    MirrorReach.epMgmt hreach hep
                  have hct : CtOK ct := hCt _ ct hA
                  have hrec : MirrorReach MsgOK CtOK capNat qep qFuel n
                      (st₁.record 3 P () ⟨⟨P, st₁.epoch P, st₁.idx P + 1⟩, (ρs.get av).2.1, ct⟩
                        false) :=
                    MirrorReach.record hreach hep hm hct
                  have hidxFit : _root_.MainSecurity.Fits w (st₁.idx P + 1) := by
                    have hi := hrec.idx_le P
                    simp only [GameState.record, Function.update_self] at hi
                    exact fits_mono' (by omega) hReg.hK
                  have h1Fit : _root_.MainSecurity.Fits w 1 := fits_mono' (by omega) hReg.h2
                  let ρ₃ : Env (mirrorTy :: (.base .ct : Ty (smDFSrcSig ℓ Pt)) ::
                      (.opt (.base .ct) : Ty (smDFSrcSig ℓ Pt)) :: pairTy :: Γ) :=
                    .cons (mirrorEnc st₁) ρ₂
                  have hposFit : srcFitsW w (fun _ _ => False)
                      (.pair (.fst (.snd (.v3 : Expr (fig8SmOpsShallow ℓ Pt) _ _)))
                        (.pair (pGet (mEpoch .v0) (.fst (.snd .v3)))
                          (.add (pGet (mIdx .v0) (.fst (.snd .v3))) (.nat 1))))
                      ρ₃ := by
                    refine ⟨trivial, srcFitsW_pGet trivial trivial,
                      srcFitsW_pGet trivial trivial, h1Fit, ?_⟩
                    have hIdxEq : (pGet (mIdx (.v0 : Expr (fig8SmOpsShallow ℓ Pt) _ _))
                        (.fst (.snd .v3))).eval ρ₃ = st₁.idx P := by
                      show (if (ρs.get av).1 = true then st₁.idx .B else st₁.idx .A) = st₁.idx P
                      rw [hp]
                      cases hP : P <;> simp [partyEnc]
                    change _root_.MainSecurity.Fits w (_ + 1)
                    rw [hIdxEq]
                    exact hidxFit
                  refine ⟨trivial,
                    srcFitsW_mRecordE (s := Expr.v0) (ρ := ρ₃) rfl
                      (mirrorFits_of_le hqF hReg hreach₁) hReg.hΔ
                      trivial trivial ⟨hposFit, trivial, trivial⟩ trivial⟩
      · intro aux ρs₄ hR
        cases ρs₄ with
        | cons v₁ ρs₃ =>
          cases ρs₃ with
          | cons ct ρs₂ =>
            cases ρs₂ with
            | cons optC ρs₁ =>
              cases ρs₁ with
              | cons x₀ ρs =>
                obtain ⟨⟨⟨⟨hR0, hpair⟩, hA, hfit⟩, hsome⟩, hepE⟩ := hR
                change transmitPre_qFuel idOf MsgOK CtOK capNat qep qFuel n Lq sv av aux ρs at hR0
                change x₀ = (ρs.get sv, ρs.get av) at hpair
                change optC = some ct at hsome
                subst hpair; subst hsome
                obtain ⟨_, ⟨st, hst, hreach⟩, hm, _⟩ := hR0
                set P : Party := partyDec (ρs.get av).1
                have hp : (ρs.get av).1 = partyEnc P := (partyEnc_partyDec _).symm
                let ρ₂ : Env ((.base .ct : Ty (smDFSrcSig ℓ Pt)) ::
                    (.opt (.base .ct) : Ty (smDFSrcSig ℓ Pt)) :: pairTy :: Γ) :=
                  .cons ct (.cons (some ct) (.cons (ρs.get sv, ρs.get av) ρs))
                have hepEval : (mEpMgmtE (O' := fig8SmOpsShallow ℓ Pt) 3 qep
                    (.fst .v2) (.fst (.snd .v2)) (.bool false)).eval ρ₂ =
                    (st.epMgmt 3 qep P false).map mirrorEnc :=
                  mEpMgmtE_eval 3 qep
                    (.fst (Expr.v2 (O := fig8SmOpsShallow ℓ Pt)))
                    (.fst (.snd (Expr.v2 (O := fig8SmOpsShallow ℓ Pt))))
                    (.bool false) ρ₂ st P hst hp
                change (mEpMgmtE (O' := fig8SmOpsShallow ℓ Pt) 3 qep
                  (.fst .v2) (.fst (.snd .v2)) (.bool false)).eval ρ₂ = some v₁ at hepE
                rw [hepEval] at hepE
                obtain ⟨st₁, hep, rfl⟩ := Option.map_eq_some_iff.mp hepE
                have hct : CtOK ct := hCt _ ct hA
                set recVal : CryptoGames.SM.Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
                  ⟨⟨P, st₁.epoch P, st₁.idx P + 1⟩, (ρs.get av).2.1, ct⟩
                let ρ₃ : Env (mirrorTy :: (.base .ct : Ty (smDFSrcSig ℓ Pt)) ::
                    (.opt (.base .ct) : Ty (smDFSrcSig ℓ Pt)) :: pairTy :: Γ) :=
                  .cons (mirrorEnc st₁) ρ₂
                refine ⟨⟨st₁.record 3 P () recVal false, ?_,
                  MirrorReach.record hreach hep hm hct⟩, hA, hfit, fun c hc => ?_⟩
                · refine mRecordE_eval 3 (.v0 : Expr (fig8SmOpsShallow ℓ Pt) _ _)
                    (.fst (.snd .v3)) _ (.bool false) ρ₃ st₁ P recVal rfl hp ?_
                  simp only [ρ₃, ρ₂, recVal, pGet, mEpoch, mIdx, mirrorEnc,
                    CryptoGames.SM.gsEnc, CryptoGames.SM.recEnc, CryptoGames.SM.posEnc,
                    Expr.eval, Expr.v0, Expr.v1, Expr.v3]
                  have hb : (ρs.get av).1 = partyEnc P := hp
                  cases hP : P <;> simp [hb, hP, partyEnc]
                · cases hc; exact hct

end Transmit

end Computational.Proofs.WordRAM.Session.ChallSimDFHandlerTransmit
