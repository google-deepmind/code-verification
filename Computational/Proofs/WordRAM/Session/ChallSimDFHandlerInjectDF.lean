/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK  -- proof-setup: allow-public-import SrcOK, SrcInv, SrcPost appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts  -- proof-setup: allow-public-import dfTightQPre, sessDynKit, fig8DFChalAnsA, smDFSrcSig, smDFSrcIface, smDFAuxT appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime  -- proof-setup: allow-public-import MirrorRegime and MirrorReach appear in exported theorems
public import Computational.Proofs.ReductionDsl.SM.DeliverForge  -- proof-setup: allow-public-import simInjectCDF and simDeliverForgeCDF appear in exported theorems
import Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit

/-!
# `SrcOK` of the DF mirror inject / deliverForge handlers (C4B, SESS-ODF-3 handlers 4 and 6)

**Not trusted.** Unified source-level `SrcOK` derivations for `simInjectCDF` (`.ij`) and
`simDeliverForgeCDF` (`.df`) at `M := smDFPureAuxBundle`, bound `97 * Lq + dfTightChalWeight w capTag g`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var SMTagDF atomicFig8Ops atomicSessionOps
  atomicSig fig8SmIfaceDF)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFHandlerInjectDF

open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C)
open _root_.CryptoGames.SM (mirrorTy mirrorEnc simInjectCDF simDeliverForgeCDF mAcceptE
  mAcceptE_eval_trunc otherE posEnc partyEnc partyDec partyEnc_partyDec partyEnc_other)
open _root_.MainSecurity (RAMMacros)
open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW ValFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SrcOK)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCode_tight
  dfTightChalWeight)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (smDFPureAuxBundle smOpMacro
  fig8SmOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (SrcInv SrcPost SrcLeaf
  SrcOK.ret_src SrcOK.bind_src SrcOK.caseOpt_src SrcOK.caseSum_src SrcOK.query_src SrcOK.conseq_src)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (smDFLeafKit srcLeaf_noOps)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (smDFSrcSig smDFSrcIface smDFAuxT
  dfTightQPre queryCert_ij_tight queryCert_df_tight toVal_surj)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (MirrorFits MirrorFits.of_reach
  fits_mono' srcFitsW_mAcceptE)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime (MirrorRegime)

section Handler

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}

/-- The `.ij` answer is a `toVal` image whose accepted position `(t, i)` is bounded by `capNat`. -/
theorem ansBound_ij {cap capNat : ℕ}
    {x : ((fig8SmIfaceDF ℓ Pt).dom .ij).denote} {y : ((fig8SmIfaceDF ℓ Pt).cod .ij).denote}
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w cap capNat (.inr (.inr .ij)) x y) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .ij) v ∧
      ∀ t i m, v = some (.inr (t, i, m)) → t ≤ capNat ∧ i ≤ capNat := by
  obtain ⟨v, rfl⟩ := toVal_surj .ij y
  refine ⟨v, rfl, ?_⟩
  rintro t i m rfl
  have hN := h.2.2; simp only [toVal, Option.map_some, Sum.map_inr] at hN
  exact ⟨Nat.lt_succ_iff.mp hN.1, Nat.lt_succ_iff.mp hN.2.1⟩

/-- The `.df` answer is a `toVal` image whose accepted position `(t, i)` is bounded by `capNat`. -/
theorem ansBound_df {cap capNat : ℕ}
    {x : ((fig8SmIfaceDF ℓ Pt).dom .df).denote} {y : ((fig8SmIfaceDF ℓ Pt).cod .df).denote}
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w cap capNat (.inr (.inr .df)) x y) :
    ∃ v, y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .df) v ∧
      ∀ t i m, v = some (.inr (t, i, m)) → t ≤ capNat ∧ i ≤ capNat := by
  obtain ⟨v, rfl⟩ := toVal_surj .df y
  refine ⟨v, rfl, ?_⟩
  rintro t i m rfl
  have hN := h.2.2; simp only [toVal, Option.map_some, Sum.map_inr] at hN
  exact ⟨Nat.lt_succ_iff.mp hN.1, Nat.lt_succ_iff.mp hN.2.1⟩

variable (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (Mm : RAMMacros)
  (hfin : GsuppFiniteAll (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) A)
  (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ)

private theorem mirrorRegime_fits_le {q qep capNat qFuel k : ℕ}
    {Msg Ct : Type} {MsgOK : Msg → Prop} {CtOK : Ct → Prop}
    {st : CryptoGames.SM.Thm1.Mirror Msg Ct}
    (hReg : MirrorRegime w q qep capNat) (hqf : qFuel ≤ q + 2)
    (hreach : MirrorReach MsgOK CtOK capNat qep qFuel k st) :
    MirrorFits w 3 st :=
  MirrorFits.of_reach hreach (fits_mono' (by
    have hsq : qFuel * qFuel ≤ (q + 2) * (q + 2) := Nat.mul_le_mul hqf hqf; omega) hReg.hD)

omit [Inhabited Pt] in
/-- Shared `SrcOK` core for both `simInjectCDF` (`.ij`) and `simDeliverForgeCDF` (`.df`),
parameterized by the single query step `qComp`. -/
private theorem srcOK_simAcceptDF_core
    {Wd : Computational.Proofs.WordRAM.Compile.DynSites.SiteD
      (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : CryptoGames.SM.SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    {q qep qFuel k Bq : ℕ} {payloadT : Ty (smDFSrcSig ℓ Pt)}
    {MsgOK : LibsignalMsgPublicPart × Plain ℓ → Prop} {CtOK : Fig8C Pt → Prop}
    (hReg : MirrorRegime w q qep capNat) (hqf : qFuel ≤ q + 2)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy)
    (va : Var Γ (.prod .bool payloadT))
    (R : (smDFAuxT ℓ Pt).denote → Env Γ → Prop)
    (Sq : (smDFAuxT ℓ Pt).denote → Env (.prod mirrorTy (.prod .bool payloadT) :: Γ) →
      (Ty.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base CryptoGames.SM.SMSort.msg))))) :
        Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (S : (smDFAuxT ℓ Pt).denote → Env Γ →
      (Ty.prod (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base CryptoGames.SM.SMSort.msg))))))
        mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (qComp : Comp (fig8SmOpsShallow ℓ Pt) (smDFSrcIface ℓ Pt)
      (.prod mirrorTy (.prod .bool payloadT) :: Γ)
      (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base CryptoGames.SM.SMSort.msg)))))))
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      ∃ st, ρs.get vs = mirrorEnc st ∧ MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st)
    (hqComp : SrcOK K decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux ρ₁ => R aux (envTl ρ₁) ∧ envHd ρ₁ = ((envTl ρ₁).get vs, (envTl ρ₁).get va)))
      qComp
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (fun aux ρ₁ => R aux (envTl ρ₁) ∧ envHd ρ₁ = ((envTl ρ₁).get vs, (envTl ρ₁).get va))
        (fun aux ρ₁ optRr => Sq aux ρ₁ optRr ∧
          ∀ t i m, optRr = some (.inr (t, i, m)) → t ≤ capNat ∧ i ≤ capNat))
      Bq)
    (hS : ∀ aux ρs optRr st' v, R aux ρs →
      Sq aux (.cons (ρs.get vs, ρs.get va) ρs) optRr →
      v.1 = optRr → v.2 = mirrorEnc st' → MirrorReach MsgOK CtOK capNat qep qFuel k st' →
      S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A Wd (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (Comp.bind (.ret (.pair (.var vs) (.var va)))
        (Comp.bind qComp
          (.caseOpt (.var .zero)
            (.ret (.pair .none (.fst (.var (.succ .zero)))))
            (.caseSum (.var .zero)
              (.ret (.pair (.some (.inl .unit)) (.fst (.var (.succ (.succ (.succ .zero)))))))
              (.ret (.pair (.some (.inr (.var .zero)))
                (mAcceptE qFuel (.fst (.var (.succ (.succ (.succ .zero)))))
                  (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
                  (.pair (otherE (.fst (.snd (.var (.succ (.succ (.succ .zero)))))))
                    (.pair (.fst (.var .zero)) (.fst (.snd (.var .zero))))))))))))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S) Bq := by
  set L := smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w
    (aEnc ℓ Pt) idOf OpOK hOp
  refine SrcOK.conseq_src (R := R) (S := S) ?_ (fun _ _ h => h) (fun _ _ _ _ h => h)
    (show 0 + (Bq + (0 + (0 + 0))) ≤ _ by omega)
  refine SrcOK.bind_src
    (Sa := fun _ ρs v => v = (ρs.get vs, ρs.get va))
    (SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl (fun a ρ h => (hR a ρ h).1)
      (fun _ _ _ => ⟨trivial, trivial⟩)) (fun _ _ _ => rfl)) ?_
  refine SrcOK.bind_src hqComp ?_
  refine SrcOK.caseOpt_src L (srcLeaf_noOps idOf OpOK hOp _ rfl
    (fun a _ h => (hR a _ h.1.1).1) (fun _ _ _ => trivial)) ?_ ?_
  · refine SrcOK.conseq_src (B := 0) ?_ (fun _ _ h => h) (fun _ _ _ _ h => h) (by omega)
    refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl
      (fun a _ h => (hR a _ h.1.1.1).1) (fun _ _ _ => ⟨trivial, trivial⟩)) ?_
    rintro a (_ | ⟨optRr, _ | ⟨v, ρ⟩⟩) ⟨⟨⟨h, hv⟩, hSq, -⟩, hopt⟩
    obtain ⟨-, st, hst, hreach⟩ := hR a ρ h
    have hv' : v = (ρ.get vs, ρ.get va) := hv; subst hv'
    exact hS a ρ optRr st _ h hSq (Eq.symm hopt) hst (hreach.mono (Nat.le_succ k))
  · refine SrcOK.caseSum_src L (srcLeaf_noOps idOf OpOK hOp _ rfl
      (fun a _ h => (hR a _ h.1.1.1).1) (fun _ _ _ => trivial)) ?_ ?_
    · refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl
        (fun a _ h => (hR a _ h.1.1.1.1).1) (fun _ _ _ => ⟨trivial, trivial⟩)) ?_
      rintro a (_ | ⟨u, _ | ⟨rr, _ | ⟨optRr, _ | ⟨v, ρ⟩⟩⟩⟩) ⟨⟨⟨⟨h, hv⟩, hSq, -⟩, hopt⟩, hrr⟩
      obtain ⟨-, st, hst, hreach⟩ := hR a ρ h
      have hv' : v = (ρ.get vs, ρ.get va) := hv; subst hv'; cases u
      exact hS a ρ optRr st _ h hSq
        (Eq.symm ((show optRr = some rr from hopt).trans (congrArg some (show rr = .inl () from hrr))))
        hst (hreach.mono (Nat.le_succ k))
    · refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl
        (fun a _ h => (hR a _ h.1.1.1.1).1) ?_) ?_
      · rintro a (_ | ⟨tim, _ | ⟨rr, _ | ⟨optRr, _ | ⟨v, ρ⟩⟩⟩⟩) ⟨⟨⟨⟨h, hv⟩, -⟩, -⟩, -⟩
        obtain ⟨-, st, hst, hreach⟩ := hR a ρ h
        have hs : v.1 = mirrorEnc st := by rw [show v = _ from hv]; exact hst
        exact ⟨trivial, srcFitsW_mAcceptE hs (mirrorRegime_fits_le hReg hqf hreach)
          (fits_mono' hqf hReg.hK) trivial trivial ⟨trivial, trivial, trivial⟩⟩
      · rintro a (_ | ⟨⟨t', i', m⟩, _ | ⟨rr, _ | ⟨optRr, _ | ⟨v, ρ⟩⟩⟩⟩) ⟨⟨⟨⟨h, hv⟩, hSq, hbd⟩, hopt⟩, hrr⟩
        obtain ⟨-, st, hst, hreach⟩ := hR a ρ h
        have hv' : v = (ρ.get vs, ρ.get va) := hv; subst hv'
        have hopt' : optRr = some rr := hopt; have hrr' : rr = .inr (t', i', m) := hrr
        have ⟨ht, hi⟩ := hbd t' i' m (hopt'.trans (congrArg some hrr'))
        have hTrans : st.trans.length ≤ qFuel := by have := hreach.trans_le; omega
        have hChall : st.chall.length ≤ qFuel := by have := hreach.chall_le; omega
        let P : Party := partyDec (ρ.get va).1
        let pos₀ : CryptoGames.SM.Pos := ⟨P.other, t', i'⟩
        refine hS a ρ optRr ({ st with comp := st.comp.take qFuel }.accept P () pos₀) _ h hSq
          (Eq.symm (hopt'.trans (congrArg some hrr'))) ?_
          (hreach.accept_take P pos₀ (le_trans ht (le_max_right qep capNat))
            (le_trans hi (le_max_right qFuel capNat)))
        refine mAcceptE_eval_trunc qFuel _ _ _ _ st P pos₀ hTrans hChall hst
          (partyEnc_partyDec (ρ.get va).1).symm ?_
        simp [posEnc, otherE, P, pos₀, Expr.eval, ← partyEnc_other, partyEnc_partyDec]

/-- **SESS-ODF-3 handler 4.** Source-level `SrcOK` of `simInjectCDF`. -/
theorem srcOK_simInjectCDF {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.ij)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.ij)) x y)
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : CryptoGames.SM.SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    {q qep qFuel k Lq : ℕ}
    {MsgOK : LibsignalMsgPublicPart × Plain ℓ → Prop} {CtOK : Fig8C Pt → Prop}
    (hReg : MirrorRegime w q qep capNat) (hqf : qFuel ≤ q + 2)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy)
    (va : Var Γ (.prod .bool (.base CryptoGames.SM.SMSort.ct)))
    (R : (smDFAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (smDFAuxT ℓ Pt).denote → Env Γ →
      (Ty.prod ((smDFSrcIface ℓ Pt).cod .ij) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      (∃ st, ρs.get vs = mirrorEnc st ∧
        MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st) ∧
      dfTightQPre (ℓ := ℓ) (Pt := Pt) Lq .ij
        (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .ij) (ρs.get va)) aux)
    (hS : ∀ aux ρs v st', R aux ρs → v.2 = mirrorEnc st' →
      MirrorReach MsgOK CtOK capNat qep qFuel k st' →
      ∀ (x : ((fig8SmIfaceDF ℓ Pt).dom .ij).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod .ij).denote),
        x = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .ij) (ρs.get va) →
        y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .ij) v.1 →
        A (.inr (.inr SMTagDF.ij)) x y →
        S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (simInjectCDF qFuel (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S)
      (97 * Lq + dfTightChalWeight w capTag .ij) := by
  unfold simInjectCDF
  set L := smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w
    (aEnc ℓ Pt) idOf OpOK hOp
  refine srcOK_simAcceptDF_core capNat idOf OpOK hOp hReg hqf vs va R
    (fun _ ρ₁ optRr =>
      ∃ x : ((fig8SmIfaceDF ℓ Pt).dom .ij).denote,
        x = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .ij) (envHd ρ₁).2 ∧
        A (.inr (.inr SMTagDF.ij)) x
          (show ((fig8SmIfaceDF ℓ Pt).cod .ij).denote from
            toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .ij) optRr))
    S (.query (I := smDFSrcIface ℓ Pt) CryptoGames.SM.SMTagDF.ij (.snd (.var .zero)))
    (fun a ρ h => ⟨(hR a ρ h).1, (hR a ρ h).2.1⟩) ?_
    (fun a ρ optRr st' v h ⟨x, hx, hA⟩ hv1 hv2 hreach =>
      hS a ρ v st' h hv2 hreach x _ hx (congrArg (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) _) hv1.symm) hA)
  refine (SrcOK.query_src L CryptoGames.SM.SMTagDF.ij
    (srcLeaf_noOps idOf OpOK hOp (.snd (.var .zero)) rfl (fun a _ h => (hR a _ h.1).1) (fun _ _ _ => by trivial))
    (QPre := dfTightQPre Lq .ij)
    (QPost := fun x _ y => A (.inr (.inr SMTagDF.ij)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .ij) y)
    (queryCert_ij_tight hw64 hw192 hw0 Mm hfin capPrim capTag capNat hAimp _ Lq)
    (by rintro a (_ | ⟨v, ρ⟩) ⟨h, hv⟩; obtain rfl : v = (ρ.get vs, ρ.get va) := hv; exact (hR a ρ h).2.2)
    (by rintro a (_ | ⟨w', ρ⟩) y ⟨-, -⟩ ⟨hAy, -⟩; obtain ⟨v, rfl, hbd⟩ := ansBound_ij (hAimp _ _ hAy); exact ⟨v, rfl, ⟨_, rfl, hAy⟩, hbd⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- **SESS-ODF-3 handler 6.** Source-level `SrcOK` of `simDeliverForgeCDF`. -/
theorem srcOK_simDeliverForgeCDF {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.df)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.df)) x y)
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : CryptoGames.SM.SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    {q qep qFuel k Lq : ℕ}
    {MsgOK : LibsignalMsgPublicPart × Plain ℓ → Prop} {CtOK : Fig8C Pt → Prop}
    (hReg : MirrorRegime w q qep capNat) (hqf : qFuel ≤ q + 2)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy)
    (va : Var Γ (.prod .bool (.prod (.base CryptoGames.SM.SMSort.ct)
      (.base CryptoGames.SM.SMSort.ct))))
    (R : (smDFAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (smDFAuxT ℓ Pt).denote → Env Γ →
      (Ty.prod ((smDFSrcIface ℓ Pt).cod .df) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      (∃ st, ρs.get vs = mirrorEnc st ∧
        MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st) ∧
      dfTightQPre (ℓ := ℓ) (Pt := Pt) Lq .df
        (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .df) (ρs.get va)) aux)
    (hS : ∀ aux ρs v st', R aux ρs → v.2 = mirrorEnc st' →
      MirrorReach MsgOK CtOK capNat qep qFuel k st' →
      ∀ (x : ((fig8SmIfaceDF ℓ Pt).dom .df).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod .df).denote),
        x = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .df) (ρs.get va) →
        y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .df) v.1 →
        A (.inr (.inr SMTagDF.df)) x y →
        S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (simDeliverForgeCDF qFuel (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S)
      (97 * Lq + dfTightChalWeight w capTag .df) := by
  unfold simDeliverForgeCDF
  set L := smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w
    (aEnc ℓ Pt) idOf OpOK hOp
  refine srcOK_simAcceptDF_core capNat idOf OpOK hOp hReg hqf vs va R
    (fun _ ρ₁ optRr =>
      ∃ x : ((fig8SmIfaceDF ℓ Pt).dom .df).denote,
        x = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .df) (envHd ρ₁).2 ∧
        A (.inr (.inr SMTagDF.df)) x
          (show ((fig8SmIfaceDF ℓ Pt).cod .df).denote from
            toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .df) optRr))
    S (.query (I := smDFSrcIface ℓ Pt) CryptoGames.SM.SMTagDF.df (.snd (.var .zero)))
    (fun a ρ h => ⟨(hR a ρ h).1, (hR a ρ h).2.1⟩) ?_
    (fun a ρ optRr st' v h ⟨x, hx, hA⟩ hv1 hv2 hreach =>
      hS a ρ v st' h hv2 hreach x _ hx (congrArg (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) _) hv1.symm) hA)
  refine (SrcOK.query_src L CryptoGames.SM.SMTagDF.df
    (srcLeaf_noOps idOf OpOK hOp (.snd (.var .zero)) rfl (fun a _ h => (hR a _ h.1).1) (fun _ _ _ => by trivial))
    (QPre := dfTightQPre Lq .df)
    (QPost := fun x _ y => A (.inr (.inr SMTagDF.df)) x y ∧
      ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .df) y)
    (queryCert_df_tight hw64 hw192 hw0 Mm hfin capPrim capTag capNat hAimp _ Lq)
    (by rintro a (_ | ⟨v, ρ⟩) ⟨h, hv⟩; obtain rfl : v = (ρ.get vs, ρ.get va) := hv; exact (hR a ρ h).2.2)
    (by rintro a (_ | ⟨w', ρ⟩) y ⟨-, -⟩ ⟨hAy, -⟩; obtain ⟨v, rfl, hbd⟩ := ansBound_df (hAimp _ _ hAy); exact ⟨v, rfl, ⟨_, rfl, hAy⟩, hbd⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

end Handler

end Computational.Proofs.WordRAM.Session.ChallSimDFHandlerInjectDF
