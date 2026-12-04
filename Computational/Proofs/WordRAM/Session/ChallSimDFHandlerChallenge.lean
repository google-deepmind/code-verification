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
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim  -- proof-setup: allow-public-import simChallC'DFPaper appears in exported theorems
import Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit

/-!
# `SrcOK` of the DF mirror challenge handler `simChallC'DFPaper` (C4B, SESS-ODF-3 handler 2)

**Not trusted.** Source-level `SrcOK` derivation (in `SrcInv`/`SrcPost` form,
`ChallSimDFHandlerSrcOK`) for the coin-stripping challenge handler of `challSimDF'PaperProg`:

  `simChallC'DFPaper 3 qep (.var vs) (.var va)`

at `M := smDFPureAuxBundle`, the tight `sessDynKit … (dfSessQueryCode_tight …)` weights and
`aEnc`, with bound `97 * Lq + dfTightChalWeight w capTag .tr`.

**Note:** `simChallC'DFPaper` forwards a coin-stripped **`SMTagDF.tr`** query `(p, m_b, none)`
(not `.ch`!), where `m_b = if st.b then m₁ else m₀`, so it consumes `queryCert_tr_tight`. Every
pure expression leaf (`mEpMgmtE`, `mSafeChE`, `mRecordE`) is operator-free and costs `0` work.

* Parameterized by any `qFuel ≤ q + 2` (covers both `qFuel = q` from `challSimDF'PaperAtomicProg`
  and `qFuel = q + 2`).
* Pre: any invariant `R` pinning `aux = (idOf .A, idOf .B)`, a mirror state `st` at `vs` with
  `MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st`, `MsgOK m_b` (for `m_b = if st.b then m₁
  else m₀`), and `dfTightQPre Lq .tr` on `toVal … (p, m_b, none)`.
* Post: the mirror component `v.2` is `mirrorEnc st'` with
  `MirrorReach MsgOK CtOK capNat qep qFuel k st'` (`MirrorReach.record` when the query returns
  `some ct`, `MirrorReach.mono` on the `none` branches), and the reply `v.1` is either `none` or a
  `some ct` satisfying `A (.inr (.inr .tr)) x y`.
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

namespace Computational.Proofs.WordRAM.Session.ChallSimDFHandlerChallenge

open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C)
open _root_.CryptoGames.SM (mirrorTy mirrorEnc recEnc posEnc
  simChallC'DFPaper mEpMgmtE_eval mRecordE_eval mIdx mEpoch pGet mEpMgmtE mB
  partyEnc partyDec partyEnc_partyDec)
open _root_.MainSecurity (Fits RAMMacros)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork ExprOps exprWork_le_cost_on)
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
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (smDFPureAuxBundle smOpMacro
  fig8SmOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (SrcInv SrcPost SrcLeaf
  SrcOK.ret_src SrcOK.bind_src SrcOK.caseOpt_src SrcOK.ite_src SrcOK.query_src SrcOK.conseq_src)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (smDFLeafKit liftQFree_smDF opsAll
  srcLeaf_noOps)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (smDFSrcSig smDFSrcIface smDFAuxT
  dfTightQPre queryCert_tr_tight toVal_surj)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (MirrorFits MirrorFits.of_reach
  fits_mono' fits_pGet_succ srcFitsW_ite_of srcFitsW_pGet
  srcFitsW_mEpMgmtE srcFitsW_mSafeChE srcFitsW_mRecordE)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime (MirrorRegime)

/-! ## 1. The challenge handler -/

section Handler

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}

private theorem mirrorRegime_fits_le {q qep capNat qFuel k : ℕ}
    {Msg : Type} {Ct : Type} {MsgOK : Msg → Prop} {CtOK : Ct → Prop}
    {st : CryptoGames.SM.Thm1.Mirror Msg Ct}
    (hReg : MirrorRegime w q qep capNat) (hqf : qFuel ≤ q + 2)
    (hreach : MirrorReach MsgOK CtOK capNat qep qFuel k st) :
    MirrorFits w 3 st :=
  MirrorFits.of_reach hreach (fits_mono' (by
    have hsq : qFuel * qFuel ≤ (q + 2) * (q + 2) := Nat.mul_le_mul hqf hqf
    omega) hReg.hD)

private theorem mirrorRegime_idx_succ_fits {q qep capNat qFuel k : ℕ}
    {Msg : Type} {Ct : Type} {MsgOK : Msg → Prop} {CtOK : Ct → Prop}
    {st : CryptoGames.SM.Thm1.Mirror Msg Ct}
    (hReg : MirrorRegime w q qep capNat) (hqf : qFuel ≤ q + 2)
    (hreach : MirrorReach MsgOK CtOK capNat qep qFuel k st) (P : Party) :
    Fits w (st.idx P + 1) := by
  have h1 : st.idx P + k ≤ qFuel := hreach.idx_le P
  exact fits_mono' (by
    have hsq : 1 ≤ (q + 2) * (q + 2) := by nlinarith
    omega) hReg.hD

variable (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (Mm : RAMMacros)
  (hfin : GsuppFiniteAll (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) A)
  (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ)

/-- **SESS-ODF-3 handler 2.** Source-level `SrcOK` of the coin-stripping DF mirror challenge
handler `simChallC'DFPaper 3 qep (.var vs) (.var va)` at the tight `sessDynKit` weights, bound
`97 * Lq + dfTightChalWeight w capTag .tr` (queries `SMTagDF.tr` with `(p, m_b, none)`).

Parameterized by any `qFuel ≤ q + 2` (covers both `qFuel = q` from `challSimDF'PaperAtomicProg`
and `qFuel = q + 2`). -/
theorem srcOK_simChallC'DFPaper {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.tr)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.tr)) x y)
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
    (hCtOK : ∀ (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod .tr).denote)
      (ct : Fig8C Pt),
      y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .tr) (some ct) →
      A (.inr (.inr SMTagDF.tr)) x y → CtOK ct)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy)
    (va : Var Γ ((smDFSrcIface ℓ Pt).dom .ch))
    (R : (smDFAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (smDFAuxT ℓ Pt).denote → Env Γ →
      (Ty.prod ((smDFSrcIface ℓ Pt).cod .ch) mirrorTy : Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      ∃ st, ρs.get vs = mirrorEnc st ∧
        MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st ∧
        MsgOK (if st.b then (ρs.get va).2.2.1 else (ρs.get va).2.1) ∧
        dfTightQPre (ℓ := ℓ) (Pt := Pt) Lq .tr
          (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .tr)
            ((ρs.get va).1, (if st.b then (ρs.get va).2.2.1 else (ρs.get va).2.1), none)) aux)
    (hS : ∀ aux ρs v st', R aux ρs → v.2 = mirrorEnc st' →
      MirrorReach MsgOK CtOK capNat qep qFuel k st' →
      (v.1 = none ∨
        ∃ (st : CryptoGames.SM.Thm1.Mirror (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
          (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote)
          (y : ((fig8SmIfaceDF ℓ Pt).cod .tr).denote),
          ρs.get vs = mirrorEnc st ∧
          x = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .tr)
            ((ρs.get va).1, (if st.b then (ρs.get va).2.2.1 else (ρs.get va).2.1), none) ∧
          y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .tr) v.1 ∧
          A (.inr (.inr SMTagDF.tr)) x y) →
      S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (simChallC'DFPaper 3 qep (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S)
      (97 * Lq + dfTightChalWeight w capTag .tr) := by
  set L := smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w
    (aEnc ℓ Pt) idOf OpOK hOp with hL
  unfold simChallC'DFPaper
  refine SrcOK.conseq_src (R := R) (S := S) ?_ (fun _ _ h => h) (fun _ _ _ _ h => h)
    (show 0 + (0 + (0 + ((0 + (97 * Lq + dfTightChalWeight w capTag .tr)) + (0 + 0)))) ≤ _ by
      omega)
  -- `(s0, p, m₀, m₁, _) ← return (s, arg)`
  refine SrcOK.bind_src
    (Sa := fun _ ρs v => v = (ρs.get vs, ρs.get va))
    (SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl (fun a ρ h => (hR a ρ h).1)
      (fun _ _ _ => ⟨trivial, trivial⟩)) (fun _ _ _ => rfl)) ?_
  -- `match mEpMgmtE 3 qep s0 p false with`
  refine SrcOK.caseOpt_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_ ?_
  · rintro a ρ ⟨h, -⟩; exact (hR a _ h).1
  · rintro a ρ₁ ⟨h, hv⟩
    cases ρ₁ with
    | cons v ρ =>
      obtain ⟨-, st, hst, hreach, -, -⟩ := hR a ρ h
      have hs : v.1 = mirrorEnc st := by rw [show v = _ from hv]; exact hst
      exact srcFitsW_mEpMgmtE hs (mirrorRegime_fits_le hReg hqf hreach) hReg.hΔ hReg.h2
        hReg.hqep trivial trivial trivial
  · -- `mEpMgmtE = none`: `return (none, s0)`
    refine SrcOK.conseq_src (B := 0) ?_ (fun _ _ h => h) (fun _ _ _ _ h => h) (Nat.zero_le _)
    refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_
    · rintro a ρ ⟨⟨h, -⟩, -⟩; exact (hR a _ h).1
    · intro _ _ _; exact ⟨trivial, trivial⟩
    · rintro a ρ₁ ⟨⟨h, hv⟩, -⟩
      cases ρ₁ with
      | cons v ρ =>
        obtain ⟨-, st, hst, hreach, -, -⟩ := hR a ρ h
        refine hS a ρ _ st h ?_ (hreach.mono (Nat.le_succ k)) (Or.inl rfl)
        change v.1 = mirrorEnc st; rw [show v = _ from hv]; exact hst
  · -- `mEpMgmtE = some s1`: `if !(mSafeChE 3 s1 p) then ...`
    refine SrcOK.ite_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_ ?_
    · rintro a ρ ⟨⟨h, -⟩, -⟩; exact (hR a _ h).1
    · rintro a ρ₂ ⟨⟨h, hv⟩, hmg⟩
      cases ρ₂ with
      | cons s1 ρ₁ =>
        cases ρ₁ with
        | cons v ρ =>
          obtain ⟨-, st, hst, hreach, -, -⟩ := hR a ρ h
          have hs : v.1 = mirrorEnc st := by rw [show v = _ from hv]; exact hst
          have hmg' : (mEpMgmtE 3 qep (.fst (.var .zero)) (.fst (.snd (.var .zero)))
              (.bool false)).eval (.cons v ρ) = some s1 := hmg
          rw [mEpMgmtE_eval 3 qep (O' := fig8SmOpsShallow ℓ Pt)
            (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.bool false) (.cons v ρ)
            st (partyDec v.2.1) hs (partyEnc_partyDec v.2.1).symm] at hmg'
          obtain ⟨st₁, hep, hst₁⟩ := Option.map_eq_some_iff.mp hmg'
          exact srcFitsW_mSafeChE (st := st₁) hst₁.symm
            (mirrorRegime_fits_le hReg hqf (hreach.epMgmt hep)) hReg.hΔ trivial trivial
    · -- `!(mSafeChE 3 s1 p) = true`: `return (none, s0)`
      refine SrcOK.conseq_src (B := 0) ?_ (fun _ _ h => h) (fun _ _ _ _ h => h) (Nat.zero_le _)
      refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_
      · rintro a ρ ⟨⟨⟨h, -⟩, -⟩, -⟩; exact (hR a _ h).1
      · intro _ _ _; exact ⟨trivial, trivial⟩
      · rintro a ρ₂ ⟨⟨⟨h, hv⟩, -⟩, -⟩
        cases ρ₂ with
        | cons s1 ρ₁ =>
          cases ρ₁ with
          | cons v ρ =>
            obtain ⟨-, st, hst, hreach, -, -⟩ := hR a ρ h
            refine hS a ρ _ st h ?_ (hreach.mono (Nat.le_succ k)) (Or.inl rfl)
            change v.1 = mirrorEnc st; rw [show v = _ from hv]; exact hst
    · -- `!(mSafeChE 3 s1 p) = false`: query `tr` with `(p, mb, none)`
      refine SrcOK.bind_src
        (Sa := fun _ (ρ₂ : Env (mirrorTy ::
            .prod mirrorTy ((smDFSrcIface ℓ Pt).dom .ch) :: Γ)) optC =>
          ∃ (x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote)
            (y : ((fig8SmIfaceDF ℓ Pt).cod .tr).denote),
            x = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .tr)
              ((envHd (envTl ρ₂)).2.1,
                (if (envHd (envTl ρ₂)).1.2.1 then (envHd (envTl ρ₂)).2.2.2.1
                 else (envHd (envTl ρ₂)).2.2.1), none) ∧
            y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .tr) optC ∧
            A (.inr (.inr SMTagDF.tr)) x y)
        (SrcOK.query_src L .tr (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_)
          (QPre := dfTightQPre Lq .tr)
          (QPost := fun x _ y => A (.inr (.inr SMTagDF.tr)) x y ∧
            ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .tr) y)
          (queryCert_tr_tight hw64 hw192 hw0 Mm hfin capPrim capTag capNat hAimp _ Lq)
          ?_ ?_) ?_
      · rintro a ρ ⟨⟨⟨h, -⟩, -⟩, -⟩; exact (hR a _ h).1
      · intro _ _ _; exact ⟨trivial, srcFitsW_ite_of trivial trivial trivial, trivial⟩
      · rintro a ρ₂ ⟨⟨⟨h, hv⟩, -⟩, -⟩
        cases ρ₂ with
        | cons s1 ρ₁ =>
          cases ρ₁ with
          | cons v ρ =>
            obtain ⟨-, st, hst, -, -, hq⟩ := hR a ρ h
            have hv' : v = (ρ.get vs, ρ.get va) := hv
            rw [hv']
            convert hq using 2
            simp only [Expr.eval, Expr.v1, mB, Env.get_cons_zero, Env.get_cons_succ, hst]
            rfl
      · rintro a ρ₂ y ⟨⟨⟨h, hv⟩, -⟩, -⟩ ⟨hAy, -⟩
        obtain ⟨optC, rfl⟩ := toVal_surj .tr y
        cases ρ₂ with
        | cons s1 ρ₁ =>
          cases ρ₁ with
          | cons v ρ =>
            exact ⟨optC, rfl, _, _, rfl, rfl, hAy⟩
      -- `match optC with`
      refine SrcOK.caseOpt_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_ ?_
      · rintro a ρ ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩; exact (hR a _ h).1
      · intro _ _ _; trivial
      · -- `optC = none`: `return (none, s0)`
        refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_
        · rintro a ρ ⟨⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩, -⟩; exact (hR a _ h).1
        · intro _ _ _; exact ⟨trivial, trivial⟩
        · rintro a ρ₃ ⟨⟨⟨⟨⟨h, hv⟩, -⟩, -⟩, -⟩, -⟩
          cases ρ₃ with
          | cons optC ρ₂ =>
            cases ρ₂ with
            | cons s1 ρ₁ =>
              cases ρ₁ with
              | cons v ρ =>
                obtain ⟨-, st, hst, hreach, -, -⟩ := hR a ρ h
                refine hS a ρ _ st h ?_ (hreach.mono (Nat.le_succ k)) (Or.inl rfl)
                change v.1 = mirrorEnc st; rw [show v = _ from hv]; exact hst
      · -- `optC = some ct`: `return (some ct, mRecordE 3 s1 p rec_ true)`
        refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_
        · rintro a ρ ⟨⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩, -⟩; exact (hR a _ h).1
        · rintro a ρ₄ ⟨⟨⟨⟨⟨h, hv⟩, hmg⟩, -⟩, -⟩, -⟩
          cases ρ₄ with
          | cons ct ρ₃ =>
            cases ρ₃ with
            | cons optC ρ₂ =>
              cases ρ₂ with
              | cons s1 ρ₁ =>
                cases ρ₁ with
                | cons v ρ =>
                  obtain ⟨-, st, hst, hreach, -, -⟩ := hR a ρ h
                  have hs : v.1 = mirrorEnc st := by rw [show v = _ from hv]; exact hst
                  have hmg' : (mEpMgmtE 3 qep (.fst (.var .zero)) (.fst (.snd (.var .zero)))
                      (.bool false)).eval (.cons v ρ) = some s1 := hmg
                  rw [mEpMgmtE_eval 3 qep (O' := fig8SmOpsShallow ℓ Pt)
                    (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.bool false) (.cons v ρ)
                    st (partyDec v.2.1) hs (partyEnc_partyDec v.2.1).symm] at hmg'
                  obtain ⟨st₁, hep, hst₁⟩ := Option.map_eq_some_iff.mp hmg'
                  have hreach₁ := hreach.epMgmt hep
                  have hs1 : s1 = mirrorEnc st₁ := hst₁.symm
                  have h1 : Fits w 1 := fits_mono' (by omega) hReg.h2
                  refine ⟨trivial, srcFitsW_mRecordE hs1
                    (mirrorRegime_fits_le hReg hqf hreach₁) hReg.hΔ
                    trivial trivial ?_ trivial⟩
                  refine ⟨⟨trivial, srcFitsW_pGet trivial trivial,
                    ⟨srcFitsW_pGet trivial trivial, h1,
                      fits_pGet_succ (show (mIdx (.var _)).eval _ = (st₁.idx .A, st₁.idx .B)
                        by simp [mIdx, Expr.eval, hs1, mirrorEnc, CryptoGames.SM.gsEnc])
                        (mirrorRegime_idx_succ_fits hReg hqf hreach₁ .A)
                        (mirrorRegime_idx_succ_fits hReg hqf hreach₁ .B)⟩⟩,
                    srcFitsW_ite_of trivial trivial trivial, trivial⟩
        · rintro a ρ₄ ⟨⟨⟨⟨⟨h, hv⟩, hmg⟩, -⟩, x, y, hx, hy, hAy⟩, hopt⟩
          cases ρ₄ with
          | cons ct ρ₃ =>
            cases ρ₃ with
            | cons optC ρ₂ =>
              cases ρ₂ with
              | cons s1 ρ₁ =>
                cases ρ₁ with
                | cons v ρ =>
                  obtain ⟨-, st, hst, hreach, hMsg, -⟩ := hR a ρ h
                  have hv' : v = (ρ.get vs, ρ.get va) := hv
                  have hs : v.1 = mirrorEnc st := by rw [hv']; exact hst
                  have hmg' : (mEpMgmtE 3 qep (.fst (.var .zero)) (.fst (.snd (.var .zero)))
                      (.bool false)).eval (.cons v ρ) = some s1 := hmg
                  rw [mEpMgmtE_eval 3 qep (O' := fig8SmOpsShallow ℓ Pt)
                    (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.bool false) (.cons v ρ)
                    st (partyDec v.2.1) hs (partyEnc_partyDec v.2.1).symm] at hmg'
                  obtain ⟨st₁, hep, hst₁⟩ := Option.map_eq_some_iff.mp hmg'
                  have hs1 : s1 = mirrorEnc st₁ := hst₁.symm
                  have hopt' : optC = some ct := hopt
                  have hCt : CtOK ct := hCtOK x y ct (by rw [hy]; exact congrArg _ hopt') hAy
                  let P : Party := partyDec v.2.1
                  let mb := if st.b then (ρ.get va).2.2.1 else (ρ.get va).2.1
                  let rec₀ : CryptoGames.SM.Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) :=
                    ⟨⟨P, st₁.epoch P, st₁.idx P + 1⟩, mb, ct⟩
                  refine hS a ρ _ (st₁.record 3 P () rec₀ true) h ?_
                    (hreach.record hep hMsg hCt) (Or.inr ⟨st, x, y, hst, ?_, ?_, hAy⟩)
                  · refine mRecordE_eval 3 _ _ _ (.bool true) _ st₁ P rec₀ hs1
                      (partyEnc_partyDec v.2.1).symm ?_
                    have hp' : v.2.1 = partyEnc P := (partyEnc_partyDec v.2.1).symm
                    have hpa : (ρ.get va).1 = partyEnc P := by
                      rw [← show v.2.1 = (ρ.get va).1 from by rw [hv']]; exact hp'
                    cases hP : P <;> simp [recEnc, posEnc, rec₀, mb, pGet, mEpoch, mIdx, hs1,
                      CryptoGames.SM.mB, hv', hst, hpa, hP, partyEnc,
                      CryptoGames.SM.mirrorEnc, CryptoGames.SM.gsEnc,
                      Expr.eval, Expr.v0, Expr.v2, Expr.v3]
                  · rw [hx]
                    have hmb : (if v.1.2.1 then v.2.2.2.1 else v.2.2.1) = mb := by
                      rw [hv', hst]; rfl
                    have hp' : v.2.1 = (ρ.get va).1 := by rw [hv']
                    have hdom : (v.2.1, (if v.1.2.1 then v.2.2.2.1 else v.2.2.1),
                          (none : Option (BitVec 256))) =
                        ((ρ.get va).1, mb, (none : Option (BitVec 256))) := by
                      rw [hp', hmb]
                    exact congrArg
                      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).dom .tr)) hdom
                  · rw [hy]
                    exact congrArg
                      (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .tr)) hopt'

end Handler

end Computational.Proofs.WordRAM.Session.ChallSimDFHandlerChallenge
