/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK  -- proof-setup: allow-public-import SrcOK, SrcInv, SrcPost appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts  -- proof-setup: allow-public-import dfTightQPre, sessDynKit and fig8DFChalAnsA appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime  -- proof-setup: allow-public-import MirrorRegime and MirrorReach appear in exported theorems
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim  -- proof-setup: allow-public-import simCorrCDFPaper appears in exported theorems
import Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit

/-!
# `SrcOK` of the DF mirror corrupt handler `simCorrCDFPaper` (C4B-H53, SESS-ODF-3 handler 5)

**Not trusted.** Source-level `SrcOK` derivation (in `SrcInv`/`SrcPost` form,
`ChallSimDFHandlerSrcOK`) for the corrupt handler of `challSimDFPaperProg`

  `simCorrCDFPaper qFuel (.var s) (.var arg)`

at `M := smDFPureAuxBundle`, the tight `sessDynKit … (dfSessQueryCode_tight …)` weights and
`aEnc`, with bound `97 * Lq + dfTightChalWeight w capTag .cr` (the `cr` query site; every pure
leaf of the handler is operator-free and costs no expression work). Parameterized by any
`qFuel ≤ q + 2` (covers both `qFuel = q` from `challSimDF'PaperAtomicProg` and `qFuel = q + 2`).

* Pre: any invariant `R` that pins `aux = (idOf .A, idOf .B)`, gives a mirror state `st` at `s`
  with `MirrorReach … qFuel (k + 1) st`, and bounds the `cr` wire query by `Lq`
  (`dfTightQPre`).
* Post: the mirror component of the result is `mirrorEnc st'` with `MirrorReach … qFuel k st'`
  (`MirrorReach.afterCorr` on the successful-corruption branch, `MirrorReach.mono` otherwise), and
  the reply component `v.1` is either `none` (disallowed branch) or satisfies
  `A (.inr (.inr .cr)) (ρs.get va) y` (`y = toVal … v.1`).

The handler issues no `eqCt`: every leaf is `LiftQFree` (`liftQFree_smDF`).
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

namespace Computational.Proofs.WordRAM.Session.ChallSimDFHandlerCorrupt

open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM (mirrorTy mirrorEnc simCorrCDFPaper mCorrAllowedPaperE mAfterCorrE
  isSomeE)
open _root_.MainSecurity (RAMMacros Fits)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork ExprOps exprWork_le_cost_on)
open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW)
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
  SrcOK.ret_src SrcOK.bind_src SrcOK.ite_src SrcOK.query_src SrcOK.conseq_src env_eta)
open Computational.Proofs.WordRAM.Session.ChallSimDFLeafKit (smDFLeafKit liftQFree_smDF opsAll
  smLiftQFreeOp srcLeaf_noOps)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (smDFSrcSig smDFSrcIface smDFAuxT
  dfTightQPre queryCert_cr_tight toVal_surj)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorReach (MirrorReach)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (MirrorFits MirrorFits.of_reach
  fits_mono' srcFitsW_mAfterCorrE)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime (MirrorRegime)

/-! ## 1. Source fit of `mCorrAllowedPaperE` -/

section Fits

variable {Key St St₂ Msg Coins RCoins C : Type} {S' : Sig} {w K : ℕ}
  {O' : Ops (CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C)}
  {OpOK : (o : O'.Op) → (O'.dom o).denote → Prop}

theorem srcFitsW_mCorrAllowedPaperE
    {Γ : List (Ty (CryptoGames.SM.smSig Key St St₂ Msg Coins RCoins C))}
    {s : Expr O' Γ mirrorTy} {p : Expr O' Γ .bool} {ρ : Env Γ} (hK : Fits w K)
    (hsF : srcFitsW w OpOK s ρ) (hpF : srcFitsW w OpOK p ρ) :
    srcFitsW w OpOK (mCorrAllowedPaperE K s p) ρ :=
  ⟨⟨hsF, hpF⟩, hK, trivial, fun _ _ => ⟨trivial, by split <;> trivial⟩⟩

end Fits

/-! ## 2. The corrupt handler -/

section Handler

open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}

variable (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (Mm : RAMMacros)
  (hfin : GsuppFiniteAll (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) A)
  (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ)

private theorem mirrorRegime_fits_le {q qep capNat qFuel k : ℕ}
    {Msg : Type} {Ct : Type} {MsgOK : Msg → Prop} {CtOK : Ct → Prop}
    {st : CryptoGames.SM.Thm1.Mirror Msg Ct}
    (hReg : MirrorRegime w q qep capNat) (hqf : qFuel ≤ q + 2)
    (hreach : MirrorReach MsgOK CtOK capNat qep qFuel k st) :
    MirrorFits w 3 st :=
  MirrorFits.of_reach hreach (fits_mono' (by
    have hsq : qFuel * qFuel ≤ (q + 2) * (q + 2) := Nat.mul_le_mul hqf hqf
    omega) hReg.hD)

/-- **SESS-ODF-3 handler 5.** Source-level `SrcOK` of the DF mirror corrupt handler
`simCorrCDFPaper qFuel (.var vs) (.var va)` at the tight `sessDynKit` weights, bound
`97 * Lq + dfTightChalWeight w capTag .cr`, for any `qFuel ≤ q + 2` (covers both `qFuel = q` from
`challSimDF'PaperAtomicProg` and `qFuel = q + 2`). -/
theorem srcOK_simCorrCDFPaper {cap : ℕ}
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.cr)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.cr)) x y)
    (idOf : Party → IdentityKey)
    (OpOK : IdentityKey × IdentityKey → (o : CryptoGames.SM.SMOp) →
      ((fig8SmOpsShallow ℓ Pt).dom o).denote → Prop)
    (hOp : ∀ aux o x, OpOK aux o x →
      exprFitsW w (aEnc ℓ Pt) (smOpMacro ℓ Pt C Dh encPt encT lam o)
        (.cons (toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((fig8SmOpsShallow ℓ Pt).dom o) x)
          (.cons aux .nil)))
    {q qep qFuel k Lq : ℕ} {MsgOK : LibsignalMsgPublicPart × Plain ℓ → Prop}
    {CtOK : Fig8C Pt → Prop} (hReg : MirrorRegime w q qep capNat) (hqf : qFuel ≤ q + 2)
    {Γ : List (Ty (smDFSrcSig ℓ Pt))} (vs : Var Γ mirrorTy) (va : Var Γ .bool)
    (R : (smDFAuxT ℓ Pt).denote → Env Γ → Prop)
    (S : (smDFAuxT ℓ Pt).denote → Env Γ →
      (Ty.prod (.opt (.base CryptoGames.SM.SMSort.st)) mirrorTy :
        Ty (smDFSrcSig ℓ Pt)).denote → Prop)
    (hR : ∀ aux ρs, R aux ρs → aux = (idOf .A, idOf .B) ∧
      (∃ st, ρs.get vs = mirrorEnc st ∧
        MirrorReach MsgOK CtOK capNat qep qFuel (k + 1) st) ∧
      dfTightQPre (ℓ := ℓ) (Pt := Pt) Lq .cr (ρs.get va) aux)
    (hS : ∀ aux ρs v st', R aux ρs → v.2 = mirrorEnc st' →
      MirrorReach MsgOK CtOK capNat qep qFuel k st' →
      (v.1 = none ∨
        ∃ (x : ((fig8SmIfaceDF ℓ Pt).dom .cr).denote)
          (y : ((fig8SmIfaceDF ℓ Pt).cod .cr).denote),
          x = ρs.get va ∧
          y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .cr) v.1 ∧
          A (.inr (.inr SMTagDF.cr)) x y) →
      S aux ρs v) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt) R)
      (simCorrCDFPaper qFuel (.var vs) (.var va))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt) R S)
      (97 * Lq + dfTightChalWeight w capTag .cr) := by
  set L := smDFLeafKit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w
    (aEnc ℓ Pt) idOf OpOK hOp with hL
  unfold simCorrCDFPaper
  refine SrcOK.conseq_src (R := R) (S := S) ?_ (fun _ _ h => h) (fun _ _ _ _ h => h)
    (show 0 + (0 + ((0 + (97 * Lq + dfTightChalWeight w capTag .cr)) + (0 + 0))) ≤ _ by omega)
  refine SrcOK.bind_src
    (Sa := fun _ ρs v => v = (ρs.get vs, ρs.get va))
    (SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl (fun a ρ h => (hR a ρ h).1)
      (fun _ _ _ => ⟨trivial, trivial⟩)) (fun _ _ _ => rfl)) ?_
  refine SrcOK.ite_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_ ?_
  · rintro a ρ ⟨h, -⟩; exact (hR a _ h).1
  · rintro a ρ ⟨-, -⟩
    exact srcFitsW_mCorrAllowedPaperE (fits_mono' hqf hReg.hK) trivial trivial
  · -- disallowed: `(none, s0)`
    refine SrcOK.conseq_src (B := 0) ?_ (fun _ _ h => h) (fun _ _ _ _ h => h) (Nat.zero_le _)
    refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_
    · rintro a ρ ⟨⟨h, -⟩, -⟩; exact (hR a _ h).1
    · intro _ _ _; exact ⟨trivial, trivial⟩
    · rintro a ρ' ⟨⟨h, hv⟩, -⟩
      cases ρ' with
      | cons v ρ =>
        obtain ⟨-, ⟨st, hst, hreach⟩, -⟩ := hR a ρ h
        refine hS a ρ _ st h ?_ (hreach.mono (Nat.le_succ k)) (Or.inl rfl)
        change v.1 = _
        rw [show v = _ from hv]
        exact hst
  · -- allowed: query `cr`
    refine SrcOK.bind_src
      (Sa := fun _ (ρ₁ : Env (.prod mirrorTy .bool :: Γ)) res =>
        ∃ (x : ((fig8SmIfaceDF ℓ Pt).dom .cr).denote)
          (y : ((fig8SmIfaceDF ℓ Pt).cod .cr).denote),
          x = (envHd ρ₁).2 ∧
          y = toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) ((smDFSrcIface ℓ Pt).cod .cr) res ∧
          A (.inr (.inr SMTagDF.cr)) x y)
      (SrcOK.query_src L .cr (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_)
        (QPre := dfTightQPre Lq .cr)
        (QPost := fun x _ y => A (.inr (.inr SMTagDF.cr)) x y ∧
          ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod .cr) y)
        (queryCert_cr_tight hw64 hw192 hw0 Mm hfin capPrim capTag capNat hAimp _ Lq)
        ?_ ?_) ?_
    · rintro a ρ ⟨⟨h, -⟩, -⟩; exact (hR a _ h).1
    · intro _ _ _; trivial
    · rintro a ρ' ⟨⟨h, hv⟩, -⟩
      cases ρ' with
      | cons v ρ =>
        have hq := (hR a ρ h).2.2
        change dfTightQPre Lq .cr v.2 a
        rw [show v = _ from hv]
        exact hq
    · rintro a ρ' y ⟨⟨-, -⟩, -⟩ ⟨hAy, -⟩
      obtain ⟨res, rfl⟩ := toVal_surj .cr y
      cases ρ' with
      | cons v ρ => exact ⟨res, rfl, v.2, _, rfl, rfl, hAy⟩
    refine SrcOK.ite_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_ ?_
    · rintro a ρ ⟨⟨⟨h, -⟩, -⟩, -⟩; exact (hR a _ h).1
    · intro _ _ _; exact ⟨trivial, by split <;> trivial⟩
    · -- corrupted: `(res, mAfterCorrE s0 p0)`
      refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_
      · rintro a ρ ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩; exact (hR a _ h).1
      · rintro a ρ'' ⟨⟨⟨⟨h, hv⟩, -⟩, -⟩, -⟩
        cases ρ'' with
        | cons r ρ' =>
          cases ρ' with
          | cons v ρ =>
            obtain ⟨-, ⟨st, hst, hreach⟩, -⟩ := hR a ρ h
            have hs : v.1 = mirrorEnc st := by rw [show v = _ from hv]; exact hst
            exact ⟨trivial, srcFitsW_mAfterCorrE hs
              (mirrorRegime_fits_le hReg hqf hreach) (fits_mono' hqf hReg.hK)
              trivial trivial⟩
      · rintro a ρ'' ⟨⟨⟨⟨h, hv⟩, -⟩, x, y, hx, hy, hAy⟩, -⟩
        cases ρ'' with
        | cons r ρ' =>
          cases ρ' with
          | cons v ρ =>
            obtain ⟨-, ⟨st, hst, hreach⟩, -⟩ := hR a ρ h
            have hv' : v = (ρ.get vs, ρ.get va) := hv
            have hs : v.1 = mirrorEnc st := by rw [hv']; exact hst
            have hK := hreach.trans_le
            refine hS a ρ _ (st.afterCorr (CryptoGames.SM.partyDec v.2)) h ?_
              (hreach.afterCorr _) (Or.inr ⟨x, y, ?_, hy, hAy⟩)
            · exact CryptoGames.SM.mAfterCorrE_eval qFuel
                (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
                (.cons r (.cons v ρ)) st _ (by omega) hs
                (CryptoGames.SM.partyEnc_partyDec v.2).symm
            · change x = v.2 at hx; rw [hx, hv']
    · -- not corrupted: `(res, s0)`
      refine SrcOK.ret_src L (srcLeaf_noOps idOf OpOK hOp _ rfl ?_ ?_) ?_
      · rintro a ρ ⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩; exact (hR a _ h).1
      · intro _ _ _; exact ⟨trivial, trivial⟩
      · rintro a ρ'' ⟨⟨⟨⟨h, hv⟩, -⟩, x, y, hx, hy, hAy⟩, -⟩
        cases ρ'' with
        | cons r ρ' =>
          cases ρ' with
          | cons v ρ =>
            obtain ⟨-, ⟨st, hst, hreach⟩, -⟩ := hR a ρ h
            have hv' : v = (ρ.get vs, ρ.get va) := hv
            refine hS a ρ _ st h ?_ (hreach.mono (Nat.le_succ k)) (Or.inr ⟨x, y, ?_, hy, hAy⟩)
            · change v.1 = _; rw [hv']; exact hst
            · change x = v.2 at hx; rw [hx, hv']

end Handler

end Computational.Proofs.WordRAM.Session.ChallSimDFHandlerCorrupt
