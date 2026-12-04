/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach  -- proof-setup: allow-public-import E0KemTrFit, E0KemDeliverPostSpec, CtxOK appear in public SessOK statements here
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub  -- proof-setup: allow-public-import kemOnDeliverPostAtomicE, kemTrackDeliverAtomicE, b64Take48ToB32E, listNthOptB appear in public SessOK statements here
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Session/SpkEpoch0KemDl`

**Not trusted.** Piece (3) of the S3 deliver arm for ledger leaf #25 (`epoch0Red`):
`e0_kemOnDeliverPost : E0KemDeliverPostSpec`, i.e. the KemFail tracker update
`kemOnDeliverPostAtomicE` preserves `E0KemTrFit N` within `Bq + Bj + Br + Bt + e0KemDlB`.

* `ok_caseSumE`, `ok_andE`: `qFree`-agnostic / pure `CtxOK` combinators for `.caseSum` and `.and`.
* `ok_listNthOptB`: the op-free `listNthOptB` lookup (two `foldrB L`, no unrolling), zero work.
* `ok_b64Take48`: `b64Take48ToB32E` (`spqrAssembleMsg` + `bytesDrop 32`), output `Sat (3, 865)`.
* `ok_kemTrackDeliver`: the tabled `spqrBraidRecv` step (`ok_op_sat`, input `Sat` shape
  `((2^20/9+1, 2^20), ((1,64), (3,865)))`, output `capShp 2^20`) and the tracker rebuild; the
  `sentB` list and the send-counter tables are passed through unchanged.

Purely structural (fits + work); no caps beyond the leaf's side conditions.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSpqrKemOp B BV256 BV512 Comp Env Expr Ops Sig Ty U32 U64
  Var atomicPureOps atomicSessionOps atomicSig bits liftRen)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC isSamplePt noSamp
 withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bits_le_of_fits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx dropSamplePtC_renameM_eq
  noSamp_liftE_local noSamp_renameM_local reSampC_renameM_eq spkOpCapTight spkOpDomSlope
  spkOpQConst)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK capShp fitsW_of_lt64
  ok_caseOptE ok_iteE ok_letE ok_monoB ok_noOpE ok_op_sat ok_pairE ok_postQ ok_pureE ok_pureOp
  ok_scalarOp ok_sndE ok_spqrAssembleMsg ok_trivE ok_unitE fw_foldrB shpEncCap env_get_zero
  env_get_succ ite_bool_cases ite_bool_prop sat_capShp_of_encode_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp sessSpqrKemOp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (sOpPure sOpSpqr eLet)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (kemTrackT kemCoinsT kemSentEntryT
  kemOnDeliverPostAtomicE kemTrackDeliverAtomicE b64Take48ToB32E listNthOptB)
open Computational.Proofs.WordRAM.Session.SpkEpoch0SimReach (E0KemTrFit e0KemDlB
  E0KemDeliverPostSpec e0Ctx)

namespace Computational.Proofs.WordRAM.Session.SpkEpoch0KemDl

/-! ## Generic combinators -/

section Comb

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem noSamp_of_eq_kd (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true) :
    noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true := by
  subst heq; exact h₁

private theorem liftRe_congr_kd (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : c₁ = c₂)
    (h₁ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₁ = true)
    (h₂ : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt c₂ = true) :
    reSampC ctx.f
      (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₁ h₁) =
    reSampC ctx.f
      (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂ h₂) := by
  subst heq; rfl

private theorem liftReE_congr_kd (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) Γ t}
    (heq : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e = c₂) :
    ctx.liftReE e =
      reSampC ctx.f
        (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) c₂
          (noSamp_of_eq_kd ctx heq
            (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e))) :=
  liftRe_congr_kd ctx heq _ _

private theorem unwrap_ok_ret_qFree_kd (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hq : qFree ctx.tbl e = true)
    (he : ctx.OK P (.ret e) Q B) :
    SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret e) Q B := by
  have h := he
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.ret e)) Q B at h
  rwa [ctx.liftReC_ret, ctx.liftReE_of_qFree e hq] at h

private theorem liftReE_push_renameM_kd (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (hno : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
      ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) = true) :
    reSampC ctx.f (dropSamplePtC (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
      ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e).renameM ξ) hno) =
      (ctx.liftReE e).renameM ξ :=
  (congrArg (reSampC ctx.f) (dropSamplePtC_renameM_eq
    (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
    (liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e)
    (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e)
    ξ hno)).trans (reSampC_renameM_eq ctx.f _ ξ)

/-- Compositional `ctx.OK` for `ctx.liftReE (.caseSum e l r)` regardless of `qFree`. -/
theorem ok_caseSumE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (l : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) t)
    (r : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (b :: Γ) t)
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : CtxOK ctx P (.ret e)
      (fun ρ v => match v with | .inl x => Qa ρ x | .inr y => Qb ρ y) Be)
    (hl : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret l)
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : CtxOK ctx (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (.ret r)
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    CtxOK ctx P (.ret (.caseSum e l r)) Q (Be + Bbody) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.caseSum e l r)) Q (Be + Bbody)
  by_cases hq : qFree ctx.tbl (.caseSum e l r) = true
  · obtain ⟨hqel, hqr⟩ := Bool.and_eq_true_iff.mp hq
    obtain ⟨hqe, hql⟩ := Bool.and_eq_true_iff.mp hqel
    rw [ctx.liftReE_of_qFree (.caseSum e l r) hq]
    have he' := unwrap_ok_ret_qFree_kd ctx e hqe he
    have hl' := unwrap_ok_ret_qFree_kd ctx l hql hl
    have hr' := unwrap_ok_ret_qFree_kd ctx r hqr hr
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => by
        have hef := he'.fits ρ hp hρ
        have hev := exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef
        have hep := he'.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp])
        refine ⟨hef, ?_⟩
        cases hx : e.eval ρ <;> rw [hx] at hep hev
        · rename_i xv
          exact hl'.fits (.cons xv ρ) (And.intro hp hep) (And.intro hev hρ)
        · rename_i yv
          exact hr'.fits (.cons yv ρ) (And.intro hp hep) (And.intro hev hρ))
      (fun ρ hp hρ => by
        have hef := he'.fits ρ hp hρ
        have hev := exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef
        have hep := he'.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp])
        dsimp only [Expr.eval]
        cases hx : e.eval ρ <;> rw [hx] at hep hev
        · rename_i xv
          exact hl'.post (.cons xv ρ) (And.intro hp hep) (And.intro hev hρ)
            (l.eval (.cons xv ρ)) (by simp [wireEval, gsupp])
        · rename_i yv
          exact hr'.post (.cons yv ρ) (And.intro hp hep) (And.intro hev hρ)
            (r.eval (.cons yv ρ)) (by simp [wireEval, gsupp]))
      (fun ρ hp hρ => by
        have hef := he'.fits ρ hp hρ
        have hev := exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef
        have hep := he'.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp])
        dsimp only [exprWork]
        refine Nat.add_le_add (he'.dyn ρ hp hρ) ?_
        cases hx : e.eval ρ <;> rw [hx] at hep hev
        · rename_i xv
          exact hl'.dyn (.cons xv ρ) (And.intro hp hep) (And.intro hev hρ)
        · rename_i yv
          exact hr'.dyn (.cons yv ρ) (And.intro hp hep) (And.intro hev hρ))
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (.sum a b :: Γ) u := fun ⦃_⦄ v => .succ v
    let ξ_l : ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: .sum a b :: Γ) u := liftRen ξ_wk
    let ξ_r : ∀ ⦃u⦄, Var (b :: Γ) u → Var (b :: .sum a b :: Γ) u := liftRen ξ_wk
    have hno_l : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl l).renameM ξ_l) = true :=
      (noSamp_renameM_local (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        isSamplePt ξ_l _).trans
        (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt l)
    have hno_r : noSamp (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) isSamplePt
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl r).renameM ξ_r) = true :=
      (noSamp_renameM_local (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        isSamplePt ξ_r _).trans
        (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt r)
    have hle : ctx.liftReE (.caseSum e l r) =
        .bind (ctx.liftReE e)
          (.caseSum (.var .zero)
            (reSampC ctx.f (dropSamplePtC _ hno_l))
            (reSampC ctx.f (dropSamplePtC _ hno_r))) := by
      have hl0 : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.caseSum e l r) =
          .bind (liftE _ _ _ _ e)
            (.caseSum (.var .zero)
              ((liftE _ _ _ _ l).renameM ξ_l)
              ((liftE _ _ _ _ r).renameM ξ_r)) := by
        dsimp only [liftE, guardQ, Comp.wk1]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
      exact liftReE_congr_kd ctx (.caseSum e l r) hl0
    rw [hle, liftReE_push_renameM_kd ctx l ξ_l hno_l, liftReE_push_renameM_kd ctx r ξ_r hno_r]
    refine (SessOK.bind he (SessOK.caseSum (e := .var .zero)
      (Qa := fun ρ' x => Qa (envTl ρ') x) (Qb := fun ρ' y => Qb (envTl ρ') y)
      (Be := 0) (Bbody := Bbody)
      (fun ρ' ⟨_, hep⟩ _ => ⟨trivial, le_rfl,
        (fun x hx => by
          rcases ρ' with _ | ⟨v, ρ⟩; dsimp only [Expr.eval, Env.get] at hx; subst hx; exact hep),
        (fun y hy => by
          rcases ρ' with _ | ⟨v, ρ⟩; dsimp only [Expr.eval, Env.get] at hy; subst hy; exact hep)⟩)
      (SessOK.renameM ξ_l hl fun ρ'' ⟨⟨hp, _⟩, hqa⟩ hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨v, ρ⟩⟩
        exact ⟨.cons x ρ, ⟨hp, hqa⟩, ⟨hρ''.1, hρ''.2.2⟩,
          (fun ⦃_⦄ u => by cases u <;> rfl), fun _ hz => hz⟩)
      (SessOK.renameM ξ_r hr fun ρ'' ⟨⟨hp, _⟩, hqb⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨v, ρ⟩⟩
        exact ⟨.cons y ρ, ⟨hp, hqb⟩, ⟨hρ''.1, hρ''.2.2⟩,
          (fun ⦃_⦄ u => by cases u <;> rfl), fun _ hz => hz⟩))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `CtxOK` for `.and a b` of two `qFree` (pure) boolean expressions. -/
theorem ok_andE (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (a b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    {Qa Qb : Env Γ → Bool → Prop} {Q : Env Γ → Bool → Prop} {Ba Bb : ℕ}
    (hqa : qFree ctx.tbl a = true) (hqb : qFree ctx.tbl b = true)
    (ha : CtxOK ctx P (.ret a) Qa Ba) (hb : CtxOK ctx P (.ret b) Qb Bb)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x → Qb ρ y → Q ρ (x && y)) :
    CtxOK ctx P (.ret (.and a b)) Q (Ba + Bb) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.and a b)) Q (Ba + Bb)
  have hq : qFree ctx.tbl (.and a b) = true := by
    dsimp only [qFree]; rw [hqa, hqb]; rfl
  rw [ctx.liftReE_of_qFree (.and a b) hq]
  have ha' := unwrap_ok_ret_qFree_kd ctx a hqa ha
  have hb' := unwrap_ok_ret_qFree_kd ctx b hqb hb
  exact SessOK.ret ctx.A ctx.W
    (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, hb'.fits ρ hp hρ⟩)
    (fun ρ hp hρ => hQ ρ _ _ hp (ha'.post ρ hp hρ (a.eval ρ) (by simp [wireEval, gsupp]))
      (hb'.post ρ hp hρ (b.eval ρ) (by simp [wireEval, gsupp])))
    (fun ρ hp hρ => by
      dsimp only [exprWork]; exact Nat.add_le_add (ha'.dyn ρ hp hρ) (hb'.dyn ρ hp hρ))

/-! ## Pure-op leaves -/

/-- `bytesDrop 32` on a `Sat (3, 865)` blob keeps `Sat (3, 865)`. -/
theorem ok_bytesDrop32 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod .nat (B 32)))
    {Ba : ℕ}
    (ha : CtxOK ctx P (.ret ea) (fun _ x => Sat (aEnc ℓ Pt) (B 32) (3, 865) x.2) Ba) :
    CtxOK ctx P (.ret (sessPureOp (.bytesDrop 32) ea))
      (fun _ y => Sat (aEnc ℓ Pt) (B 32) (3, 865) y) (Ba + 2 ^ 20) :=
  ok_pureOp ctx (.bytesDrop 32) ea ha fun _ x _ hx hvx => by
    obtain ⟨_, henc⟩ := hx
    have h9 := aEnc_bytes_length ℓ Pt 32 x.2
    have h9' := aEnc_bytes_length ℓ Pt 32 (x.2.drop x.1)
    have hdl : (x.2.drop x.1).length ≤ x.2.length := by rw [List.length_drop]; omega
    have henc' : (aEnc ℓ Pt (.bytes 32) x.2).length ≤ 865 := henc
    have hlen : x.2.length ≤ 96 := by omega
    have hbits : bits x.1 ≤ w := bits_le_of_fits (by have := ctx.hw64; omega) hvx.1
    have hb0 : bits x.1 / 256 = 0 := Nat.div_eq_of_lt (by have := ctx.hw192; omega)
    have houtEnc : (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt (.bytesDrop 32) x)).length ≤ 865 := by
      change (aEnc ℓ Pt (.bytes 32) (x.2.drop x.1)).length ≤ 865; omega
    have houtSat : Sat (aEnc ℓ Pt) (B 32) (3, 865) (AtomicPureOp.eval ℓ Pt (.bytesDrop 32) x) :=
      ⟨by show ((x.2.drop x.1).length + 32 - 1) / 32 ≤ 3; omega, houtEnc⟩
    have hvfit : ValFitsW w (aEnc ℓ Pt) (B 32) (AtomicPureOp.eval ℓ Pt (.bytesDrop 32) x) :=
      lt_of_le_of_lt houtEnc (fitsW_of_lt64 ctx.hw64 (by decide : 865 < 2 ^ 64))
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) x ≤ 64 := by
      change (1 + (bits x.1 / 256 + 1) + ((x.2.length + 31) / 32 + 1)) +
        (((x.2.drop x.1).length + 31) / 32 + 1) ≤ 64
      omega
    have hfio : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesDrop 32) x + 1)) := by
      have hlt64 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesDrop 32) x + 1) < 2 ^ 64 := by
        dsimp only [opFitsK]
        have hm : (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) x + 1 ≤ 65 := by omega
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ctx.hw192) hm
        omega
      exact fitsW_of_lt64 ctx.hw64 hlt64
    exact ⟨hfio, hvfit,
      by change 1600 * 33 + 1600 * (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) x ≤ 2 ^ 20; omega,
      houtSat⟩

/-- `bytesEq 32 32` on two short blobs (`≤ 96` bytes each). -/
theorem ok_bytesEq32 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod (B 32) (B 32)))
    {Ba : ℕ}
    (ha : CtxOK ctx P (.ret ea) (fun _ x => x.1.length ≤ 96 ∧ x.2.length ≤ 96) Ba) :
    CtxOK ctx P (.ret (sessPureOp (.bytesEq 32 32) ea)) (fun _ _ => True) (Ba + 2 ^ 20) :=
  ok_pureOp ctx (.bytesEq 32 32) ea ha fun _ x _ hx _ => by
    obtain ⟨h1, h2⟩ := hx
    have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) x ≤ 64 := by
      change (1 + ((x.1.length + 31) / 32 + 1) + ((x.2.length + 31) / 32 + 1)) + 1 ≤ 64
      omega
    have hfio : Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) x + 1)) := by
      have hlt64 : opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) x + 1) < 2 ^ 64 := by
        dsimp only [opFitsK]
        have hm : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) x + 1 ≤ 65 := by omega
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ctx.hw192) hm
        omega
      exact fitsW_of_lt64 ctx.hw64 hlt64
    exact ⟨hfio, trivial,
      by change 1600 * 64 + 1600 * (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) x ≤ 2 ^ 20; omega,
      trivial⟩

/-- `b64Take48ToB32E`: `spqrAssembleMsg` (zero epoch/index) then `bytesDrop 32` by `3`. -/
theorem ok_b64Take48 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (suf : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 64))
    {Bs : ℕ}
    (hs : CtxOK ctx P (.ret suf) (fun _ x => (aEnc ℓ Pt (.bytes 64) x).length ≤ 2 ^ 20) Bs) :
    CtxOK ctx P (.ret (b64Take48ToB32E suf)) (fun _ y => Sat (aEnc ℓ Pt) (B 32) (3, 865) y)
      (Bs + 2 ^ 24) := by
  unfold b64Take48ToB32E sOpPure
  have hlits := ok_pairE ctx _ _
    (ok_scalarOp ctx (.u64Lit 0#64) rfl (.unit : Expr _ Γ _) (Qa := fun _ _ => True)
      (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial)
    (ok_pairE ctx _ _
      (ok_scalarOp ctx (.u32Lit 0#32) rfl (.unit : Expr _ Γ _) (Qa := fun _ _ => True)
        (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial) hs)
  have hasm := ok_spqrAssembleMsg ctx _ (ok_postQ ctx hlits (fun _ _ _ h => h.2.2) le_rfl)
  have h3 := ok_trivE ctx (P := P) (.nat 3 : Expr _ Γ .nat) (Q := fun _ _ => True) (B := 0) rfl
    fun _ _ _ => trivial
  have hdrop := ok_bytesDrop32 ctx _ (ok_postQ ctx (ok_pairE ctx _ _ h3 hasm) (fun _ _ _ h => h.2)
    le_rfl)
  exact ok_monoB ctx hdrop (by omega)

/-! ## `listNthOptB` -/

theorem foldr_snd_mem {α β : Type} (g : α → β × Option α → β × Option α)
    (hg : ∀ y acc, (g y acc).2 = some y ∨ (g y acc).2 = acc.2) (z : β × Option α) :
    ∀ (l : List α) (v : α), (l.foldr g z).2 = some v → v ∈ l ∨ z.2 = some v
  | [], v, h => Or.inr h
  | a :: l, v, h => by
      rw [List.foldr_cons] at h
      rcases hg a (l.foldr g z) with h1 | h1
      · rw [h1] at h; cases h; exact Or.inl List.mem_cons_self
      · rw [h1] at h
        rcases foldr_snd_mem g hg z l v h with h2 | h2
        · exact Or.inl (List.mem_cons_of_mem a h2)
        · exact Or.inr h2

theorem foldr_one_add_zero {α : Type} :
    ∀ l : List α, l.foldr (fun _ acc => 1 + acc) 0 = l.length
  | [] => rfl
  | _ :: l => by rw [List.foldr_cons, foldr_one_add_zero l, List.length_cons]; omega

/-- General `listNthOptB` certificate parameterized by `Fits w (L + 1)`. -/
theorem ok_listNthOptB_fit (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {t : Ty (atomicSig ℓ Pt)}
    (L : ℕ) (hLf : Fits w (L + 1))
    (xsE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list t))
    (jE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat)
    {Qx : Env Γ → t.denote → Prop} {Bx Bj : ℕ}
    (hx : CtxOK ctx P (.ret xsE) (fun ρ xs => ∀ x ∈ xs, Qx ρ x) Bx)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (listNthOptB L xsE jE))
      (fun ρ o => match o with | none => True | some x => Qx ρ x) (Bx + Bj) := by
  unfold listNthOptB eLet
  refine ok_letE ctx _ _ (ok_pairE ctx _ _ hx hj) (Bb := 0) ?_
  refine ok_noOpE ctx _ rfl fun ρ' hp _ => ?_
  rcases ρ' with _ | ⟨⟨xs, j⟩, ρ⟩
  obtain ⟨_, hxs, _⟩ := hp
  have hL0 : Fits w L := lt_of_le_of_lt (Nat.le_succ L) hLf
  have h0 : Fits w 0 := fitsW_of_lt64 ctx.hw64 (by decide)
  have h1 : Fits w 1 := fitsW_of_lt64 ctx.hw64 (by decide)
  refine ⟨?_, ?_⟩
  · simp only [exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ,
      foldr_one_add_zero, true_and, and_true, hL0, h0, h1]
    refine ⟨fun j' x _ => lt_of_le_of_lt ?_ hLf, fun _ _ _ => ?_⟩
    · have := List.length_take_le L xs
      simp only [List.length_drop]; omega
    · split <;> trivial
  · split
    · trivial
    · rename_i v heq
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at heq
      rcases foldr_snd_mem _ (fun y acc => by dsimp only; split <;> simp) _ _ v heq with h | h
      · exact hxs v (List.mem_of_mem_take h)
      · simp at h

/-- The op-free `listNthOptB` lookup: any hit is an element of the list; zero work. -/
theorem ok_listNthOptB (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {t : Ty (atomicSig ℓ Pt)}
    (L : ℕ) (hL : L < 2 ^ 40)
    (xsE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list t))
    (jE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat)
    {Qx : Env Γ → t.denote → Prop} {Bx Bj : ℕ}
    (hx : CtxOK ctx P (.ret xsE) (fun ρ xs => ∀ x ∈ xs, Qx ρ x) Bx)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (listNthOptB L xsE jE))
      (fun ρ o => match o with | none => True | some x => Qx ρ x) (Bx + Bj) :=
  ok_listNthOptB_fit ctx L (fitsW_of_lt64 ctx.hw64 (by omega)) xsE jE hx hj

/-! ## `kemTrackDeliverAtomicE` -/

theorem vf_u64 (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (v : (U64 (ℓ := ℓ) (Pt := Pt)).denote) : ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) v := by
  have h : (aEnc ℓ Pt .u64 v).length = 64 := by
    change (BitCodec.encode v).length = 64; rw [encode_bv_length]
  show Fits w (aEnc ℓ Pt .u64 v).length
  rw [h]; exact fitsW_of_lt64 ctx.hw64 (by decide)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem sat_u64 (v : (U64 (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) (1, 64) v :=
  ⟨le_rfl, by change (BitCodec.encode v).length ≤ 64; rw [encode_bv_length]⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem len_le_96_of_sat {y : (B (ℓ := ℓ) (Pt := Pt) 32).denote}
    (h : Sat (aEnc ℓ Pt) (B 32) (3, 865) y) : y.length ≤ 96 := by
  have h9 := aEnc_bytes_length ℓ Pt 32 y
  have h2 : (aEnc ℓ Pt (.bytes 32) y).length ≤ 865 := h.2
  omega

/-- `e + 1` as `u64Add`. -/
theorem ok_eNext (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (e2 : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (U64 (ℓ := ℓ) (Pt := Pt)))
    {Be : ℕ} (he : CtxOK ctx P (.ret e2) (fun _ _ => True) Be) :
    CtxOK ctx P (.ret (sessPureOp .u64Add (.pair e2 (sessPureOp (.u64Lit 1#64) .unit))))
      (fun _ v => ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) v) (Be + 2 ^ 20) :=
  ok_monoB ctx (ok_scalarOp ctx .u64Add rfl _ (ok_pairE ctx _ _ he
    (ok_scalarOp ctx (.u64Lit 1#64) rfl (.unit : Expr _ Γ _) (Qa := fun _ _ => True)
      (Q := fun _ _ => True) (ok_unitE ctx) fun _ _ _ _ => trivial))
    fun _ _ _ _ => vf_u64 ctx _) (by omega)

/-- `spqrBraidRecv` output shape type. -/
abbrev brOutT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (.prod (U64 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt)))) (B (ℓ := ℓ) (Pt := Pt) 32)

/-- Core deliver tracker certificate parameterized by `Fits w (L + 1)` and any preserved tail
predicate `R` on `t.2.2.2` (shared by both `E0KemTrFit` and `SpkHop2KemTrackSOK.KemTrInv`). -/
theorem ok_kemTrackDeliver_core (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (L : ℕ) (hLf : Fits w (L + 1))
    (R : (List (kemSentEntryT ℓ Pt).denote × ((ℕ → ℕ) × (ℕ → ℕ)) ×
      Option (BitVec 512 × BitVec 256)) → Prop)
    (trE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (kemTrackT ℓ Pt))
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (jE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat)
    {Bt Bq Bj : ℕ}
    (ht : CtxOK ctx P (.ret trE) (fun _ t =>
      (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
      (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
      (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
      R t.2.2.2) Bt)
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (kemTrackDeliverAtomicE L trE qBE jE))
      (fun _ t =>
        ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt) t ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.1).length ≤ 2 ^ 20 ∧
        (aEnc ℓ Pt (.bytes 32) t.2.2.1.2).length ≤ 2 ^ 20 ∧
        (∀ e ∈ t.2.2.2.1, (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20) ∧
        R t.2.2.2) (Bt + Bq + Bj + 2 ^ 35) := by
  unfold kemTrackDeliverAtomicE eLet sOpPure sOpSpqr sessSpqrKemOp
  refine ok_letE ctx _ _ (ok_pairE ctx _ _ ht (ok_pairE ctx _ _ hq hj)) (Bb := 2 ^ 35) ?_ (by omega)
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (e : (kemSentEntryT ℓ Pt).denote) =>
      (aEnc ℓ Pt (.bytes 64) e.1.2).length ≤ 2 ^ 20)
    (Be := 0 + 0) (Bbody := 2 ^ 34 + 2 ^ 25 + 2 ^ 27)
    (ok_listNthOptB_fit ctx L hLf _ _
      (ok_noOpE ctx _ (B := 0) rfl fun ρ1 hp _ => by
        rcases ρ1 with _ | ⟨⟨tr, q, j⟩, ρ⟩
        obtain ⟨_, ⟨_, _, hs, _⟩, _⟩ := hp
        exact ⟨trivial, hs⟩)
      (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩))
    (ok_noOpE ctx _ rfl fun ρ1 hp hρ1 => by
      rcases ρ1 with _ | ⟨⟨tr, q, j⟩, ρ⟩
      obtain ⟨⟨_, hT, _⟩, _⟩ := hp
      exact ⟨trivial, hρ1.1.1, hT⟩) ?_) (by omega)
  refine ok_monoB ctx (ok_caseOptE ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (bo : (brOutT ℓ Pt).denote) =>
      Sat (aEnc ℓ Pt) (brOutT ℓ Pt) (capShp ℓ Pt (2 ^ 20) (brOutT ℓ Pt)) bo)
    (Be := 2 ^ 25 + 2 ^ 34) (Bbody := 2 ^ 27) ?_ ?_ ?_) (by omega)
  · -- the tabled `spqrBraidRecv` query
    refine ok_sndE ctx _ ?_
    refine ok_sndE ctx _ ?_
    refine ok_postQ ctx (ok_op_sat ctx (.inr .spqrBraidRecv) (.spqr .spqrBraidRecv)
        (fun h => nomatch h) rfl rfl ((2 ^ 20 / 9 + 1, 2 ^ 20), ((1, 64), (3, 865))) _
        (Ba := 2 ^ 25) (Bq := 2 ^ 34) ?_ ?_ (fun _ _ _ _ hsat => hsat)) ?_ le_rfl
    · refine ok_monoB ctx (ok_postQ ctx (ok_pairE ctx _ _
        (ok_iteE ctx _ _ _ (Bb := 0)
          (Q := fun _ x => Sat (aEnc ℓ Pt) (B 32) (2 ^ 20 / 9 + 1, 2 ^ 20) x)
          (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, trivial⟩)
          (ok_noOpE ctx _ (B := 0) rfl fun ρ2 hp _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩
            obtain ⟨⟨_, ⟨_, ha2, _⟩, _⟩, _⟩ := hp
            exact ⟨trivial, sat_capShp_of_encode_le (C := 2 ^ 20) ctx.hPt768 (B 32) trivial rfl _ ha2⟩)
          (ok_noOpE ctx _ rfl fun ρ2 hp _ => by
            rcases ρ2 with _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩
            obtain ⟨⟨_, ⟨ha1, _⟩, _⟩, _⟩ := hp
            exact ⟨trivial, sat_capShp_of_encode_le (C := 2 ^ 20) ctx.hPt768 (B 32) trivial rfl _ ha1⟩))
        (ok_pairE ctx _ _
          (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, sat_u64 _⟩)
          (ok_b64Take48 ctx _ (ok_noOpE ctx _ (B := 0) rfl fun ρ2 hp _ => by
            rcases ρ2 with _ | ⟨_, ρ⟩
            obtain ⟨_, hs⟩ := hp
            exact ⟨trivial, hs⟩))))
        (fun _ _ _ h => h) le_rfl) (by omega)
    · dsimp only [atomicSessionOps, ReductionDsl.atomicSpqrKemOps,
        ReductionDsl.AtomicSpqrKemOp.dom, Ops.sum, Sum.elim,
        spkOpDomSlope, spkOpQConst, shpEncCap, B, U64]
      omega
    · intro _ y _ hsat
      rcases y with ⟨_, _, o⟩
      cases o with
      | none => trivial
      | some x => obtain ⟨_, _, h3⟩ := hsat; exact h3
  · exact ok_noOpE ctx _ rfl fun ρ2 hp hρ2 => by
      rcases ρ2 with _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩
      obtain ⟨⟨⟨_, hT, _⟩, _⟩, _⟩ := hp
      exact ⟨trivial, hρ2.2.1.1, hT⟩
  · -- tracker rebuild
    refine ok_monoB ctx (ok_postQ ctx (ok_pairE ctx _ _
      (ok_iteE ctx _ _ _ (Bb := 2 ^ 25)
        (Q := fun _ v => ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) v) ?adv
        (ok_eNext ctx _ (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩))
        (ok_noOpE ctx _ rfl fun _ _ _ => ⟨trivial, vf_u64 ctx _⟩))
      (ok_pairE ctx _ _
        (ok_iteE ctx _ _ _ (Bb := 2 ^ 25)
          (Q := fun _ v => ValFitsW w (aEnc ℓ Pt) (kemCoinsT ℓ Pt) v) ?adv
          (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩)
          (ok_noOpE ctx _ rfl fun ρ3 hp hρ3 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩⟩
            exact ⟨trivial, hρ3.2.2.1.1.2.1⟩))
        (ok_noOpE ctx _ (B := 0) rfl
          (Q := fun _ v => ∀ (e : (U64 (ℓ := ℓ) (Pt := Pt)).denote) (c : (kemCoinsT ℓ Pt).denote),
            ValFitsW w (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) e →
            ValFitsW w (aEnc ℓ Pt) (kemCoinsT ℓ Pt) c →
            ValFitsW w (aEnc ℓ Pt) (kemTrackT ℓ Pt) (e, c, v) ∧
            (aEnc ℓ Pt (.bytes 32) v.1.1).length ≤ 2 ^ 20 ∧
            (aEnc ℓ Pt (.bytes 32) v.1.2).length ≤ 2 ^ 20 ∧
            (∀ e' ∈ v.2.1, (aEnc ℓ Pt (.bytes 64) e'.1.2).length ≤ 2 ^ 20) ∧
            R v.2)
          fun ρ3 hp hρ3 => by
            rcases ρ3 with _ | ⟨⟨oc, nv⟩, _ | ⟨_, _ | ⟨⟨tr, q, j⟩, ρ⟩⟩⟩
            obtain ⟨⟨⟨_, ⟨ha1, ha2, hsent, hR⟩, _⟩, _⟩, ⟨_, _, hnv⟩⟩ := hp
            obtain ⟨_, _, ⟨hva1, hva2⟩, hvr⟩ := hρ3.2.2.1.1
            have hvn : ValFitsW w (aEnc ℓ Pt) (B 32) nv :=
              lt_of_le_of_lt hnv (fitsW_of_lt64 ctx.hw64 (by decide : (2 : ℕ) ^ 20 < 2 ^ 64))
            cases q
            · refine ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩, ?_⟩
              intro e c he hc
              exact ⟨⟨he, hc, ⟨hvn, hva2⟩, hvr⟩, hnv, ha2, hsent, hR⟩
            · refine ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, trivial⟩, ?_⟩
              intro e c he hc
              exact ⟨⟨he, hc, ⟨hva1, hvn⟩, hvr⟩, ha1, hnv, hsent, hR⟩)))
      (fun _ y _ h => h.2.2 y.1 y.2.1 h.1 h.2.1) le_rfl) (by omega)
    case adv =>
      refine ok_monoB ctx (ok_andE ctx _ _ (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl)
        (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (ok_andE ctx _ _ (ctx.qFree_of_pure _ rfl rfl) (ctx.qFree_of_pure _ rfl rfl)
          (Qa := fun _ _ => True) (Qb := fun _ _ => True)
          (ok_scalarOp ctx .u64Eq rfl _ (Q := fun _ _ => True) (ok_pairE ctx _ _
            (ok_noOpE ctx _ (B := 0) (Q := fun _ _ => True) rfl fun _ _ _ => ⟨trivial, trivial⟩)
            (ok_eNext ctx _ (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ => ⟨trivial, trivial⟩)))
            fun _ _ _ _ => trivial)
          (ok_bytesEq32 ctx _ (ok_postQ ctx (ok_pairE ctx _ _
            (ok_b64Take48 ctx _ (ok_noOpE ctx _ (B := 0) rfl fun ρ3 hp _ => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, ρ⟩⟩
              obtain ⟨⟨_, hs⟩, _⟩ := hp
              exact ⟨trivial, hs⟩))
            (ok_scalarOp ctx (.bytesLit 32 [0#8]) rfl (.unit : Expr _ _ _) (Qa := fun _ _ => True)
              (Q := fun _ v => v.length ≤ 96) (ok_unitE ctx) fun _ _ _ _ => by simp [AtomicPureOp.eval]))
            (fun _ _ _ h => ⟨len_le_96_of_sat h.1, h.2⟩) le_rfl))
          fun _ _ _ _ _ _ => trivial)
        (ok_noOpE ctx _ (B := 0) rfl fun _ _ _ =>
          ⟨⟨trivial, by (split <;> simp only [exprFitsW]); split <;> trivial⟩, trivial⟩)
        fun _ _ _ _ _ _ => trivial) (by omega)

/-- The KemFail deliver tracker step preserves `E0KemTrFit N` (same `N`) within a fixed `2^35`. -/
theorem ok_kemTrackDeliver (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (L N : ℕ) (hL : L < 2 ^ 40)
    (trE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (kemTrackT ℓ Pt))
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (jE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat)
    {Bt Bq Bj : ℕ}
    (ht : CtxOK ctx P (.ret trE) (fun _ t => E0KemTrFit ℓ w Pt N t) Bt)
    (hq : CtxOK ctx P (.ret qBE) (fun _ _ => True) Bq)
    (hj : CtxOK ctx P (.ret jE) (fun _ _ => True) Bj) :
    CtxOK ctx P (.ret (kemTrackDeliverAtomicE L trE qBE jE))
      (fun _ t => E0KemTrFit ℓ w Pt N t) (Bt + Bq + Bj + 2 ^ 35) :=
  ok_postQ ctx
    (ok_kemTrackDeliver_core ctx L (fitsW_of_lt64 ctx.hw64 (by omega))
      (fun r => r.1.length ≤ N ∧ (∀ i, r.2.1.1 i ≤ N) ∧ (∀ i, r.2.1.2 i ≤ N))
      trE qBE jE
      (ok_postQ ctx ht (fun _ _ _ ⟨_, hlen, ha1, ha2, hsent, htA, htB⟩ =>
        ⟨ha1, ha2, hsent, hlen, htA, htB⟩) le_rfl)
      hq hj)
    (fun _ _ _ ⟨hvt, ha1, ha2, hsent, hlen, htA, htB⟩ =>
      ⟨hvt, hlen, ha1, ha2, hsent, htA, htB⟩) le_rfl

end Comb

end Computational.Proofs.WordRAM.Session.SpkEpoch0KemDl
