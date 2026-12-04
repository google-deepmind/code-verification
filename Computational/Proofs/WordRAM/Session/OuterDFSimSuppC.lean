/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore -- proof-setup: allow-public-import SuppC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC appears in exported signatures
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer

/-!
# `SuppC`: structural over-approximation of guarded supports of lifted session comps

Public copy of the `SuppEngine` in `HaltedPrefixKeyLenSem` (there `private`), retargeted to plain
`liftC` (no inner `reSampC`), plus the bridge through `liftSessReC = reSampC f ∘ dropSamplePtC ∘
liftC`:

* `SuppE tbl e ρ v` / `SuppC tbl c ρ v`: relational over-approximations of the guarded support of
  the lifted expression / computation (exact on tabled-op-free parts, `OpPostVal` at tabled ops,
  `True` at samplers, queries, and loops).
* `gsupp_liftC_sub_suppC`: `gsupp (withOpQ I E tbl stbl) A (wireEval (liftC I E tbl stbl c) ρ) ⊆
  SuppC tbl c ρ`.
* `gsupp_liftSessReC_sub_suppC`: the same for `liftSessReC … I hw0 c` and `sessTblL`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicSessionOps atomicSig get_top2Ren
  liftRen)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp ptStbl
  sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (wireEval_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (OpPostVal SuppC SuppE
  liftE_of_qFree' suppE_eval_of_qFree)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimSuppC

section SuppEngine

private theorem wireEval_wk1_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I₀ Γ t) (x : a.denote)
    (ρ : Env Γ) :
    wireEval (Comp.wk1 (a := a) c) (.cons x ρ) = wireEval c ρ :=
  wireEval_renameM c _ ρ (.cons x ρ) (fun _ _ => rfl)

private theorem wireEval_rn1_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀} (c : Comp O I₀ (a :: Γ) t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons x (.cons y ρ)) =
      wireEval c (.cons x ρ) :=
  wireEval_renameM c _ (.cons x ρ) (.cons x (.cons y ρ)) (fun ⦃_⦄ w => by cases w <;> rfl)

private theorem gsupp_liftE_catchall {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A₀ : AnsPred (withOpQ I E tbl stbl)) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote}
    (hSupp : SuppE tbl e ρ v = if qFree tbl e then v = e.eval ρ else True)
    (hv : v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl e) ρ)) :
    SuppE tbl e ρ v := by
  rw [hSupp]
  by_cases hqf : qFree tbl e = true
  · rw [liftE_of_qFree' I E tbl stbl e hqf] at hv
    simp only [hqf, ↓reduceIte]
    exact mem_gsupp_pure hv
  · simp [hqf]

/-- **Expression engine**: the guarded support of a lifted expression lies in `SuppE`. -/
theorem gsupp_liftE_sub_suppE {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A₀ : AnsPred (withOpQ I E tbl stbl)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote},
      v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl e) ρ) →
      SuppE tbl e ρ v := by
  intro Γ t e
  induction e with
  | var x =>
      intro ρ v hv
      exact mem_gsupp_pure hv
  | none =>
      intro ρ v hv
      exact mem_gsupp_pure hv
  | pair a b iha ihb =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.pair a b) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.pair a b) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
        rw [wireEval_wk1_eq] at hvb
        exact ⟨va, vb, iha ρ hva, ihb ρ hvb, mem_gsupp_pure hv⟩
  | fst a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.fst a) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.fst a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | snd a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.snd a) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.snd a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | @inl _ _ u a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (Expr.inl (u := u) a) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (Expr.inl (u := u) a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | @inr _ t0 _ a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (Expr.inr (t := t0) a) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (Expr.inr (t := t0) a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | some a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.some a) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.some a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | letE a b iha ihb =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.letE a b) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.letE a b) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, ihb (.cons va ρ) hv⟩
  | ite c a b ihc iha ihb =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.ite c a b) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.ite c a b) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vc, hvc, hv⟩ := mem_gsupp_bind hv
        refine ⟨vc, ihc ρ hvc, ?_⟩
        cases vc
        · simp only [Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq] at hv
          exact ihb ρ hv
        · simp only [Expr.eval, Env.get, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq] at hv
          exact iha ρ hv
  | caseOpt e n s ihe ihn ihs =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.caseOpt e n s) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.caseOpt e n s) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, ihe ρ hve, ?_⟩
        cases ve with
        | none =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_wk1_eq] at hv
            exact ihn ρ hv
        | some x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact ihs (.cons x ρ) hv
  | caseSum e l r ihe ihl ihr =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.caseSum e l r) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.caseSum e l r) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, ihe ρ hve, ?_⟩
        cases ve with
        | inl x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact ihl (.cons x ρ) hv
        | inr y =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact ihr (.cons y ρ) hv
  | appendL K a b iha ihb =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.appendL K a b) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.appendL K a b) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
        rw [wireEval_wk1_eq] at hvb
        exact ⟨va, vb, iha ρ hva, ihb ρ hvb, mem_gsupp_pure hv⟩
  | op o a _ =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.op o a) = true
      · rw [liftE_of_qFree' I E tbl stbl _ hqf] at hv
        simp only [SuppE, hqf, ↓reduceIte]
        exact mem_gsupp_pure hv
      · have hqf' : qFree tbl (.op o a) = false := Bool.eq_false_iff.mpr hqf
        dsimp only [SuppE, OpPostVal]
        rw [hqf']
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases ho : (tbl o).isSome = true
        · rw [liftE] at hv
          simp only [ho, ↓reduceDIte] at hv ⊢
          dsimp only [wireEval, withOpQ, OpQ.postE] at hv
          obtain ⟨va, -, hv⟩ := mem_gsupp_bind hv
          obtain ⟨r, -, hv⟩ := mem_gsupp_bind hv
          have hvEq := mem_gsupp_pure hv
          exact ⟨va, r, hvEq.trans (Expr.renameM_eval ((tbl o).get ho).post (get_top2Ren r va ρ))⟩
        · simp [ho]
  | unit | bool _ | nat _ | nil | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ _ | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro ρ v hv
      exact gsupp_liftE_catchall I E tbl stbl A₀ _ ρ rfl hv

/-- **Computation engine**: the guarded support of a lifted computation lies in `SuppC`. -/
theorem gsupp_liftC_sub_suppC {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (A₀ : AnsPred (withOpQ I E tbl stbl)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) {v : t.denote},
      v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftC I E tbl stbl c) ρ) →
      SuppC tbl c ρ v
  | _, _, .ret e, ρ, _, hv =>
      gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hv
  | _, _, .bind c k, ρ, _, hv => by
      dsimp only [liftC, wireEval] at hv
      obtain ⟨vc, hvc, hv⟩ := mem_gsupp_bind hv
      exact ⟨vc, gsupp_liftC_sub_suppC I E tbl stbl A₀ c ρ hvc,
        gsupp_liftC_sub_suppC I E tbl stbl A₀ k (.cons vc ρ) hv⟩
  | _, _, .ite b c d, ρ, _, hv => by
      dsimp only [liftC] at hv
      by_cases hqf : qFree tbl b = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        refine ⟨b.eval ρ, suppE_eval_of_qFree tbl b ρ hqf, ?_⟩
        split_ifs at hv ⊢ <;>
          [exact gsupp_liftC_sub_suppC I E tbl stbl A₀ c ρ hv;
           exact gsupp_liftC_sub_suppC I E tbl stbl A₀ d ρ hv]
      · have hqf' : qFree tbl b = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
        refine ⟨vb, gsupp_liftE_sub_suppE I E tbl stbl A₀ b ρ hvb, ?_⟩
        cases vb
        · simp only [Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq] at hv
          exact gsupp_liftC_sub_suppC I E tbl stbl A₀ d ρ hv
        · simp only [Expr.eval, Env.get, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq] at hv
          exact gsupp_liftC_sub_suppC I E tbl stbl A₀ c ρ hv
  | _, _, .caseOpt e n s, ρ, _, hv => by
      dsimp only [liftC] at hv
      by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hOpt : e.eval ρ with
        | none =>
            rw [hOpt] at hv
            exact gsupp_liftC_sub_suppC I E tbl stbl A₀ n ρ hv
        | some x =>
            rw [hOpt] at hv
            exact gsupp_liftC_sub_suppC I E tbl stbl A₀ s (.cons x ρ) hv
      · have hqf' : qFree tbl e = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve with
        | none =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_wk1_eq] at hv
            exact gsupp_liftC_sub_suppC I E tbl stbl A₀ n ρ hv
        | some x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact gsupp_liftC_sub_suppC I E tbl stbl A₀ s (.cons x ρ) hv
  | _, _, .caseSum e l r, ρ, _, hv => by
      dsimp only [liftC] at hv
      by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hSum : e.eval ρ with
        | inl x =>
            rw [hSum] at hv
            exact gsupp_liftC_sub_suppC I E tbl stbl A₀ l (.cons x ρ) hv
        | inr y =>
            rw [hSum] at hv
            exact gsupp_liftC_sub_suppC I E tbl stbl A₀ r (.cons y ρ) hv
      · have hqf' : qFree tbl e = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve with
        | inl x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact gsupp_liftC_sub_suppC I E tbl stbl A₀ l (.cons x ρ) hv
        | inr y =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact gsupp_liftC_sub_suppC I E tbl stbl A₀ r (.cons y ρ) hv
  | _, _, .sample _ _, _, _, _ | _, _, .query _ _, _, _, _ | _, _, .iter _ _ _, _, _, _
  | _, _, .findM _ _ _, _, _, _ | _, _, .anyM _ _ _, _, _, _ | _, _, .mapM _ _ _, _, _, _
  | _, _, .consumeFirstM _ _ _ _, _, _, _ | _, _, .foldM _ _ _ _, _, _, _ => trivial

end SuppEngine

section LiftSessBridge

/-- `dropSamplePtC` does not change the wire-level semantics (non-`.pt` samplers coincide). -/
theorem wireEval_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) (ρ : Env Γ) :
    wireEval (dropSamplePtC c h) ρ = wireEval c ρ := by
  induction c with
  | ret _ | query _ _ => rfl
  | sample s _ =>
    rcases s with _ | _ | (_ | _ | _ | _)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact nomatch h
  | bind _ _ ihc ihk =>
    simp only [dropSamplePtC, wireEval, ihc _ ρ]
    exact bind_congr fun x => ihk _ (.cons x ρ)
  | ite _ _ _ ihc ihd =>
    simp only [dropSamplePtC, wireEval, ihc _ ρ, ihd _ ρ]
    rfl
  | caseOpt e _ _ ihn ihs =>
    simp only [dropSamplePtC, wireEval]
    cases e.eval ρ with
    | none => exact ihn _ ρ
    | some x => exact ihs _ (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [dropSamplePtC, wireEval]
    cases e.eval ρ with
    | inl x => exact ihl _ (.cons x ρ)
    | inr y => exact ihr _ (.cons y ρ)
  | iter _ _ _ ih =>
    have hb := funext fun a => ih h (.cons a ρ)
    simp only [dropSamplePtC, wireEval, hb]
    rfl
  | findM _ _ _ ih =>
    have hp := funext fun x => ih h (.cons x ρ)
    simp only [dropSamplePtC, wireEval, hp]
    rfl
  | anyM _ _ _ ih =>
    have hp := funext fun x => ih h (.cons x ρ)
    simp only [dropSamplePtC, wireEval, hp]
    rfl
  | mapM _ _ _ ih =>
    have hf := funext fun x => ih h (.cons x ρ)
    simp only [dropSamplePtC, wireEval, hf]
    rfl
  | consumeFirstM _ _ _ _ ih =>
    have hp := funext fun x => ih h (.cons x ρ)
    simp only [dropSamplePtC, wireEval, hp]
    rfl
  | foldM _ _ _ _ ih =>
    have hf := funext fun x => funext fun acc => ih h (.cons x (.cons acc ρ))
    simp only [dropSamplePtC, wireEval, hf]
    rfl

/-- `gsupp` ignores the sampler table. -/
theorem gsupp_withBaseSmp {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι}
    (J : Iface (atomicSig ℓ Pt) T) (A : AnsPred J) {α : Type}
    (oa : OracleComp (unifSpec + Computational.Proofs.WordRAM.Compile.Interface.wireSpec J) α) :
    gsupp (withBaseSmp J) A oa = gsupp J A oa := by
  have hg : Computational.Proofs.WordRAM.Compile.Interface.ansGuard (withBaseSmp J) A =
      Computational.Proofs.WordRAM.Compile.Interface.ansGuard J A := by
    funext q
    rcases q with u | ⟨g, x⟩
    · rfl
    · rfl
  unfold gsupp
  rw [hg]
  rfl

/-- Public restatement of `Fig8Compile.sessReSampFn_support_sub`. -/
theorem sessReSampFn_support_sub' {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {w : ℕ} (hw0 : 0 < w)
    (s : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.Samp)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.sDom s).denote) :
    support (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0 s x) ⊆
      support ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.samp s x) := by
  rcases s with _ | _ | (_ | _ | _)
  · exact fun _ hv => hv
  · exact fun _ hv => hv
  · intro v _; simp [sessBaseIface, withBaseSmp, ReductionDsl.atomicBaseSamplers,
      ReductionDsl.unifSamplers, ReductionDsl.AtomicBaseUnif.sort]; exact Set.mem_univ _
  · intro v _; simp [sessBaseIface, withBaseSmp, ReductionDsl.atomicBaseSamplers,
      ReductionDsl.unifSamplers, ReductionDsl.AtomicBaseUnif.sort]; exact Set.mem_univ _
  · intro v _; simp [sessBaseIface, withBaseSmp, ReductionDsl.atomicBaseSamplers,
      ReductionDsl.unifSamplers, ReductionDsl.AtomicBaseUnif.sort]; exact Set.mem_univ _

/-- **Bridge**: the guarded support of `liftSessReC … c` lies in `SuppC sessTblL c`. -/
theorem gsupp_liftSessReC_sub_suppC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ)) :
    SuppC (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c ρ v := by
  have h1 := gsupp_reSampC_subset (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (fun s x => sessReSampFn_support_sub' hw0 s x) A _ ρ hv
  erw [wireEval_dropSamplePtC] at h1
  exact gsupp_liftC_sub_suppC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) A c ρ
    (Eq.mp (congrArg (v ∈ ·) (gsupp_withBaseSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) A _)) h1)

end LiftSessBridge

end Computational.Proofs.WordRAM.Session.OuterDFSimSuppC
