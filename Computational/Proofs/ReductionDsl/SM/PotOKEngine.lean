/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import
public import Computational.Proofs.GameHop.ReductionDsl.SupportWP -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Potential
import Computational.Proofs.ReductionDsl.Notation

/-!
# Shared Potential-Method Lemmas for `SM.Engine` Costed Reductions

Unifies the invariant-carrying potential predicate (`PotOKInv`), `SM.Engine` expression
state-preservation lemmas, `simulateQ (handlerImpl ...)` induction, and generic engine
dispatchers (`vSendStep1C`..`implEC`) across CKA, PRF-PRNG, single-session FS-AEAD, and
multi-session FS-AEAD potential proofs.
-/

namespace Computational.Proofs.ReductionDsl.SM.PotOKEngine

public section

set_option autoImplicit false

open OracleSpec OracleComp
open _root_.ReductionDsl
  (Sig Ty Ops Iface Env Expr Comp GameCodec CostedReduction handlerImpl isGameQuery)
open _root_.Computational.Proofs.GameHop.ReductionDsl.SupportWP
  (PotOK)
open _root_.CryptoGames.CKA (CKAOp ckaSig ckaSMQ ckaHdrTy ckaHdrCtTy)
open _root_.CryptoGames.SM
  (posTy sendsInE otherE pGet pSet orE isSomeE letE_eval pair_eval ite_eval some_eval orE_eval)
open _root_.CryptoGames.SM.Engine
  (HooksC ConfigEC Policy cRecTy cGsTy esTy
   esG esH esAbort esMk esSetG esSetH esSetAbort
   cGsSt cGsEpoch cGsWin cGsB cGsMk cGsSetStP cGsSetWin cRecPos
   cLeakE cEpMgmtE cDeleteE cAcceptE cRecordE cAfterCorrE
   vpTcur vpTcurNat vpΓ vpRoot
   vSendStep1C vSendC vRecvStep1C vRecvC commitEC
   transmitEC challEC deliverEC injectEC corrEC implEC
   eval_bind eval_bind_ret eval_ret)

/-! ### 1. Generic `IsQueryBoundP` and `PotOKInv` Combinators -/

theorem isQueryBoundP_min {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} {α : Type}
    {P : ι' → Prop} [DecidablePred P] {oa : OracleComp spec' α} {a b : ℕ}
    (ha : oa.IsQueryBoundP P a) (hb : oa.IsQueryBoundP P b) :
    oa.IsQueryBoundP P (min a b) := by
  rcases Nat.le_total a b with h | h
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right h]

theorem fwdU_inl_zero {ι : Type} {G : OracleSpec.{0, 0} ι}
    {P : (unifSpec + G).Domain → Prop} [DecidablePred P]
    (hP : ∀ n, ¬ P (.inl n)) (n : ℕ) :
    (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) :
      OracleComp (unifSpec + G) (Fin (n + 1))).IsQueryBoundP P 0 := by
  rw [← bind_pure (liftM _), isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (hP n), fun _ => by simp⟩

theorem ite_fst_eq {α β : Type} {c : Prop} [Decidable c]
    {g1 g2 : α × β} {x : α} (h1 : g1.1 = x) (h2 : g2.1 = x) :
    (if c then g1 else g2).1 = x := by
  by_cases hc : c <;> simp [hc, h1, h2]

/-- Invariant-carrying potential predicate for `IsQueryBoundP`. -/
structure PotOKInv {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {α : Type}
    (P : ι' → Prop) [DecidablePred P] (Inv : α → Prop) (B : α → ℕ)
    (oa : OracleComp T' α) (n : ℕ) : Prop where
  run : ∀ {β : Type} (k : α → OracleComp T' β),
    (∀ a, Inv a → (k a).IsQueryBoundP P (B a)) → (oa >>= k).IsQueryBoundP P n

theorem PotOKInv.ofPotOK {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {α : Type}
    {P : ι' → Prop} [DecidablePred P] {B : α → ℕ} {oa : OracleComp T' α} {n : ℕ}
    (h : PotOK P B oa n) : PotOKInv P (fun _ => True) B oa n :=
  ⟨fun k hk => h k (fun a => hk a trivial)⟩

theorem PotOKInv.toPotOK {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {α : Type}
    {P : ι' → Prop} [DecidablePred P] {B : α → ℕ} {oa : OracleComp T' α} {n : ℕ}
    (h : PotOKInv P (fun _ => True) B oa n) : PotOK P B oa n :=
  fun k hk => h.run k (fun a _ => hk a)

theorem PotOKInv.mono {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {α : Type}
    {P : ι' → Prop} [DecidablePred P] {Inv : α → Prop} {B : α → ℕ}
    {oa : OracleComp T' α} {n m : ℕ} (h : PotOKInv P Inv B oa n) (hnm : n ≤ m) :
    PotOKInv P Inv B oa m :=
  ⟨fun k hk => (h.run k hk).mono hnm⟩

theorem PotOKInv.imp {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {α : Type}
    {P : ι' → Prop} [DecidablePred P] {Inv₁ Inv₂ : α → Prop} {B₁ B₂ : α → ℕ}
    {oa : OracleComp T' α} {n : ℕ} (h : PotOKInv P Inv₁ B₁ oa n)
    (hInv : ∀ a, Inv₁ a → Inv₂ a) (hB : ∀ a, Inv₁ a → B₂ a ≤ B₁ a) :
    PotOKInv P Inv₂ B₂ oa n :=
  ⟨fun k hk => h.run k (fun a ha => (hk a (hInv a ha)).mono (hB a ha))⟩

theorem PotOKInv.bindPot {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {α γ : Type}
    {P : ι' → Prop} [DecidablePred P] {Inv₁ : α → Prop} {B₁ : α → ℕ}
    {Inv₂ : γ → Prop} {B₂ : γ → ℕ} {oa : OracleComp T' α} {f : α → OracleComp T' γ} {n : ℕ}
    (h1 : PotOKInv P Inv₁ B₁ oa n)
    (h2 : ∀ a, Inv₁ a → PotOKInv P Inv₂ B₂ (f a) (B₁ a)) :
    PotOKInv P Inv₂ B₂ (oa >>= f) n :=
  ⟨fun k hk => by rw [bind_assoc]; exact h1.run _ (fun a ha => (h2 a ha).run k hk)⟩

theorem PotOKInv.bind' {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {α γ : Type}
    {P : ι' → Prop} [DecidablePred P] {Inv : γ → Prop} {B : γ → ℕ}
    {oa : OracleComp T' α} {f : α → OracleComp T' γ} {m n r : ℕ}
    (hoa : oa.IsQueryBoundP P m) (hf : ∀ a, PotOKInv P Inv B (f a) r) (hmn : m + r ≤ n) :
    PotOKInv P Inv B (oa >>= f) n :=
  ⟨fun k hk => by
    rw [bind_assoc]
    exact (isQueryBoundP_bind hoa (fun a _ => (hf a).run k hk)).mono hmn⟩

theorem potInv_ret {S' : Sig} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    {O' : Ops S'} {I' : Iface S' T'} {P : ι' → Prop} [DecidablePred P]
    {Γ' : List (Ty S')} {τ : Ty S'} {Inv : τ.denote → Prop} {B : τ.denote → ℕ}
    {e : Expr O' Γ' τ} {ρ : Env Γ'} {n : ℕ}
    (hInv : Inv (e.eval ρ)) (hB : B (e.eval ρ) ≤ n) :
    PotOKInv P Inv B ((Comp.ret (I := I') e).eval ρ) n :=
  ⟨fun k hk => by rw [Comp.eval, pure_bind]; exact (hk _ hInv).mono hB⟩

theorem potInv_ite {S' : Sig} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    {O' : Ops S'} {I' : Iface S' T'} {P : ι' → Prop} [DecidablePred P]
    {Γ' : List (Ty S')} {τ : Ty S'} {Inv : τ.denote → Prop} {B : τ.denote → ℕ}
    {cond : Expr O' Γ' .bool} {t f : Comp O' I' Γ' τ} {ρ : Env Γ'} {n : ℕ}
    (ht : cond.eval ρ = true → PotOKInv P Inv B (t.eval ρ) n)
    (hf : cond.eval ρ = false → PotOKInv P Inv B (f.eval ρ) n) :
    PotOKInv P Inv B ((Comp.ite cond t f).eval ρ) n := by
  simp only [Comp.eval]
  cases hc : (cond.eval ρ : Bool)
  · simpa using hf hc
  · simpa using ht hc

theorem potInv_caseOpt {S' : Sig} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    {O' : Ops S'} {I' : Iface S' T'} {P : ι' → Prop} [DecidablePred P]
    {Γ' : List (Ty S')} {α τ : Ty S'} {Inv : τ.denote → Prop} {B : τ.denote → ℕ}
    {scrut : Expr O' Γ' (.opt α)} {onNone : Comp O' I' Γ' τ}
    {onSome : Comp O' I' (α :: Γ') τ} {ρ : Env Γ'} {n : ℕ}
    (hNone : scrut.eval ρ = none → PotOKInv P Inv B (onNone.eval ρ) n)
    (hSome : ∀ v, scrut.eval ρ = some v → PotOKInv P Inv B (onSome.eval (.cons v ρ)) n) :
    PotOKInv P Inv B ((Comp.caseOpt scrut onNone onSome).eval ρ) n := by
  simp only [Comp.eval]
  cases hs : scrut.eval ρ with
  | none => exact hNone hs
  | some v => exact hSome v hs

theorem potInv_caseSum {S' : Sig} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    {O' : Ops S'} {I' : Iface S' T'} {P : ι' → Prop} [DecidablePred P]
    {Γ' : List (Ty S')} {α β τ : Ty S'} {Inv : τ.denote → Prop} {B : τ.denote → ℕ}
    {scrut : Expr O' Γ' (.sum α β)} {onInl : Comp O' I' (α :: Γ') τ}
    {onInr : Comp O' I' (β :: Γ') τ} {ρ : Env Γ'} {n : ℕ}
    (hInl : ∀ v, scrut.eval ρ = .inl v → PotOKInv P Inv B (onInl.eval (.cons v ρ)) n)
    (hInr : ∀ v, scrut.eval ρ = .inr v → PotOKInv P Inv B (onInr.eval (.cons v ρ)) n) :
    PotOKInv P Inv B ((Comp.caseSum scrut onInl onInr).eval ρ) n := by
  simp only [Comp.eval]
  cases hs : scrut.eval ρ with
  | inl v => exact hInl v hs
  | inr v => exact hInr v hs

theorem potInv_comp_const {S' : Sig} {ι' : Type} {T' : OracleSpec.{0, 0} ι'}
    {O' : Ops S'} {I' : Iface S' T'} {P : ι' → Prop} [DecidablePred P]
    (hU : ∀ n, (I'.fwdU n).IsQueryBoundP P 0)
    {Γ' : List (Ty S')} {τ : Ty S'} (c : Comp O' I' Γ' τ) (ρ : Env Γ')
    {B : τ.denote → ℕ} (r n : ℕ) (hB : ∀ a, B a ≤ r)
    (hq : c.queries (fun _ => 1) (fun _ => 0) + r ≤ n) :
    PotOKInv P (fun _ => True) B (c.eval ρ) n :=
  ⟨fun _ hk =>
    (isQueryBoundP_bind
      (Comp.queryBound_eval P (fun _ => 1) (fun _ => 0) (fun _ _ _ => Nat.le_refl 1) hU c ρ)
      (fun a _ => (hk a trivial).mono (hB a))).mono hq⟩

theorem potInv_simulateQ_handlerImpl_step1
    {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {I' : Iface S' T'}
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec S' G} {σ : Ty S'} {α : Type}
    {P : ι' → Prop} [DecidablePred P] (Inv : σ.denote → Prop) (B : σ.denote → ℕ)
    (hU : ∀ n, (I'.fwdU n).IsQueryBoundP P 0) (h : Comp O' I' [σ, C.Q] (.prod C.R σ))
    (hStep : ∀ (m : ℕ) q s, Inv s →
      PotOKInv P (fun x : C.R.denote × σ.denote => Inv x.2)
        (fun x : C.R.denote × σ.denote => m + B x.2)
        (h.eval (.cons s (.cons q .nil))) (1 + m + B s))
    {mx : OracleComp (unifSpec + G) α} {qAdv : ℕ}
    (hq : mx.IsQueryBoundP (isGameQuery (G := G)) qAdv) (st : σ.denote) (hst : Inv st) :
    PotOKInv P (fun x : α × σ.denote => Inv x.2) (fun _ : α × σ.denote => 0)
      ((simulateQ (handlerImpl (C := C) h) mx).run st) (qAdv + B st) := by
  induction mx using OracleComp.inductionOn generalizing qAdv st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact ⟨fun k hk => by simpa using (hk (a, st) hst).mono (Nat.zero_le (qAdv + B st))⟩
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_query_bind, StateT.run_bind]
    rcases q with uq | gq
    · change PotOKInv P _ _
        ((do let u ← I'.fwdU uq; return (u, st)) >>=
          fun x => (simulateQ (handlerImpl (C := C) h) (k x.1)).run x.2) (qAdv + B st)
      rw [bind_assoc]
      refine PotOKInv.bind' (m := 0) (r := qAdv + B st) (hU uq) (fun u => ?_) (by omega)
      rw [pure_bind]; exact ih u (by simpa [isGameQuery] using hq.2 u) st hst
    · have hpos : 0 < qAdv := hq.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qAdv = m + 1 := ⟨qAdv - 1, by omega⟩
      have hq' : ∀ u, (k u).IsQueryBoundP (isGameQuery (G := G)) m := by
        intro u; simpa [isGameQuery] using hq.2 u
      change PotOKInv P _ _
        ((do let p ← h.eval (.cons st (.cons (C.qenc gq) .nil)); return (C.rdec gq p.1, p.2)) >>=
          fun x => (simulateQ (handlerImpl (C := C) h) (k x.1)).run x.2) (m + 1 + B st)
      rw [bind_assoc]
      have hSt := hStep m (C.qenc gq) st hst
      rw [show m + 1 + B st = 1 + m + B st by omega]
      refine PotOKInv.bindPot hSt (fun p hp => ?_)
      rw [pure_bind]; exact ih (C.rdec gq p.1) (hq' _) p.2 hp

theorem costedReduction_potOKInv_isQueryBoundP
    {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {I' : Iface S' T'}
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C : GameCodec S' G}
    {P : ι' → Prop} [DecidablePred P]
    (hU : ∀ n, (I'.fwdU n).IsQueryBoundP P 0)
    (R : CostedReduction O' I' G C .unit .unit .bool .bool)
    (Inv : R.σ.denote → Prop) (pot : R.σ.denote → ℕ) (q cInit : ℕ)
    (A : OracleComp (unifSpec + G) Bool)
    (hA' : A.IsQueryBoundP (isGameQuery (G := G)) q)
    (hInit : PotOKInv P (fun as : (Ty.prod .unit R.σ : Ty S').denote => Inv as.2)
      (fun as : (Ty.prod .unit R.σ : Ty S').denote => q + pot as.2)
      (R.init.eval (Env.cons (t := .unit) () .nil)) (q + cInit))
    (hStep : ∀ (m : ℕ) qv sv, Inv sv →
      PotOKInv P (fun x => Inv x.2) (fun x => m + pot x.2)
        (R.handle.eval (.cons sv (.cons qv .nil))) (1 + m + pot sv))
    (hFin : R.finish.queries (fun _ => 1) (fun _ => 0) = 0) :
    (R.eval (fun _ => A) ()).IsQueryBoundP P (q + cInit) := by
  unfold CostedReduction.eval CostedReduction.impl
  refine hInit.run _ ?_
  rintro ⟨_, s0⟩ hs0
  have hSim := potInv_simulateQ_handlerImpl_step1 Inv pot hU R.handle hStep hA' s0 hs0
  refine hSim.run _ ?_
  rintro ⟨bOut, sOut⟩ _
  have hF := Comp.queryBound_eval P (fun _ => 1) (fun _ => 0)
    (fun _ _ _ => Nat.le_refl 1) hU R.finish (.cons sOut (.cons bOut .nil))
  exact hF.mono (by simp [hFin])

/-! ### 2. `SM.Engine` Expression State-Preservation Lemmas -/

section EngineExprState

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}

local notation "S_cka" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E

theorem pGet_eval_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (st : Expr O' Γ' (.prod vpT vpT)) (p : Expr O' Γ' .bool) (ρ : Env Γ') :
    (pGet st p).eval ρ = if p.eval ρ then (st.eval ρ).2 else (st.eval ρ).1 := by
  cases hp : (p.eval ρ : Bool) <;> simp [pGet, Expr.eval, Expr.v0, hp]

theorem pSet_eval_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (st : Expr O' Γ' (.prod vpT vpT)) (p : Expr O' Γ' .bool) (v : Expr O' Γ' vpT) (ρ : Env Γ') :
    (pSet st p v).eval ρ =
      if p.eval ρ then ((st.eval ρ).1, v.eval ρ) else (v.eval ρ, (st.eval ρ).2) := by
  cases hp : (p.eval ρ : Bool) <;> simp [pSet, Expr.eval, Expr.v0, hp]

theorem cLeakE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (s : Expr O' Γ' (cGsTy vpT)) (l : Expr O' Γ' .nat) (ρ : Env Γ') :
    ((cLeakE s l).eval ρ).1 = (s.eval ρ).1 := by
  simp [cLeakE, cGsMk, cGsSt, Expr.eval, Expr.v0]

theorem cEpMgmtE_some_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (Δ qep : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (p bad : Expr O' Γ' .bool) (ρ : Env Γ')
    {s₁ : (cGsTy vpT).denote} (h : (cEpMgmtE Δ qep s p bad).eval ρ = some s₁) :
    s₁.1 = (s.eval ρ).1 := by
  simp only [cEpMgmtE, letE_eval, pair_eval, ite_eval] at h
  set v0 : (Ty.prod (cGsTy vpT) (.prod .bool .bool)).denote := (s.eval ρ, p.eval ρ, bad.eval ρ)
  change (if (sendsInE _ _).eval (Env.cons (t := .prod (cGsTy vpT) (.prod .bool .bool)) v0 ρ)
    then _ else _) = some s₁ at h
  split_ifs at h
  · cases h
  · simp only [some_eval, Option.some.injEq] at h; subst h
    simp only [cGsMk, cGsSt, Expr.eval, Expr.v0, Env.get_cons_zero]; exact cLeakE_st _ _ _
  · simp only [some_eval, Option.some.injEq] at h; subst h; rfl
  · cases h
  · simp only [some_eval, Option.some.injEq] at h; subst h; rfl

theorem cDeleteE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (L : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (pos : Expr O' Γ' posTy) (ρ : Env Γ') :
    ((cDeleteE L s pos).eval ρ).1 = (s.eval ρ).1 := by
  simp [cDeleteE, cGsMk, cGsSt, Expr.eval, Expr.v0]

theorem cAcceptE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (L : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool)
    (st' : Expr O' Γ' vpT) (pos : Expr O' Γ' posTy) (ρ : Env Γ') :
    ((cAcceptE L s p st' pos).eval ρ).1 =
      if p.eval ρ then ((s.eval ρ).1.1, st'.eval ρ) else (st'.eval ρ, (s.eval ρ).1.2) := by
  cases hp : (p.eval ρ : Bool) <;>
    simp [cAcceptE, cGsMk, cGsSt, pSet_eval_st, cDeleteE_st, Expr.eval, Expr.v0, hp]

theorem cGsSetStP_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) (st' : Expr O' Γ' vpT) (ρ : Env Γ') :
    ((cGsSetStP s p st').eval ρ).1 =
      if p.eval ρ then ((s.eval ρ).1.1, st'.eval ρ) else (st'.eval ρ, (s.eval ρ).1.2) := by
  cases hp : (p.eval ρ : Bool) <;>
    simp [cGsSetStP, cGsMk, cGsSt, pSet_eval_st, Expr.eval, Expr.v0, hp]

theorem cGsSetWin_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (s : Expr O' Γ' (cGsTy vpT)) (w : Expr O' Γ' .bool) (ρ : Env Γ') :
    ((cGsSetWin s w).eval ρ).1 = (s.eval ρ).1 := by
  simp [cGsSetWin, cGsMk, cGsSt, Expr.eval, Expr.v0]

theorem cRecordE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (L Δ : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool)
    (st' : Expr O' Γ' vpT) (r : Expr O' Γ' cRecTy) (isChall : Expr O' Γ' .bool) (ρ : Env Γ') :
    ((cRecordE L Δ s p st' r isChall).eval ρ).1 =
      if p.eval ρ then ((s.eval ρ).1.1, st'.eval ρ) else (st'.eval ρ, (s.eval ρ).1.2) := by
  cases hp : (p.eval ρ : Bool) <;>
    simp [cRecordE, cGsMk, cGsSt, pSet_eval_st, Expr.eval, Expr.v0, hp]

theorem cAfterCorrE_st {O' : Ops S_cka} {vpT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (L : ℕ) (s : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) (ρ : Env Γ') :
    ((cAfterCorrE L s p).eval ρ).1 = (s.eval ρ).1 := by
  simp [cAfterCorrE, cGsMk, cGsSt, cLeakE_st, Expr.eval, Expr.v0]

end EngineExprState

/-! ### 3. Hook-Potential `SM.Engine` Lifting (FS-AEAD Single-Session & Multi-Session) -/

section EngineHPot

variable
  {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → M → SS × E}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S_cka" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E

@[expose] def esHPot {vpT hsT : Ty S_cka} (hPot : hsT.denote → ℕ)
    (es : (esTy vpT hsT).denote) : ℕ :=
  hPot es.2.1

@[expose] def esPairInv {vpT hsT : Ty S_cka} (vpInv : vpT.denote → Prop)
    (es : (esTy vpT hsT).denote) : Prop :=
  vpInv es.1.1.1 ∧ vpInv es.1.1.2

private theorem vpInv_pGet {vpT : Ty S_cka} {vpInv : vpT.denote → Prop}
    (stAB : vpT.denote × vpT.denote) (p : Bool) (hAB : vpInv stAB.1 ∧ vpInv stAB.2) :
    vpInv (if p then stAB.2 else stAB.1) := by
  cases p <;> simp [hAB.1, hAB.2]

private theorem vpInv_pSet {vpT : Ty S_cka} {vpInv : vpT.denote → Prop}
    (stAB : vpT.denote × vpT.denote) (p : Bool) (vp' : vpT.denote)
    (hAB : vpInv stAB.1 ∧ vpInv stAB.2) (hvp' : vpInv vp') :
    let st' := if p then (stAB.1, vp') else (vp', stAB.2)
    vpInv st'.1 ∧ vpInv st'.2 := by
  cases p <;> simp [hAB.1, hAB.2, hvp']

private theorem esPairInv_ite_win {vpT hsT : Ty S_cka} {vpInv : vpT.denote → Prop}
    {c : Prop} [Decidable c] {g1 g2 : (cGsTy vpT).denote} {h : hsT.denote} {ab : Bool}
    {x : vpT.denote × vpT.denote} (h1 : g1.1 = x) (h2 : g2.1 = x) (hx : vpInv x.1 ∧ vpInv x.2) :
    esPairInv vpInv ((if c then g1 else g2), h, ab) := by
  unfold esPairInv; dsimp only; rw [ite_fst_eq h1 h2]; exact hx

/-- Step-level hook-potential interface for `SM.Engine` (`vSendC`, `vRecvC`, `commit`, `reveal`). -/
structure EngineHPotSpec {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    (P : (unifSpec + TSpec).Domain → Prop) [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (H : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (vpInv : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → Prop)
    (hPot : hsT.denote → ℕ) : Prop where
  vSendC_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (mE : Expr OO_cka Γ' (.base .msg))
    (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ),
    vpInv (sE.eval ρ) →
    PotOKInv P (fun res => ∀ stCt, res.1 = some stCt → vpInv stCt.1)
      (fun res => m + hPot res.2)
      ((vSendC H hE ctxE pE sE mE pairE rE).eval ρ) (1 + m + hPot (hE.eval ρ))
  vRecvC_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (cE : Expr OO_cka Γ' hdrCtTy) (recE : Expr OO_cka Γ' (.opt cRecTy)) (ρ : Env Γ') (m : ℕ),
    vpInv (sE.eval ρ) →
    PotOKInv P (fun res => ∀ tup, res.1 = some (some tup) → vpInv tup.1)
      (fun res => m + hPot res.2)
      ((vRecvC H hE ctxE pE sE cE recE).eval ρ) (1 + m + hPot (hE.eval ρ))
  commit_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (oldE newE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (ρ : Env Γ') (m : ℕ),
    vpInv (newE.eval ρ) →
    PotOKInv P (fun res => ∀ new', res.1 = some new' → vpInv new')
      (fun res => m + hPot res.2)
      ((H.commit hE ctxE pE oldE newE).eval ρ) (m + hPot (hE.eval ρ))
  reveal_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (vpE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (ρ : Env Γ') (m : ℕ),
    vpInv (vpE.eval ρ) →
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.reveal hE ctxE pE vpE).eval ρ) (1 + m + hPot (hE.eval ρ))

/-- Invariant-free 6-hook potential specification (multi-session FS-AEAD reductions). -/
structure HooksTrivHPotSpec {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    (P : (unifSpec + TSpec).Domain → Prop) [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (H : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (hPot : hsT.denote → ℕ) : Prop where
  startSend : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' γvT) (σE : Expr OO_cka Γ' svT)
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.startSend hE ctxE pE tE γE σE rE).eval ρ) (m + hPot (hE.eval ρ))
  startRecv : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat)
    (γE : Expr OO_cka Γ' γvT) (σE : Expr OO_cka Γ' svT)
    (tnE : Expr OO_cka Γ' (.base .t)) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.startRecv hE ctxE pE tE γE σE tnE).eval ρ) (m + hPot (hE.eval ρ))
  fsSend : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat) (ssvE : Expr OO_cka Γ' ssvT)
    (hdrE : Expr OO_cka Γ' hdrTy) (mE : Expr OO_cka Γ' (.base .msg))
    (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.fsSend hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) (1 + m + hPot (hE.eval ρ))
  fsRecv : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool) (tE : Expr OO_cka Γ' .nat) (rsvE : Expr OO_cka Γ' rsvT)
    (hdrE : Expr OO_cka Γ' hdrTy) (eE : Expr OO_cka Γ' (.base .ct))
    (recE : Expr OO_cka Γ' (.opt cRecTy)) (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.fsRecv hE ctxE pE tE rsvE hdrE eE recE).eval ρ) (1 + m + hPot (hE.eval ρ))
  commit : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (oldE newE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.commit hE ctxE pE oldE newE).eval ρ) (m + hPot (hE.eval ρ))
  reveal : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (vpE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (ρ : Env Γ') (m : ℕ),
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((H.reveal hE ctxE pE vpE).eval ρ) (1 + m + hPot (hE.eval ρ))

theorem vSendStep1C_triv_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT} {hPot : hsT.denote → ℕ}
    (hH : HooksTrivHPotSpec P H hPot) {Γ' : List (Ty S_cka)}
    (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((vSendStep1C H hE ctxE pE sE rE).eval ρ) (m + hPot (hE.eval ρ)) := by
  unfold vSendStep1C; rw [eval_bind_ret]
  refine potInv_ite (fun _ => ?_) (fun _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
  rw [eval_bind]
  have hSS := hH.startSend (.fst (Expr.v0 (O := OO_cka))) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
    (vpΓ (.fst (.snd (.snd (.snd .v0))))) (vpRoot (.fst (.snd (.snd (.snd .v0)))))
    (.snd (.snd (.snd (.snd .v0))))
    (.cons (hE.eval ρ, ctxE.eval ρ, pE.eval ρ, sE.eval ρ, rE.eval ρ) ρ) m
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSS
  refine PotOKInv.bindPot hSS (fun _ _ => ?_)
  exact potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
    (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v1]))

theorem vSendC_triv_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT} {hPot : hsT.denote → ℕ}
    (hH : HooksTrivHPotSpec P H hPot) {Γ' : List (Ty S_cka)}
    (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (mE : Expr OO_cka Γ' (.base .msg))
    (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((vSendC H hE ctxE pE sE mE pairE rE).eval ρ) (1 + m + hPot (hE.eval ρ)) := by
  unfold vSendC; rw [eval_bind_ret, eval_bind]
  have h1 := vSendStep1C_triv_potOKInv hH (.fst (Expr.v0 (O := OO_cka)))
    (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
    (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
    (.cons (hE.eval ρ, ctxE.eval ρ, pE.eval ρ, sE.eval ρ, mE.eval ρ, pairE.eval ρ, rE.eval ρ) ρ) (1 + m)
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at h1
  refine PotOKInv.bindPot h1 (fun step1Out _ => ?_)
  refine potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
    (fun s1 _ => potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
      (fun v _ => ?_))
  rw [eval_bind]
  have hFS := hH.fsSend (.snd (Expr.v2 (O := OO_cka))) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
    (vpTcurNat .v1) .v0 (.pair (vpTcurNat .v1) (vpTcur .v1))
    (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
    (.cons v (.cons s1 (.cons step1Out
      (.cons (hE.eval ρ, ctxE.eval ρ, pE.eval ρ, sE.eval ρ, mE.eval ρ, pairE.eval ρ, rE.eval ρ) ρ)))) m
  simp only [Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hFS
  refine PotOKInv.bindPot hFS (fun _ _ => ?_)
  exact potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
    (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v1]))

theorem vRecvStep1C_triv_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT} {hPot : hsT.denote → ℕ}
    (hH : HooksTrivHPotSpec P H hPot) {Γ' : List (Ty S_cka)}
    (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (cE : Expr OO_cka Γ' hdrCtTy) (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((vRecvStep1C H hE ctxE pE sE cE).eval ρ) (m + hPot (hE.eval ρ)) := by
  unfold vRecvStep1C; rw [eval_bind_ret]
  refine potInv_ite (fun _ => ?_) (fun _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
  refine potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
    (fun Tn _ => ?_)
  rw [eval_bind]
  have hSR := hH.startRecv (.fst (Expr.v1 (O := OO_cka))) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))
    (.fst (.fst (.snd (.snd (.snd (.snd .v1))))))
    (vpΓ (.fst (.snd (.snd (.snd .v1))))) (vpRoot (.fst (.snd (.snd (.snd .v1))))) .v0
    (.cons Tn (.cons (hE.eval ρ, ctxE.eval ρ, pE.eval ρ, sE.eval ρ, cE.eval ρ) ρ)) m
  simp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hSR
  refine PotOKInv.bindPot hSR (fun _ _ => ?_)
  exact potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
    (fun _ _ => potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp [Expr.eval, Expr.v1]))
      (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v2])))

theorem vRecvC_triv_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT} {hPot : hsT.denote → ℕ}
    (hH : HooksTrivHPotSpec P H hPot) {Γ' : List (Ty S_cka)}
    (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (cE : Expr OO_cka Γ' hdrCtTy) (recE : Expr OO_cka Γ' (.opt cRecTy)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun res => m + hPot res.2)
      ((vRecvC H hE ctxE pE sE cE recE).eval ρ) (1 + m + hPot (hE.eval ρ)) := by
  unfold vRecvC; rw [eval_bind_ret]
  refine potInv_ite
    (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
    (fun _ => ?_)
  rw [eval_bind]
  have hStep1 := vRecvStep1C_triv_potOKInv hH (.fst (Expr.v0 (O := OO_cka)))
    (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
    (.fst (.snd (.snd (.snd (.snd .v0)))))
    (.cons (hE.eval ρ, ctxE.eval ρ, pE.eval ρ, sE.eval ρ, cE.eval ρ, recE.eval ρ) ρ) (1 + m)
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hStep1
  refine PotOKInv.bindPot hStep1 (fun step1Out _ => ?_)
  refine potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
    (fun step1In _ => potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
      (fun s1 _ => potInv_caseOpt
        (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v2, Env.get_cons_succ, Env.get_cons_zero]; omega))
        (fun v _ => ?_)))
  rw [eval_bind]
  have hFR := hH.fsRecv (.snd (Expr.v3 (O := OO_cka))) (.fst (.snd .v4)) (.fst (.snd (.snd .v4)))
    (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))) .v0
    (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))) (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
    (.snd (.snd (.snd (.snd (.snd .v4)))))
    (.cons v (.cons s1 (.cons step1In (.cons step1Out
      (.cons (hE.eval ρ, ctxE.eval ρ, pE.eval ρ, sE.eval ρ, cE.eval ρ, recE.eval ρ) ρ))))) m
  simp only [Expr.eval, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] at hFR
  refine PotOKInv.bindPot hFR (fun _ _ => ?_)
  exact potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
    (fun _ _ => potInv_caseOpt
      (fun _ => potInv_ret trivial (by simp [Expr.eval, Expr.v1]))
      (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v2])))

theorem HooksTrivHPotSpec.toEngine {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT} {hPot : hsT.denote → ℕ}
    (hH : HooksTrivHPotSpec P H hPot) :
    EngineHPotSpec P H (fun _ => True) hPot where
  vSendC_pot hE ctxE pE sE mE pairE rE ρ m _ :=
    (vSendC_triv_potOKInv hH hE ctxE pE sE mE pairE rE ρ m).imp (fun _ _ _ _ => trivial) (fun _ _ => le_rfl)
  vRecvC_pot hE ctxE pE sE cE recE ρ m _ :=
    (vRecvC_triv_potOKInv hH hE ctxE pE sE cE recE ρ m).imp (fun _ _ _ _ => trivial) (fun _ _ => le_rfl)
  commit_pot hE ctxE pE oldE newE ρ m _ :=
    (hH.commit hE ctxE pE oldE newE ρ m).imp (fun _ _ _ _ => trivial) (fun _ _ => le_rfl)
  reveal_pot hE ctxE pE vpE ρ m _ := hH.reveal hE ctxE pE vpE ρ m

theorem commitEC_hPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpInv : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → Prop}
    {hPot : hsT.denote → ℕ}
    (hH : EngineHPotSpec P H vpInv hPot) (L : ℕ) {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (sE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (oldE newE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (posE : Expr OO_cka Γ' posTy) (ρ : Env Γ') (m : ℕ)
    (hEs : esPairInv vpInv (esE.eval ρ))
    (hS : vpInv (sE.eval ρ).1.1 ∧ vpInv (sE.eval ρ).1.2)
    (hNew : vpInv (newE.eval ρ)) :
    PotOKInv P
      (fun res => esPairInv vpInv res.2 ∧
        ∀ s_acc, res.1 = some s_acc → vpInv s_acc.1.1 ∧ vpInv s_acc.1.2)
      (fun res => m + esHPot hPot res.2)
      ((commitEC H L esE sE pE oldE newE posE).eval ρ)
      (m + esHPot hPot (esE.eval ρ)) := by
  unfold commitEC; rw [eval_bind_ret, eval_bind]
  have hFC := hH.commit_pot (esH (.fst (Expr.v0 (O := OO_cka)))) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
    (.cons ((esE.pair ((cAcceptE L sE pE newE posE).pair (pE.pair (oldE.pair newE)))).eval ρ) ρ) m
    (by simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hNew)
  have hEq : m + hPot ((esH (.fst (Expr.v0 (O := OO_cka)))).eval
      (.cons ((esE.pair ((cAcceptE L sE pE newE posE).pair (pE.pair (oldE.pair newE)))).eval ρ) ρ)) =
      m + esHPot hPot (esE.eval ρ) := rfl
  rw [hEq] at hFC
  refine PotOKInv.bindPot hFC (fun cOut hcInv => ?_)
  refine potInv_caseOpt
    (fun _ => potInv_ret ⟨by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v1] using hEs,
        fun _ h => by simp [Expr.eval] at h⟩
      (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
    (fun new' hSome => potInv_ret ?_ (by simp [esHPot, esMk, Expr.eval, Expr.v1]))
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
  have hNew' := hcInv new' hSome
  refine ⟨by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v2] using hEs, fun s_acc hs => ?_⟩
  injection hs with hs; subst hs
  simp only [cGsSetStP_st, cAcceptE_st, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ]
  cases (pE.eval ρ : Bool) <;> simp [hS.1, hS.2, hNew']

theorem transmitEC_hPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpInv : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → Prop}
    {hPot : hsT.denote → ℕ}
    (hH : EngineHPotSpec P H vpInv hPot) (L Δ qep : ℕ) (π : Policy) {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + esHPot hPot x.2)
      ((transmitEC H L Δ qep π esE argE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) := by
  unfold transmitEC; rw [eval_bind_ret]
  refine potInv_ite
    (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
    (fun _ => potInv_caseOpt
      (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
      (fun s1 hs1 => ?_))
  refine potInv_ite
    (fun _ => potInv_ret
      (by simpa [esPairInv, esSetAbort, esMk, esG, Expr.eval, Expr.v0, Expr.v1] using hInv)
      (by simp only [esHPot, esSetAbort, esMk, esH, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; omega))
    (fun _ => ?_)
  rw [eval_bind]
  have hs1_st : s1.1 = (esE.eval ρ).1.1 := by
    have hs1' := cEpMgmtE_some_st Δ qep (esG (.fst .v0)) (.fst (.snd .v0))
      (isSomeE (.snd (.snd (.snd .v0)))) (.cons (esE.eval ρ, argE.eval ρ) ρ) hs1
    simpa [esG, Expr.eval, Expr.v0, Env.get_cons_zero] using hs1'
  have hs1AB : vpInv s1.1.1 ∧ vpInv s1.1.2 := by rwa [hs1_st]
  have hSend := hH.vSendC_pot (esH (.fst (Expr.v1 (O := OO_cka)))) .v0 (.fst (.snd .v1))
    (pGet (cGsSt .v0) (.fst (.snd .v1))) (.fst (.snd (.snd .v1))) .none (.snd (.snd (.snd .v1)))
    (.cons s1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m
    (by simp only [pGet_eval_st, cGsSt, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; exact vpInv_pGet s1.1 (argE.eval ρ).1 hs1AB)
  simp only [esH, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hSend
  refine PotOKInv.bindPot hSend (fun sendOut hSendInv => ?_)
  refine potInv_caseOpt
    (fun _ => potInv_ret (by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v2] using hInv)
      (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
    (fun stCt hSome => ?_)
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
  refine potInv_ret ?_ (by simp [esHPot, esMk, Expr.eval, Expr.v1])
  simp only [esPairInv, esMk, cRecordE_st, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
  exact vpInv_pSet s1.1 (argE.eval ρ).1 stCt.1 hs1AB (hSendInv stCt hSome)

theorem challEC_hPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpInv : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → Prop}
    {hPot : hsT.denote → ℕ}
    (hH : EngineHPotSpec P H vpInv hPot) (L Δ qep : ℕ) (cfg : ConfigEC OO_cka) (π : Policy)
    {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + esHPot hPot x.2)
      ((challEC H L Δ qep cfg π esE argE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) := by
  unfold challEC; rw [eval_bind_ret]
  refine potInv_ite
    (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
    (fun _ => potInv_caseOpt
      (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
      (fun s1 hs1 => ?_))
  refine potInv_ite
    (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v1] using hInv) (by simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega))
    (fun _ => potInv_ite
      (fun _ => potInv_ret
        (by simpa [esPairInv, esSetAbort, esMk, esG, Expr.eval, Expr.v0, Expr.v1] using hInv)
        (by simp only [esHPot, esSetAbort, esMk, esH, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; omega))
      (fun _ => ?_))
  rw [eval_bind]
  have hs1_st : s1.1 = (esE.eval ρ).1.1 := by
    have hs1' := cEpMgmtE_some_st Δ qep (esG (.fst .v0)) (.fst (.snd .v0))
      (isSomeE (.snd (.snd (.snd (.snd .v0))))) (.cons (esE.eval ρ, argE.eval ρ) ρ) hs1
    simpa [esG, Expr.eval, Expr.v0, Env.get_cons_zero] using hs1'
  have hs1AB : vpInv s1.1.1 ∧ vpInv s1.1.2 := by rwa [hs1_st]
  have hSend := hH.vSendC_pot (esH (.fst (Expr.v1 (O := OO_cka)))) .v0 (.fst (.snd .v1))
    (pGet (cGsSt .v0) (.fst (.snd .v1)))
    (cfg.challMsgE (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (cGsB (esG (.fst .v1)))
      (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))))
    (.some (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))))
    (.snd (.snd (.snd (.snd .v1)))) (.cons s1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m
    (by simp only [pGet_eval_st, cGsSt, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; exact vpInv_pGet s1.1 (argE.eval ρ).1 hs1AB)
  simp only [esH, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hSend
  refine PotOKInv.bindPot hSend (fun sendOut hSendInv => ?_)
  refine potInv_caseOpt
    (fun _ => potInv_ret (by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v2] using hInv)
      (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
    (fun stCt hSome => ?_)
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
  refine potInv_ret ?_ (by simp [esHPot, esMk, Expr.eval, Expr.v1])
  simp only [esPairInv, esMk, cRecordE_st, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
  exact vpInv_pSet s1.1 (argE.eval ρ).1 stCt.1 hs1AB (hSendInv stCt hSome)

theorem deliverEC_hPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpInv : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → Prop}
    {hPot : hsT.denote → ℕ}
    (hH : EngineHPotSpec P H vpInv hPot) (L maxSkip : ℕ) (cfg : ConfigEC OO_cka)
    {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_cka Γ' (.prod .bool hdrCtTy))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + esHPot hPot x.2)
      ((deliverEC H L maxSkip cfg esE argE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) := by
  unfold deliverEC; rw [eval_bind_ret]
  refine potInv_ite
    (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
    (fun _ => potInv_caseOpt
      (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
      (fun r1 _ => ?_))
  rw [eval_bind]
  have hRecv := hH.vRecvC_pot (esH (.fst (Expr.v1 (O := OO_cka)))) (esG (.fst .v1))
    (.fst (.snd .v1)) (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd .v1)) (.some .v0)
    (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m
    (by simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ]; exact vpInv_pGet (esE.eval ρ).1.1 (argE.eval ρ).1 hInv)
  simp only [esH, Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hRecv
  refine PotOKInv.bindPot hRecv (fun recvOut hRecvInv => ?_)
  refine potInv_caseOpt
    (fun _ => potInv_ret (by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v2] using hInv)
      (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
    (fun resIn hSome => ?_)
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
  refine potInv_caseOpt (fun _ => potInv_ret ?_ (by simp [esHPot, esMk, Expr.eval, Expr.v1]))
    (fun tup hInSome => ?_)
  · simp only [esMk, pair_eval, ite_eval]
    exact esPairInv_ite_win (by rw [cGsSetWin_st]) rfl hInv
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hInSome
    rw [eval_bind]
    have hCom := commitEC_hPot_potOKInv hH L (esSetH (.fst (Expr.v4 (O := OO_cka))) (.snd .v2))
      (esG (.fst .v4)) (.fst (.snd .v4)) (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)))
      (.fst .v0) (cRecPos .v3)
      (.cons tup (.cons resIn (.cons recvOut (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ))))) m
      (by simpa [esPairInv, esSetH, esMk, esG, Expr.eval, Expr.v0, Expr.v4] using hInv)
      (by simpa [esPairInv, esG, Expr.eval, Expr.v4] using hInv)
      (by simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hRecvInv tup (by rw [hSome, hInSome]))
    simp only [esHPot, esSetH, esMk, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hCom
    refine PotOKInv.bindPot hCom (fun comOut hComInv => ?_)
    refine potInv_caseOpt
      (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hComInv.1) (by simp [esHPot, Expr.eval, Expr.v0]))
      (fun s_acc hs_acc => ?_)
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hs_acc
    refine potInv_ret ?_ (by simp [esHPot, esSetG, esMk, esH, Expr.eval, Expr.v0, Expr.v1])
    simp only [esSetG, letE_eval, esMk, pair_eval, ite_eval]
    exact esPairInv_ite_win (by rw [cGsSetWin_st]) rfl (hComInv.2 s_acc hs_acc)

theorem injectEC_hPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpInv : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → Prop}
    {hPot : hsT.denote → ℕ}
    (hH : EngineHPotSpec P H vpInv hPot) (L Δ qep : ℕ) (cfg : ConfigEC OO_cka)
    {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_cka Γ' (.prod .bool hdrCtTy))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + esHPot hPot x.2)
      ((injectEC H L Δ qep cfg esE argE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) := by
  unfold injectEC; rw [eval_bind_ret]
  refine potInv_ite
    (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
    (fun _ => ?_)
  rw [eval_bind]
  have hRecv := hH.vRecvC_pot (esH (.fst (Expr.v0 (O := OO_cka)))) (esG (.fst .v0))
    (.fst (.snd .v0)) (pGet (cGsSt (esG (.fst .v0))) (.fst (.snd .v0))) (.snd (.snd .v0)) .none
    (.cons (esE.eval ρ, argE.eval ρ) ρ) m
    (by simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v0, Env.get_cons_zero]; exact vpInv_pGet (esE.eval ρ).1.1 (argE.eval ρ).1 hInv)
  simp only [esH, Expr.eval, Expr.v0, Env.get_cons_zero] at hRecv
  refine PotOKInv.bindPot hRecv (fun recvOut hRecvInv => ?_)
  refine potInv_caseOpt
    (fun _ => potInv_ret (by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v1] using hInv)
      (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
    (fun resIn hSome => ?_)
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
  refine potInv_caseOpt
    (fun _ => potInv_ret (by simpa [esPairInv, esSetH, esMk, esG, Expr.eval, Expr.v0, Expr.v2] using hInv)
      (by simp [esHPot, esSetH, esMk, Expr.eval, Expr.v0, Expr.v1]))
    (fun tup hInSome => ?_)
  simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hInSome
  refine potInv_ite
    (fun _ => potInv_ret (by simpa [esPairInv, esSetH, esMk, esG, Expr.eval, Expr.v0, Expr.v3] using hInv)
      (by simp [esHPot, esSetH, esMk, Expr.eval, Expr.v0, Expr.v2]))
    (fun _ => potInv_ite (fun _ => ?_) (fun _ => ?_))
  · rw [eval_bind]
    have hCom := commitEC_hPot_potOKInv hH L (esSetH (.fst (Expr.v3 (O := OO_cka))) (.snd .v2))
      (esG (.fst .v3)) (.fst (.snd .v3)) (pGet (cGsSt (esG (.fst .v3))) (.fst (.snd .v3)))
      (.fst .v0) (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      (.cons tup (.cons resIn (.cons recvOut (.cons (esE.eval ρ, argE.eval ρ) ρ)))) m
      (by simpa [esPairInv, esSetH, esMk, esG, Expr.eval, Expr.v0, Expr.v3] using hInv)
      (by simpa [esPairInv, esG, Expr.eval, Expr.v3] using hInv)
      (by simpa [Expr.eval, Expr.v0, Env.get_cons_zero] using hRecvInv tup (by rw [hSome, hInSome]))
    simp only [esHPot, esSetH, esMk, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hCom
    refine PotOKInv.bindPot hCom (fun comOut hComInv => ?_)
    refine potInv_caseOpt
      (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hComInv.1) (by simp [esHPot, Expr.eval, Expr.v0]))
      (fun s_acc hs_acc => ?_)
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hs_acc
    exact potInv_ret (by simpa [esPairInv, esSetG, esMk, Expr.eval, Expr.v0] using hComInv.2 s_acc hs_acc)
      (by simp [esHPot, esSetG, esMk, esH, Expr.eval, Expr.v0, Expr.v1])
  · refine potInv_ret ?_ (by simp [esHPot, esSetG, esSetH, esMk, esH, Expr.eval, Expr.v0, Expr.v2])
    simp only [esSetG, esSetH, letE_eval, esMk, pair_eval, ite_eval]
    exact esPairInv_ite_win (by rw [cGsSetWin_st]) rfl hInv

theorem corrEC_hPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpInv : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → Prop}
    {hPot : hsT.denote → ℕ}
    (hH : EngineHPotSpec P H vpInv hPot) (L : ℕ) (π : Policy) {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (pE : Expr OO_cka Γ' .bool) (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + esHPot hPot x.2)
      ((corrEC H L π esE pE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) := by
  unfold corrEC; rw [eval_bind_ret]
  refine potInv_ite
    (fun _ => potInv_ret (by simpa [Expr.eval, Expr.v0] using hInv) (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
    (fun _ => potInv_ite
      (fun _ => potInv_ret
        (by simpa [esPairInv, esSetAbort, esMk, esG, Expr.eval, Expr.v0] using hInv)
        (by simp only [esHPot, esSetAbort, esMk, esH, Expr.eval, Expr.v0, Env.get_cons_zero]; omega))
      (fun _ => ?_))
  rw [eval_bind]
  have hRev := hH.reveal_pot (esH (.fst (Expr.v0 (O := OO_cka)))) (esG (.fst .v0)) (.snd .v0)
    (pGet (cGsSt (esG (.fst .v0))) (.snd .v0)) (.cons (esE.eval ρ, pE.eval ρ) ρ) m
    (by simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v0, Env.get_cons_zero]; exact vpInv_pGet (esE.eval ρ).1.1 (pE.eval ρ) hInv)
  simp only [esH, Expr.eval, Expr.v0, Env.get_cons_zero] at hRev
  refine PotOKInv.bindPot hRev (fun _ _ => ?_)
  exact potInv_caseOpt
    (fun _ => potInv_ret (by simpa [esPairInv, esMk, esG, Expr.eval, Expr.v1] using hInv)
      (by simp [esHPot, esMk, Expr.eval, Expr.v0]))
    (fun _ _ => potInv_ret (by simpa [esPairInv, esMk, cAfterCorrE_st, esG, Expr.eval, Expr.v2] using hInv)
      (by simp [esHPot, esMk, Expr.eval, Expr.v1]))

theorem implEC_hPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpInv : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → Prop}
    {hPot : hsT.denote → ℕ}
    (hH : EngineHPotSpec P H vpInv hPot) (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO_cka) (π : Policy)
    {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (qE : Expr OO_cka Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (ρ : Env Γ') (m : ℕ) (hInv : esPairInv vpInv (esE.eval ρ)) :
    PotOKInv P (fun x => esPairInv vpInv x.2) (fun x => m + esHPot hPot x.2)
      ((implEC H L Δ qep maxSkip cfg π esE qE).eval ρ) (1 + m + esHPot hPot (esE.eval ρ)) := by
  unfold implEC; rw [eval_bind_ret]
  refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
  · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
    · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
      · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
        · rw [eval_bind]; exact PotOKInv.bindPot
            (transmitEC_hPot_potOKInv hH L Δ qep π (.fst (Expr.v4 (O := OO_cka))) .v0 _ m (by simpa [Expr.eval, Expr.v4] using hInv))
            (fun _ h' => potInv_ret (by simpa [Expr.eval, Expr.v0] using h') (by simp [Expr.eval, Expr.v0]))
        · rw [eval_bind]; exact PotOKInv.bindPot
            (challEC_hPot_potOKInv hH L Δ qep cfg π (.fst (Expr.v4 (O := OO_cka))) .v0 _ m (by simpa [Expr.eval, Expr.v4] using hInv))
            (fun _ h' => potInv_ret (by simpa [Expr.eval, Expr.v0] using h') (by simp [Expr.eval, Expr.v0]))
      · rw [eval_bind]; exact PotOKInv.bindPot
          (deliverEC_hPot_potOKInv hH L maxSkip cfg (.fst (Expr.v3 (O := OO_cka))) .v0 _ m (by simpa [Expr.eval, Expr.v3] using hInv))
          (fun _ h' => potInv_ret (by simpa [Expr.eval, Expr.v0] using h') (by simp [Expr.eval, Expr.v0]))
    · rw [eval_bind]; exact PotOKInv.bindPot
        (injectEC_hPot_potOKInv hH L Δ qep cfg (.fst (Expr.v2 (O := OO_cka))) .v0 _ m (by simpa [Expr.eval, Expr.v2] using hInv))
        (fun _ h' => potInv_ret (by simpa [Expr.eval, Expr.v0] using h') (by simp [Expr.eval, Expr.v0]))
  · rw [eval_bind]; exact PotOKInv.bindPot
      (corrEC_hPot_potOKInv hH L π (.fst (Expr.v1 (O := OO_cka))) .v0 _ m (by simpa [Expr.eval, Expr.v1] using hInv))
      (fun _ h' => potInv_ret (by simpa [Expr.eval, Expr.v0] using h') (by simp [Expr.eval, Expr.v0]))

end EngineHPot

/-! ### 4. VP-Potential `SM.Engine` Lifting (CKA & PRF-PRNG) -/

section EngineVpPot

variable
  {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → CryptoGames.SM.Construction.Header T → M → SS × E}
  {fsReceive : RS → CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S_cka" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E

@[expose] def esVpPot {vpT hsT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    (es : (esTy vpT hsT).denote) : ℕ :=
  if es.2.2 then 0 else vpPot es.1.1.1 + vpPot es.1.1.2

@[expose] def otherVpPot {vpT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    (stAB : vpT.denote × vpT.denote) (p : Bool) : ℕ :=
  if p then vpPot stAB.1 else vpPot stAB.2

theorem otherVpPot_add_pGet {vpT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    (stAB : vpT.denote × vpT.denote) (p : Bool) :
    otherVpPot vpPot stAB p + vpPot (if p then stAB.2 else stAB.1) =
      vpPot stAB.1 + vpPot stAB.2 := by
  cases p <;> simp [otherVpPot, Nat.add_comm]

theorem esVpPot_pSet_eq {vpT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    (stAB : vpT.denote × vpT.denote) (p : Bool) (vp' : vpT.denote) :
    (let st' := if p then (stAB.1, vp') else (vp', stAB.2)
     vpPot st'.1 + vpPot st'.2) = otherVpPot vpPot stAB p + vpPot vp' := by
  cases p <;> simp [otherVpPot, Nat.add_comm]

theorem esVpPot_mk_eq {vpT hsT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    {g1 g2 : (cGsTy vpT).denote} {h1 h2 : hsT.denote} {ab : Bool} (hst : g1.1 = g2.1) :
    esVpPot vpPot (g1, h1, ab) = esVpPot vpPot (g2, h2, ab) := by
  simp only [esVpPot, hst]

@[expose] def vpVSendPost {vpT hsT : Ty S_cka} (vpPot : vpT.denote → ℕ) (m m_other : ℕ)
    (res : (Ty.prod (.opt (.prod vpT hdrCtTy)) hsT : Ty S_cka).denote) : ℕ :=
  match res.1 with
  | none => m
  | some (vp', _) => m + m_other + vpPot vp'

@[expose] def vpVRecvPost {vpT hsT : Ty S_cka} (vpPot : vpT.denote → ℕ)
    (commitNeed : vpT.denote → vpT.denote → ℕ) (m m_other : ℕ) (s0 : vpT.denote)
    (res : (Ty.prod (.opt (.opt (.prod vpT (.prod .nat (.prod .nat (.base .msg)))))) hsT : Ty S_cka).denote) : ℕ :=
  match res.1 with
  | none => m
  | some none => m + m_other + vpPot s0
  | some (some (st', _, _, _)) => m + m_other + max (vpPot s0) (commitNeed s0 st')

@[expose] def vpCommitPost {vpT hsT : Ty S_cka} (vpPot : vpT.denote → ℕ) (m : ℕ)
    (res : (Ty.prod (.opt (cGsTy vpT)) (esTy vpT hsT) : Ty S_cka).denote) : ℕ :=
  match res.1 with
  | none => m + esVpPot vpPot res.2
  | some s_acc => m + esVpPot vpPot (s_acc, res.2.2.1, res.2.2.2)

/-- Step-level VP-potential interface unifying CKA and PRF-PRNG `SM.Engine` reductions. -/
structure EngineVpPotSpec {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    (P : (unifSpec + TSpec).Domain → Prop) [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (H : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (vpPot : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → ℕ)
    (commitNeed : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote →
      (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → ℕ) : Prop where
  vSendC_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (mE : Expr OO_cka Γ' (.base .msg))
    (pairE : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO_cka Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (m m_other : ℕ),
    PotOKInv P (fun _ => True) (vpVSendPost vpPot m m_other)
      ((vSendC H hE ctxE pE sE mE pairE rE).eval ρ) (1 + m + m_other + vpPot (sE.eval ρ))
  vRecvC_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (sE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (cE : Expr OO_cka Γ' hdrCtTy) (recE : Expr OO_cka Γ' (.opt cRecTy)) (ρ : Env Γ') (m m_other : ℕ),
    PotOKInv P (fun _ => True) (vpVRecvPost vpPot commitNeed m m_other (sE.eval ρ))
      ((vRecvC H hE ctxE pE sE cE recE).eval ρ) (1 + m + m_other + vpPot (sE.eval ρ))
  commitEC_pot : ∀ (L : ℕ) {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (sE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (oldE newE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (posE : Expr OO_cka Γ' posTy) (ρ : Env Γ') (m : ℕ),
    (esE.eval ρ).2.2 = false →
    oldE.eval ρ = (pGet (cGsSt sE) pE).eval ρ →
    PotOKInv P (fun _ => True) (vpCommitPost vpPot m)
      ((commitEC H L esE sE pE oldE newE posE).eval ρ)
      (m + otherVpPot vpPot (sE.eval ρ).1 (pE.eval ρ) + commitNeed (oldE.eval ρ) (newE.eval ρ))
  reveal_pot : ∀ {Γ' : List (Ty S_cka)} (hE : Expr OO_cka Γ' hsT)
    (ctxE : Expr OO_cka Γ' (cGsTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (pE : Expr OO_cka Γ' .bool)
    (vpE : Expr OO_cka Γ' (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (ρ : Env Γ') (r : ℕ),
    PotOKInv P (fun _ => True) (fun _ => r)
      ((H.reveal hE ctxE pE vpE).eval ρ) (1 + r)

theorem transmitEC_vpPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpPot : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → ℕ}
    {commitNeed}
    (hH : EngineVpPotSpec P H vpPot commitNeed) (L Δ qep : ℕ) (π : Policy)
    {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun x => m + esVpPot vpPot x.2)
      ((transmitEC H L Δ qep π esE argE).eval ρ) (1 + m + esVpPot vpPot (esE.eval ρ)) := by
  unfold transmitEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun hNot => ?_)
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun s1 hs1 => ?_)
  refine potInv_ite (fun _ => potInv_ret trivial (by simp [esVpPot, esSetAbort, letE_eval, esMk, Expr.eval, Expr.v0, Expr.v1]; omega)) (fun _ => ?_)
  rw [eval_bind]
  have hs1_st : s1.1 = (esE.eval ρ).1.1 := by
    have hs1' := cEpMgmtE_some_st Δ qep (esG (.fst .v0)) (.fst (.snd .v0))
      (isSomeE (.snd (.snd (.snd .v0)))) (.cons (esE.eval ρ, argE.eval ρ) ρ) hs1
    simpa [esG, Expr.eval, Expr.v0, Env.get_cons_zero] using hs1'
  set p0 := (argE.eval ρ).1; set m_other := otherVpPot vpPot s1.1 p0
  have hSend := hH.vSendC_pot (esH (.fst (Expr.v1 (O := OO_cka)))) .v0 (.fst (.snd .v1))
    (pGet (cGsSt .v0) (.fst (.snd .v1))) (.fst (.snd (.snd .v1))) .none (.snd (.snd (.snd .v1)))
    (.cons s1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m m_other
  simp only [pGet_eval_st, cGsSt, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hSend
  have hSum : m_other + vpPot (if p0 then s1.1.2 else s1.1.1) = esVpPot vpPot (esE.eval ρ) := by
    rw [otherVpPot_add_pGet, hs1_st]; simp [esVpPot, hab]
  rw [show 1 + m + esVpPot vpPot (esE.eval ρ) = 1 + m + m_other + vpPot (if p0 then s1.1.2 else s1.1.1) by omega]
  refine PotOKInv.bindPot hSend (fun _ _ => ?_)
  refine potInv_caseOpt (fun hNone => ?_) (fun stCt hSome => ?_)
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
    exact potInv_ret trivial (by simp [vpVSendPost, hNone, esVpPot, esMk, Expr.eval])
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
    refine potInv_ret trivial ?_
    simp only [vpVSendPost, hSome, esVpPot, esMk, esAbort, cRecordE_st,
      Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab,
      Bool.false_eq_true, ↓reduceIte]
    have hEq := esVpPot_pSet_eq vpPot s1.1 p0 stCt.1; dsimp only at hEq
    change m + (let st' := if p0 then (s1.1.1, stCt.1) else (stCt.1, s1.1.2); vpPot st'.1 + vpPot st'.2) ≤
      m + m_other + vpPot stCt.1
    rw [hEq]; omega

theorem challEC_vpPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpPot : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → ℕ}
    {commitNeed}
    (hH : EngineVpPotSpec P H vpPot commitNeed) (L Δ qep : ℕ) (cfg : ConfigEC OO_cka) (π : Policy)
    {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun x => m + esVpPot vpPot x.2)
      ((challEC H L Δ qep cfg π esE argE).eval ρ) (1 + m + esVpPot vpPot (esE.eval ρ)) := by
  unfold challEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun hNot => ?_)
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun s1 hs1 => ?_)
  refine potInv_ite (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v1, Env.get_cons_succ, Env.get_cons_zero]; omega)) (fun _ => ?_)
  refine potInv_ite (fun _ => potInv_ret trivial (by simp [esVpPot, esSetAbort, letE_eval, esMk, Expr.eval, Expr.v0, Expr.v1]; omega)) (fun _ => ?_)
  rw [eval_bind]
  have hs1_st : s1.1 = (esE.eval ρ).1.1 := by
    have hs1' := cEpMgmtE_some_st Δ qep (esG (.fst .v0)) (.fst (.snd .v0))
      (isSomeE (.snd (.snd (.snd (.snd .v0))))) (.cons (esE.eval ρ, argE.eval ρ) ρ) hs1
    simpa [esG, Expr.eval, Expr.v0, Env.get_cons_zero] using hs1'
  set p0 := (argE.eval ρ).1; set m_other := otherVpPot vpPot s1.1 p0
  have hSend := hH.vSendC_pot (esH (.fst (Expr.v1 (O := OO_cka)))) .v0 (.fst (.snd .v1))
    (pGet (cGsSt .v0) (.fst (.snd .v1)))
    (cfg.challMsgE (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (cGsB (esG (.fst .v1)))
      (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1)))))
    (.some (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))))
    (.snd (.snd (.snd (.snd .v1)))) (.cons s1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m m_other
  simp only [pGet_eval_st, cGsSt, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hSend
  have hSum : m_other + vpPot (if p0 then s1.1.2 else s1.1.1) = esVpPot vpPot (esE.eval ρ) := by
    rw [otherVpPot_add_pGet, hs1_st]; simp [esVpPot, hab]
  rw [show 1 + m + esVpPot vpPot (esE.eval ρ) = 1 + m + m_other + vpPot (if p0 then s1.1.2 else s1.1.1) by omega]
  refine PotOKInv.bindPot hSend (fun _ _ => ?_)
  refine potInv_caseOpt (fun hNone => ?_) (fun stCt hSome => ?_)
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
    exact potInv_ret trivial (by simp [vpVSendPost, hNone, esVpPot, esMk, Expr.eval])
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
    refine potInv_ret trivial ?_
    simp only [vpVSendPost, hSome, esVpPot, esMk, esAbort, cRecordE_st,
      Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab,
      Bool.false_eq_true, ↓reduceIte]
    have hEq := esVpPot_pSet_eq vpPot s1.1 p0 stCt.1; dsimp only at hEq
    change m + (let st' := if p0 then (s1.1.1, stCt.1) else (stCt.1, s1.1.2); vpPot st'.1 + vpPot st'.2) ≤
      m + m_other + vpPot stCt.1
    rw [hEq]; omega

theorem deliverEC_vpPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpPot : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → ℕ}
    {commitNeed}
    (hH : EngineVpPotSpec P H vpPot commitNeed) (L maxSkip : ℕ) (cfg : ConfigEC OO_cka)
    {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_cka Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun x => m + esVpPot vpPot x.2)
      ((deliverEC H L maxSkip cfg esE argE).eval ρ) (1 + m + esVpPot vpPot (esE.eval ρ)) := by
  unfold deliverEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun hNot => ?_)
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  refine potInv_caseOpt (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun r1 _ => ?_)
  rw [eval_bind]
  set p0 := (argE.eval ρ).1; set s0 := if p0 then (esE.eval ρ).1.1.2 else (esE.eval ρ).1.1.1
  set m_other := otherVpPot vpPot (esE.eval ρ).1.1 p0
  have hRecv := hH.vRecvC_pot (esH (.fst (Expr.v1 (O := OO_cka)))) (esG (.fst .v1))
    (.fst (.snd .v1)) (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd .v1)) (.some .v0)
    (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ)) m m_other
  simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hRecv
  change PotOKInv P (fun _ => True) (vpVRecvPost vpPot commitNeed m m_other s0) _ _ at hRecv
  have hSum : m_other + vpPot s0 = esVpPot vpPot (esE.eval ρ) := by
    rw [otherVpPot_add_pGet]; simp [esVpPot, hab]
  rw [show 1 + m + esVpPot vpPot (esE.eval ρ) = 1 + m + m_other + vpPot s0 by omega]
  refine PotOKInv.bindPot hRecv (fun recvOut _ => ?_)
  refine potInv_caseOpt (fun hNone => ?_) (fun resInner hSome => ?_)
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
    exact potInv_ret trivial (by simp [vpVRecvPost, hNone, esVpPot, esMk, Expr.eval])
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
    refine potInv_caseOpt (fun hInNone => ?_) (fun tup hInSome => ?_)
    · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hInNone
      refine potInv_ret trivial ?_
      simp only [vpVRecvPost, hSome, hInNone, esMk, esAbort, esG,
        Expr.eval, Expr.v1, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab]
      refine Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq
        (esVpPot_mk_eq vpPot (g2 := (esE.eval ρ).1) (h2 := (esE.eval ρ).2.1)
          (ite_fst_eq (by rw [cGsSetWin_st]; rfl) rfl))) m) ?_
      simp only [esVpPot, Bool.false_eq_true, ↓reduceIte]
      have hEqSum : vpPot (esE.eval ρ).1.1.1 + vpPot (esE.eval ρ).1.1.2 = m_other + vpPot s0 := by
        simpa [esVpPot, hab] using hSum.symm
      omega
    · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hInSome
      rw [eval_bind]
      have hCom := hH.commitEC_pot L (esSetH (.fst (Expr.v4 (O := OO_cka))) (.snd .v2))
        (esG (.fst .v4)) (.fst (.snd .v4)) (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4)))
        (.fst .v0) (cRecPos .v3)
        (.cons tup (.cons resInner (.cons recvOut (.cons r1 (.cons (esE.eval ρ, argE.eval ρ) ρ))))) m
        (by simp [esSetH, letE_eval, esMk, esAbort, Expr.eval, Expr.v0, Expr.v4, hab]) rfl
      simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v0, Expr.v4, Env.get_cons_zero, Env.get_cons_succ] at hCom
      have hPre : m + m_other + commitNeed s0 tup.1 ≤ vpVRecvPost vpPot commitNeed m m_other s0 recvOut := by
        simp [vpVRecvPost, hSome, hInSome]
      refine (PotOKInv.bindPot hCom (fun comOut _ => ?_)).mono hPre
      refine potInv_caseOpt (fun hCNone => ?_) (fun s_acc hCSome => ?_)
      · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hCNone
        exact potInv_ret trivial (by simp [vpCommitPost, hCNone, Expr.eval, Expr.v0])
      · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hCSome
        refine potInv_ret trivial ?_
        simp only [vpCommitPost, hCSome, esSetG, letE_eval, esMk, esAbort,
          Expr.eval, Expr.v0, Expr.v1, Expr.v5, Expr.v6, Env.get_cons_zero, Env.get_cons_succ]
        exact Nat.add_le_add_left (Nat.le_of_eq
          (esVpPot_mk_eq vpPot (g2 := s_acc) (h2 := comOut.2.2.1)
            (ite_fst_eq (by rw [cGsSetWin_st]; rfl) rfl))) m

theorem injectEC_vpPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpPot : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → ℕ}
    {commitNeed}
    (hH : EngineVpPotSpec P H vpPot commitNeed) (L Δ qep : ℕ) (cfg : ConfigEC OO_cka)
    {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (argE : Expr OO_cka Γ' (.prod .bool hdrCtTy)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun x => m + esVpPot vpPot x.2)
      ((injectEC H L Δ qep cfg esE argE).eval ρ) (1 + m + esVpPot vpPot (esE.eval ρ)) := by
  unfold injectEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun hNot => ?_)
  have hab : (esE.eval ρ).2.2 = false := by simp [orE_eval, esAbort, Expr.eval, Expr.v0] at hNot; exact hNot.1
  rw [eval_bind]
  set p0 := (argE.eval ρ).1; set s0 := if p0 then (esE.eval ρ).1.1.2 else (esE.eval ρ).1.1.1
  set m_other := otherVpPot vpPot (esE.eval ρ).1.1 p0
  have hRecv := hH.vRecvC_pot (esH (.fst (Expr.v0 (O := OO_cka)))) (esG (.fst .v0))
    (.fst (.snd .v0)) (pGet (cGsSt (esG (.fst .v0))) (.fst (.snd .v0))) (.snd (.snd .v0)) .none
    (.cons (esE.eval ρ, argE.eval ρ) ρ) m m_other
  simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v0, Env.get_cons_zero] at hRecv
  change PotOKInv P (fun _ => True) (vpVRecvPost vpPot commitNeed m m_other s0) _ _ at hRecv
  have hSum : m_other + vpPot s0 = esVpPot vpPot (esE.eval ρ) := by
    rw [otherVpPot_add_pGet]; simp [esVpPot, hab]
  rw [show 1 + m + esVpPot vpPot (esE.eval ρ) = 1 + m + m_other + vpPot s0 by omega]
  refine PotOKInv.bindPot hRecv (fun recvOut _ => ?_)
  refine potInv_caseOpt (fun hNone => ?_) (fun resInner hSome => ?_)
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hNone
    exact potInv_ret trivial (by simp [vpVRecvPost, hNone, esVpPot, esMk, Expr.eval])
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hSome
    refine potInv_caseOpt (fun hInNone => ?_) (fun tup hInSome => ?_)
    · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hInNone
      refine potInv_ret trivial ?_
      simp only [vpVRecvPost, hSome, hInNone, esVpPot, esSetH, letE_eval, esMk, esAbort, esG,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ, hab,
        Bool.false_eq_true, ↓reduceIte]
      have hEqSum : vpPot (esE.eval ρ).1.1.1 + vpPot (esE.eval ρ).1.1.2 = m_other + vpPot s0 := by
        simpa [esVpPot, hab] using hSum.symm
      omega
    · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hInSome
      refine potInv_ite (fun _ => ?_) (fun _ => potInv_ite (fun _ => ?_) (fun _ => ?_))
      · refine potInv_ret trivial ?_
        simp only [vpVRecvPost, hSome, hInSome, esVpPot, esSetH, letE_eval, esMk, esAbort, esG,
          Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab,
          Bool.false_eq_true, ↓reduceIte]
        have hEqSum : vpPot (esE.eval ρ).1.1.1 + vpPot (esE.eval ρ).1.1.2 = m_other + vpPot s0 := by
          simpa [esVpPot, hab] using hSum.symm
        omega
      · rw [eval_bind]
        have hCom := hH.commitEC_pot L (esSetH (.fst (Expr.v3 (O := OO_cka))) (.snd .v2))
          (esG (.fst .v3)) (.fst (.snd .v3)) (pGet (cGsSt (esG (.fst .v3))) (.fst (.snd .v3)))
          (.fst .v0) (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
          (.cons tup (.cons resInner (.cons recvOut (.cons (esE.eval ρ, argE.eval ρ) ρ)))) m
          (by simp [esSetH, letE_eval, esMk, esAbort, Expr.eval, Expr.v0, Expr.v3, hab]) rfl
        simp only [pGet_eval_st, cGsSt, esG, Expr.eval, Expr.v0, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] at hCom
        have hPre : m + m_other + commitNeed s0 tup.1 ≤ vpVRecvPost vpPot commitNeed m m_other s0 recvOut := by
          simp [vpVRecvPost, hSome, hInSome]
        refine (PotOKInv.bindPot hCom (fun _ _ => ?_)).mono hPre
        refine potInv_caseOpt (fun hCNone => ?_) (fun _ hCSome => ?_)
        · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hCNone
          exact potInv_ret trivial (by simp [vpCommitPost, hCNone, Expr.eval, Expr.v0])
        · simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hCSome
          exact potInv_ret trivial (by simp [vpCommitPost, hCSome, esVpPot, esSetG, letE_eval, esMk, esH, esAbort, Expr.eval, Expr.v0, Expr.v1])
      · refine potInv_ret trivial ?_
        simp only [vpVRecvPost, hSome, hInSome, esSetG, esSetH, letE_eval, esMk, esAbort, esG,
          Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, hab]
        refine Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq
          (esVpPot_mk_eq vpPot (g2 := (esE.eval ρ).1) (h2 := (esE.eval ρ).2.1)
            (ite_fst_eq (by rw [cGsSetWin_st]; rfl) rfl))) m) ?_
        simp only [esVpPot, Bool.false_eq_true, ↓reduceIte]
        have hEqSum : vpPot (esE.eval ρ).1.1.1 + vpPot (esE.eval ρ).1.1.2 = m_other + vpPot s0 := by
          simpa [esVpPot, hab] using hSum.symm
        omega

theorem corrEC_vpPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpPot : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → ℕ}
    {commitNeed}
    (hH : EngineVpPotSpec P H vpPot commitNeed) (L : ℕ) (π : Policy) {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (pE : Expr OO_cka Γ' .bool) (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun x => m + esVpPot vpPot x.2)
      ((corrEC H L π esE pE).eval ρ) (1 + m + esVpPot vpPot (esE.eval ρ)) := by
  unfold corrEC; rw [eval_bind_ret]
  refine potInv_ite (fun _ => potInv_ret trivial (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero]; omega)) (fun _ => ?_)
  refine potInv_ite (fun _ => potInv_ret trivial (by simp [esVpPot, esSetAbort, letE_eval, esMk, Expr.eval, Expr.v0]; omega)) (fun _ => ?_)
  rw [eval_bind]
  have hRev := hH.reveal_pot (esH (.fst (Expr.v0 (O := OO_cka)))) (esG (.fst .v0)) (.snd .v0)
    (pGet (cGsSt (esG (.fst .v0))) (.snd .v0)) (.cons (esE.eval ρ, pE.eval ρ) ρ) (m + esVpPot vpPot (esE.eval ρ))
  rw [show 1 + m + esVpPot vpPot (esE.eval ρ) = 1 + (m + esVpPot vpPot (esE.eval ρ)) by omega]
  refine PotOKInv.bindPot hRev (fun _ _ => ?_)
  exact potInv_caseOpt
    (fun _ => potInv_ret trivial (by simp [esVpPot, esMk, Expr.eval]))
    (fun _ _ => potInv_ret trivial (by simp [esVpPot, esMk, esAbort, esG, cAfterCorrE_st, Expr.eval, Expr.v2]))

theorem implEC_vpPot_potOKInv {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)}
    {P : (unifSpec + TSpec).Domain → Prop} [DecidablePred P]
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {H : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {vpPot : (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote → ℕ}
    {commitNeed}
    (hH : EngineVpPotSpec P H vpPot commitNeed) (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO_cka) (π : Policy)
    {Γ' : List (Ty S_cka)}
    (esE : Expr OO_cka Γ' (esTy (@CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (qE : Expr OO_cka Γ' (ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E)) (ρ : Env Γ') (m : ℕ) :
    PotOKInv P (fun _ => True) (fun x => m + esVpPot vpPot x.2)
      ((implEC H L Δ qep maxSkip cfg π esE qE).eval ρ) (1 + m + esVpPot vpPot (esE.eval ρ)) := by
  unfold implEC; rw [eval_bind_ret]
  refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
  · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
    · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
      · refine potInv_caseSum (fun _ _ => ?_) (fun _ _ => ?_)
        · rw [eval_bind]; exact PotOKInv.bindPot
            (transmitEC_vpPot_potOKInv hH L Δ qep π (.fst (Expr.v4 (O := OO_cka))) .v0 _ m)
            (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
        · rw [eval_bind]; exact PotOKInv.bindPot
            (challEC_vpPot_potOKInv hH L Δ qep cfg π (.fst (Expr.v4 (O := OO_cka))) .v0 _ m)
            (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
      · rw [eval_bind]; exact PotOKInv.bindPot
          (deliverEC_vpPot_potOKInv hH L maxSkip cfg (.fst (Expr.v3 (O := OO_cka))) .v0 _ m)
          (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
    · rw [eval_bind]; exact PotOKInv.bindPot
        (injectEC_vpPot_potOKInv hH L Δ qep cfg (.fst (Expr.v2 (O := OO_cka))) .v0 _ m)
        (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))
  · rw [eval_bind]; exact PotOKInv.bindPot
      (corrEC_vpPot_potOKInv hH L π (.fst (Expr.v1 (O := OO_cka))) .v0 _ m)
      (fun _ _ => potInv_ret trivial (by simp [Expr.eval, Expr.v0]))

end EngineVpPot

end

end Computational.Proofs.ReductionDsl.SM.PotOKEngine
