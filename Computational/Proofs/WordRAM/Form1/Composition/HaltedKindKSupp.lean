/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`gsupp`, `wireEval`, `EnvFitsW`, `AnsPred` in exported `CSupp`)
public import Computational.Proofs.WordRAM.Compile.Interface
-- proof-setup: allow-public-import (`lowerKindC` in exported `KSupp`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
-- proof-setup: allow-public-import (`envHd`, `envTl` in exported combinator statements)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
-- proof-setup: allow-public-import (`qFree` in exported `_nq` combinator statements)
public import Computational.Proofs.ReductionDsl.OpQuery
-- proof-setup: allow-public-import (`modelRawTbl` in exported `_nq` / `tabledOp` statements)
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij

/-!
# Generic `KSupp` support-triple combinators (`HaltedKindKSupp`, #66 Track B)

Untrusted, proofs only. These are semantic support triples for the generic `KindOK` route. They
carry no size, fits or cost content; that part belongs to the Track A walker.

* `CSupp w enc A P c R`: for any `Comp O I Γ t`, every guarded wire-support point of `c` from a
  `P`-environment that fits satisfies `R`.
* `KSupp S ℓ MP w hw A P c R := CSupp w (aEnc ℓ Pt) A P (lowerKindC S ℓ MP w hw c) R`. This
  is the #66 Track B interface
  `∀ ρ, P ρ → EnvFitsW w ρ → ∀ y ∈ gsupp I A (wireEval (lowerKindC c) ρ), R ρ y`, and it is generic
  in `A : AnsPred (compKindIface …)`.

The combinators are proved at the `CSupp` level and transported to `KSupp` through the `rfl` /
purity equations `lowerKindC_*`. Pre/post conditions under binders use `envTl` / `envHd`, as in
`KindOK.bind`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open OracleComp
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicE2EOps atomicSig
  e2eKeyIndTargetIface iterM liftRen)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC lowerKindC_bind
  lowerKindC_caseOpt_nq lowerKindC_caseOpt_pure lowerKindC_caseSum_pure lowerKindC_ite_nq
  lowerKindC_ite_pure lowerKindC_iter_pure lowerKindC_query_pure lowerKindC_ret lowerKindE
  lowerKindE_caseOpt_nq lowerKindE_ite_nq lowerKindE_letE_nq lowerKindE_pure lowerKindE_tabledOp
  pureifyExpr_eval)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)

/-! ## §1. Generic `CSupp` -/

section Generic

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

/-- **Generic support triple.** Every guarded wire-support point of `c`, started from an
environment that satisfies `P` and fits, satisfies `R`. -/
@[expose] def CSupp (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S₀)} {t : Ty S₀} (P : Env Γ → Prop) (c : Comp O I Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y ∈ gsupp I A (wireEval c ρ), R ρ y

variable {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}

/-- Consequence rule. -/
theorem CSupp.conseq {Γ : List (Ty S₀)} {t : Ty S₀} {P P' : Env Γ → Prop} {c : Comp O I Γ t}
    {R R' : Env Γ → t.denote → Prop} (h : CSupp w enc A P c R)
    (hP : ∀ ρ, P' ρ → EnvFitsW w enc ρ → P ρ) (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) :
    CSupp w enc A P' c R' :=
  fun ρ hp hρ y hy => hR ρ y hp (h ρ (hP ρ hp hρ) hρ y hy)

/-- Conjunction of posts. -/
theorem CSupp.and {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R₁ R₂ : Env Γ → t.denote → Prop} (h₁ : CSupp w enc A P c R₁) (h₂ : CSupp w enc A P c R₂) :
    CSupp w enc A P c (fun ρ y => R₁ ρ y ∧ R₂ ρ y) :=
  fun ρ hp hρ y hy => ⟨h₁ ρ hp hρ y hy, h₂ ρ hp hρ y hy⟩

/-- `ret`: the support is `{e.eval ρ}`. -/
theorem CSupp.ret {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} (e : Expr O Γ t)
    {R : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → EnvFitsW w enc ρ → R ρ (e.eval ρ)) :
    CSupp w enc A P (.ret e) R := by
  intro ρ hp hρ y hy
  rw [eq_of_mem_gsupp_retW A hy]
  exact h ρ hp hρ

/-- `bind`. The continuation is checked at `x :: ρ` for every support point `x` of `c`, under
`P ρ ∧ Ra ρ x`. `hfit` supplies `ValFitsW x`, which `EnvFitsW (x :: ρ)` requires. Track A's
`compFitsW_val` provides it, or it can be folded into `Ra` via `CSupp.bind_fitsPost`. -/
theorem CSupp.bind {Γ : List (Ty S₀)} {a b : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) b} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : CSupp w enc A P c Ra)
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ x ∈ gsupp I A (wireEval c ρ), ValFitsW w enc a x)
    (hk : CSupp w enc A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    CSupp w enc A P (.bind c k) R := by
  intro ρ hp hρ y hy
  obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  exact hk (.cons x ρ) ⟨hp, hc ρ hp hρ x hx⟩ ⟨hfit ρ hp hρ x hx, hρ⟩ y hy'

/-- `bind`, where the first post already implies `ValFitsW`. -/
theorem CSupp.bind_fitsPost {Γ : List (Ty S₀)} {a b : Ty S₀} {P : Env Γ → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {Ra : Env Γ → a.denote → Prop}
    {R : Env Γ → b.denote → Prop}
    (hc : CSupp w enc A P c Ra) (hRa : ∀ ρ x, Ra ρ x → ValFitsW w enc a x)
    (hk : CSupp w enc A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    CSupp w enc A P (.bind c k) R :=
  hc.bind (fun ρ hp hρ x hx => hRa ρ x (hc ρ hp hρ x hx)) hk

/-- `ite`. -/
theorem CSupp.ite {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {b : Expr O Γ .bool}
    {c d : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    (hc : CSupp w enc A (fun ρ => P ρ ∧ b.eval ρ = true) c R)
    (hd : CSupp w enc A (fun ρ => P ρ ∧ b.eval ρ = false) d R) :
    CSupp w enc A P (.ite b c d) R := by
  intro ρ hp hρ y hy
  simp only [wireEval] at hy
  cases hb : b.eval ρ
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
    exact hd ρ ⟨hp, hb⟩ hρ y hy
  · simp only [hb, ↓reduceIte] at hy
    exact hc ρ ⟨hp, hb⟩ hρ y hy

/-- `caseOpt`. `hfit` is the scrutinee fits fact (Track A `exprFitsW_val`). -/
theorem CSupp.caseOpt {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → ValFitsW w enc (.opt a) (e.eval ρ))
    (hn : CSupp w enc A (fun ρ => P ρ ∧ e.eval ρ = none) n R)
    (hs : CSupp w enc A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) s
      (fun ρ' y => R (envTl ρ') y)) :
    CSupp w enc A P (.caseOpt e n s) R := by
  intro ρ hp hρ y hy
  have he := hfit ρ hp hρ
  simp only [wireEval] at hy
  rcases hex : e.eval ρ with _ | x
  · simp only [hex] at hy
    exact hn ρ ⟨hp, hex⟩ hρ y hy
  · simp only [hex, ValFitsW] at he hy
    exact hs (.cons x ρ) ⟨hp, hex⟩ ⟨he, hρ⟩ y hy

/-- `caseSum`. `hfit` is the scrutinee fits fact (Track A `exprFitsW_val`). -/
theorem CSupp.caseSum {Γ : List (Ty S₀)} {a b t : Ty S₀} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → ValFitsW w enc (.sum a b) (e.eval ρ))
    (hl : CSupp w enc A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => R (envTl ρ') y))
    (hr : CSupp w enc A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => R (envTl ρ') y)) :
    CSupp w enc A P (.caseSum e l r) R := by
  intro ρ hp hρ y hy
  have he := hfit ρ hp hρ
  simp only [wireEval] at hy
  rcases hex : e.eval ρ with x | x
  · simp only [hex, ValFitsW] at he hy
    exact hl (.cons x ρ) ⟨hp, hex⟩ ⟨he, hρ⟩ y hy
  · simp only [hex, ValFitsW] at he hy
    exact hr (.cons x ρ) ⟨hp, hex⟩ ⟨he, hρ⟩ y hy

/-- `query`: every guarded answer satisfies `A`. -/
theorem CSupp.query {Γ : List (Ty S₀)} {P : Env Γ → Prop} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {R : Env Γ → (I.cod g).denote → Prop}
    (h : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y, A g (e.eval ρ) y → R ρ y) :
    CSupp w enc A P (.query g e) R :=
  fun ρ hp hρ y hy => h ρ hp hρ y (gsupp_query_inr_subset A g (e.eval ρ) hy)

/-- `sample`: every guarded draw lies in the support of the sampler. -/
theorem CSupp.sample {Γ : List (Ty S₀)} {P : Env Γ → Prop} (s : I.smp.Samp)
    (e : Expr O Γ (I.smp.sDom s)) {R : Env Γ → (I.smp.sTy s).denote → Prop}
    (h : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y ∈ support (I.smp.samp s (e.eval ρ)), R ρ y) :
    CSupp w enc A P (.sample s e) R :=
  fun ρ hp hρ y hy => h ρ hp hρ y (gsupp_coins_subset A _ hy)

/-- **`iter` with a loop invariant** `J ρ a`. `J` must imply `ValFitsW` of the accumulator (`hJ`).
It must hold initially, and every body run from `J` must re-establish `J`. -/
theorem CSupp.iter_inv {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} (n : ℕ)
    {e : Expr O Γ t} {body : Comp O I (t :: Γ) t} (J : Env Γ → t.denote → Prop)
    (hJ : ∀ ρ a, J ρ a → ValFitsW w enc t a)
    (h0 : ∀ ρ, P ρ → EnvFitsW w enc ρ → J ρ (e.eval ρ))
    (hb : CSupp w enc A (fun ρ' => P (envTl ρ') ∧ J (envTl ρ') (envHd ρ')) body
      (fun ρ' y => J (envTl ρ') y)) :
    CSupp w enc A P (.iter n e body) J := by
  intro ρ hp hρ y hy
  simp only [wireEval] at hy
  have key : ∀ (m : ℕ) (a : t.denote), J ρ a →
      ∀ z ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) m a), J ρ z := by
    intro m
    induction m with
    | zero =>
      intro a ha z hz
      simp only [iterM] at hz
      rw [mem_gsupp_pure hz]
      exact ha
    | succ m ih =>
      intro a ha z hz
      simp only [iterM] at hz
      obtain ⟨u, hu, hz⟩ := mem_gsupp_bind hz
      exact ih u (hb (.cons a ρ) ⟨hp, ha⟩ ⟨hJ ρ a ha, hρ⟩ u hu) z hz
  exact key n _ (h0 ρ hp hρ) y hy

end Generic

/-! ## §1b. Generic NF support triples (no fits premise; the preferred Track B form) -/

section GenericNF

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

/-- **NF support triple.** Every guarded wire-support point of `c`, started from an environment
satisfying `P`, satisfies `R`. There is no `EnvFitsW` premise, so `bind` needs no fits fact. -/
@[expose] def CSuppNF (A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀} (P : Env Γ → Prop)
    (c : Comp O I Γ t) (R : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → ∀ y ∈ gsupp I A (wireEval c ρ), R ρ y

variable {A : AnsPred I}

/-- `Env (a :: Γ)` eta. -/
theorem env_eta_cons {a : Ty S₀} {Γ : List (Ty S₀)} :
    ∀ ρ : Env (a :: Γ), ρ = .cons (envHd ρ) (envTl ρ)
  | .cons _ _ => rfl

/-- `var .zero` reads `envHd`. -/
theorem eval_v0_envHd {a : Ty S₀} {Γ : List (Ty S₀)} :
    ∀ ρ : Env (a :: Γ), (Expr.var (O := O) .zero : Expr O (a :: Γ) a).eval ρ = envHd ρ
  | .cons _ _ => rfl

/-- NF implies the fits-guarded form. -/
theorem cSupp_of_nf {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Γ : List (Ty S₀)}
    {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    (h : CSuppNF A P c R) : CSupp w enc A P c R :=
  fun ρ hp _ y hy => h ρ hp y hy

/-- Consequence rule. -/
theorem CSuppNF.conseq {Γ : List (Ty S₀)} {t : Ty S₀} {P P' : Env Γ → Prop} {c : Comp O I Γ t}
    {R R' : Env Γ → t.denote → Prop} (h : CSuppNF A P c R) (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) : CSuppNF A P' c R' :=
  fun ρ hp y hy => hR ρ y hp (h ρ (hP ρ hp) y hy)

/-- Conjunction of posts. -/
theorem CSuppNF.and {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R₁ R₂ : Env Γ → t.denote → Prop} (h₁ : CSuppNF A P c R₁) (h₂ : CSuppNF A P c R₂) :
    CSuppNF A P c (fun ρ y => R₁ ρ y ∧ R₂ ρ y) :=
  fun ρ hp y hy => ⟨h₁ ρ hp y hy, h₂ ρ hp y hy⟩

/-- `ret`. -/
theorem CSuppNF.ret {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} (e : Expr O Γ t)
    {R : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    CSuppNF A P (.ret e) R := by
  intro ρ hp y hy
  rw [eq_of_mem_gsupp_retW A hy]
  exact h ρ hp

/-- `bind` (no fits premise). -/
theorem CSuppNF.bind {Γ : List (Ty S₀)} {a b : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) b} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : CSuppNF A P c Ra)
    (hk : CSuppNF A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A P (.bind c k) R := by
  intro ρ hp y hy
  obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  exact hk (.cons x ρ) ⟨hp, hc ρ hp x hx⟩ y hy'

/-- `ite`. -/
theorem CSuppNF.ite {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {b : Expr O Γ .bool}
    {c d : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    (hc : CSuppNF A (fun ρ => P ρ ∧ b.eval ρ = true) c R)
    (hd : CSuppNF A (fun ρ => P ρ ∧ b.eval ρ = false) d R) :
    CSuppNF A P (.ite b c d) R := by
  intro ρ hp y hy
  simp only [wireEval] at hy
  cases hb : b.eval ρ
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
    exact hd ρ ⟨hp, hb⟩ y hy
  · simp only [hb, ↓reduceIte] at hy
    exact hc ρ ⟨hp, hb⟩ y hy

/-- `caseOpt` (no fits premise). -/
theorem CSuppNF.caseOpt {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hn : CSuppNF A (fun ρ => P ρ ∧ e.eval ρ = none) n R)
    (hs : CSuppNF A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) s
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A P (.caseOpt e n s) R := by
  intro ρ hp y hy
  simp only [wireEval] at hy
  rcases hex : e.eval ρ with _ | x
  · simp only [hex] at hy
    exact hn ρ ⟨hp, hex⟩ y hy
  · simp only [hex] at hy
    exact hs (.cons x ρ) ⟨hp, hex⟩ y hy

/-- `caseSum` (no fits premise). -/
theorem CSuppNF.caseSum {Γ : List (Ty S₀)} {a b t : Ty S₀} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hl : CSuppNF A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => R (envTl ρ') y))
    (hr : CSuppNF A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A P (.caseSum e l r) R := by
  intro ρ hp y hy
  simp only [wireEval] at hy
  rcases hex : e.eval ρ with x | x
  · simp only [hex] at hy
    exact hl (.cons x ρ) ⟨hp, hex⟩ y hy
  · simp only [hex] at hy
    exact hr (.cons x ρ) ⟨hp, hex⟩ y hy

/-- `query`: every guarded answer satisfies `A`. -/
theorem CSuppNF.query {Γ : List (Ty S₀)} {P : Env Γ → Prop} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {R : Env Γ → (I.cod g).denote → Prop} (h : ∀ ρ, P ρ → ∀ y, A g (e.eval ρ) y → R ρ y) :
    CSuppNF A P (.query g e) R :=
  fun ρ hp y hy => h ρ hp y (gsupp_query_inr_subset A g (e.eval ρ) hy)

/-- `sample`. -/
theorem CSuppNF.sample {Γ : List (Ty S₀)} {P : Env Γ → Prop} (s : I.smp.Samp)
    (e : Expr O Γ (I.smp.sDom s)) {R : Env Γ → (I.smp.sTy s).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y ∈ support (I.smp.samp s (e.eval ρ)), R ρ y) :
    CSuppNF A P (.sample s e) R :=
  fun ρ hp y hy => h ρ hp y (gsupp_coins_subset A _ hy)

/-- `iter` with a loop invariant `J` (no fits premise). -/
theorem CSuppNF.iter_inv {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} (n : ℕ)
    {e : Expr O Γ t} {body : Comp O I (t :: Γ) t} (J : Env Γ → t.denote → Prop)
    (h0 : ∀ ρ, P ρ → J ρ (e.eval ρ))
    (hb : CSuppNF A (fun ρ' => P (envTl ρ') ∧ J (envTl ρ') (envHd ρ')) body
      (fun ρ' y => J (envTl ρ') y)) :
    CSuppNF A P (.iter n e body) J := by
  intro ρ hp y hy
  simp only [wireEval] at hy
  have key : ∀ (m : ℕ) (a : t.denote), J ρ a →
      ∀ z ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) m a), J ρ z := by
    intro m
    induction m with
    | zero =>
      intro a ha z hz
      simp only [iterM] at hz
      rw [mem_gsupp_pure hz]
      exact ha
    | succ m ih =>
      intro a ha z hz
      simp only [iterM] at hz
      obtain ⟨u, hu, hz⟩ := mem_gsupp_bind hz
      exact ih u (hb (.cons a ρ) ⟨hp, ha⟩ u hu) z hz
  exact key n _ (h0 ρ hp) y hy

/-- **Renaming.** `π` reads the source environment back out of the target one. -/
theorem CSuppNF.renameM {Γ Δ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R : Env Γ → t.denote → Prop} (h : CSuppNF A P c R) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (π : Env Δ → Env Γ) (hπ : ∀ (ρ' : Env Δ) ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (π ρ').get v) :
    CSuppNF A (fun ρ' => P (π ρ')) (c.renameM ξ) (fun ρ' y => R (π ρ') y) := by
  intro ρ' hp y hy
  rw [wireEval_renameM c ξ (π ρ') ρ' (hπ ρ')] at hy
  exact h _ hp y hy

/-- **Weakening** `Comp.wk1`. -/
theorem CSuppNF.wk1 {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R : Env Γ → t.denote → Prop} (h : CSuppNF A P c R) :
    CSuppNF A (fun ρ' : Env (a :: Γ) => P (envTl ρ')) (Comp.wk1 (a := a) c)
      (fun ρ' y => R (envTl ρ') y) :=
  h.renameM (fun ⦃_⦄ v => .succ v) envTl fun ρ' _ _ => by rw [env_eta_cons ρ']; rfl

/-- **Weakening under one binder** (`renameM (liftRen succ)`, as in the `caseOpt_nq` lowerings). -/
theorem CSuppNF.wkUnder {Γ : List (Ty S₀)} {a b t : Ty S₀} {P : Env (a :: Γ) → Prop}
    {c : Comp O I (a :: Γ) t} {R : Env (a :: Γ) → t.denote → Prop} (h : CSuppNF A P c R) :
    CSuppNF A (fun ρ' : Env (a :: b :: Γ) => P (.cons (envHd ρ') (envTl (envTl ρ'))))
      (c.renameM (liftRen (a := a) (fun ⦃_⦄ (v : Var Γ _) => (.succ v : Var (b :: Γ) _))))
      (fun ρ' y => R (.cons (envHd ρ') (envTl (envTl ρ'))) y) :=
  h.renameM _ (fun ρ' => .cons (envHd ρ') (envTl (envTl ρ'))) fun ρ' _ v => by
    rw [env_eta_cons ρ', env_eta_cons (envTl ρ')]
    cases v <;> rfl

end GenericNF

/-! ## §2. `KSupp` (the #66 Track B interface) -/

section Kind

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

/-- **`KSupp`** (#66 Track B interface):
`∀ ρ, P ρ → EnvFitsW w ρ → ∀ y ∈ gsupp I A (wireEval (lowerKindC c) ρ), R ρ y`, with
`I := compKindIface S ℓ Pt MP w hw`, `enc := aEnc ℓ Pt` and any `A : AnsPred I`
(instantiate `A := qcs.A`, `hw := hwPos hWin`). -/
@[expose] def KSupp (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
    ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ), R ρ y

variable {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

/-- `KSupp` is `CSupp` of the lowered computation. -/
theorem kSupp_iff_cSupp {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop} :
    KSupp S ℓ MP w hw A P c R ↔ CSupp w (aEnc ℓ Pt) A P (lowerKindC S ℓ MP w hw c) R :=
  Iff.rfl

/-- Consequence rule. -/
theorem KSupp.conseq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {R R' : Env Γ → t.denote → Prop} (h : KSupp S ℓ MP w hw A P c R)
    (hP : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P ρ) (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) :
    KSupp S ℓ MP w hw A P' c R' :=
  CSupp.conseq (kSupp_iff_cSupp.1 h) hP hR

/-- Conjunction of posts. -/
theorem KSupp.and {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {R₁ R₂ : Env Γ → t.denote → Prop} (h₁ : KSupp S ℓ MP w hw A P c R₁)
    (h₂ : KSupp S ℓ MP w hw A P c R₂) :
    KSupp S ℓ MP w hw A P c (fun ρ y => R₁ ρ y ∧ R₂ ρ y) :=
  CSupp.and (kSupp_iff_cSupp.1 h₁) (kSupp_iff_cSupp.1 h₂)

/-- **`ret` of a pure expression**: the support is `{e.eval ρ}`. -/
theorem KSupp.ret_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hpure : ExprOps IsPureE2EOp e) {R : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → R ρ (e.eval ρ)) :
    KSupp S ℓ MP w hw A P (.ret e) R := by
  refine kSupp_iff_cSupp.2 ?_
  rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw e hpure]
  exact CSupp.ret _ fun ρ hp hρ => by rw [pureifyExpr_eval]; exact h ρ hp hρ

/-- **`bind`** (shape of `lowerKindC_bind`). `hfit` is the support-fits fact for `c` (Track A),
needed to form `EnvFitsW (x :: ρ)`. -/
theorem KSupp.bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ a}
    {k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : KSupp S ℓ MP w hw A P c Ra)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ x ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ),
        ValFitsW w (aEnc ℓ Pt) a x)
    (hk : KSupp S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    KSupp S ℓ MP w hw A P (.bind c k) R := by
  refine kSupp_iff_cSupp.2 ?_
  rw [lowerKindC_bind]
  exact CSupp.bind (kSupp_iff_cSupp.1 hc) hfit (kSupp_iff_cSupp.1 hk)

/-- `bind`, where the first post already implies `ValFitsW`. -/
theorem KSupp.bind_fitsPost {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ a}
    {k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : KSupp S ℓ MP w hw A P c Ra) (hRa : ∀ ρ x, Ra ρ x → ValFitsW w (aEnc ℓ Pt) a x)
    (hk : KSupp S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    KSupp S ℓ MP w hw A P (.bind c k) R :=
  hc.bind (fun ρ hp hρ x hx => hRa ρ x (hc ρ hp hρ x hx)) hk

end Kind

/-! ## §3. `KSuppNF` / `KESuppNF` (NF Track B interface, preferred) -/

section KindNF

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the source interface (section-variable capture). -/
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

/-- **`KSuppNF`** (NF #66 Track B interface):
`∀ ρ, P ρ → ∀ y ∈ gsupp I A (wireEval (lowerKindC c) ρ), R ρ y`, with
`I := compKindIface S ℓ Pt MP w hw` and any `A : AnsPred I`. -/
@[expose] def KSuppNF (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ →
    ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ), R ρ y

/-- **`KESuppNF`**: the NF support triple of an expression, i.e. of `lowerKindE e`
(`= KSuppNF P (.ret e) R`). -/
@[expose] def KESuppNF (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  KSuppNF S ℓ MP w hw A P (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt) e) R

variable {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

theorem kSuppNF_iff_cSuppNF {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp KO KI Γ t} {R : Env Γ → t.denote → Prop} :
    KSuppNF S ℓ MP w hw A P c R ↔ CSuppNF A P (lowerKindC S ℓ MP w hw c) R :=
  Iff.rfl

theorem kESuppNF_iff_cSuppNF {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr KO Γ t} {R : Env Γ → t.denote → Prop} :
    KESuppNF S ℓ MP w hw A P e R ↔ CSuppNF A P (lowerKindE S ℓ MP w hw e) R :=
  Iff.rfl

/-- NF implies the fits-guarded `KSupp`. -/
theorem kSupp_of_nf {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp KO KI Γ t} {R : Env Γ → t.denote → Prop}
    (h : KSuppNF S ℓ MP w hw A P c R) : KSupp S ℓ MP w hw A P c R :=
  cSupp_of_nf (kSuppNF_iff_cSuppNF.1 h)

theorem KSuppNF.conseq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop} {c : Comp KO KI Γ t} {R R' : Env Γ → t.denote → Prop}
    (h : KSuppNF S ℓ MP w hw A P c R) (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) : KSuppNF S ℓ MP w hw A P' c R' :=
  CSuppNF.conseq (kSuppNF_iff_cSuppNF.1 h) hP hR

theorem KSuppNF.and {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp KO KI Γ t} {R₁ R₂ : Env Γ → t.denote → Prop}
    (h₁ : KSuppNF S ℓ MP w hw A P c R₁) (h₂ : KSuppNF S ℓ MP w hw A P c R₂) :
    KSuppNF S ℓ MP w hw A P c (fun ρ y => R₁ ρ y ∧ R₂ ρ y) :=
  CSuppNF.and (kSuppNF_iff_cSuppNF.1 h₁) (kSuppNF_iff_cSuppNF.1 h₂)

/-- `ret` of a pure expression. -/
theorem KSuppNF.ret_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr KO Γ t) (hpure : ExprOps IsPureE2EOp e)
    {R : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    KSuppNF S ℓ MP w hw A P (Comp.ret (I := KI) e) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw e hpure]
  exact CSuppNF.ret _ fun ρ hp => by rw [pureifyExpr_eval]; exact h ρ hp

/-- `bind` (no fits premise). -/
theorem KSuppNF.bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp KO KI Γ a} {k : Comp KO KI (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : KSuppNF S ℓ MP w hw A P c Ra)
    (hk : KSuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    KSuppNF S ℓ MP w hw A P (.bind c k) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_bind]
  exact CSuppNF.bind (kSuppNF_iff_cSuppNF.1 hc) (kSuppNF_iff_cSuppNF.1 hk)

/-- `ite` with a pure condition. -/
theorem KSuppNF.ite_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (b : Expr KO Γ .bool) (hb : ExprOps IsPureE2EOp b) {c d : Comp KO KI Γ t}
    {R : Env Γ → t.denote → Prop}
    (hc : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ b.eval ρ = true) c R)
    (hd : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ b.eval ρ = false) d R) :
    KSuppNF S ℓ MP w hw A P (.ite b c d) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_ite_pure S ℓ MP w hw b c d hb]
  exact CSuppNF.ite (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hc)
    (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hd)

/-- `caseOpt` with a pure scrutinee. -/
theorem KSuppNF.caseOpt_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr KO Γ (.opt a)) (he : ExprOps IsPureE2EOp e)
    {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hn : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ e.eval ρ = none) n R)
    (hs : KSuppNF S ℓ MP w hw A
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) s
      (fun ρ' y => R (envTl ρ') y)) :
    KSuppNF S ℓ MP w hw A P (.caseOpt e n s) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_caseOpt_pure S ℓ MP w hw e n s he]
  exact CSuppNF.caseOpt (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hn)
    (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hs)

/-- `caseSum` with a pure scrutinee. -/
theorem KSuppNF.caseSum_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr KO Γ (.sum a b)) (he : ExprOps IsPureE2EOp e)
    {l : Comp KO KI (a :: Γ) t} {r : Comp KO KI (b :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hl : KSuppNF S ℓ MP w hw A
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => R (envTl ρ') y))
    (hr : KSuppNF S ℓ MP w hw A
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => R (envTl ρ') y)) :
    KSuppNF S ℓ MP w hw A P (.caseSum e l r) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_caseSum_pure S ℓ MP w hw e l r he]
  exact CSuppNF.caseSum (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hl)
    (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hr)

/-- Source `query` with a pure argument: lowered to tag `.inl (.inr (.inr g))`. -/
theorem KSuppNF.query_pure {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (g : (KI).Tag)
    (e : Expr KO Γ ((KI).dom g)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).cod g).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y, A (.inl (.inr (.inr g))) (e.eval ρ) y → R ρ y) :
    KSuppNF S ℓ MP w hw A P (.query g e) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_query_pure S ℓ MP w hw g e he]
  exact CSuppNF.query _ _ fun ρ hp y hy =>
    h ρ hp y (Eq.mp (congrArg (fun z => A (.inl (.inr (.inr g))) z y) (pureifyExpr_eval e he ρ)) hy)

/-- `iter` with a pure seed and a loop invariant. -/
theorem KSuppNF.iter_inv_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (n : ℕ) (e : Expr KO Γ t) (he : ExprOps IsPureE2EOp e)
    {body : Comp KO KI (t :: Γ) t} (J : Env Γ → t.denote → Prop)
    (h0 : ∀ ρ, P ρ → J ρ (e.eval ρ))
    (hb : KSuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ J (envTl ρ') (envHd ρ')) body
      (fun ρ' y => J (envTl ρ') y)) :
    KSuppNF S ℓ MP w hw A P (.iter n e body) J := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_iter_pure S ℓ MP w hw n e body he]
  exact CSuppNF.iter_inv n J (fun ρ hp => by rw [pureifyExpr_eval]; exact h0 ρ hp)
    (kSuppNF_iff_cSuppNF.1 hb)

/-- `ite` whose condition may contain tabled ops (`qFree … b = false`, `lowerKindC_ite_nq`).
`Rb` is the condition's support post. -/
theorem KSuppNF.ite_nq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (b : Expr KO Γ .bool) (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b = false)
    {c d : Comp KO KI Γ t} {Rb : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop}
    (hb : KESuppNF S ℓ MP w hw A P b Rb)
    (hc : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rb ρ true) c R)
    (hd : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rb ρ false) d R) :
    KSuppNF S ℓ MP w hw A P (.ite b c d) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_ite_nq S ℓ MP w hw b c d hq]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 hb) (CSuppNF.ite ?_ ?_)
  · refine (kSuppNF_iff_cSuppNF.1 hc).wk1.conseq (fun ρ' hp => ⟨hp.1.1, ?_⟩) fun _ _ _ h => h
    have h2 := hp.2
    rw [eval_v0_envHd] at h2
    exact h2 ▸ hp.1.2
  · refine (kSuppNF_iff_cSuppNF.1 hd).wk1.conseq (fun ρ' hp => ⟨hp.1.1, ?_⟩) fun _ _ _ h => h
    have h2 := hp.2
    rw [eval_v0_envHd] at h2
    exact h2 ▸ hp.1.2

/-- `caseOpt` whose scrutinee may contain tabled ops (`lowerKindC_caseOpt_nq`). `Re` is the
scrutinee's support post. -/
theorem KSuppNF.caseOpt_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr KO Γ (.opt a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = false)
    {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t} {Re : Env Γ → Option a.denote → Prop}
    {R : Env Γ → t.denote → Prop}
    (he : KESuppNF S ℓ MP w hw A P e Re)
    (hn : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Re ρ none) n R)
    (hs : KSuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) :
    KSuppNF S ℓ MP w hw A P (.caseOpt e n s) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_caseOpt_nq S ℓ MP w hw e n s hq]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 he) (CSuppNF.caseOpt ?_ ?_)
  · refine (kSuppNF_iff_cSuppNF.1 hn).wk1.conseq (fun ρ' hp => ⟨hp.1.1, ?_⟩) fun _ _ _ h => h
    have h2 := hp.2
    rw [eval_v0_envHd] at h2
    exact h2 ▸ hp.1.2
  · refine (kSuppNF_iff_cSuppNF.1 hs).wkUnder.conseq (fun ρ'' hp => ⟨hp.1.1, ?_⟩)
      fun _ _ _ h => h
    have h2 := hp.2
    rw [eval_v0_envHd] at h2
    exact h2 ▸ hp.1.2

/-! ### Expression level (`KESuppNF`) -/

theorem KESuppNF.conseq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop} {e : Expr KO Γ t} {R R' : Env Γ → t.denote → Prop}
    (h : KESuppNF S ℓ MP w hw A P e R) (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) : KESuppNF S ℓ MP w hw A P' e R' :=
  KSuppNF.conseq h hP hR

theorem KESuppNF.and {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr KO Γ t} {R₁ R₂ : Env Γ → t.denote → Prop}
    (h₁ : KESuppNF S ℓ MP w hw A P e R₁) (h₂ : KESuppNF S ℓ MP w hw A P e R₂) :
    KESuppNF S ℓ MP w hw A P e (fun ρ y => R₁ ρ y ∧ R₂ ρ y) :=
  KSuppNF.and h₁ h₂

/-- A pure expression: the support is `{e.eval ρ}`. -/
theorem KESuppNF.pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr KO Γ t) (hpure : ExprOps IsPureE2EOp e)
    {R : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    KESuppNF S ℓ MP w hw A P e R :=
  KSuppNF.ret_pure e hpure h

/-- `letE` (`lowerKindE_letE_nq`). -/
theorem KESuppNF.letE_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ea : Expr KO Γ a) (eb : Expr KO (a :: Γ) b)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.letE ea eb) = false)
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea Ra)
    (hb : KESuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) eb
      (fun ρ' y => R (envTl ρ') y)) :
    KESuppNF S ℓ MP w hw A P (.letE ea eb) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindE_letE_nq S ℓ MP w hw ea eb hq]
  exact CSuppNF.bind (kESuppNF_iff_cSuppNF.1 ha) (kESuppNF_iff_cSuppNF.1 hb)

/-- Expression `ite` (`lowerKindE_ite_nq`). -/
theorem KESuppNF.ite_nq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ec : Expr KO Γ .bool) (ea eb : Expr KO Γ t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.ite ec ea eb) = false)
    {Rc : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop}
    (hc : KESuppNF S ℓ MP w hw A P ec Rc)
    (ha : KESuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rc ρ true) ea R)
    (hb : KESuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rc ρ false) eb R) :
    KESuppNF S ℓ MP w hw A P (.ite ec ea eb) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindE_ite_nq S ℓ MP w hw ec ea eb hq]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 hc) (CSuppNF.ite ?_ ?_)
  · refine (kESuppNF_iff_cSuppNF.1 ha).wk1.conseq (fun ρ' hp => ⟨hp.1.1, ?_⟩) fun _ _ _ h => h
    have h2 := hp.2
    rw [eval_v0_envHd] at h2
    exact h2 ▸ hp.1.2
  · refine (kESuppNF_iff_cSuppNF.1 hb).wk1.conseq (fun ρ' hp => ⟨hp.1.1, ?_⟩) fun _ _ _ h => h
    have h2 := hp.2
    rw [eval_v0_envHd] at h2
    exact h2 ▸ hp.1.2

/-- Expression `caseOpt` (`lowerKindE_caseOpt_nq`). -/
theorem KESuppNF.caseOpt_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ee : Expr KO Γ (.opt a)) (en : Expr KO Γ t) (es : Expr KO (a :: Γ) t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseOpt ee en es) = false)
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop}
    (he : KESuppNF S ℓ MP w hw A P ee Re)
    (hn : KESuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Re ρ none) en R)
    (hs : KESuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) es
      (fun ρ' y => R (envTl ρ') y)) :
    KESuppNF S ℓ MP w hw A P (.caseOpt ee en es) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindE_caseOpt_nq S ℓ MP w hw ee en es hq]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 he) (CSuppNF.caseOpt ?_ ?_)
  · refine (kESuppNF_iff_cSuppNF.1 hn).wk1.conseq (fun ρ' hp => ⟨hp.1.1, ?_⟩) fun _ _ _ h => h
    have h2 := hp.2
    rw [eval_v0_envHd] at h2
    exact h2 ▸ hp.1.2
  · refine (kESuppNF_iff_cSuppNF.1 hs).wkUnder.conseq (fun ρ'' hp => ⟨hp.1.1, ?_⟩)
      fun _ _ _ h => h
    have h2 := hp.2
    rw [eval_v0_envHd] at h2
    exact h2 ▸ hp.1.2

/-- The lowered query tag of tabled op `o` (`.inl (.inl ⟨o, ho⟩)` of `compKindIface`). -/
@[expose] def kOpTag (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) :
    (compKindIface S ℓ Pt MP w hw).Tag :=
  Sum.inl (Sum.inl (Subtype.mk o ho))

/-- **Tabled op** (`lowerKindE_tabledOp`): the argument's support post `Ra`, then an arbitrary
answer `y` subject only to `A` at tag `kOpTag o ho`, then the table's pure post-expression. -/
theorem KESuppNF.tabledOp {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (o : (KO).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (a : Expr KO Γ ((KO).dom o))
    (hpost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ))
    {Ra : Env Γ → ((KO).dom o).denote → Prop} {R : Env Γ → ((KO).cod o).denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P a Ra)
    (h : ∀ ρ x, P ρ → Ra ρ x → ∀ y, A (kOpTag S ℓ MP w hw o ho) x y →
      R ρ ((((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ).eval (.cons y (.cons x ρ)))) :
    KESuppNF S ℓ MP w hw A P (.op o a) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindE_tabledOp S ℓ MP w hw o ho a hpost]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 ha)
    (CSuppNF.bind (Ra := fun ρ' y => A (kOpTag S ℓ MP w hw o ho) (envHd ρ') y)
      (CSuppNF.query _ _ fun ρ' _ y hy => Eq.mp
        (congrArg (fun z => A (kOpTag S ℓ MP w hw o ho) z y) (eval_v0_envHd ρ')) hy)
      (CSuppNF.ret _ fun ρ'' hp => ?_))
  match ρ'', hp with
  | .cons y (.cons x ρ), hp =>
    exact (congrArg (R ρ) (pureifyExpr_eval _ hpost _)).mpr (h ρ x hp.1.1 hp.1.2 y hp.2)

end KindNF

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
