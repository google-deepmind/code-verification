/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`gsupp`, `wireEval`, `EnvFitsW`, `AnsPred` in exported `KSupp`/`CSuppNF`)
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
# Generic `KSupp` / `KSuppNF` support-triple combinators (`HaltedKindKSupp`, #66 Track B)

Untrusted, proofs only. Semantic support triples (`CSuppNF`, `KSupp`, `KSuppNF`, `KESuppNF`)
and their structural combinators for the generic `KindOK` route.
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
open WordRAM.Compile.CodeSizeDepth (ExprOps)
open WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open WordRAM.Native.PqLay (aEnc)
open WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open ReductionDsl.OpQuery (qFree)
open ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Inst1 (compKindIface)
open PureifyOps (IsPureE2EOp)
open HaltedKindSimBase (KindOK KindOK.bind KindOK.caseOpt KindOK.caseSum KindOK.conseq
  KindOK.ite KindOK.iter KindOK.query KindOK.renameM KindOK.ret KindOK.sample lowerKindC
  lowerKindC_bind lowerKindC_caseOpt_nq lowerKindC_caseOpt_pure lowerKindC_caseSum_pure
  lowerKindC_ite_nq lowerKindC_ite_pure lowerKindC_query_pure lowerKindC_ret lowerKindE
  lowerKindE_caseOpt_nq lowerKindE_ite_nq lowerKindE_pure lowerKindE_tabledOp pureifyExpr_eval)

section GenericNF

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

/-- **NF support triple.** Every guarded wire-support point of `c`, started from an environment
satisfying `P`, satisfies `R`. -/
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

theorem CSuppNF.conseq {Γ : List (Ty S₀)} {t : Ty S₀} {P P' : Env Γ → Prop} {c : Comp O I Γ t}
    {R R' : Env Γ → t.denote → Prop} (h : CSuppNF A P c R) (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) : CSuppNF A P' c R' :=
  fun ρ hp y hy => hR ρ y hp (h ρ (hP ρ hp) y hy)

theorem CSuppNF.and {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R₁ R₂ : Env Γ → t.denote → Prop} (h₁ : CSuppNF A P c R₁) (h₂ : CSuppNF A P c R₂) :
    CSuppNF A P c (fun ρ y => R₁ ρ y ∧ R₂ ρ y) :=
  fun ρ hp y hy => ⟨h₁ ρ hp y hy, h₂ ρ hp y hy⟩

theorem CSuppNF.ret {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} (e : Expr O Γ t)
    {R : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    CSuppNF A P (.ret e) R :=
  fun ρ hp _ hy => eq_of_mem_gsupp_retW A hy ▸ h ρ hp

theorem CSuppNF.bind {Γ : List (Ty S₀)} {a b : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) b} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : CSuppNF A P c Ra)
    (hk : CSuppNF A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A P (.bind c k) R := fun ρ hp y hy => by
  obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  exact hk (.cons x ρ) ⟨hp, hc ρ hp x hx⟩ y hy'

theorem CSuppNF.ite {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {b : Expr O Γ .bool}
    {c d : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    (hc : CSuppNF A (fun ρ => P ρ ∧ b.eval ρ = true) c R)
    (hd : CSuppNF A (fun ρ => P ρ ∧ b.eval ρ = false) d R) :
    CSuppNF A P (.ite b c d) R := fun ρ hp y hy => by
  simp only [wireEval] at hy
  cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
  · exact hd ρ ⟨hp, hb⟩ y hy
  · exact hc ρ ⟨hp, hb⟩ y hy

theorem CSuppNF.caseOpt {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hn : CSuppNF A (fun ρ => P ρ ∧ e.eval ρ = none) n R)
    (hs : CSuppNF A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) s
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A P (.caseOpt e n s) R := fun ρ hp y hy => by
  simp only [wireEval] at hy
  rcases hex : e.eval ρ with _ | x <;> simp only [hex] at hy
  · exact hn ρ ⟨hp, hex⟩ y hy
  · exact hs (.cons x ρ) ⟨hp, hex⟩ y hy

theorem CSuppNF.caseSum {Γ : List (Ty S₀)} {a b t : Ty S₀} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hl : CSuppNF A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => R (envTl ρ') y))
    (hr : CSuppNF A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A P (.caseSum e l r) R := fun ρ hp y hy => by
  simp only [wireEval] at hy
  rcases hex : e.eval ρ with x | x <;> simp only [hex] at hy
  · exact hl (.cons x ρ) ⟨hp, hex⟩ y hy
  · exact hr (.cons x ρ) ⟨hp, hex⟩ y hy

theorem CSuppNF.query {Γ : List (Ty S₀)} {P : Env Γ → Prop} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {R : Env Γ → (I.cod g).denote → Prop} (h : ∀ ρ, P ρ → ∀ y, A g (e.eval ρ) y → R ρ y) :
    CSuppNF A P (.query g e) R :=
  fun ρ hp y hy => h ρ hp y (gsupp_query_inr_subset A g (e.eval ρ) hy)

theorem CSuppNF.sample {Γ : List (Ty S₀)} {P : Env Γ → Prop} (s : I.smp.Samp)
    (e : Expr O Γ (I.smp.sDom s)) {R : Env Γ → (I.smp.sTy s).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y ∈ support (I.smp.samp s (e.eval ρ)), R ρ y) :
    CSuppNF A P (.sample s e) R :=
  fun ρ hp y hy => h ρ hp y (gsupp_coins_subset A _ hy)

theorem CSuppNF.iter_inv {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} (n : ℕ)
    {e : Expr O Γ t} {body : Comp O I (t :: Γ) t} (J : Env Γ → t.denote → Prop)
    (h0 : ∀ ρ, P ρ → J ρ (e.eval ρ))
    (hb : CSuppNF A (fun ρ' => P (envTl ρ') ∧ J (envTl ρ') (envHd ρ')) body
      (fun ρ' y => J (envTl ρ') y)) :
    CSuppNF A P (.iter n e body) J := fun ρ hp y hy => by
  simp only [wireEval] at hy
  have key : ∀ (m : ℕ) (a : t.denote), J ρ a →
      ∀ z ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) m a), J ρ z := by
    intro m; induction m with
    | zero => intro a ha z hz; exact mem_gsupp_pure hz ▸ ha
    | succ m ih =>
      intro a ha z hz; obtain ⟨u, hu, hz⟩ := mem_gsupp_bind hz
      exact ih u (hb (.cons a ρ) ⟨hp, ha⟩ u hu) z hz
  exact key n _ (h0 ρ hp) y hy

theorem CSuppNF.renameM {Γ Δ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R : Env Γ → t.denote → Prop} (h : CSuppNF A P c R) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (π : Env Δ → Env Γ) (hπ : ∀ (ρ' : Env Δ) ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (π ρ').get v) :
    CSuppNF A (fun ρ' => P (π ρ')) (c.renameM ξ) (fun ρ' y => R (π ρ') y) := fun ρ' hp y hy => by
  rw [wireEval_renameM c ξ (π ρ') ρ' (hπ ρ')] at hy; exact h _ hp y hy

theorem CSuppNF.wk1 {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R : Env Γ → t.denote → Prop} (h : CSuppNF A P c R) :
    CSuppNF A (fun ρ' : Env (a :: Γ) => P (envTl ρ')) (Comp.wk1 (a := a) c)
      (fun ρ' y => R (envTl ρ') y) :=
  h.renameM (fun ⦃_⦄ v => .succ v) envTl fun ρ' _ _ => by rw [env_eta_cons ρ']; rfl

theorem CSuppNF.wkUnder {Γ : List (Ty S₀)} {a b t : Ty S₀} {P : Env (a :: Γ) → Prop}
    {c : Comp O I (a :: Γ) t} {R : Env (a :: Γ) → t.denote → Prop} (h : CSuppNF A P c R) :
    CSuppNF A (fun ρ' : Env (a :: b :: Γ) => P (.cons (envHd ρ') (envTl (envTl ρ'))))
      (c.renameM (liftRen (a := a) (fun ⦃_⦄ (v : Var Γ _) => (.succ v : Var (b :: Γ) _))))
      (fun ρ' y => R (.cons (envHd ρ') (envTl (envTl ρ'))) y) :=
  h.renameM _ (fun ρ' => .cons (envHd ρ') (envTl (envTl ρ'))) fun ρ' _ v => by
    rw [env_eta_cons ρ', env_eta_cons (envTl ρ')]; cases v <;> rfl

private theorem CSuppNF.wk1_v0 {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop}
    {Ra : Env Γ → a.denote → Prop} {v : a.denote} {c : Comp O I Γ t} {R : Env Γ → t.denote → Prop}
    (h : CSuppNF A (fun ρ => P ρ ∧ Ra ρ v) c R) :
    CSuppNF A (fun ρ' : Env (a :: Γ) => (P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) ∧
      (Expr.var (O := O) .zero).eval ρ' = v) (Comp.wk1 (a := a) c) (fun ρ' y => R (envTl ρ') y) :=
  h.wk1.conseq (fun _ hp => ⟨hp.1.1, (eval_v0_envHd _ ▸ hp.2) ▸ hp.1.2⟩) (fun _ _ _ h => h)

private theorem CSuppNF.wkUnder_v0 {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop}
    {Re : Env Γ → Option a.denote → Prop} {s : Comp O I (a :: Γ) t} {R : Env Γ → t.denote → Prop}
    (h : CSuppNF A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) :
    CSuppNF A (fun ρ'' : Env (a :: .opt a :: Γ) =>
      (P (envTl (envTl ρ'')) ∧ Re (envTl (envTl ρ'')) (envHd (envTl ρ''))) ∧
      (Expr.var (O := O) .zero).eval (envTl ρ'') = some (envHd ρ''))
      (s.renameM (liftRen (a := a) (fun ⦃_⦄ (v : Var Γ _) => (.succ v : Var (.opt a :: Γ) _))))
      (fun ρ'' y => R (envTl (envTl ρ'')) y) :=
  h.wkUnder.conseq (fun _ hp => ⟨hp.1.1, (eval_v0_envHd _ ▸ hp.2) ▸ hp.1.2⟩) (fun _ _ _ h => h)

end GenericNF

section Kind

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
set_option hygiene false in
local notation "AT" => Ty (atomicSig ℓ Pt)

/-- **`KSupp`** (#66 Track B interface). -/
@[expose] def KSupp (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
    ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ), R ρ y

theorem KSupp.bind {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ a} {k : Comp KO KI (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : KSupp S ℓ MP w hw A P c Ra)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ x ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ),
        ValFitsW w (aEnc ℓ Pt) a x)
    (hk : KSupp S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    KSupp S ℓ MP w hw A P (.bind c k) R := fun ρ hp hρ y hy => by
  rw [lowerKindC_bind] at hy
  obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
  exact hk (.cons x ρ) ⟨hp, hc ρ hp hρ x hx⟩ ⟨hfit ρ hp hρ x hx, hρ⟩ y hy'

/-- **`KSuppNF`** (NF #66 Track B interface). -/
@[expose] def KSuppNF (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ →
    ∀ y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c) ρ), R ρ y

/-- **`KESuppNF`**: the NF support triple of an expression (`= KSuppNF P (.ret e) R`). -/
@[expose] def KESuppNF (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (R : Env Γ → t.denote → Prop) : Prop :=
  KSuppNF S ℓ MP w hw A P (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt) e) R

variable {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
local notation "KS" => KSuppNF S ℓ MP w hw A
set_option hygiene false in
local notation "KES" => KESuppNF S ℓ MP w hw A

theorem kSuppNF_iff_cSuppNF {Γ : List AT} {t : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R : Env Γ → t.denote → Prop} : KS P c R ↔ CSuppNF A P (lowerKindC S ℓ MP w hw c) R := Iff.rfl

theorem kESuppNF_iff_cSuppNF {Γ : List AT} {t : AT} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} : KES P e R ↔ CSuppNF A P (lowerKindE S ℓ MP w hw e) R := Iff.rfl

theorem kSupp_of_nf {Γ : List AT} {t : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R : Env Γ → t.denote → Prop} (h : KS P c R) : KSupp S ℓ MP w hw A P c R :=
  fun ρ hp _ y hy => h ρ hp y hy

theorem KSuppNF.conseq {Γ : List AT} {t : AT} {P P' : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R R' : Env Γ → t.denote → Prop} (h : KS P c R) (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) : KS P' c R' := CSuppNF.conseq h hP hR

theorem KSuppNF.and {Γ : List AT} {t : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R₁ R₂ : Env Γ → t.denote → Prop} (h₁ : KS P c R₁) (h₂ : KS P c R₂) :
    KS P c (fun ρ y => R₁ ρ y ∧ R₂ ρ y) := CSuppNF.and h₁ h₂

theorem KSuppNF.ret_pure {Γ : List AT} {t : AT} {P : Env Γ → Prop} (e : Expr KO Γ t)
    (hpure : ExprOps IsPureE2EOp e) {R : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) : KS P (Comp.ret (I := KI) e) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_ret, lowerKindE_pure S ℓ MP w hw e hpure]
  exact CSuppNF.ret _ fun ρ hp => pureifyExpr_eval e hpure ρ ▸ h ρ hp

theorem KSuppNF.true_post {Γ : List AT} {t : AT} {P : Env Γ → Prop} (c : Comp KO KI Γ t) :
    KS P c (fun _ _ => True) := fun _ _ _ _ => _root_.trivial

theorem KESuppNF.true_post {Γ : List AT} {t : AT} {P : Env Γ → Prop} (e : Expr KO Γ t) :
    KES P e (fun _ _ => True) := fun _ _ _ _ => _root_.trivial

theorem KSuppNF.bind {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ a}
    {k : Comp KO KI (a :: Γ) b} {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : KS P c Ra)
    (hk : KS (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k (fun ρ' y => R (envTl ρ') y)) :
    KS P (.bind c k) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_bind]
  exact CSuppNF.bind hc hk

theorem KSuppNF.ite_pure {Γ : List AT} {t : AT} {P : Env Γ → Prop} (b : Expr KO Γ .bool)
    (hb : ExprOps IsPureE2EOp b) {c d : Comp KO KI Γ t} {R : Env Γ → t.denote → Prop}
    (hc : KS (fun ρ => P ρ ∧ b.eval ρ = true) c R)
    (hd : KS (fun ρ => P ρ ∧ b.eval ρ = false) d R) : KS P (.ite b c d) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_ite_pure S ℓ MP w hw b c d hb]
  exact CSuppNF.ite (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hc)
    (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hd)

theorem KSuppNF.caseOpt_pure {Γ : List AT} {a t : AT} {P : Env Γ → Prop} (e : Expr KO Γ (.opt a))
    (he : ExprOps IsPureE2EOp e) {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t}
    {R : Env Γ → t.denote → Prop} (hn : KS (fun ρ => P ρ ∧ e.eval ρ = none) n R)
    (hs : KS (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ')) s
      (fun ρ' y => R (envTl ρ') y)) : KS P (.caseOpt e n s) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_caseOpt_pure S ℓ MP w hw e n s he]
  exact CSuppNF.caseOpt (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hn)
    (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hs)

theorem KSuppNF.caseSum_pure {Γ : List AT} {a b t : AT} {P : Env Γ → Prop}
    (e : Expr KO Γ (.sum a b)) (he : ExprOps IsPureE2EOp e) {l : Comp KO KI (a :: Γ) t}
    {r : Comp KO KI (b :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hl : KS (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => R (envTl ρ') y))
    (hr : KS (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => R (envTl ρ') y)) : KS P (.caseSum e l r) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_caseSum_pure S ℓ MP w hw e l r he]
  exact CSuppNF.caseSum (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hl)
    (by simpa only [pureifyExpr_eval] using kSuppNF_iff_cSuppNF.1 hr)

theorem KSuppNF.query_pure {Γ : List AT} {P : Env Γ → Prop} (g : (KI).Tag)
    (e : Expr KO Γ ((KI).dom g)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).cod g).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y, A (.inl (.inr (.inr g))) (e.eval ρ) y → R ρ y) : KS P (.query g e) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_query_pure S ℓ MP w hw g e he]
  exact CSuppNF.query _ _ fun ρ hp y hy => h ρ hp y (pureifyExpr_eval e he ρ ▸ hy)

theorem KSuppNF.ite_nq {Γ : List AT} {t : AT} {P : Env Γ → Prop} (b : Expr KO Γ .bool)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b = false) {c d : Comp KO KI Γ t}
    {Rb : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop} (hb : KES P b Rb)
    (hc : KS (fun ρ => P ρ ∧ Rb ρ true) c R) (hd : KS (fun ρ => P ρ ∧ Rb ρ false) d R) :
    KS P (.ite b c d) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_ite_nq S ℓ MP w hw b c d hq]
  exact CSuppNF.bind hb (CSuppNF.ite (CSuppNF.wk1_v0 hc) (CSuppNF.wk1_v0 hd))

theorem KSuppNF.caseOpt_nq {Γ : List AT} {a t : AT} {P : Env Γ → Prop} (e : Expr KO Γ (.opt a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = false) {n : Comp KO KI Γ t}
    {s : Comp KO KI (a :: Γ) t} {Re : Env Γ → Option a.denote → Prop}
    {R : Env Γ → t.denote → Prop} (he : KES P e Re) (hn : KS (fun ρ => P ρ ∧ Re ρ none) n R)
    (hs : KS (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) : KS P (.caseOpt e n s) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_; rw [lowerKindC_caseOpt_nq S ℓ MP w hw e n s hq]
  exact CSuppNF.bind he (CSuppNF.caseOpt (CSuppNF.wk1_v0 hn) (CSuppNF.wkUnder_v0 hs))

theorem KESuppNF.conseq {Γ : List AT} {t : AT} {P P' : Env Γ → Prop} {e : Expr KO Γ t}
    {R R' : Env Γ → t.denote → Prop} (h : KES P e R) (hP : ∀ ρ, P' ρ → P ρ)
    (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) : KES P' e R' := KSuppNF.conseq h hP hR

theorem KESuppNF.and {Γ : List AT} {t : AT} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R₁ R₂ : Env Γ → t.denote → Prop} (h₁ : KES P e R₁) (h₂ : KES P e R₂) :
    KES P e (fun ρ y => R₁ ρ y ∧ R₂ ρ y) := KSuppNF.and h₁ h₂

theorem KESuppNF.pure {Γ : List AT} {t : AT} {P : Env Γ → Prop} (e : Expr KO Γ t)
    (hpure : ExprOps IsPureE2EOp e) {R : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) : KES P e R := KSuppNF.ret_pure e hpure h

theorem KESuppNF.ite_nq {Γ : List AT} {t : AT} {P : Env Γ → Prop} (ec : Expr KO Γ .bool)
    (ea eb : Expr KO Γ t) (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.ite ec ea eb) = false)
    {Rc : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop} (hc : KES P ec Rc)
    (ha : KES (fun ρ => P ρ ∧ Rc ρ true) ea R) (hb : KES (fun ρ => P ρ ∧ Rc ρ false) eb R) :
    KES P (.ite ec ea eb) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_; rw [lowerKindE_ite_nq S ℓ MP w hw ec ea eb hq]
  exact CSuppNF.bind hc (CSuppNF.ite (CSuppNF.wk1_v0 ha) (CSuppNF.wk1_v0 hb))

theorem KESuppNF.caseOpt_nq {Γ : List AT} {a t : AT} {P : Env Γ → Prop} (ee : Expr KO Γ (.opt a))
    (en : Expr KO Γ t) (es : Expr KO (a :: Γ) t)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseOpt ee en es) = false)
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop} (he : KES P ee Re)
    (hn : KES (fun ρ => P ρ ∧ Re ρ none) en R)
    (hs : KES (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) es
      (fun ρ' y => R (envTl ρ') y)) : KES P (.caseOpt ee en es) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_; rw [lowerKindE_caseOpt_nq S ℓ MP w hw ee en es hq]
  exact CSuppNF.bind he (CSuppNF.caseOpt (CSuppNF.wk1_v0 hn) (CSuppNF.wkUnder_v0 hs))

/-- The lowered query tag of tabled op `o` (`.inl (.inl ⟨o, ho⟩)` of `compKindIface`). -/
@[expose] def kOpTag (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) :
    (compKindIface S ℓ Pt MP w hw).Tag :=
  Sum.inl (Sum.inl (Subtype.mk o ho))

theorem KESuppNF.tabledOp {Γ : List AT} {P : Env Γ → Prop} (o : (KO).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (a : Expr KO Γ ((KO).dom o))
    (hpost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ))
    {Ra : Env Γ → ((KO).dom o).denote → Prop} {R : Env Γ → ((KO).cod o).denote → Prop}
    (ha : KES P a Ra)
    (h : ∀ ρ x, P ρ → Ra ρ x → ∀ y, A (kOpTag S ℓ MP w hw o ho) x y →
      R ρ ((((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ).eval (.cons y (.cons x ρ)))) :
    KES P (.op o a) R := by
  refine kESuppNF_iff_cSuppNF.2 ?_; rw [lowerKindE_tabledOp S ℓ MP w hw o ho a hpost]
  refine CSuppNF.bind ha
    (CSuppNF.bind (Ra := fun ρ' y => A (kOpTag S ℓ MP w hw o ho) (envHd ρ') y)
      (CSuppNF.query _ _ fun ρ' _ y hy => eval_v0_envHd ρ' ▸ hy)
      (CSuppNF.ret _ fun ρ'' hp => ?_))
  match ρ'', hp with
  | .cons y (.cons x ρ), hp =>
    exact (congrArg (R ρ) (pureifyExpr_eval _ hpost _)).mpr (h ρ x hp.1.1 hp.1.2 y hp.2)

end Kind

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
