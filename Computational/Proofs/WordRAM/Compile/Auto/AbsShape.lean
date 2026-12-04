/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AbsVal`/`BaseAbs`/`AbsEnv` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
-- proof-setup: allow-public-import (`AutoOK`/`AutoExprOK` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer
-- proof-setup: allow-public-import (`SiteD`/`dynX` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Generic State-Shape & `SOK` Invariant Preservation Engine (`Compile/Auto/AbsShape`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL signature `S`,
operator table `O`, interface `I`, answer predicate `A`, and run-local site weights `W`.

Provides the second generic v2 analyzer capability:
1. **`ExprShapeOK` & `ShapeOK` (`SOK`)** (§1): relational state-shape, word-width (`compFitsW`),
   and run-local work (`dynX ≤ B`) certificates generalizing BOTH `AutoOK` (abstract-domain lattice)
   and `Session`'s `SessOK` / `Composition`'s `SOK` / `Pqxdh`'s `Reach` invariants.
2. **Automatic Preservation Across ALL 13 `Comp` Constructors** (§2): compositional cut & loop
   rules for `ret`, `bind`, `ite` (both uniform and path-refined on `b.eval ρ = true/false`),
   `caseOpt` (path-refined on `none`/`some`), `caseSum` (path-refined on `inl`/`inr`), `sample`,
   `query`, `iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`, and `foldM`, plus frame/weakening
   rules (`ShapeOK.conseq`, `ShapeOK.frame`, `ShapeOK.ofAutoOK`).
3. **Accumulator-Style `ShapeOKAcc` for O(|AST|) Zero-`Nat.max` Tactic Discharge** (§3): tracks
   `used + dynX A W c ρ ≤ cap` so `auto_shape` / `auto_sok` never builds exponential `Nat.max`
   trees across deep `bind` / `ite` / `caseOpt` / `caseSum` / `foldM` cascades.
4. **Refined Symbolic Base Domain (`RefBaseAbs`)** (§4): extends `StdBaseDom` with an arbitrary
   extra domain predicate per base sort (for `shortKey`, fixed-size curve/AEAD/KEM payloads, and
   `SOK` invariants) with automatic `ValFitsW` / `EnvFitsW` extraction.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.AbsShape

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface iterM findML anyML mapML
  consumeFirstML foldML)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset gsupp_coins_subset gsupp_findML_mem gsupp_mapML_mem
  gsupp_consumeFirstML_mem)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs StdBaseDom)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK)

/-! ## §1. Relational Expression & Computation Shape Certificates (`ExprShapeOK`, `ShapeOK`) -/

section Core

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def envHd {a : Ty S} {Γ : List (Ty S)} : Env (a :: Γ) → a.denote
  | .cons x _ => x

@[expose] def envTl {a : Ty S} {Γ : List (Ty S)} : Env (a :: Γ) → Env Γ
  | .cons _ ρ => ρ

@[simp] theorem envHd_cons {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    envHd (.cons x ρ) = x := rfl

@[simp] theorem envTl_cons {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    envTl (.cons x ρ) = ρ := rfl

/-- Relational expression certificate: under environment invariant `P ρ` and `EnvFitsW`,
`e` fits word width `w`, its value satisfies `Q ρ (e.eval ρ)`, and `exprWork opW e ρ ≤ B`. -/
structure ExprShapeOK (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (opW : (o : O.Op) → (O.dom o).denote → Nat) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (e : Expr O Γ t) (Q : Env Γ → t.denote → Prop) (B : Nat) : Prop where
  fits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ
  post : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)
  work : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprWork opW e ρ ≤ B

/-- Relational computation (`SOK`) certificate: under environment invariant `P ρ` and `EnvFitsW`,
`c` preserves word-width (`compFitsW`), every guarded-support output satisfies `Q ρ y`, and
`dynX A W c ρ ≤ B`. Structurally identical to `Session`'s `SessOK` and a direct generalization
of `AutoOK`. -/
structure ShapeOK (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (c : Comp O I Γ t) (Q : Env Γ → t.denote → Prop) (B : Nat) : Prop where
  fits : ∀ ρ, P ρ → EnvFitsW w enc ρ → compFitsW w enc A c ρ
  post : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y ∈ gsupp I A (wireEval c ρ), Q ρ y
  dyn : ∀ ρ, P ρ → EnvFitsW w enc ρ → dynX A W c ρ ≤ B

/-- Bridge from `AutoExprOK` to `ExprShapeOK`. -/
theorem ExprShapeOK.ofAutoExprOK {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {B : BaseAbs S enc} {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoExprOK w enc B opW ε e U workCap) :
    ExprShapeOK w enc opW (AbsEnv.Sat B w ε) e (fun _ v => AbsVal.Sat B w t U v) workCap where
  fits ρ hP hF := (h ρ hF hP).1
  post ρ hP hF := (h ρ hF hP).2.1
  work ρ hP hF := (h ρ hF hP).2.2

/-- Bridge from `AutoOK` to `ShapeOK`. -/
theorem ShapeOK.ofAutoOK {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {B : BaseAbs S enc} {A : AnsPred I} {Qdom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoOK w enc B A Qdom W ε c U workCap) :
    ShapeOK w enc A W (AbsEnv.Sat B w ε) c (fun _ y => AbsVal.Sat B w t U y) workCap where
  fits ρ hP hF := (h ρ hF hP).1
  post ρ hP hF := (h ρ hF hP).2.1
  dyn ρ hP hF := (h ρ hF hP).2.2.2

/-- Rule of consequence (pre/post/work weakening) for `ExprShapeOK`. -/
theorem ExprShapeOK.conseq {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {opW : (o : O.Op) → (O.dom o).denote → Nat} {Γ : List (Ty S)} {t : Ty S}
    {P₁ P₂ : Env Γ → Prop} {e : Expr O Γ t} {Q₁ Q₂ : Env Γ → t.denote → Prop} {B₁ B₂ : Nat}
    (h : ExprShapeOK w enc opW P₁ e Q₁ B₁)
    (hPre : ∀ ρ, P₂ ρ → EnvFitsW w enc ρ → P₁ ρ)
    (hPost : ∀ ρ v, P₂ ρ → EnvFitsW w enc ρ → Q₁ ρ v → Q₂ ρ v)
    (hB : B₁ ≤ B₂) :
    ExprShapeOK w enc opW P₂ e Q₂ B₂ where
  fits ρ hP hF := h.fits ρ (hPre ρ hP hF) hF
  post ρ hP hF := hPost ρ _ hP hF (h.post ρ (hPre ρ hP hF) hF)
  work ρ hP hF := (h.work ρ (hPre ρ hP hF) hF).trans hB

/-- Rule of consequence (pre/post/work weakening) for `ShapeOK`. -/
theorem ShapeOK.conseq {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P₁ P₂ : Env Γ → Prop} {c : Comp O I Γ t} {Q₁ Q₂ : Env Γ → t.denote → Prop} {B₁ B₂ : Nat}
    (h : ShapeOK w enc A W P₁ c Q₁ B₁)
    (hPre : ∀ ρ, P₂ ρ → EnvFitsW w enc ρ → P₁ ρ)
    (hPost : ∀ ρ y, P₂ ρ → EnvFitsW w enc ρ → Q₁ ρ y → Q₂ ρ y)
    (hB : B₁ ≤ B₂) :
    ShapeOK w enc A W P₂ c Q₂ B₂ where
  fits ρ hP hF := h.fits ρ (hPre ρ hP hF) hF
  post ρ hP hF y hy := hPost ρ y hP hF (h.post ρ (hPre ρ hP hF) hF y hy)
  dyn ρ hP hF := (h.dyn ρ (hPre ρ hP hF) hF).trans hB

/-- Frame rule: automatically preserve an arbitrary environment invariant `F ρ` across `c`. -/
theorem ShapeOK.frame {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P F : Env Γ → Prop} {c : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : Nat}
    (h : ShapeOK w enc A W P c Q B) :
    ShapeOK w enc A W (fun ρ => P ρ ∧ F ρ) c (fun ρ y => Q ρ y ∧ F ρ) B where
  fits ρ hP hF := h.fits ρ hP.1 hF
  post ρ hP hF y hy := ⟨h.post ρ hP.1 hF y hy, hP.2⟩
  dyn ρ hP hF := h.dyn ρ hP.1 hF

/-- Conjunction of two `ShapeOK` certificates on the same computation. -/
theorem ShapeOK.and {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {c : Comp O I Γ t} {Q₁ Q₂ : Env Γ → t.denote → Prop} {B₁ B₂ : Nat}
    (h₁ : ShapeOK w enc A W P c Q₁ B₁) (h₂ : ShapeOK w enc A W P c Q₂ B₂) :
    ShapeOK w enc A W P c (fun ρ y => Q₁ ρ y ∧ Q₂ ρ y) (min B₁ B₂) where
  fits := h₁.fits
  post ρ hP hF y hy := ⟨h₁.post ρ hP hF y hy, h₂.post ρ hP hF y hy⟩
  dyn ρ hP hF := Nat.le_min.2 ⟨h₁.dyn ρ hP hF, h₂.dyn ρ hP hF⟩

end Core

/-! ## §2. Compositional `ShapeOK` Preservation Rules Across All 13 `Comp` Constructors -/

section CompRules

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}

theorem shapeOK_ret {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ t} {Q : Env Γ → t.denote → Prop} {B : Nat}
    (he : ExprShapeOK w enc W.f P e Q B) :
    ShapeOK w enc A W P (.ret e : Comp O I Γ t) Q B where
  fits := he.fits
  post ρ hP hF y hy := by
    dsimp only [wireEval] at hy
    cases mem_gsupp_pure hy
    exact he.post ρ hP hF
  dyn := he.work

theorem shapeOK_bind {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    {Q₁ : Env Γ → a.denote → Prop} {Q₂ : Env Γ → t.denote → Prop} {B₁ B₂ B : Nat}
    (hc : ShapeOK w enc A W P c Q₁ B₁)
    (hFit : ∀ ρ x, P ρ → EnvFitsW w enc ρ → Q₁ ρ x → ValFitsW w enc a x)
    (hk : ShapeOK w enc A W (fun ρ' => P (envTl ρ') ∧ Q₁ (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Q₂ (envTl ρ') y) B₂)
    (hB : B₁ + B₂ ≤ B) :
    ShapeOK w enc A W P (.bind c k) Q₂ B where
  fits ρ hP hF :=
    ⟨hc.fits ρ hP hF, fun x hx =>
      have hQ1 := hc.post ρ hP hF x hx
      have hVx := hFit ρ x hP hF hQ1
      ⟨hVx, hk.fits (.cons x ρ) ⟨hP, hQ1⟩ ⟨hVx, hF⟩⟩⟩
  post ρ hP hF y hy := by
    dsimp only [wireEval] at hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    have hQ1 := hc.post ρ hP hF x hx
    have hVx := hFit ρ x hP hF hQ1
    exact hk.post (.cons x ρ) ⟨hP, hQ1⟩ ⟨hVx, hF⟩ y hyk
  dyn ρ hP hF := by
    dsimp only [dynX]
    have h1 := hc.dyn ρ hP hF
    have h2 : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤ B₂ := by
      refine csSup_le' ?_
      rintro _ ⟨x, hx, rfl⟩
      have hQ1 := hc.post ρ hP hF x hx
      have hVx := hFit ρ x hP hF hQ1
      exact hk.dyn (.cons x ρ) ⟨hP, hQ1⟩ ⟨hVx, hF⟩
    omega

/-- Path-sensitive `ite` rule: refines `P` with `b.eval ρ = true` on the `then` branch and
`b.eval ρ = false` on the `else` branch! -/
theorem shapeOK_ite {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bc Bd B : Nat}
    (hb : ExprShapeOK w enc W.f P b Qb Bb)
    (hc : ShapeOK w enc A W (fun ρ => P ρ ∧ b.eval ρ = true ∧ Qb ρ true) c Q Bc)
    (hd : ShapeOK w enc A W (fun ρ => P ρ ∧ b.eval ρ = false ∧ Qb ρ false) d Q Bd)
    (hB : Bb + max Bc Bd ≤ B) :
    ShapeOK w enc A W P (.ite b c d) Q B where
  fits ρ hP hF := by
    refine ⟨hb.fits ρ hP hF, ?_⟩
    have hqb := hb.post ρ hP hF
    cases hbv : b.eval ρ with
    | true => rw [hbv] at hqb; exact hc.fits ρ ⟨hP, hbv, hqb⟩ hF
    | false => rw [hbv] at hqb; exact hd.fits ρ ⟨hP, hbv, hqb⟩ hF
  post ρ hP hF y hy := by
    dsimp only [wireEval] at hy
    have hqb := hb.post ρ hP hF
    cases hbv : b.eval ρ with
    | true =>
        rw [hbv] at hqb hy
        exact hc.post ρ ⟨hP, hbv, hqb⟩ hF y hy
    | false =>
        rw [hbv] at hqb hy
        exact hd.post ρ ⟨hP, hbv, hqb⟩ hF y hy
  dyn ρ hP hF := by
    dsimp only [dynX]
    have hwb := hb.work ρ hP hF
    have hqb := hb.post ρ hP hF
    cases hbv : b.eval ρ with
    | true =>
        rw [hbv] at hqb
        have hwc := hc.dyn ρ ⟨hP, hbv, hqb⟩ hF
        simp only [↓reduceIte]
        have := Nat.le_max_left Bc Bd
        omega
    | false =>
        rw [hbv] at hqb
        have hwd := hd.dyn ρ ⟨hP, hbv, hqb⟩ hF
        simp only [Bool.false_eq_true, ↓reduceIte]
        have := Nat.le_max_right Bc Bd
        omega

/-- Path-sensitive `caseOpt` rule: refines `none` vs `some x` with `e.eval ρ = ...`! -/
theorem shapeOK_caseOpt {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bn Bs B : Nat}
    (he : ExprShapeOK w enc W.f P e Qe Be)
    (hn : ShapeOK w enc A W (fun ρ => P ρ ∧ e.eval ρ = none ∧ Qe ρ none) n Q Bn)
    (hs : ShapeOK w enc A W
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ') ∧ Qe (envTl ρ') (some (envHd ρ')))
      s (fun ρ' y => Q (envTl ρ') y) Bs)
    (hB : Be + max Bn Bs ≤ B) :
    ShapeOK w enc A W P (.caseOpt e n s) Q B where
  fits ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    refine ⟨fe, ?_⟩
    cases hv : e.eval ρ with
    | none => rw [hv] at hqe; exact hn.fits ρ ⟨hP, hv, hqe⟩ hF
    | some x =>
        rw [hv] at hqe hve
        exact hs.fits (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
  post ρ hP hF y hy := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    dsimp only [wireEval] at hy
    cases hv : e.eval ρ with
    | none =>
        rw [hv] at hqe hy
        exact hn.post ρ ⟨hP, hv, hqe⟩ hF y hy
    | some x =>
        rw [hv] at hqe hve hy
        exact hs.post (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩ y hy
  dyn ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    have hwe := he.work ρ hP hF
    dsimp only [dynX]
    cases hv : e.eval ρ with
    | none =>
        rw [hv] at hqe
        have hwn := hn.dyn ρ ⟨hP, hv, hqe⟩ hF
        dsimp only [Option.elim]
        have := Nat.le_max_left Bn Bs
        omega
    | some x =>
        rw [hv] at hqe hve
        have hws := hs.dyn (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
        dsimp only [Option.elim]
        have := Nat.le_max_right Bn Bs
        omega

/-- Path-sensitive `caseSum` rule: refines `inl x` vs `inr y` with `e.eval ρ = ...`! -/
theorem shapeOK_caseSum {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Qe : Env Γ → Sum a.denote b.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bl Br B : Nat}
    (he : ExprShapeOK w enc W.f P e Qe Be)
    (hl : ShapeOK w enc A W
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ')))
      l (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : ShapeOK w enc A W
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ')))
      r (fun ρ' y => Q (envTl ρ') y) Br)
    (hB : Be + max Bl Br ≤ B) :
    ShapeOK w enc A W P (.caseSum e l r) Q B where
  fits ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    refine ⟨fe, ?_⟩
    cases hv : e.eval ρ with
    | inl x =>
        rw [hv] at hqe hve
        exact hl.fits (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
    | inr y =>
        rw [hv] at hqe hve
        exact hr.fits (.cons y ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
  post ρ hP hF z hz := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    dsimp only [wireEval] at hz
    cases hv : e.eval ρ with
    | inl x =>
        rw [hv] at hqe hve hz
        exact hl.post (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩ z hz
    | inr y =>
        rw [hv] at hqe hve hz
        exact hr.post (.cons y ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩ z hz
  dyn ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    have hwe := he.work ρ hP hF
    dsimp only [dynX]
    cases hv : e.eval ρ with
    | inl x =>
        rw [hv] at hqe hve
        have hwl := hl.dyn (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
        dsimp only [Sum.elim]
        have := Nat.le_max_left Bl Br
        omega
    | inr y =>
        rw [hv] at hqe hve
        have hwr := hr.dyn (.cons y ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
        dsimp only [Sum.elim]
        have := Nat.le_max_right Bl Br
        omega

theorem shapeOK_sample {Γ : List (Ty S)} {P : Env Γ → Prop}
    (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    {Qe : Env Γ → (I.smp.sDom s).denote → Prop} {Q : Env Γ → (I.smp.sTy s).denote → Prop}
    {Be Bs B : Nat}
    (he : ExprShapeOK w enc W.f P e Qe Be)
    (hS : ∀ ρ x, P ρ → EnvFitsW w enc ρ → ValFitsW w enc (I.smp.sDom s) x → Qe ρ x →
      (∀ y ∈ support (I.smp.samp s x), ValFitsW w enc (I.smp.sTy s) y ∧ Q ρ y) ∧ W.s s x ≤ Bs)
    (hB : Be + Bs ≤ B) :
    ShapeOK w enc A W P (.sample s e) Q B where
  fits ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    exact ⟨fe, fun y hy => ((hS ρ _ hP hF hve (he.post ρ hP hF)).1 y hy).1⟩
  post ρ hP hF y hy := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    exact ((hS ρ _ hP hF hve (he.post ρ hP hF)).1 y (gsupp_coins_subset A _ hy)).2
  dyn ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hwe := he.work ρ hP hF
    have hws := (hS ρ _ hP hF hve (he.post ρ hP hF)).2
    dsimp only [dynX]
    omega

theorem shapeOK_query {Γ : List (Ty S)} {P : Env Γ → Prop}
    (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Qe : Env Γ → (I.dom g).denote → Prop} {Q : Env Γ → (I.cod g).denote → Prop}
    {Be Bq B : Nat}
    (he : ExprShapeOK w enc W.f P e Qe Be)
    (hQ : ∀ ρ x, P ρ → EnvFitsW w enc ρ → ValFitsW w enc (I.dom g) x → Qe ρ x →
      (∀ y, A g x y → ValFitsW w enc (I.cod g) y ∧ Q ρ y) ∧ W.q g x ≤ Bq)
    (hB : Be + Bq ≤ B) :
    ShapeOK w enc A W P (.query g e) Q B where
  fits ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    exact ⟨fe, fun y hy => ((hQ ρ _ hP hF hve (he.post ρ hP hF)).1 y hy).1⟩
  post ρ hP hF y hy := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    exact ((hQ ρ _ hP hF hve (he.post ρ hP hF)).1 y (gsupp_query_inr_subset A g _ hy)).2
  dyn ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hwe := he.work ρ hP hF
    have hwq := (hQ ρ _ hP hF hve (he.post ρ hP hF)).2
    dsimp only [dynX]
    omega

/-- Indexed invariant preservation across `Comp.iter n e body` (`Inv ρ j s` at iteration `j ≤ n`). -/
theorem shapeOK_iter {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    (Inv : Env Γ → Nat → t.denote → Prop) {Be Bb B : Nat}
    (hn : Fits w n)
    (he : ExprShapeOK w enc W.f P e (fun ρ s => Inv ρ 0 s) Be)
    (hFit : ∀ ρ j s, j ≤ n → P ρ → EnvFitsW w enc ρ → Inv ρ j s → ValFitsW w enc t s)
    (hStep : ∀ j, j < n →
      ShapeOK w enc A W (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ')) body
        (fun ρ' s' => Inv (envTl ρ') (j + 1) s') Bb)
    (hB : Be + n * Bb ≤ B) :
    ShapeOK w enc A W P (.iter n e body) (fun ρ s => Inv ρ n s) B := by
  have hReach : ∀ (ρ : Env Γ), P ρ → EnvFitsW w enc ρ →
      ∀ (k j : Nat) (s : t.denote), j + k ≤ n → Inv ρ j s →
        ∀ a ∈ gsupp I A (iterM (fun u => wireEval body (.cons u ρ)) k s),
          Inv ρ (j + k) a := by
    intro ρ hP hF k
    induction k with
    | zero =>
        intro j s _ hs a ha
        cases mem_gsupp_pure ha
        simpa using hs
    | succ k ih =>
        intro j s hjk hs a ha
        dsimp only [iterM] at ha
        obtain ⟨a₀, ha₀, ha₁⟩ := mem_gsupp_bind ha
        have hjlt : j < n := by omega
        have hVs := hFit ρ j s (Nat.le_of_lt hjlt) hP hF hs
        have hInv0 := (hStep j hjlt).post (.cons s ρ) ⟨hP, hs⟩ ⟨hVs, hF⟩ a₀ ha₀
        have hres := ih (j + 1) a₀ (by omega) hInv0 a ha₁
        rwa [show j + 1 + k = j + (k + 1) by omega] at hres
  refine ⟨fun ρ hP hF => ?_, fun ρ hP hF y hy => ?_, fun ρ hP hF => ?_⟩
  · refine ⟨hn, he.fits ρ hP hF, fun k hk a ha => ?_⟩
    have hInv := hReach ρ hP hF k 0 (e.eval ρ) (by omega) (he.post ρ hP hF) a ha
    rw [Nat.zero_add] at hInv
    have hVa := hFit ρ k a (Nat.le_of_lt hk) hP hF hInv
    exact ⟨hVa, (hStep k hk).fits (.cons a ρ) ⟨hP, hInv⟩ ⟨hVa, hF⟩⟩
  · have hInv := hReach ρ hP hF n 0 (e.eval ρ) (by omega) (he.post ρ hP hF) y hy
    rwa [Nat.zero_add] at hInv
  · dsimp only [dynX]
    have hwe := he.work ρ hP hF
    have hsup : sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
        (iterM (fun u => wireEval body (.cons u ρ)) k (e.eval ρ)),
        v = dynX A W body (.cons a ρ)} ≤ Bb := by
      refine csSup_le' ?_
      rintro _ ⟨k, hk, a, ha, rfl⟩
      have hInv := hReach ρ hP hF k 0 (e.eval ρ) (by omega) (he.post ρ hP hF) a ha
      rw [Nat.zero_add] at hInv
      have hVa := hFit ρ k a (Nat.le_of_lt hk) hP hF hInv
      exact (hStep k hk).dyn (.cons a ρ) ⟨hP, hInv⟩ ⟨hVa, hF⟩
    have hmul : n * sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
        (iterM (fun u => wireEval body (.cons u ρ)) k (e.eval ρ)),
        v = dynX A W body (.cons a ρ)} ≤ n * Bb :=
      Nat.mul_le_mul_left n hsup
    omega

/-- Indexed invariant preservation across `Comp.foldM K l z f` (`Inv ρ j acc` after `j ≤ K`
elements). Directly subsumes `Session` / `Pqxdh` / `Composition` `foldM` `SOK` walks! -/
theorem shapeOK_foldM {Γ : List (Ty S)} {a u : Ty S} {P : Env Γ → Prop}
    {K : Nat} {l : Expr O Γ (.list a)} {z : Expr O Γ u} {f : Comp O I (a :: u :: Γ) u}
    {Qe : Env Γ → a.denote → Prop} (Inv : Env Γ → Nat → u.denote → Prop)
    {L Bl Bz Bf B : Nat}
    (hK : Fits w K)
    (hl : ExprShapeOK w enc W.f P l (fun ρ xs => xs.length ≤ L ∧ ∀ x ∈ xs, Qe ρ x) Bl)
    (hz : ExprShapeOK w enc W.f P z (fun ρ acc => Inv ρ 0 acc) Bz)
    (hFit : ∀ ρ j acc, j ≤ K → P ρ → EnvFitsW w enc ρ → Inv ρ j acc → ValFitsW w enc u acc)
    (hStep : ∀ j, j < K →
      ShapeOK w enc A W
        (fun ρ'' => P (envTl (envTl ρ'')) ∧ Qe (envTl (envTl ρ'')) (envHd ρ'') ∧
          Inv (envTl (envTl ρ'')) j (envHd (envTl ρ'')))
        f (fun ρ'' acc' => Inv (envTl (envTl ρ'')) (j + 1) acc') Bf)
    (hB : Bl + Bz + K * Bf ≤ B) :
    ShapeOK w enc A W P (.foldM K l z f) (fun ρ acc => ∃ j ≤ min K L, Inv ρ j acc) B := by
  have hFold : ∀ (ρ : Env Γ), P ρ → EnvFitsW w enc ρ →
      ∀ (xs : List a.denote) (j : Nat) (acc : u.denote),
        (∀ x ∈ xs, ValFitsW w enc a x ∧ Qe ρ x) →
        j + xs.length ≤ K →
        Inv ρ j acc →
        ∀ y ∈ gsupp I A (foldML (fun x s => wireEval f (.cons x (.cons s ρ))) acc xs),
          Inv ρ (j + xs.length) y := by
    intro ρ hP hF xs
    induction xs with
    | nil =>
        intro j acc _ _ hInv y hy
        cases mem_gsupp_pure hy
        simpa using hInv
    | cons x xs ih =>
        intro j acc hxs hlen hInv y hy
        have hjlt : j < K := by simp only [List.length_cons] at hlen; omega
        have hVx := (hxs x List.mem_cons_self).1
        have hQx := (hxs x List.mem_cons_self).2
        have hVacc := hFit ρ j acc (Nat.le_of_lt hjlt) hP hF hInv
        dsimp only [foldML] at hy
        obtain ⟨acc₁, hacc₁, hy'⟩ := mem_gsupp_bind hy
        have hInv1 := (hStep j hjlt).post (.cons x (.cons acc ρ)) ⟨hP, hQx, hInv⟩
          ⟨hVx, hVacc, hF⟩ acc₁ hacc₁
        have hres := ih (j + 1) acc₁ (fun z hz => hxs z (List.mem_cons_of_mem x hz))
          (by simp only [List.length_cons] at hlen; omega) hInv1 y hy'
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
  refine ⟨fun ρ hP hF => ?_, fun ρ hP hF y hy => ?_, fun ρ hP hF => ?_⟩
  · have fl := hl.fits ρ hP hF
    have fz := hz.fits ρ hP hF
    have hvl := exprFitsW_val w enc l ρ hF fl
    have hql := hl.post ρ hP hF
    refine ⟨hK, fl, fz, fun m hmK x hx acc hacc => ?_⟩
    have hxm : x ∈ l.eval ρ := List.mem_of_getElem? hx
    have htk : ((l.eval ρ).take m).length ≤ m := List.length_take_le m (l.eval ρ)
    have hInv := hFold ρ hP hF ((l.eval ρ).take m) 0 (z.eval ρ)
      (fun z hz' => ⟨hvl.2 z (List.mem_of_mem_take hz'), hql.2 z (List.mem_of_mem_take hz')⟩)
      (by omega) (hz.post ρ hP hF) acc hacc
    rw [Nat.zero_add] at hInv
    have hmLt : ((l.eval ρ).take m).length < K := by omega
    have hVacc := hFit ρ _ acc (Nat.le_of_lt hmLt) hP hF hInv
    have hVx := hvl.2 x hxm
    have hQx := hql.2 x hxm
    exact ⟨hVacc, (hStep _ hmLt).fits (.cons x (.cons acc ρ)) ⟨hP, hQx, hInv⟩ ⟨hVx, hVacc, hF⟩⟩
  · have fl := hl.fits ρ hP hF
    have hvl := exprFitsW_val w enc l ρ hF fl
    have hql := hl.post ρ hP hF
    have htake : ((l.eval ρ).take K).length ≤ min K L := by
      rw [List.length_take]; exact min_le_min (Nat.le_refl K) hql.1
    have htakeK : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
    have hInv := hFold ρ hP hF ((l.eval ρ).take K) 0 (z.eval ρ)
      (fun z hz' => ⟨hvl.2 z (List.mem_of_mem_take hz'), hql.2 z (List.mem_of_mem_take hz')⟩)
      (by omega) (hz.post ρ hP hF) y hy
    rw [Nat.zero_add] at hInv
    exact ⟨((l.eval ρ).take K).length, htake, hInv⟩
  · have fl := hl.fits ρ hP hF
    have hvl := exprFitsW_val w enc l ρ hF fl
    have hql := hl.post ρ hP hF
    have hwl := hl.work ρ hP hF
    have hwz := hz.work ρ hP hF
    dsimp only [dynX]
    have hsup : sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
        ∃ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take k)),
        v = dynX A W f (.cons x (.cons acc ρ))} ≤ Bf := by
      refine csSup_le' ?_
      rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
      have htk : ((l.eval ρ).take k).length ≤ k := List.length_take_le k (l.eval ρ)
      have hInv := hFold ρ hP hF ((l.eval ρ).take k) 0 (z.eval ρ)
        (fun z hz' => ⟨hvl.2 z (List.mem_of_mem_take hz'), hql.2 z (List.mem_of_mem_take hz')⟩)
        (by omega) (hz.post ρ hP hF) acc hacc
      rw [Nat.zero_add] at hInv
      have hjlt : ((l.eval ρ).take k).length < K := by omega
      have hVacc := hFit ρ _ acc (Nat.le_of_lt hjlt) hP hF hInv
      have hVx := hvl.2 x (List.mem_of_mem_take hx)
      have hQx := hql.2 x (List.mem_of_mem_take hx)
      exact (hStep _ hjlt).dyn (.cons x (.cons acc ρ)) ⟨hP, hQx, hInv⟩ ⟨hVx, hVacc, hF⟩
    have hmul := Nat.mul_le_mul_left K hsup
    omega

end CompRules

/-! ## §3. Accumulator-Style `ShapeOKAcc` (O(|AST|) Zero-`Nat.max` Tactic Rules) -/

section ShapeAcc

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}

/-- Top-down accumulator version of `ShapeOK`: tracks `used + dynX A W c ρ ≤ cap` so `ite`,
`caseOpt`, `caseSum`, and `bind` never construct `Nat.max` expressions. -/
structure ShapeOKAcc (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (c : Comp O I Γ t) (Q : Env Γ → t.denote → Prop)
    (used cap : Nat) : Prop where
  fits : ∀ ρ, P ρ → EnvFitsW w enc ρ → compFitsW w enc A c ρ
  post : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y ∈ gsupp I A (wireEval c ρ), Q ρ y
  dyn : ∀ ρ, P ρ → EnvFitsW w enc ρ → used + dynX A W c ρ ≤ cap

theorem shapeOK_of_acc {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {cap : Nat}
    (h : ShapeOKAcc w enc A W P c Q 0 cap) : ShapeOK w enc A W P c Q cap where
  fits := h.fits
  post := h.post
  dyn ρ hP hF := by have := h.dyn ρ hP hF; omega

theorem shapeOKAcc_of_shapeOK {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B used cap : Nat}
    (h : ShapeOK w enc A W P c Q B) (hw : used + B ≤ cap) :
    ShapeOKAcc w enc A W P c Q used cap where
  fits := h.fits
  post := h.post
  dyn ρ hP hF := by have := h.dyn ρ hP hF; omega

theorem shapeOKAcc_ret {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ t} {Q : Env Γ → t.denote → Prop} {Be used cap : Nat}
    (he : ExprShapeOK w enc W.f P e Q Be) (hw : used + Be ≤ cap) :
    ShapeOKAcc w enc A W P (.ret e : Comp O I Γ t) Q used cap :=
  shapeOKAcc_of_shapeOK (shapeOK_ret he) hw

theorem shapeOKAcc_bind {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    {Q₁ : Env Γ → a.denote → Prop} {Q₂ : Env Γ → t.denote → Prop} {B₁ used cap : Nat}
    (hc : ShapeOK w enc A W P c Q₁ B₁)
    (hFit : ∀ ρ x, P ρ → EnvFitsW w enc ρ → Q₁ ρ x → ValFitsW w enc a x)
    (hk : ShapeOKAcc w enc A W (fun ρ' => P (envTl ρ') ∧ Q₁ (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Q₂ (envTl ρ') y) (used + B₁) cap)
    (hused : used + B₁ ≤ cap) :
    ShapeOKAcc w enc A W P (.bind c k) Q₂ used cap where
  fits ρ hP hF :=
    ⟨hc.fits ρ hP hF, fun x hx =>
      have hQ1 := hc.post ρ hP hF x hx
      have hVx := hFit ρ x hP hF hQ1
      ⟨hVx, hk.fits (.cons x ρ) ⟨hP, hQ1⟩ ⟨hVx, hF⟩⟩⟩
  post ρ hP hF y hy := by
    dsimp only [wireEval] at hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    have hQ1 := hc.post ρ hP hF x hx
    have hVx := hFit ρ x hP hF hQ1
    exact hk.post (.cons x ρ) ⟨hP, hQ1⟩ ⟨hVx, hF⟩ y hyk
  dyn ρ hP hF := by
    dsimp only [dynX]
    have h1 := hc.dyn ρ hP hF
    have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤
        cap - (used + B₁) := by
      refine csSup_le' ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hQ1 := hc.post ρ hP hF x hx
      have hVx := hFit ρ x hP hF hQ1
      have h2 := hk.dyn (.cons x ρ) ⟨hP, hQ1⟩ ⟨hVx, hF⟩
      omega
    omega

theorem shapeOKAcc_ite {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb used cap : Nat}
    (hb : ExprShapeOK w enc W.f P b Qb Bb)
    (hc : ShapeOKAcc w enc A W (fun ρ => P ρ ∧ b.eval ρ = true ∧ Qb ρ true) c Q (used + Bb) cap)
    (hd : ShapeOKAcc w enc A W (fun ρ => P ρ ∧ b.eval ρ = false ∧ Qb ρ false) d Q (used + Bb) cap) :
    ShapeOKAcc w enc A W P (.ite b c d) Q used cap where
  fits ρ hP hF := by
    refine ⟨hb.fits ρ hP hF, ?_⟩
    have hqb := hb.post ρ hP hF
    cases hbv : b.eval ρ with
    | true => rw [hbv] at hqb; exact hc.fits ρ ⟨hP, hbv, hqb⟩ hF
    | false => rw [hbv] at hqb; exact hd.fits ρ ⟨hP, hbv, hqb⟩ hF
  post ρ hP hF y hy := by
    dsimp only [wireEval] at hy
    have hqb := hb.post ρ hP hF
    cases hbv : b.eval ρ with
    | true => rw [hbv] at hqb hy; exact hc.post ρ ⟨hP, hbv, hqb⟩ hF y hy
    | false => rw [hbv] at hqb hy; exact hd.post ρ ⟨hP, hbv, hqb⟩ hF y hy
  dyn ρ hP hF := by
    dsimp only [dynX]
    have hwb := hb.work ρ hP hF
    have hqb := hb.post ρ hP hF
    cases hbv : b.eval ρ with
    | true =>
        rw [hbv] at hqb
        have hwc := hc.dyn ρ ⟨hP, hbv, hqb⟩ hF
        simp only [↓reduceIte]; omega
    | false =>
        rw [hbv] at hqb
        have hwd := hd.dyn ρ ⟨hP, hbv, hqb⟩ hF
        simp only [Bool.false_eq_true, ↓reduceIte]; omega

theorem shapeOKAcc_caseOpt {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be used cap : Nat}
    (he : ExprShapeOK w enc W.f P e Qe Be)
    (hn : ShapeOKAcc w enc A W (fun ρ => P ρ ∧ e.eval ρ = none ∧ Qe ρ none) n Q (used + Be) cap)
    (hs : ShapeOKAcc w enc A W
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = some (envHd ρ') ∧ Qe (envTl ρ') (some (envHd ρ')))
      s (fun ρ' y => Q (envTl ρ') y) (used + Be) cap) :
    ShapeOKAcc w enc A W P (.caseOpt e n s) Q used cap where
  fits ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    refine ⟨fe, ?_⟩
    cases hv : e.eval ρ with
    | none => rw [hv] at hqe; exact hn.fits ρ ⟨hP, hv, hqe⟩ hF
    | some x => rw [hv] at hqe hve; exact hs.fits (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
  post ρ hP hF y hy := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    dsimp only [wireEval] at hy
    cases hv : e.eval ρ with
    | none => rw [hv] at hqe hy; exact hn.post ρ ⟨hP, hv, hqe⟩ hF y hy
    | some x => rw [hv] at hqe hve hy; exact hs.post (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩ y hy
  dyn ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    have hwe := he.work ρ hP hF
    dsimp only [dynX]
    cases hv : e.eval ρ with
    | none =>
        rw [hv] at hqe
        have hwn := hn.dyn ρ ⟨hP, hv, hqe⟩ hF
        dsimp only [Option.elim]; omega
    | some x =>
        rw [hv] at hqe hve
        have hws := hs.dyn (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
        dsimp only [Option.elim]; omega

theorem shapeOKAcc_caseSum {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Qe : Env Γ → Sum a.denote b.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be used cap : Nat}
    (he : ExprShapeOK w enc W.f P e Qe Be)
    (hl : ShapeOKAcc w enc A W
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ')))
      l (fun ρ' y => Q (envTl ρ') y) (used + Be) cap)
    (hr : ShapeOKAcc w enc A W
      (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ')))
      r (fun ρ' y => Q (envTl ρ') y) (used + Be) cap) :
    ShapeOKAcc w enc A W P (.caseSum e l r) Q used cap where
  fits ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    refine ⟨fe, ?_⟩
    cases hv : e.eval ρ with
    | inl x => rw [hv] at hqe hve; exact hl.fits (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
    | inr y => rw [hv] at hqe hve; exact hr.fits (.cons y ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
  post ρ hP hF z hz := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    dsimp only [wireEval] at hz
    cases hv : e.eval ρ with
    | inl x => rw [hv] at hqe hve hz; exact hl.post (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩ z hz
    | inr y => rw [hv] at hqe hve hz; exact hr.post (.cons y ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩ z hz
  dyn ρ hP hF := by
    have fe := he.fits ρ hP hF
    have hve := exprFitsW_val w enc e ρ hF fe
    have hqe := he.post ρ hP hF
    have hwe := he.work ρ hP hF
    dsimp only [dynX]
    cases hv : e.eval ρ with
    | inl x =>
        rw [hv] at hqe hve
        have hwl := hl.dyn (.cons x ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
        dsimp only [Sum.elim]; omega
    | inr y =>
        rw [hv] at hqe hve
        have hwr := hr.dyn (.cons y ρ) ⟨hP, hv, hqe⟩ ⟨hve, hF⟩
        dsimp only [Sum.elim]; omega

end ShapeAcc

/-! ## §4. Refined Symbolic Base Domain (`RefBaseDom`, `refBaseAbs`) -/

section RefBase

/-- Refined base-sort abstract value tracking block-size cap `szCap`, bit-encoding cap `encCap`,
short-key flag `shortKey`, and an auxiliary payload length/byte cap `auxCap` (for `Bytes.length`,
`Pt`, `PublicKey`, `Ciphertext`, etc.). -/
structure RefBaseDom where
  szCap : Nat
  encCap : Nat
  auxCap : Nat
  shortKey : Bool := false
  deriving DecidableEq, Repr

/-- Generic refined base-sort abstract domain supporting arbitrary payload-length projection
`auxLen` and short-key predicate `shortPred`. -/
@[expose] def refBaseAbs (S : Sig) (enc : (b : S.Base) → S.den b → List Bool)
    (auxLen : (b : S.Base) → S.den b → Nat)
    (shortPred : (b : S.Base) → S.den b → Prop := fun _ _ => True) : BaseAbs S enc where
  Dom := fun _ => RefBaseDom
  bot := fun _ => ⟨0, 0, 0, false⟩
  join := fun _ a b =>
    ⟨max a.szCap b.szCap, max a.encCap b.encCap, max a.auxCap b.auxCap, a.shortKey && b.shortKey⟩
  sub := fun _ a b =>
    ⟨a.szCap - b.szCap, a.encCap - b.encCap, a.auxCap - b.auxCap, a.shortKey && b.shortKey⟩
  addMul := fun _ a n d =>
    ⟨a.szCap + n * d.szCap, a.encCap + n * d.encCap, a.auxCap + n * d.auxCap,
      a.shortKey && d.shortKey⟩
  Le := fun _ a b =>
    a.szCap ≤ b.szCap ∧ a.encCap ≤ b.encCap ∧ a.auxCap ≤ b.auxCap ∧
      (b.shortKey = true → a.shortKey = true)
  encCap := fun _ a => a.encCap
  Sat := fun b a v =>
    S.sz b v ≤ a.szCap ∧ (enc b v).length ≤ a.encCap ∧ auxLen b v ≤ a.auxCap ∧
      (a.shortKey = true → shortPred b v)
  le_refl := fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, id⟩
  le_trans := fun _ _ _ _ h1 h2 =>
    ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
      fun h => h1.2.2.2 (h2.2.2.2 h)⟩
  le_join_left := fun _ _ _ =>
    ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _,
      fun h => (Bool.and_eq_true _ _ |>.mp h).1⟩
  le_join_right := fun _ _ _ =>
    ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
      fun h => (Bool.and_eq_true _ _ |>.mp h).2⟩
  addMul_mono := fun _ _ d _ _ h =>
    ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d.szCap h) _,
     Nat.add_le_add_left (Nat.mul_le_mul_right d.encCap h) _,
     Nat.add_le_add_left (Nat.mul_le_mul_right d.auxCap h) _, id⟩
  le_addMul := fun _ a _ _ =>
    ⟨Nat.le_add_right a.szCap _, Nat.le_add_right a.encCap _, Nat.le_add_right a.auxCap _,
      fun h => (Bool.and_eq_true _ _ |>.mp h).1⟩
  sat_mono := fun _ _ _ _ h hv =>
    ⟨Nat.le_trans hv.1 h.1, Nat.le_trans hv.2.1 h.2.1, Nat.le_trans hv.2.2.1 h.2.2.1,
      fun hs => hv.2.2.2 (h.2.2.2 hs)⟩
  enc_le := fun _ _ _ hv => hv.2.1

end RefBase

end Computational.Proofs.WordRAM.Compile.Auto.AbsShape
