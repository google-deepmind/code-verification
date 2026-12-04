/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AbsVal`/`AbsEnv`/`BaseAbs` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
-- proof-setup: allow-public-import (`WireQDom`/`compQFit` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CanonQueries
-- proof-setup: allow-public-import (`SiteD`/`dynX`/`exactX`/`CompXB` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.DynSites
-- proof-setup: allow-public-import (`CompFitsVal` helpers)
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Unified Single-Pass Reduction-DSL Static Analyzer (`Compile/Auto/Analyzer`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any signature `S`, operator table `O`,
interface `I`, base-sort abstract domain `B : BaseAbs S enc`, answer predicate `A`, query-domain
predicate `Q`, and run-local work weights `W : SiteD O I`.

In a **single structural pass** over `Expr` and all 13 `Comp` constructors (`ret`, `bind`, `ite`,
`caseOpt`, `caseSum`, `sample`, `query`, `iter`, `findM`, `anyM`, `mapM`, `consumeFirstM`,
`foldM`), proves the 4-in-1 semantic certificate `AutoOK`:
1. `compFitsW w enc A c ρ` (word-width preservation),
2. `∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y` (reachable-state & output invariants,
   subsuming `SOK`, `Reach`, `DrvMirrorBounded`, `DrvBytesBounded`, `InstTblBytesBounded`, and
   response bit-length caps),
3. `compQFit A Q c ρ` (and hence `WireQDom I A Q (wireEval c ρ)` via `wireQDom_of_compQFit`),
4. `dynX A W c ρ ≤ workCap` (and hence `exactX ≤ workCap` and `CompXB` via `exactX_le_dynX` /
   `compXB_exactX`).

Provides BOTH:
* **Executable single-pass structural analyzers (`analyzeExpr`, `analyzeComp`)** with path-sensitive
  pruning (`BoolAbs`, `OptTag`, `SumTag`) and affine `K·δ` loop inference (`loopFamily`), proved
  sound by `analyzeExpr_sound` and `analyzeComp_sound`; AND
* **Compositional cut & path-refinement rules (`autoOK_bind`, `autoOK_ite`, `autoOK_ite_cond`,
  `autoOK_caseOpt`, `autoOK_caseOpt_ref`, `autoOK_caseSum`, `autoOK_caseSum_ref`, `autoOK_sample`,
  `autoOK_query`, `autoOK_iter`, `autoOK_findM`, `autoOK_anyM`, `autoOK_mapM`,
  `autoOK_consumeFirstM`, `autoOK_foldM`)** for large programs and tactic-driven proof emission.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.Analyzer

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface iterM findML anyML mapML
  consumeFirstML foldML)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW
  gsupp opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff
  wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX compXB_exactX SitesOK)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset gsupp_coins_subset gsupp_findML_mem gsupp_mapML_mem
  gsupp_consumeFirstML_mem)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag envFitsW_of_sat loopFamily loopOk loopVal valFitsW_of_sat)

/-! ## §1. Unified Semantic Certificates (`AutoExprOK`, `AutoOK`) -/

section Certs

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (B : BaseAbs S enc)

/-- **Unified Expression Certificate**: width preservation (`exprFitsW`), output abstract-value
satisfaction (`AbsVal.Sat`), and dynamic op-work upper bound (`exprWork W.f ≤ workCap`). -/
@[expose] def AutoExprOK (opW : (o : O.Op) → (O.dom o).denote → Nat)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (e : Expr O Γ t)
    (U : AbsVal B t) (workCap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ →
    exprFitsW w enc e ρ ∧
    AbsVal.Sat B w t U (e.eval ρ) ∧
    exprWork opW e ρ ≤ workCap

/-- **Unified 4-in-1 Computation Certificate**: simultaneously discharges `compFitsW`,
guarded-support output satisfaction `AbsVal.Sat`, query-domain fit `compQFit` (hence `WireQDom`),
and run-local work bound `dynX ≤ workCap` (hence `exactX ≤ workCap` and `CompXB`). -/
@[expose] def AutoOK (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (c : Comp O I Γ t)
    (U : AbsVal B t) (workCap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ →
    compFitsW w enc A c ρ ∧
    (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y) ∧
    compQFit A Q c ρ ∧
    dynX A W c ρ ≤ workCap

variable {w enc B}

/-- Drop the `EnvFitsW` precondition when `AbsEnv.Caps` holds. -/
theorem AutoOK.of_envCaps {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoOK w enc B A Q W ε c U workCap) (hCap : AbsEnv.Caps B w ε)
    (ρ : Env Γ) (hρ : AbsEnv.Sat B w ε ρ) :
    compFitsW w enc A c ρ ∧
    (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y) ∧
    compQFit A Q c ρ ∧
    dynX A W c ρ ≤ workCap :=
  h ρ (envFitsW_of_sat B w ε ρ hCap hρ) hρ

theorem AutoOK.toCompFitsW {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoOK w enc B A Q W ε c U workCap) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) :
    compFitsW w enc A c ρ :=
  (h ρ hF hρ).1

theorem AutoOK.toGsuppSat {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoOK w enc B A Q W ε c U workCap) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) :
    ∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y :=
  (h ρ hF hρ).2.1

theorem AutoOK.toGsuppValFitsW {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoOK w enc B A Q W ε c U workCap) (hCapU : AbsVal.Caps B w t U) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) :
    ∀ y ∈ gsupp I A (wireEval c ρ), ValFitsW w enc t y :=
  fun y hy => valFitsW_of_sat B w t U y hCapU ((h ρ hF hρ).2.1 y hy)

theorem AutoOK.toCompQFit {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoOK w enc B A Q W ε c U workCap) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) :
    compQFit A Q c ρ :=
  (h ρ hF hρ).2.2.1

theorem AutoOK.toWireQDom {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoOK w enc B A Q W ε c U workCap) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) :
    WireQDom I A Q (wireEval c ρ) :=
  wireQDom_of_compQFit I c ρ (h ρ hF hρ).2.2.1

theorem AutoOK.toDynXLe {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoOK w enc B A Q W ε c U workCap) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) :
    dynX A W c ρ ≤ workCap :=
  (h ρ hF hρ).2.2.2

/-- Combine `AutoOK` with `exactX_le_dynX` to obtain `exactX ≤ workCap` directly. -/
theorem AutoOK.toExactXLe {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {E : ExtCode O} {EC : ExtCodeC O I}
    (hfin : GsuppFiniteAll I A)
    {R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop}
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls (fun o x => E.opX o x ≤ W.f o x) e ρ)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ W.s s (e.eval ρ))
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      EC.queryX g (e.eval ρ) ≤ W.q g (e.eval ρ))
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : AutoOK w enc B A Q W ε c U workCap) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hS : SitesOK A R c ρ) :
    exactX A E EC c ρ ≤ workCap :=
  (exactX_le_dynX A E EC W hfin R hec hsc hqc c ρ hS).trans (h ρ hF hρ).2.2.2

/-- Global `CompXB` witness via `exactX` paired with `AutoOK`'s `exactX ≤ workCap` bound. -/
theorem AutoOK.compXB_exactX {A : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (hfin : GsuppFiniteAll I A) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    CompXB A E EC c (exactX A E EC c) :=
  Computational.Proofs.WordRAM.Compile.CompXBExact.compXB_exactX A E EC hfin c

/-- Weakening / subsumption for `AutoExprOK`. -/
theorem AutoExprOK.weaken {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε₁ ε₂ : AbsEnv B Γ} {e : Expr O Γ t}
    {U₁ U₂ : AbsVal B t} {w₁ w₂ : Nat}
    (h : AutoExprOK w enc B opW ε₂ e U₁ w₁)
    (hEnv : AbsEnv.Le B ε₁ ε₂) (hOut : AbsVal.Le B t U₁ U₂) (hw : w₁ ≤ w₂) :
    AutoExprOK w enc B opW ε₁ e U₂ w₂ := fun ρ hF hρ => by
  obtain ⟨fe, se, we⟩ := h ρ hF (AbsEnv.sat_mono B w hEnv hρ)
  exact ⟨fe, AbsVal.sat_mono B w t _ _ _ hOut se, Nat.le_trans we hw⟩

/-- Weakening / subsumption for `AutoOK`. -/
theorem AutoOK.weaken {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε₁ ε₂ : AbsEnv B Γ} {c : Comp O I Γ t}
    {U₁ U₂ : AbsVal B t} {w₁ w₂ : Nat}
    (h : AutoOK w enc B A Q W ε₂ c U₁ w₁)
    (hEnv : AbsEnv.Le B ε₁ ε₂) (hOut : AbsVal.Le B t U₁ U₂) (hw : w₁ ≤ w₂) :
    AutoOK w enc B A Q W ε₁ c U₂ w₂ := fun ρ hF hρ => by
  obtain ⟨fc, sc, qc, wc⟩ := h ρ hF (AbsEnv.sat_mono B w hEnv hρ)
  exact ⟨fc, fun y hy => AbsVal.sat_mono B w t _ _ _ hOut (sc y hy), qc, Nat.le_trans wc hw⟩

theorem AutoOK.cons_le {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {a t : Ty S} {s₁ s₂ : AbsVal B a}
    {ε : AbsEnv B Γ} {c : Comp O I (a :: Γ) t} {U : AbsVal B t} {workCap : Nat}
    (hle : AbsVal.Le B a s₁ s₂)
    (h : AutoOK w enc B A Q W (.cons s₂ ε) c U workCap) :
    AutoOK w enc B A Q W (.cons s₁ ε) c U workCap :=
  h.weaken ⟨hle, AbsEnv.le_refl B ε⟩ (AbsVal.le_refl B t U) (Nat.le_refl _)

end Certs

/-! ## §2. Executable Single-Pass Expression Analyzer (`analyzeExpr`) -/

section ExprAnalyze

variable {S : Sig} {O : Ops S} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

/-- Operator hooks for the unified analyzer: output abstract value, `ioW` cap, work cap, and
optional operator-specific precondition `opCond`. -/
structure OpAbsHooks (O : Ops S) (B : BaseAbs S enc) where
  opVal : (o : O.Op) → AbsVal B (O.dom o) → AbsVal B (O.cod o)
  opIo : (o : O.Op) → AbsVal B (O.dom o) → Nat
  opWork : (o : O.Op) → AbsVal B (O.dom o) → Nat
  opCond : (o : O.Op) → AbsVal B (O.dom o) → Prop := fun _ _ => True

/-- Soundness of operator hooks at word width `w` and op-weight function `opW`. -/
@[expose] def OpAbsHooks.Sound (w : Nat) (opW : (o : O.Op) → (O.dom o).denote → Nat)
    (H : OpAbsHooks O B) : Prop :=
  ∀ (o : O.Op) (a : AbsVal B (O.dom o)) (x : (O.dom o).denote),
    ValFitsW w enc (O.dom o) x →
    AbsVal.Sat B w (O.dom o) a x →
    H.opCond o a →
    AbsVal.Sat B w (O.cod o) (H.opVal o a) (O.eval o x) ∧
    O.ioW o x ≤ H.opIo o a ∧
    opW o x ≤ H.opWork o a

private theorem mem_take' {α : Type} {K : Nat} {l : List α} {x : α} (h : x ∈ l.take K) : x ∈ l :=
  List.mem_of_mem_take h

private theorem loopX_le_of_mem {α : Type} (K M : Nat) (xs : List α) {f : α → Nat}
    (hf : ∀ x ∈ xs.take K, f x ≤ M) :
    Computational.Proofs.ReductionDsl.CostAlg.Work.loopX K xs f ≤ min K xs.length * M := by
  unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
  have hsum : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ M) → (ys.map f).sum ≤ ys.length * M := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h1 := hys y List.mem_cons_self
      have h2 := ih fun x hx => hys x (List.mem_cons_of_mem y hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have h1 := hsum (xs.take K) hf
  rw [List.length_take] at h1
  exact h1

private theorem foldr_idx_work {α β : Type} (P : Nat → β → Prop) (Q : α → Prop)
    (f : α → β → β) (g : α → β → Nat) (m c : Nat) (z : β)
    (h0 : P 0 z)
    (hs : ∀ j x b, j < m → Q x → P j b → P (j + 1) (f x b) ∧ g x b ≤ c) :
    ∀ ys : List α, (∀ y ∈ ys, Q y) → ys.length ≤ m →
      P ys.length (ys.foldr f z) ∧ foldrX f g ys z ≤ ys.length * c
  | [], _, _ => ⟨h0, Nat.zero_le _⟩
  | y :: ys, hq, hl => by
      have hl' : ys.length < m := hl
      have ih := foldr_idx_work P Q f g m c z h0 hs ys
        (fun u hu => hq u (List.mem_cons_of_mem y hu)) (Nat.le_of_lt hl')
      have hst := hs ys.length y (ys.foldr f z) hl' (hq y List.mem_cons_self) ih.1
      refine ⟨hst.1, ?_⟩
      simp only [foldrX, List.length_cons, Nat.succ_mul]
      omega

/-- **Single-pass path-sensitive expression analyzer.** Returns `(outVal, workBound, sideCond)`. -/
@[expose] def analyzeExpr (w : Nat) (H : OpAbsHooks O B) :
    {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Expr O Γ t → AbsVal B t × Nat × Prop
  | _, _, ε, .var v => (AbsEnv.get B ε v, 0, True)
  | _, _, _, .unit => ((), 0, True)
  | _, _, _, .bool b => (BoolAbs.ofBool b, 0, True)
  | _, _, _, .nat n => (⟨n, false⟩, 0, Fits w n)
  | _, _, ε, .add a b =>
      let ra := analyzeExpr w H ε a
      let rb := analyzeExpr w H ε b
      (⟨ra.1.cap + rb.1.cap, false⟩, ra.2.1 + rb.2.1,
       ra.2.2 ∧ rb.2.2 ∧ Fits w (ra.1.cap + rb.1.cap))
  | _, _, ε, .sub a b =>
      let ra := analyzeExpr w H ε a
      let rb := analyzeExpr w H ε b
      (⟨ra.1.cap, ra.1.short⟩, ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, _, ε, .mulK k a =>
      let ra := analyzeExpr w H ε a
      (⟨k * ra.1.cap, false⟩, ra.2.1, Fits w k ∧ ra.2.2 ∧ Fits w (k * ra.1.cap))
  | _, _, ε, .divK k a =>
      let ra := analyzeExpr w H ε a
      (⟨ra.1.cap, ra.1.short⟩, ra.2.1, Fits w k ∧ ra.2.2)
  | _, _, ε, .modK k a =>
      let ra := analyzeExpr w H ε a
      (⟨ra.1.cap, ra.1.short⟩, ra.2.1, Fits w k ∧ ra.2.2)
  | _, _, ε, .lt a b =>
      let ra := analyzeExpr w H ε a
      let rb := analyzeExpr w H ε b
      (.top, ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, _, ε, .eqN a b =>
      let ra := analyzeExpr w H ε a
      let rb := analyzeExpr w H ε b
      (.top, ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, _, ε, .not a =>
      let ra := analyzeExpr w H ε a
      (BoolAbs.not ra.1, ra.2.1, ra.2.2)
  | _, _, ε, .and a b =>
      let ra := analyzeExpr w H ε a
      let rb := analyzeExpr w H ε b
      (BoolAbs.and ra.1 rb.1, ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, t, ε, .ite c a b =>
      let rc := analyzeExpr w H ε c
      let ra := analyzeExpr w H ε a
      let rb := analyzeExpr w H ε b
      -- Note: `exprWork` charges `max` of both arms on `Expr.ite`, while `Sat` & `exprFitsW` are
      -- path-sensitive on `rc.1 : BoolAbs`.
      match rc.1 with
      | BoolAbs.bot => (AbsVal.bot B t, rc.2.1 + max ra.2.1 rb.2.1, rc.2.2)
      | BoolAbs.tt => (ra.1, rc.2.1 + max ra.2.1 rb.2.1, rc.2.2 ∧ ra.2.2 ∧ rb.2.2)
      | BoolAbs.ff => (rb.1, rc.2.1 + max ra.2.1 rb.2.1, rc.2.2 ∧ ra.2.2 ∧ rb.2.2)
      | BoolAbs.top => (AbsVal.join B t ra.1 rb.1, rc.2.1 + max ra.2.1 rb.2.1, rc.2.2 ∧ ra.2.2 ∧ rb.2.2)
  | _, _, ε, .pair a b =>
      let ra := analyzeExpr w H ε a
      let rb := analyzeExpr w H ε b
      ((ra.1, rb.1), ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, _, ε, .fst a =>
      let ra := analyzeExpr w H ε a
      (ra.1.1, ra.2.1, ra.2.2)
  | _, _, ε, .snd a =>
      let ra := analyzeExpr w H ε a
      (ra.1.2, ra.2.1, ra.2.2)
  | _, .sum _ u, ε, .inl a =>
      let ra := analyzeExpr w H ε a
      ((.inl, ra.1, AbsVal.bot B u), ra.2.1, ra.2.2)
  | _, .sum t _, ε, .inr a =>
      let ra := analyzeExpr w H ε a
      ((.inr, AbsVal.bot B t, ra.1), ra.2.1, ra.2.2)
  | _, .opt t, _, .none => ((.none, AbsVal.bot B t), 0, True)
  | _, _, ε, .some a =>
      let ra := analyzeExpr w H ε a
      ((.some, ra.1), ra.2.1, ra.2.2)
  | _, u, ε, .caseOpt (t := t) e n s =>
      let re := analyzeExpr w H ε e
      match re.1.1 with
      | .bot => (AbsVal.bot B u, re.2.1, re.2.2)
      | .none =>
          let rn := analyzeExpr w H ε n
          (rn.1, re.2.1 + rn.2.1, re.2.2 ∧ rn.2.2)
      | .some =>
          let rs := analyzeExpr w H (.cons (show AbsVal B t from re.1.2) ε) s
          (rs.1, re.2.1 + rs.2.1, re.2.2 ∧ rs.2.2)
      | .any =>
          let rn := analyzeExpr w H ε n
          let rs := analyzeExpr w H (.cons (show AbsVal B t from re.1.2) ε) s
          (AbsVal.join B u rn.1 rs.1, re.2.1 + max rn.2.1 rs.2.1, re.2.2 ∧ rn.2.2 ∧ rs.2.2)
  | _, v, ε, .caseSum e l r =>
      let re := analyzeExpr w H ε e
      match re.1.1 with
      | .bot => (AbsVal.bot B v, re.2.1, re.2.2)
      | .inl =>
          let rl := analyzeExpr w H (.cons re.1.2.1 ε) l
          (rl.1, re.2.1 + rl.2.1, re.2.2 ∧ rl.2.2)
      | .inr =>
          let rr := analyzeExpr w H (.cons re.1.2.2 ε) r
          (rr.1, re.2.1 + rr.2.1, re.2.2 ∧ rr.2.2)
      | .any =>
          let rl := analyzeExpr w H (.cons re.1.2.1 ε) l
          let rr := analyzeExpr w H (.cons re.1.2.2 ε) r
          (AbsVal.join B v rl.1 rr.1, re.2.1 + max rl.2.1 rr.2.1, re.2.2 ∧ rl.2.2 ∧ rr.2.2)
  | _, _, ε, .letE e b =>
      let re := analyzeExpr w H ε e
      let rb := analyzeExpr w H (.cons re.1 ε) b
      (rb.1, re.2.1 + rb.2.1, re.2.2 ∧ rb.2.2)
  | _, _, ε, .op o a =>
      let ra := analyzeExpr w H ε a
      let outV := H.opVal o ra.1
      (outV, ra.2.1 + H.opWork o ra.1,
       ra.2.2 ∧ H.opCond o ra.1 ∧ AbsVal.Caps B w (O.cod o) outV ∧
         Fits w (opFitsK * w * (H.opIo o ra.1 + 1)))
  | _, .list t, _, .nil => (((0 : Nat), AbsVal.bot B t), 0, True)
  | _, .list t, ε, .cons x l =>
      let rx := analyzeExpr w H ε x
      let rl := analyzeExpr w H ε l
      (((show Nat from rl.1.1) + 1, AbsVal.join B t rx.1 rl.1.2), rx.2.1 + rl.2.1,
       rx.2.2 ∧ rl.2.2 ∧ Fits w ((show Nat from rl.1.1) + 1))
  | _, _, ε, .len l =>
      let rl := analyzeExpr w H ε l
      (⟨(show Nat from rl.1.1), false⟩, rl.2.1, rl.2.2)
  | _, _, ε, .take n l =>
      let rn := analyzeExpr w H ε n
      let rl := analyzeExpr w H ε l
      ((min rn.1.cap (show Nat from rl.1.1), rl.1.2), rn.2.1 + rl.2.1, rn.2.2 ∧ rl.2.2)
  | _, .list t, ε, .appendL K a b =>
      let ra := analyzeExpr w H ε a
      let rb := analyzeExpr w H ε b
      ((min K ((show Nat from ra.1.1) + (show Nat from rb.1.1)), AbsVal.join B t ra.1.2 rb.1.2),
       ra.2.1 + rb.2.1, Fits w K ∧ ra.2.2 ∧ rb.2.2)
  | _, _, ε, .findB K l p =>
      let rl := analyzeExpr w H ε l
      let rp := analyzeExpr w H (.cons rl.1.2 ε) p
      ((.any, rl.1.2), rl.2.1 + min K (show Nat from rl.1.1) * rp.2.1,
       Fits w K ∧ rl.2.2 ∧ rp.2.2)
  | _, _, ε, .anyB K l p =>
      let rl := analyzeExpr w H ε l
      let rp := analyzeExpr w H (.cons rl.1.2 ε) p
      (.top, rl.2.1 + min K (show Nat from rl.1.1) * rp.2.1, Fits w K ∧ rl.2.2 ∧ rp.2.2)
  | _, _, ε, .mapB K l f =>
      let rl := analyzeExpr w H ε l
      let rf := analyzeExpr w H (.cons rl.1.2 ε) f
      ((min K (show Nat from rl.1.1), rf.1), rl.2.1 + min K (show Nat from rl.1.1) * rf.2.1,
       Fits w K ∧ rl.2.2 ∧ rf.2.2)
  | _, u, ε, .foldrB K l z f =>
      let rl := analyzeExpr w H ε l
      let rz := analyzeExpr w H ε z
      let m := min K (show Nat from rl.1.1)
      let body := fun s => analyzeExpr w H (.cons rl.1.2 (.cons s ε)) f
      let inv := AbsVal.join B u rz.1 (body rz.1).1
      let stepW := max (body inv).2.1
        (body (AbsVal.addMul B u inv m (AbsVal.sub B u (body inv).1 inv))).2.1
      (loopVal B u (fun s => (body s).1) rz.1 m,
       rl.2.1 + rz.2.1 + m * stepW,
       Fits w K ∧ rl.2.2 ∧ rz.2.2 ∧ loopOk B u body rz.1 m (fun _ => True) stepW)
  | _, _, ε, .tconst a =>
      let ra := analyzeExpr w H ε a
      (ra.1, ra.2.1, ra.2.2)
  | _, _, ε, .tget m i =>
      let rm := analyzeExpr w H ε m
      let ri := analyzeExpr w H ε i
      (rm.1, rm.2.1 + ri.2.1, rm.2.2 ∧ ri.2.2)
  | _, .tbl t, ε, .tset m i a =>
      let rm := analyzeExpr w H ε m
      let ri := analyzeExpr w H ε i
      let ra := analyzeExpr w H ε a
      (AbsVal.join B t rm.1 ra.1, rm.2.1 + ri.2.1 + ra.2.1, rm.2.2 ∧ ri.2.2 ∧ ra.2.2)

/-- **Soundness of `analyzeExpr`**: proves `AutoExprOK` (width + value invariant + work bound)
in a single structural induction. -/
theorem analyzeExpr_sound (w : Nat) (opW : (o : O.Op) → (O.dom o).denote → Nat)
    (H : OpAbsHooks O B) (hH : H.Sound w opW) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ε : AbsEnv B Γ),
      (analyzeExpr w H ε e).2.2 →
      AutoExprOK w enc B opW ε e (analyzeExpr w H ε e).1 (analyzeExpr w H ε e).2.1 := by
  intro Γ t e
  induction e with
  | var v =>
      intro ε _ ρ _ hρ
      exact ⟨trivial, AbsEnv.sat_get B w ε ρ v hρ, Nat.le_refl 0⟩
  | unit =>
      intro _ _ _ _ _; exact ⟨trivial, trivial, Nat.le_refl 0⟩
  | bool b =>
      intro _ _ _ _ _; exact ⟨trivial, BoolAbs.sat_ofBool b, Nat.le_refl 0⟩
  | nat n =>
      intro _ hok _ _ _; exact ⟨hok, Nat.le_refl n, Nat.le_refl 0⟩
  | add a b iha ihb =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.1 ρ hF hρ
      obtain ⟨fb, sb, wb⟩ := ihb ε hok.2.1 ρ hF hρ
      have hle : a.eval ρ + b.eval ρ ≤ (analyzeExpr w H ε a).1.cap + (analyzeExpr w H ε b).1.cap :=
        Nat.add_le_add sa sb
      exact ⟨⟨fa, fb, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, Nat.add_le_add wa wb⟩
  | sub a b iha ihb =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.1 ρ hF hρ
      obtain ⟨fb, _, wb⟩ := ihb ε hok.2 ρ hF hρ
      exact ⟨⟨fa, fb⟩, Nat.le_trans (Nat.sub_le _ _) sa, Nat.add_le_add wa wb⟩
  | mulK k a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.2.1 ρ hF hρ
      have hle : k * a.eval ρ ≤ k * (analyzeExpr w H ε a).1.cap := Nat.mul_le_mul_left k sa
      exact ⟨⟨hok.1, fa, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, wa⟩
  | divK k a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.2 ρ hF hρ
      exact ⟨⟨hok.1, fa⟩, Nat.le_trans (Nat.div_le_self _ _) sa, wa⟩
  | modK k a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.2 ρ hF hρ
      exact ⟨⟨hok.1, fa⟩, Nat.le_trans (Nat.mod_le _ _) sa, wa⟩
  | lt a b iha ihb | eqN a b iha ihb =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, _, wa⟩ := iha ε hok.1 ρ hF hρ
      obtain ⟨fb, _, wb⟩ := ihb ε hok.2 ρ hF hρ
      exact ⟨⟨fa, fb⟩, trivial, Nat.add_le_add wa wb⟩
  | not a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok ρ hF hρ
      exact ⟨fa, BoolAbs.sat_not sa, wa⟩
  | and a b iha ihb =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.1 ρ hF hρ
      obtain ⟨fb, sb, wb⟩ := ihb ε hok.2 ρ hF hρ
      exact ⟨⟨fa, fb⟩, BoolAbs.sat_and sa sb, Nat.add_le_add wa wb⟩
  | ite c a b ihc iha ihb =>
      intro ε hok ρ hF hρ
      dsimp only [analyzeExpr] at hok ⊢
      cases hcv : (analyzeExpr w H ε c).1 with
      | bot =>
          rw [hcv] at hok
          obtain ⟨_, sc, _⟩ := ihc ε hok ρ hF hρ
          rw [hcv] at sc
          exact False.elim sc
      | tt =>
          rw [hcv] at hok
          obtain ⟨fc, sc, wc⟩ := ihc ε hok.1 ρ hF hρ
          obtain ⟨fa, sa, wa⟩ := iha ε hok.2.1 ρ hF hρ
          obtain ⟨_, _, wb⟩ := ihb ε hok.2.2 ρ hF hρ
          rw [hcv] at sc
          have hct : c.eval ρ = true := sc
          refine ⟨⟨fc, by rw [ite_eq_left hct]; exact fa⟩,
            by simp only [Expr.eval, hct, ite_true]; exact sa,
            Nat.add_le_add wc (max_le_max wa wb)⟩
      | ff =>
          rw [hcv] at hok
          obtain ⟨fc, sc, wc⟩ := ihc ε hok.1 ρ hF hρ
          obtain ⟨_, _, wa⟩ := iha ε hok.2.1 ρ hF hρ
          obtain ⟨fb, sb, wb⟩ := ihb ε hok.2.2 ρ hF hρ
          rw [hcv] at sc
          have hcf : c.eval ρ = false := sc
          refine ⟨⟨fc, by simp only [hcf, Bool.false_eq_true, ite_false]; exact fb⟩,
            by simp only [Expr.eval, hcf, Bool.false_eq_true, ite_false]; exact sb,
            Nat.add_le_add wc (max_le_max wa wb)⟩
      | top =>
          rw [hcv] at hok
          obtain ⟨fc, _, wc⟩ := ihc ε hok.1 ρ hF hρ
          obtain ⟨fa, sa, wa⟩ := iha ε hok.2.1 ρ hF hρ
          obtain ⟨fb, sb, wb⟩ := ihb ε hok.2.2 ρ hF hρ
          refine ⟨⟨fc, by split <;> assumption⟩, ?_, Nat.add_le_add wc (max_le_max wa wb)⟩
          simp only [Expr.eval]
          split
          · exact AbsVal.sat_join_left B w _ _ _ _ sa
          · exact AbsVal.sat_join_right B w _ _ _ _ sb
  | pair a b iha ihb =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.1 ρ hF hρ
      obtain ⟨fb, sb, wb⟩ := ihb ε hok.2 ρ hF hρ
      exact ⟨⟨fa, fb⟩, ⟨sa, sb⟩, Nat.add_le_add wa wb⟩
  | fst a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok ρ hF hρ
      exact ⟨fa, sa.1, wa⟩
  | snd a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok ρ hF hρ
      exact ⟨fa, sa.2, wa⟩
  | inl a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok ρ hF hρ
      exact ⟨fa, sa, wa⟩
  | inr a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok ρ hF hρ
      exact ⟨fa, sa, wa⟩
  | none =>
      intro _ _ _ _ _; exact ⟨trivial, trivial, Nat.le_refl 0⟩
  | some a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok ρ hF hρ
      exact ⟨fa, sa, wa⟩
  | caseOpt e n s ihe ihn ihs =>
      intro ε hok ρ hF hρ
      dsimp only [analyzeExpr] at hok ⊢
      rcases heq : (analyzeExpr w H ε e).1 with ⟨tg, av⟩
      cases tg with
      | bot =>
          rw [heq] at hok
          obtain ⟨_, se, _⟩ := ihe ε hok ρ hF hρ
          rw [heq] at se
          exact False.elim se
      | none =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := ihe ε hok.1 ρ hF hρ
          obtain ⟨fn, sn, wn⟩ := ihn ε hok.2 ρ hF hρ
          rw [heq] at se
          cases hx : e.eval ρ with
          | none =>
              refine ⟨⟨fe, by simp [hx, fn]⟩, by simp only [Expr.eval, hx]; exact sn,
                by simp only [exprWork, hx, Option.elim]; exact Nat.add_le_add we wn⟩
          | some _ => rw [hx] at se; exact False.elim se
      | some =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := ihe ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | none => rw [hx] at se; exact False.elim se
          | some x =>
              rw [hx] at se hve
              obtain ⟨fs, ss, ws⟩ := ihs (.cons av ε) hok.2 (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fs]⟩, by simp only [Expr.eval, hx]; exact ss,
                by simp only [exprWork, hx, Option.elim]; exact Nat.add_le_add we ws⟩
      | any =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := ihe ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | none =>
              obtain ⟨fn, sn, wn⟩ := ihn ε hok.2.1 ρ hF hρ
              refine ⟨⟨fe, by simp [hx, fn]⟩,
                by simp only [Expr.eval, hx]; exact AbsVal.sat_join_left B w _ _ _ _ sn,
                by simp only [exprWork, hx, Option.elim]
                   exact Nat.add_le_add we (Nat.le_trans wn (Nat.le_max_left _ _))⟩
          | some x =>
              rw [hx] at se hve
              obtain ⟨fs, ss, ws⟩ := ihs (.cons av ε) hok.2.2 (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fs]⟩,
                by simp only [Expr.eval, hx]; exact AbsVal.sat_join_right B w _ _ _ _ ss,
                by simp only [exprWork, hx, Option.elim]
                   exact Nat.add_le_add we (Nat.le_trans ws (Nat.le_max_right _ _))⟩
  | caseSum e l r ihe ihl ihr =>
      intro ε hok ρ hF hρ
      dsimp only [analyzeExpr] at hok ⊢
      rcases heq : (analyzeExpr w H ε e).1 with ⟨tg, al, ar⟩
      cases tg with
      | bot =>
          rw [heq] at hok
          obtain ⟨_, se, _⟩ := ihe ε hok ρ hF hρ
          rw [heq] at se
          exact False.elim se
      | inl =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := ihe ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | inl x =>
              rw [hx] at se hve
              obtain ⟨fl, sl, wl⟩ := ihl (.cons al ε) hok.2 (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fl]⟩, by simp only [Expr.eval, hx]; exact sl,
                by simp only [exprWork, hx, Sum.elim]; exact Nat.add_le_add we wl⟩
          | inr _ => rw [hx] at se; exact False.elim se
      | inr =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := ihe ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | inl _ => rw [hx] at se; exact False.elim se
          | inr y =>
              rw [hx] at se hve
              obtain ⟨fr, sr, wr⟩ := ihr (.cons ar ε) hok.2 (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fr]⟩, by simp only [Expr.eval, hx]; exact sr,
                by simp only [exprWork, hx, Sum.elim]; exact Nat.add_le_add we wr⟩
      | any =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := ihe ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | inl x =>
              rw [hx] at se hve
              obtain ⟨fl, sl, wl⟩ := ihl (.cons al ε) hok.2.1 (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fl]⟩,
                by simp only [Expr.eval, hx]; exact AbsVal.sat_join_left B w _ _ _ _ sl,
                by simp only [exprWork, hx, Sum.elim]
                   exact Nat.add_le_add we (Nat.le_trans wl (Nat.le_max_left _ _))⟩
          | inr y =>
              rw [hx] at se hve
              obtain ⟨fr, sr, wr⟩ := ihr (.cons ar ε) hok.2.2 (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fr]⟩,
                by simp only [Expr.eval, hx]; exact AbsVal.sat_join_right B w _ _ _ _ sr,
                by simp only [exprWork, hx, Sum.elim]
                   exact Nat.add_le_add we (Nat.le_trans wr (Nat.le_max_right _ _))⟩
  | letE e b ihe ihb =>
      intro ε hok ρ hF hρ
      obtain ⟨fe, se, we⟩ := ihe ε hok.1 ρ hF hρ
      have hve := exprFitsW_val w enc e ρ hF fe
      obtain ⟨fb, sb, wb⟩ := ihb (.cons _ ε) hok.2 (.cons (e.eval ρ) ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
      exact ⟨⟨fe, fb⟩, sb, Nat.add_le_add we wb⟩
  | op o a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.1 ρ hF hρ
      have hva := exprFitsW_val w enc a ρ hF fa
      obtain ⟨so, hio, hwo⟩ := hH o _ _ hva sa hok.2.1
      refine ⟨⟨fa, valFitsW_of_sat B w _ _ _ hok.2.2.1 so,
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hio 1)) hok.2.2.2⟩,
        so, Nat.add_le_add wa hwo⟩
  | nil =>
      intro _ _ _ _ _
      exact ⟨trivial, ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩, Nat.le_refl 0⟩
  | cons x l ihx ihl =>
      intro ε hok ρ hF hρ
      obtain ⟨fx, sx, wx⟩ := ihx ε hok.1 ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := ihl ε hok.2.1 ρ hF hρ
      refine ⟨⟨fx, fl, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hok.2.2⟩,
        ⟨Nat.add_le_add_right sl.1 1, fun y hy => ?_⟩, Nat.add_le_add wx wl⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact AbsVal.sat_join_left B w _ _ _ _ sx
      · exact AbsVal.sat_join_right B w _ _ _ _ (sl.2 y hy)
  | len l ihl =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := ihl ε hok ρ hF hρ
      exact ⟨fl, sl.1, wl⟩
  | take n l ihn ihl =>
      intro ε hok ρ hF hρ
      obtain ⟨fn, sn, wn⟩ := ihn ε hok.1 ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := ihl ε hok.2 ρ hF hρ
      refine ⟨⟨fn, fl⟩, ⟨?_, fun y hy => sl.2 y (mem_take' hy)⟩, Nat.add_le_add wn wl⟩
      simp only [Expr.eval, List.length_take]
      exact min_le_min sn sl.1
  | appendL K a b iha ihb =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.2.1 ρ hF hρ
      obtain ⟨fb, sb, wb⟩ := ihb ε hok.2.2 ρ hF hρ
      refine ⟨⟨hok.1, fa, fb⟩, ⟨?_, fun y hy => ?_⟩, Nat.add_le_add wa wb⟩
      · simp only [Expr.eval, List.length_take, List.length_append]
        exact min_le_min (Nat.le_refl K) (Nat.add_le_add sa.1 sb.1)
      · rcases List.mem_append.1 (mem_take' hy) with hy | hy
        · exact AbsVal.sat_join_left B w _ _ _ _ (sa.2 y hy)
        · exact AbsVal.sat_join_right B w _ _ _ _ (sb.2 y hy)
  | findB K l p ihl ihp =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := ihl ε hok.2.1 ρ hF hρ
      have hvl := exprFitsW_val w enc l ρ hF fl
      have hp := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihp (.cons _ ε) hok.2.2 (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩
          ⟨sl.2 x (mem_take' hx), hρ⟩
      refine ⟨⟨hok.1, fl, fun x hx => (hp x hx).1⟩, ?_, ?_⟩
      · simp only [Expr.eval]
        rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
        · trivial
        · exact sl.2 v (mem_take' (List.mem_of_find?_eq_some hf))
      · have hloop := loopX_le_of_mem K (analyzeExpr w H (.cons (analyzeExpr w H ε l).1.2 ε) p).2.1
          (l.eval ρ) (fun x hx => (hp x hx).2.2)
        have hm : min K (l.eval ρ).length ≤ min K (analyzeExpr w H ε l).1.1 :=
          min_le_min (Nat.le_refl K) sl.1
        exact Nat.add_le_add wl (hloop.trans (Nat.mul_le_mul_right _ hm))
  | anyB K l p ihl ihp =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := ihl ε hok.2.1 ρ hF hρ
      have hvl := exprFitsW_val w enc l ρ hF fl
      have hp := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihp (.cons _ ε) hok.2.2 (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩
          ⟨sl.2 x (mem_take' hx), hρ⟩
      have hloop := loopX_le_of_mem K (analyzeExpr w H (.cons (analyzeExpr w H ε l).1.2 ε) p).2.1
        (l.eval ρ) (fun x hx => (hp x hx).2.2)
      have hm : min K (l.eval ρ).length ≤ min K (analyzeExpr w H ε l).1.1 :=
        min_le_min (Nat.le_refl K) sl.1
      exact ⟨⟨hok.1, fl, fun x hx => (hp x hx).1⟩, trivial,
        Nat.add_le_add wl (hloop.trans (Nat.mul_le_mul_right _ hm))⟩
  | mapB K l f ihl ihf =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := ihl ε hok.2.1 ρ hF hρ
      have hvl := exprFitsW_val w enc l ρ hF fl
      have hf := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihf (.cons _ ε) hok.2.2 (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩
          ⟨sl.2 x (mem_take' hx), hρ⟩
      have hloop := loopX_le_of_mem K (analyzeExpr w H (.cons (analyzeExpr w H ε l).1.2 ε) f).2.1
        (l.eval ρ) (fun x hx => (hf x hx).2.2)
      have hm : min K (l.eval ρ).length ≤ min K (analyzeExpr w H ε l).1.1 :=
        min_le_min (Nat.le_refl K) sl.1
      refine ⟨⟨hok.1, fl, fun x hx => (hf x hx).1⟩, ⟨?_, fun y hy => ?_⟩,
        Nat.add_le_add wl (hloop.trans (Nat.mul_le_mul_right _ hm))⟩
      · simp only [Expr.eval, List.length_map, List.length_take]
        exact min_le_min (Nat.le_refl K) sl.1
      · simp only [Expr.eval, List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact (hf x hx).2.1
  | foldrB K l z f ihl ihz ihf =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := ihl ε hok.2.1 ρ hF hρ
      obtain ⟨fz, sz, wz⟩ := ihz ε hok.2.2.1 ρ hF hρ
      have hvl := exprFitsW_val w enc l ρ hF fl
      have hvz := exprFitsW_val w enc z ρ hF fz
      let m := min K (show Nat from (analyzeExpr w H ε l).1.1)
      let body := fun s => analyzeExpr w H (.cons (analyzeExpr w H ε l).1.2 (.cons s ε)) f
      let inv := AbsVal.join B _ (analyzeExpr w H ε z).1 (body (analyzeExpr w H ε z).1).1
      let stepW := max (body inv).2.1
        (body (AbsVal.addMul B _ inv m (AbsVal.sub B _ (body inv).1 inv))).2.1
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loopFamily B _ body (analyzeExpr w H ε z).1 m
        (fun _ => True) stepW hok.2.2.2
      have hstep : ∀ j x acc, j < m → x ∈ (l.eval ρ).take K →
          ValFitsW w enc _ acc ∧ AbsVal.Sat B w _ (sh j) acc →
          exprFitsW w enc f (.cons x (.cons acc ρ)) ∧
          (ValFitsW w enc _ (f.eval (.cons x (.cons acc ρ))) ∧
            AbsVal.Sat B w _ (sh (j + 1)) (f.eval (.cons x (.cons acc ρ)))) ∧
          exprWork opW f (.cons x (.cons acc ρ)) ≤ stepW := by
        intro j x acc hj hx ⟨hfacc, hsacc⟩
        obtain ⟨hbok, hble, hbw⟩ := hb j hj
        have hfx := hvl.2 x (mem_take' hx)
        have hsx := sl.2 x (mem_take' hx)
        obtain ⟨ff, sf, wf⟩ := ihf (.cons _ (.cons _ ε)) hbok (.cons x (.cons acc ρ))
          ⟨hfx, hfacc, hF⟩ ⟨hsx, hsacc, hρ⟩
        exact ⟨ff, ⟨exprFitsW_val w enc f _ ⟨hfx, hfacc, hF⟩ ff,
          AbsVal.sat_mono B w _ _ _ _ hble sf⟩, wf.trans hbw⟩
      have hfold := foldr_idx_work
        (fun j b => ValFitsW w enc _ b ∧ AbsVal.Sat B w _ (sh j) b)
        (fun x => x ∈ (l.eval ρ).take K)
        (fun y acc => f.eval (.cons y (.cons acc ρ)))
        (fun y acc => exprWork opW f (.cons y (.cons acc ρ)))
        m stepW (z.eval ρ)
        ⟨hvz, AbsVal.sat_mono B w _ _ _ _ h0 sz⟩
        (fun j x b hj hx hb' => ⟨(hstep j x b hj hx hb').2.1, (hstep j x b hj hx hb').2.2⟩)
      have hlen : ((l.eval ρ).take K).length ≤ m := by
        rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
      have hres := hfold ((l.eval ρ).take K) (fun y hy => hy) hlen
      refine ⟨⟨hok.1, fl, fz, fun j x hx => ?_⟩,
        AbsVal.sat_mono B w _ _ _ _ (hout _ hlen) hres.1.2,
        Nat.add_le_add (Nat.add_le_add wl wz) (hres.2.trans (Nat.mul_le_mul_right stepW hlen))⟩
      have hxm : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hx
      have hjl : j < ((l.eval ρ).take K).length := by
        rcases Nat.lt_or_ge j ((l.eval ρ).take K).length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hx; cases hx
      have hdl : (((l.eval ρ).take K).drop (j + 1)).length < m := by
        rw [List.length_drop]; omega
      exact (hstep _ x _ hdl hxm
        (hfold _ (fun y hy => List.mem_of_mem_drop hy) (Nat.le_of_lt hdl)).1).1
  | tconst a iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok ρ hF hρ
      exact ⟨fa, fun _ _ => sa, wa⟩
  | tget m i ihm ihi =>
      intro ε hok ρ hF hρ
      obtain ⟨fm, sm, wm⟩ := ihm ε hok.1 ρ hF hρ
      obtain ⟨fi, _, wi⟩ := ihi ε hok.2 ρ hF hρ
      have hvi : Fits w (i.eval ρ) := exprFitsW_val w enc i ρ hF fi
      exact ⟨⟨fm, fi⟩, sm (i.eval ρ) hvi, Nat.add_le_add wm wi⟩
  | tset m i a ihm ihi iha =>
      intro ε hok ρ hF hρ
      obtain ⟨fm, sm, wm⟩ := ihm ε hok.1 ρ hF hρ
      obtain ⟨fi, _, wi⟩ := ihi ε hok.2.1 ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := iha ε hok.2.2 ρ hF hρ
      refine ⟨⟨fm, fi, fa⟩, fun j hj => ?_, Nat.add_le_add (Nat.add_le_add wm wi) wa⟩
      simp only [Expr.eval]
      split
      · exact AbsVal.sat_join_right B w _ _ _ _ sa
      · exact AbsVal.sat_join_left B w _ _ _ _ (sm j hj)

end ExprAnalyze

/-! ## §3. Executable Single-Pass Computation Analyzer (`analyzeComp`) -/

section CompAnalyze

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

/-- Interface hooks for the unified analyzer: sampler outputs/work, target answer outputs,
query-domain obligations, and query work bounds. -/
structure IfAbsHooks (I : Iface S T) (B : BaseAbs S enc) where
  smpVal : (s : I.smp.Samp) → AbsVal B (I.smp.sDom s) → AbsVal B (I.smp.sTy s)
  smpWork : (s : I.smp.Samp) → AbsVal B (I.smp.sDom s) → Nat
  smpCond : (s : I.smp.Samp) → AbsVal B (I.smp.sDom s) → Prop := fun _ _ => True
  ansVal : (g : I.Tag) → AbsVal B (I.dom g) → AbsVal B (I.cod g)
  qDomCond : (g : I.Tag) → AbsVal B (I.dom g) → Prop := fun _ _ => True
  qWork : (g : I.Tag) → AbsVal B (I.dom g) → Nat

/-- Soundness of sampler hooks. -/
@[expose] def IfAbsHooks.SmpSound (w : Nat) (smpW : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat)
    (G : IfAbsHooks I B) : Prop :=
  ∀ (s : I.smp.Samp) (a : AbsVal B (I.smp.sDom s)) (x : (I.smp.sDom s).denote),
    ValFitsW w enc (I.smp.sDom s) x →
    AbsVal.Sat B w (I.smp.sDom s) a x →
    G.smpCond s a →
    (∀ y ∈ support (I.smp.samp s x), AbsVal.Sat B w (I.smp.sTy s) (G.smpVal s a) y) ∧
    smpW s x ≤ G.smpWork s a

/-- Soundness of target query / answer hooks for guard `A`, query predicate `Q`, and query work `qW`. -/
@[expose] def IfAbsHooks.QuerySound (w : Nat) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qW : (g : I.Tag) → (I.dom g).denote → Nat)
    (G : IfAbsHooks I B) : Prop :=
  ∀ (g : I.Tag) (a : AbsVal B (I.dom g)) (x : (I.dom g).denote),
    ValFitsW w enc (I.dom g) x →
    AbsVal.Sat B w (I.dom g) a x →
    G.qDomCond g a →
    Q g x ∧
    qW g x ≤ G.qWork g a ∧
    ∀ y, A g x y → AbsVal.Sat B w (I.cod g) (G.ansVal g a) y

/-- **Single-pass path-sensitive computation analyzer covering all 13 `Comp` constructors.**
Returns `(outVal, workBound, sideCond)`. -/
@[expose] def analyzeComp (w : Nat) (H : OpAbsHooks O B) (G : IfAbsHooks I B) :
    {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Comp O I Γ t → AbsVal B t × Nat × Prop
  | _, _, ε, .ret e => analyzeExpr w H ε e
  | _, _, ε, .bind c k =>
      let rc := analyzeComp w H G ε c
      let rk := analyzeComp w H G (.cons rc.1 ε) k
      (rk.1, rc.2.1 + rk.2.1, rc.2.2 ∧ AbsVal.Caps B w _ rc.1 ∧ rk.2.2)
  | _, t, ε, .ite b c d =>
      let rb := analyzeExpr w H ε b
      match rb.1 with
      | BoolAbs.bot => (AbsVal.bot B t, rb.2.1, rb.2.2)
      | BoolAbs.tt =>
          let rc := analyzeComp w H G ε c
          (rc.1, rb.2.1 + rc.2.1, rb.2.2 ∧ rc.2.2)
      | BoolAbs.ff =>
          let rd := analyzeComp w H G ε d
          (rd.1, rb.2.1 + rd.2.1, rb.2.2 ∧ rd.2.2)
      | BoolAbs.top =>
          let rc := analyzeComp w H G ε c
          let rd := analyzeComp w H G ε d
          (AbsVal.join B t rc.1 rd.1, rb.2.1 + max rc.2.1 rd.2.1, rb.2.2 ∧ rc.2.2 ∧ rd.2.2)
  | _, u, ε, .caseOpt (t := t) e n s =>
      let re := analyzeExpr w H ε e
      match re.1.1 with
      | .bot => (AbsVal.bot B u, re.2.1, re.2.2)
      | .none =>
          let rn := analyzeComp w H G ε n
          (rn.1, re.2.1 + rn.2.1, re.2.2 ∧ rn.2.2)
      | .some =>
          let rs := analyzeComp w H G (.cons (show AbsVal B t from re.1.2) ε) s
          (rs.1, re.2.1 + rs.2.1, re.2.2 ∧ rs.2.2)
      | .any =>
          let rn := analyzeComp w H G ε n
          let rs := analyzeComp w H G (.cons (show AbsVal B t from re.1.2) ε) s
          (AbsVal.join B u rn.1 rs.1, re.2.1 + max rn.2.1 rs.2.1, re.2.2 ∧ rn.2.2 ∧ rs.2.2)
  | _, v, ε, .caseSum e l r =>
      let re := analyzeExpr w H ε e
      match re.1.1 with
      | .bot => (AbsVal.bot B v, re.2.1, re.2.2)
      | .inl =>
          let rl := analyzeComp w H G (.cons re.1.2.1 ε) l
          (rl.1, re.2.1 + rl.2.1, re.2.2 ∧ rl.2.2)
      | .inr =>
          let rr := analyzeComp w H G (.cons re.1.2.2 ε) r
          (rr.1, re.2.1 + rr.2.1, re.2.2 ∧ rr.2.2)
      | .any =>
          let rl := analyzeComp w H G (.cons re.1.2.1 ε) l
          let rr := analyzeComp w H G (.cons re.1.2.2 ε) r
          (AbsVal.join B v rl.1 rr.1, re.2.1 + max rl.2.1 rr.2.1, re.2.2 ∧ rl.2.2 ∧ rr.2.2)
  | _, _, ε, .sample s e =>
      let re := analyzeExpr w H ε e
      let outV := G.smpVal s re.1
      (outV, re.2.1 + G.smpWork s re.1,
       re.2.2 ∧ G.smpCond s re.1 ∧ AbsVal.Caps B w (I.smp.sTy s) outV)
  | _, _, ε, .query g e =>
      let re := analyzeExpr w H ε e
      let outV := G.ansVal g re.1
      (outV, re.2.1 + G.qWork g re.1,
       re.2.2 ∧ G.qDomCond g re.1 ∧ AbsVal.Caps B w (I.cod g) outV)
  | _, t, ε, .iter n e body =>
      let re := analyzeExpr w H ε e
      let F := fun s => analyzeComp w H G (.cons s ε) body
      let inv := AbsVal.join B t re.1 (F re.1).1
      let stepW := max (F inv).2.1
        (F (AbsVal.addMul B t inv n (AbsVal.sub B t (F inv).1 inv))).2.1
      (loopVal B t (fun s => (F s).1) re.1 n,
       re.2.1 + n * stepW,
       Fits w n ∧ re.2.2 ∧ loopOk B t F re.1 n (AbsVal.Caps B w t) stepW)
  | _, _, ε, .findM K l p =>
      let rl := analyzeExpr w H ε l
      let rp := analyzeComp w H G (.cons rl.1.2 ε) p
      ((.any, rl.1.2), rl.2.1 + min K (show Nat from rl.1.1) * rp.2.1,
       Fits w K ∧ rl.2.2 ∧ rp.2.2)
  | _, _, ε, .anyM K l p =>
      let rl := analyzeExpr w H ε l
      let rp := analyzeComp w H G (.cons rl.1.2 ε) p
      (.top, rl.2.1 + min K (show Nat from rl.1.1) * rp.2.1, Fits w K ∧ rl.2.2 ∧ rp.2.2)
  | _, _, ε, .mapM K l f =>
      let rl := analyzeExpr w H ε l
      let rf := analyzeComp w H G (.cons rl.1.2 ε) f
      ((min K (show Nat from rl.1.1), rf.1), rl.2.1 + min K (show Nat from rl.1.1) * rf.2.1,
       Fits w K ∧ rl.2.2 ∧ rf.2.2)
  | _, _, ε, .consumeFirstM (t := t) K l p mk =>
      let rl := analyzeExpr w H ε l
      let rp := analyzeComp w H G (.cons rl.1.2 ε) p
      let rmk := analyzeExpr w H (.cons rl.1.2 ε) mk
      ((.top, (min K (show Nat from rl.1.1), AbsVal.join B t rl.1.2 rmk.1)),
       rl.2.1 + min K (show Nat from rl.1.1) * (rp.2.1 + rmk.2.1),
       Fits w K ∧ rl.2.2 ∧ rp.2.2 ∧ rmk.2.2)
  | _, u, ε, .foldM K l z f =>
      let rl := analyzeExpr w H ε l
      let rz := analyzeExpr w H ε z
      let m := min K ((show Nat from rl.1.1) + 1)
      let F := fun s => analyzeComp w H G (.cons rl.1.2 (.cons s ε)) f
      let inv := AbsVal.join B u rz.1 (F rz.1).1
      let stepW := max (F inv).2.1
        (F (AbsVal.addMul B u inv m (AbsVal.sub B u (F inv).1 inv))).2.1
      (loopVal B u (fun s => (F s).1) rz.1 m,
       rl.2.1 + rz.2.1 + K * stepW,
       Fits w K ∧ rl.2.2 ∧ rz.2.2 ∧ loopOk B u F rz.1 m (AbsVal.Caps B w u) stepW)

/-- **Master Soundness Theorem of `analyzeComp`**: proves `AutoOK` (`compFitsW`, `AbsVal.Sat`
output invariant, `compQFit` / `WireQDom`, AND `dynX ≤ workCap`) in a single structural pass! -/
theorem analyzeComp_sound (w : Nat) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    (H : OpAbsHooks O B) (G : IfAbsHooks I B)
    (hH : H.Sound w W.f) (hS : G.SmpSound w W.s) (hQ : G.QuerySound w A Q W.q) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ε : AbsEnv B Γ),
      (analyzeComp w H G ε c).2.2 →
      AutoOK w enc B A Q W ε c (analyzeComp w H G ε c).1 (analyzeComp w H G ε c).2.1 := by
  intro Γ t c
  induction c with
  | ret e =>
      intro ε hok ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok ρ hF hρ
      refine ⟨fe, fun y hy => ?_, trivial, we⟩
      simp only [wireEval] at hy
      cases mem_gsupp_pure hy
      exact se
  | bind c k ihc ihk =>
      intro ε hok ρ hF hρ
      obtain ⟨fc, sc, qc, wc⟩ := ihc ε hok.1 ρ hF hρ
      have hk := fun x (hx : x ∈ gsupp I A (wireEval c ρ)) =>
        ihk (.cons _ ε) hok.2.2 (.cons x ρ)
          ⟨valFitsW_of_sat B w _ _ _ hok.2.1 (sc x hx), hF⟩ ⟨sc x hx, hρ⟩
      refine ⟨⟨fc, fun x hx => ⟨valFitsW_of_sat B w _ _ _ hok.2.1 (sc x hx), (hk x hx).1⟩⟩,
        fun y hy => ?_, ⟨qc, fun x hx => (hk x hx).2.2.1⟩, ?_⟩
      · simp only [wireEval] at hy
        obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
        exact (hk x hx).2.1 y hyk
      · simp only [dynX]
        refine Nat.add_le_add wc (csSup_le' ?_)
        rintro _ ⟨x, hx, rfl⟩
        exact (hk x hx).2.2.2
  | ite b c d ihc ihd =>
      intro ε hok ρ hF hρ
      dsimp only [analyzeComp] at hok ⊢
      cases hbv : (analyzeExpr w H ε b).1 with
      | bot =>
          rw [hbv] at hok
          obtain ⟨_, sb, _⟩ := analyzeExpr_sound w W.f H hH b ε hok ρ hF hρ
          rw [hbv] at sb
          exact False.elim sb
      | tt =>
          rw [hbv] at hok
          obtain ⟨fb, sb, wb⟩ := analyzeExpr_sound w W.f H hH b ε hok.1 ρ hF hρ
          obtain ⟨fc, sc, qc, wc⟩ := ihc ε hok.2 ρ hF hρ
          rw [hbv] at sb
          have hbt : b.eval ρ = true := sb
          refine ⟨⟨fb, by simp only [hbt, ite_true]; exact fc⟩,
            fun y hy => by simp only [wireEval, hbt, ite_true] at hy; exact sc y hy,
            by simp only [compQFit, hbt, ite_true]; exact qc,
            by simp only [dynX, hbt, ite_true]; exact Nat.add_le_add wb wc⟩
      | ff =>
          rw [hbv] at hok
          obtain ⟨fb, sb, wb⟩ := analyzeExpr_sound w W.f H hH b ε hok.1 ρ hF hρ
          obtain ⟨fd, sd, qd, wd⟩ := ihd ε hok.2 ρ hF hρ
          rw [hbv] at sb
          have hbf : b.eval ρ = false := sb
          refine ⟨⟨fb, by simp only [hbf, Bool.false_eq_true, ite_false]; exact fd⟩,
            fun y hy => by simp only [wireEval, hbf, Bool.false_eq_true, ite_false] at hy; exact sd y hy,
            by simp only [compQFit, hbf, Bool.false_eq_true, ite_false]; exact qd,
            by simp only [dynX, hbf, Bool.false_eq_true, ite_false]; exact Nat.add_le_add wb wd⟩
      | top =>
          rw [hbv] at hok
          obtain ⟨fb, _, wb⟩ := analyzeExpr_sound w W.f H hH b ε hok.1 ρ hF hρ
          obtain ⟨fc, sc, qc, wc⟩ := ihc ε hok.2.1 ρ hF hρ
          obtain ⟨fd, sd, qd, wd⟩ := ihd ε hok.2.2 ρ hF hρ
          refine ⟨⟨fb, by split <;> assumption⟩, fun y hy => ?_, ?_, ?_⟩
          · simp only [wireEval] at hy
            split at hy
            · exact AbsVal.sat_join_left B w _ _ _ _ (sc y hy)
            · exact AbsVal.sat_join_right B w _ _ _ _ (sd y hy)
          · simp only [compQFit]; split <;> assumption
          · simp only [dynX]
            split
            · exact Nat.add_le_add wb (wc.trans (Nat.le_max_left _ _))
            · exact Nat.add_le_add wb (wd.trans (Nat.le_max_right _ _))
  | caseOpt e n s ihn ihs =>
      intro ε hok ρ hF hρ
      dsimp only [analyzeComp] at hok ⊢
      rcases heq : (analyzeExpr w H ε e).1 with ⟨tg, av⟩
      cases tg with
      | bot =>
          rw [heq] at hok
          obtain ⟨_, se, _⟩ := analyzeExpr_sound w W.f H hH e ε hok ρ hF hρ
          rw [heq] at se
          exact False.elim se
      | none =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok.1 ρ hF hρ
          obtain ⟨fn, sn, qn, wn⟩ := ihn ε hok.2 ρ hF hρ
          rw [heq] at se
          cases hx : e.eval ρ with
          | none =>
              refine ⟨⟨fe, by simp [hx, fn]⟩,
                fun y hy => by simp only [wireEval, hx] at hy; exact sn y hy,
                by simp only [compQFit, hx]; exact qn,
                by simp only [dynX, hx, Option.elim]; exact Nat.add_le_add we wn⟩
          | some _ => rw [hx] at se; exact False.elim se
      | some =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | none => rw [hx] at se; exact False.elim se
          | some x =>
              rw [hx] at se hve
              obtain ⟨fs, ss, qs, ws⟩ := ihs (.cons av ε) hok.2 (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fs]⟩,
                fun y hy => by simp only [wireEval, hx] at hy; exact ss y hy,
                by simp only [compQFit, hx]; exact qs,
                by simp only [dynX, hx, Option.elim]; exact Nat.add_le_add we ws⟩
      | any =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | none =>
              obtain ⟨fn, sn, qn, wn⟩ := ihn ε hok.2.1 ρ hF hρ
              refine ⟨⟨fe, by simp [hx, fn]⟩,
                fun y hy => by
                  simp only [wireEval, hx] at hy
                  exact AbsVal.sat_join_left B w _ _ _ _ (sn y hy),
                by simp only [compQFit, hx]; exact qn,
                by simp only [dynX, hx, Option.elim]
                   exact Nat.add_le_add we (wn.trans (Nat.le_max_left _ _))⟩
          | some x =>
              rw [hx] at se hve
              obtain ⟨fs, ss, qs, ws⟩ := ihs (.cons av ε) hok.2.2 (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fs]⟩,
                fun y hy => by
                  simp only [wireEval, hx] at hy
                  exact AbsVal.sat_join_right B w _ _ _ _ (ss y hy),
                by simp only [compQFit, hx]; exact qs,
                by simp only [dynX, hx, Option.elim]
                   exact Nat.add_le_add we (ws.trans (Nat.le_max_right _ _))⟩
  | caseSum e l r ihl ihr =>
      intro ε hok ρ hF hρ
      dsimp only [analyzeComp] at hok ⊢
      rcases heq : (analyzeExpr w H ε e).1 with ⟨tg, al, ar⟩
      cases tg with
      | bot =>
          rw [heq] at hok
          obtain ⟨_, se, _⟩ := analyzeExpr_sound w W.f H hH e ε hok ρ hF hρ
          rw [heq] at se
          exact False.elim se
      | inl =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | inl x =>
              rw [hx] at se hve
              obtain ⟨fl, sl, ql, wl⟩ := ihl (.cons al ε) hok.2 (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fl]⟩,
                fun y hy => by simp only [wireEval, hx] at hy; exact sl y hy,
                by simp only [compQFit, hx]; exact ql,
                by simp only [dynX, hx, Sum.elim]; exact Nat.add_le_add we wl⟩
          | inr _ => rw [hx] at se; exact False.elim se
      | inr =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | inl _ => rw [hx] at se; exact False.elim se
          | inr y =>
              rw [hx] at se hve
              obtain ⟨fr, sr, qr, wr⟩ := ihr (.cons ar ε) hok.2 (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fr]⟩,
                fun z hz => by simp only [wireEval, hx] at hz; exact sr z hz,
                by simp only [compQFit, hx]; exact qr,
                by simp only [dynX, hx, Sum.elim]; exact Nat.add_le_add we wr⟩
      | any =>
          rw [heq] at hok
          obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok.1 ρ hF hρ
          have hve := exprFitsW_val w enc e ρ hF fe
          rw [heq] at se
          cases hx : e.eval ρ with
          | inl x =>
              rw [hx] at se hve
              obtain ⟨fl, sl, ql, wl⟩ := ihl (.cons al ε) hok.2.1 (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fl]⟩,
                fun z hz => by
                  simp only [wireEval, hx] at hz
                  exact AbsVal.sat_join_left B w _ _ _ _ (sl z hz),
                by simp only [compQFit, hx]; exact ql,
                by simp only [dynX, hx, Sum.elim]
                   exact Nat.add_le_add we (wl.trans (Nat.le_max_left _ _))⟩
          | inr y =>
              rw [hx] at se hve
              obtain ⟨fr, sr, qr, wr⟩ := ihr (.cons ar ε) hok.2.2 (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by simp [hx, fr]⟩,
                fun z hz => by
                  simp only [wireEval, hx] at hz
                  exact AbsVal.sat_join_right B w _ _ _ _ (sr z hz),
                by simp only [compQFit, hx]; exact qr,
                by simp only [dynX, hx, Sum.elim]
                   exact Nat.add_le_add we (wr.trans (Nat.le_max_right _ _))⟩
  | sample s e =>
      intro ε hok ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok.1 ρ hF hρ
      have hve := exprFitsW_val w enc e ρ hF fe
      obtain ⟨hsat, hws⟩ := hS s _ _ hve se hok.2.1
      refine ⟨⟨fe, fun x hx => valFitsW_of_sat B w _ _ _ hok.2.2 (hsat x hx)⟩,
        fun y hy => by simp only [wireEval] at hy; exact hsat y (gsupp_coins_subset A _ hy),
        trivial, Nat.add_le_add we hws⟩
  | query g e =>
      intro ε hok ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok.1 ρ hF hρ
      have hve := exprFitsW_val w enc e ρ hF fe
      obtain ⟨hqd, hwq, hans⟩ := hQ g _ _ hve se hok.2.1
      refine ⟨⟨fe, fun y hy => valFitsW_of_sat B w _ _ _ hok.2.2 (hans y hy)⟩,
        fun y hy => by
          simp only [wireEval] at hy
          exact hans y (gsupp_query_inr_subset A g _ hy),
        hqd, Nat.add_le_add we hwq⟩
  | iter n e body ihb =>
      intro ε hok ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε hok.2.1 ρ hF hρ
      let F := fun s => analyzeComp w H G (.cons s ε) body
      let inv := AbsVal.join B _ (analyzeExpr w H ε e).1 (F (analyzeExpr w H ε e).1).1
      let stepW := max (F inv).2.1
        (F (AbsVal.addMul B _ inv n (AbsVal.sub B _ (F inv).1 inv))).2.1
      obtain ⟨sh, cCap, h0, hb, hout, hc, hcl⟩ := loopFamily B _ F (analyzeExpr w H ε e).1 n
        (AbsVal.Caps B w _) stepW hok.2.2
      have hstep : ∀ j a, j < n → AbsVal.Sat B w _ (sh j) a →
          compFitsW w enc A body (.cons a ρ) ∧
          (∀ y ∈ gsupp I A (wireEval body (.cons a ρ)), AbsVal.Sat B w _ (sh (j + 1)) y) ∧
          compQFit A Q body (.cons a ρ) ∧
          dynX A W body (.cons a ρ) ≤ stepW := by
        intro j a hj ha
        obtain ⟨hbok, hble, hbw⟩ := hb j hj
        have hfa : ValFitsW w enc _ a :=
          valFitsW_of_sat B w _ _ _ hc (AbsVal.sat_mono B w _ _ _ _ (hcl j (Nat.le_of_lt hj)) ha)
        obtain ⟨fb, sb, qb, wb⟩ := ihb (.cons (sh j) ε) hbok (.cons a ρ) ⟨hfa, hF⟩ ⟨ha, hρ⟩
        exact ⟨fb, fun y hy => AbsVal.sat_mono B w _ _ _ _ hble (sb y hy), qb, wb.trans hbw⟩
      have hinv : ∀ j, j ≤ n → ∀ y ∈ gsupp I A
          (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
          AbsVal.Sat B w _ (sh j) y := by
        intro j hj y hy
        have := GsuppFits.gsupp_iterM_fits A
          (fun k a => k ≤ n → AbsVal.Sat B w _ (sh k) a) 1
          (fun a => wireEval body (.cons a ρ))
          (fun k a ha y hy hk => (hstep k a (by omega) (ha (by omega))).2.1 y hy)
          j 0 (e.eval ρ) (fun _ => AbsVal.sat_mono B w _ _ _ _ h0 se) y hy
        simpa using this (by simpa using hj)
      refine ⟨⟨hok.1, fe, fun j hj a ha => ?_⟩, fun y hy => ?_,
        fun j hj a ha => (hstep j a hj (hinv j (Nat.le_of_lt hj) a ha)).2.2.1, ?_⟩
      · have hsa := hinv j (Nat.le_of_lt hj) a ha
        exact ⟨valFitsW_of_sat B w _ _ _ hc
            (AbsVal.sat_mono B w _ _ _ _ (hcl j (Nat.le_of_lt hj)) hsa),
          (hstep j a hj hsa).1⟩
      · simp only [wireEval] at hy
        exact AbsVal.sat_mono B w _ _ _ _ (hout n (Nat.le_refl n)) (hinv n (Nat.le_refl n) y hy)
      · simp only [dynX]
        refine Nat.add_le_add we (Nat.mul_le_mul_left n (csSup_le' ?_))
        rintro _ ⟨k, hk, a, ha, rfl⟩
        exact (hstep k a hk (hinv k (Nat.le_of_lt hk) a ha)).2.2.2
  | findM K l p ihp =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := analyzeExpr_sound w W.f H hH l ε hok.2.1 ρ hF hρ
      have hvl := exprFitsW_val w enc l ρ hF fl
      have hp := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihp (.cons _ ε) hok.2.2 (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩
          ⟨sl.2 x (mem_take' hx), hρ⟩
      have hloop := loopX_le_of_mem K (analyzeComp w H G (.cons (analyzeExpr w H ε l).1.2 ε) p).2.1
        (l.eval ρ) (fun x hx => (hp x hx).2.2.2)
      have hm : min K (l.eval ρ).length ≤ min K (analyzeExpr w H ε l).1.1 :=
        min_le_min (Nat.le_refl K) sl.1
      refine ⟨⟨hok.1, fl, fun x hx => (hp x hx).1⟩, fun y hy => ?_,
        fun x hx => (hp x hx).2.2.1,
        Nat.add_le_add wl (hloop.trans (Nat.mul_le_mul_right _ hm))⟩
      simp only [wireEval] at hy
      rcases y with _ | v
      · trivial
      · exact sl.2 v (mem_take' (gsupp_findML_mem A _ _ v hy))
  | anyM K l p ihp =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := analyzeExpr_sound w W.f H hH l ε hok.2.1 ρ hF hρ
      have hvl := exprFitsW_val w enc l ρ hF fl
      have hp := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihp (.cons _ ε) hok.2.2 (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩
          ⟨sl.2 x (mem_take' hx), hρ⟩
      have hloop := loopX_le_of_mem K (analyzeComp w H G (.cons (analyzeExpr w H ε l).1.2 ε) p).2.1
        (l.eval ρ) (fun x hx => (hp x hx).2.2.2)
      have hm : min K (l.eval ρ).length ≤ min K (analyzeExpr w H ε l).1.1 :=
        min_le_min (Nat.le_refl K) sl.1
      exact ⟨⟨hok.1, fl, fun x hx => (hp x hx).1⟩, fun _ _ => trivial,
        fun x hx => (hp x hx).2.2.1,
        Nat.add_le_add wl (hloop.trans (Nat.mul_le_mul_right _ hm))⟩
  | mapM K l f ihf =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := analyzeExpr_sound w W.f H hH l ε hok.2.1 ρ hF hρ
      have hvl := exprFitsW_val w enc l ρ hF fl
      have hf := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihf (.cons _ ε) hok.2.2 (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩
          ⟨sl.2 x (mem_take' hx), hρ⟩
      have hloop := loopX_le_of_mem K (analyzeComp w H G (.cons (analyzeExpr w H ε l).1.2 ε) f).2.1
        (l.eval ρ) (fun x hx => (hf x hx).2.2.2)
      have hm : min K (l.eval ρ).length ≤ min K (analyzeExpr w H ε l).1.1 :=
        min_le_min (Nat.le_refl K) sl.1
      refine ⟨⟨hok.1, fl, fun x hx => (hf x hx).1⟩, fun y hy => ?_,
        fun x hx => (hf x hx).2.2.1,
        Nat.add_le_add wl (hloop.trans (Nat.mul_le_mul_right _ hm))⟩
      simp only [wireEval] at hy
      obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ _ y hy
      refine ⟨?_, fun z hz => ?_⟩
      · rw [hlen, List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
      · obtain ⟨x, hx, hz⟩ := hmem z hz
        exact (hf x hx).2.1 z hz
  | consumeFirstM K l p mk ihp =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := analyzeExpr_sound w W.f H hH l ε hok.2.1 ρ hF hρ
      have hvl := exprFitsW_val w enc l ρ hF fl
      have hp := fun x (hx : x ∈ (l.eval ρ).take K) =>
        ihp (.cons _ ε) hok.2.2.1 (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩
          ⟨sl.2 x (mem_take' hx), hρ⟩
      have hmk := fun x (hx : x ∈ (l.eval ρ).take K) =>
        analyzeExpr_sound w W.f H hH mk (.cons _ ε) hok.2.2.2 (.cons x ρ)
          ⟨hvl.2 x (mem_take' hx), hF⟩ ⟨sl.2 x (mem_take' hx), hρ⟩
      have hloop := loopX_le_of_mem K
        ((analyzeComp w H G (.cons (analyzeExpr w H ε l).1.2 ε) p).2.1 +
          (analyzeExpr w H (.cons (analyzeExpr w H ε l).1.2 ε) mk).2.1)
        (l.eval ρ) (fun x hx => Nat.add_le_add (hp x hx).2.2.2 (hmk x hx).2.2)
      have hm : min K (l.eval ρ).length ≤ min K (analyzeExpr w H ε l).1.1 :=
        min_le_min (Nat.le_refl K) sl.1
      refine ⟨⟨hok.1, fl, fun x hx => ⟨(hp x hx).1, (hmk x hx).1⟩⟩, fun y hy => ?_,
        fun x hx => (hp x hx).2.2.1,
        Nat.add_le_add wl (hloop.trans (Nat.mul_le_mul_right _ hm))⟩
      simp only [wireEval] at hy
      obtain ⟨hlen, hmem⟩ := gsupp_consumeFirstML_mem A _ _ _ y hy
      refine ⟨trivial, ?_, fun z hz => ?_⟩
      · rw [hlen, List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
      · obtain ⟨x, hx, rfl | rfl⟩ := hmem z hz
        · exact AbsVal.sat_join_left B w _ _ _ _ (sl.2 _ (mem_take' hx))
        · exact AbsVal.sat_join_right B w _ _ _ _ (hmk x hx).2.1
  | foldM K l z f ihf =>
      intro ε hok ρ hF hρ
      obtain ⟨fl, sl, wl⟩ := analyzeExpr_sound w W.f H hH l ε hok.2.1 ρ hF hρ
      obtain ⟨fz, sz, wz⟩ := analyzeExpr_sound w W.f H hH z ε hok.2.2.1 ρ hF hρ
      have hvl := exprFitsW_val w enc l ρ hF fl
      let m := min K ((show Nat from (analyzeExpr w H ε l).1.1) + 1)
      let F := fun s => analyzeComp w H G (.cons (analyzeExpr w H ε l).1.2 (.cons s ε)) f
      let inv := AbsVal.join B _ (analyzeExpr w H ε z).1 (F (analyzeExpr w H ε z).1).1
      let stepW := max (F inv).2.1
        (F (AbsVal.addMul B _ inv m (AbsVal.sub B _ (F inv).1 inv))).2.1
      obtain ⟨sh, cCap, h0, hb, hout, hc, hcl⟩ := loopFamily B _ F (analyzeExpr w H ε z).1 m
        (AbsVal.Caps B w _) stepW hok.2.2.2
      have hstep : ∀ j x acc, j < m → ValFitsW w enc _ x →
          AbsVal.Sat B w _ (analyzeExpr w H ε l).1.2 x → AbsVal.Sat B w _ (sh j) acc →
          compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
          (∀ y ∈ gsupp I A (wireEval f (.cons x (.cons acc ρ))), AbsVal.Sat B w _ (sh (j + 1)) y) ∧
          compQFit A Q f (.cons x (.cons acc ρ)) ∧
          dynX A W f (.cons x (.cons acc ρ)) ≤ stepW := by
        intro j x acc hj hfx hsx hacc
        obtain ⟨hbok, hble, hbw⟩ := hb j hj
        have hfacc : ValFitsW w enc _ acc :=
          valFitsW_of_sat B w _ _ _ hc (AbsVal.sat_mono B w _ _ _ _ (hcl j (Nat.le_of_lt hj)) hacc)
        obtain ⟨ff, sf, qf, wf⟩ := ihf _ hbok (.cons x (.cons acc ρ))
          ⟨hfx, hfacc, hF⟩ ⟨hsx, hacc, hρ⟩
        exact ⟨ff, fun y hy => AbsVal.sat_mono B w _ _ _ _ hble (sf y hy), qf, wf.trans hbw⟩
      have hinv : ∀ xs : List _, (∀ x ∈ xs, ValFitsW w enc _ x ∧
            AbsVal.Sat B w _ (analyzeExpr w H ε l).1.2 x) →
          xs.length ≤ m →
          ∀ y ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) xs), AbsVal.Sat B w _ (sh xs.length) y := by
        intro xs hxs hl y hy
        have := GsuppFits.gsupp_foldML_fits A
          (fun k b => k ≤ m → AbsVal.Sat B w _ (sh k) b)
          (fun x => ValFitsW w enc _ x ∧ AbsVal.Sat B w _ (analyzeExpr w H ε l).1.2 x) 1
          (fun x acc => wireEval f (.cons x (.cons acc ρ)))
          (fun k x b hx hb' b' hb'' hk =>
            (hstep k x b (by omega) hx.1 hx.2 (hb' (by omega))).2.1 b' hb'')
          xs 0 (z.eval ρ) hxs (fun _ => AbsVal.sat_mono B w _ _ _ _ h0 sz) y hy
        simpa using this (by simpa using hl)
      have hsl : ∀ j, ∀ v ∈ (l.eval ρ).take j,
          ValFitsW w enc _ v ∧ AbsVal.Sat B w _ (analyzeExpr w H ε l).1.2 v :=
        fun j v hv => ⟨hvl.2 v (mem_take' hv), sl.2 v (mem_take' hv)⟩
      have hlen : ((l.eval ρ).take K).length ≤ m := by
        rw [List.length_take]
        have h1 := sl.1
        omega
      refine ⟨⟨hok.1, fl, fz, fun j hj x hx acc hacc => ?_⟩, fun y hy => ?_,
        fun j hj x hx acc hacc => ?_, ?_⟩
      · have hjl : j < (l.eval ρ).length := by
          rcases Nat.lt_or_ge j (l.eval ρ).length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hx; cases hx
        have hjm : j < m := by have h1 := sl.1; omega
        have hlt : ((l.eval ρ).take j).length = j := by rw [List.length_take]; omega
        have hsa := hinv _ (hsl j) (by omega) acc hacc
        rw [hlt] at hsa
        exact ⟨valFitsW_of_sat B w _ _ _ hc
            (AbsVal.sat_mono B w _ _ _ _ (hcl j (Nat.le_of_lt hjm)) hsa),
          (hstep j x acc hjm (hvl.2 x (List.mem_of_getElem? hx))
            (sl.2 x (List.mem_of_getElem? hx)) hsa).1⟩
      · simp only [wireEval] at hy
        exact AbsVal.sat_mono B w _ _ _ _ (hout _ hlen) (hinv _ (hsl K) hlen y hy)
      · have hjl : j < (l.eval ρ).length := by
          rcases Nat.lt_or_ge j (l.eval ρ).length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hx; cases hx
        have hjm : j < m := by have h1 := sl.1; omega
        have hlt : ((l.eval ρ).take j).length = j := by rw [List.length_take]; omega
        have hsa := hinv _ (hsl j) (by omega) acc hacc
        rw [hlt] at hsa
        exact (hstep j x acc hjm (hvl.2 x (List.mem_of_getElem? hx))
          (sl.2 x (List.mem_of_getElem? hx)) hsa).2.2.1
      · simp only [dynX]
        refine Nat.add_le_add (Nat.add_le_add wl wz) (Nat.mul_le_mul_left K (csSup_le' ?_))
        rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
        have htk : ((l.eval ρ).take k).length < m := by
          rw [List.length_take]
          have h1 := sl.1
          omega
        have hsa := hinv _ (hsl k) (Nat.le_of_lt htk) acc hacc
        exact (hstep ((l.eval ρ).take k).length x acc htk
          (hvl.2 x (mem_take' hx)) (sl.2 x (mem_take' hx)) hsa).2.2.2

end CompAnalyze

/-! ## §4. Compositional Cut & Path-Refinement Rules (`autoOK_*`) -/

section Compositional

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

/-- Bridge from `analyzeComp` into `AutoOK` with explicit target `(U, workCap)`. -/
theorem autoOK_of_analyze (H : OpAbsHooks O B) (G : IfAbsHooks I B)
    (hH : H.Sound w W.f) (hS : G.SmpSound w W.s) (hQ : G.QuerySound w A Q W.q)
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (hok : (analyzeComp w H G ε c).2.2)
    (hle : AbsVal.Le B t (analyzeComp w H G ε c).1 U)
    (hw : (analyzeComp w H G ε c).2.1 ≤ workCap) :
    AutoOK w enc B A Q W ε c U workCap :=
  (analyzeComp_sound w A Q W H G hH hS hQ c ε hok).weaken (AbsEnv.le_refl B ε) hle hw

/-- Bridge from `analyzeExpr` into `AutoExprOK` with explicit target `(U, workCap)`. -/
theorem autoExpr_of_analyze (H : OpAbsHooks O B) (hH : H.Sound w W.f)
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (hok : (analyzeExpr w H ε e).2.2)
    (hle : AbsVal.Le B t (analyzeExpr w H ε e).1 U)
    (hw : (analyzeExpr w H ε e).2.1 ≤ workCap) :
    AutoExprOK w enc B W.f ε e U workCap :=
  (analyzeExpr_sound w W.f H hH e ε hok).weaken (AbsEnv.le_refl B ε) hle hw

/-- `ret` rule from `AutoExprOK`. -/
theorem autoOK_ret {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (he : AutoExprOK w enc B W.f ε e U workCap) :
    AutoOK w enc B A Q W ε (.ret e : Comp O I Γ t) U workCap := fun ρ hF hρ => by
  obtain ⟨fe, se, we⟩ := he ρ hF hρ
  refine ⟨fe, fun y hy => ?_, trivial, we⟩
  simp only [wireEval] at hy
  cases mem_gsupp_pure hy
  exact se

/-- **`bind` path-refinement rule**: passes `x ∈ gsupp I A (wireEval c ρ)` to the continuation. -/
theorem autoOK_bind_ref {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t} {U : AbsVal B t} {workCap : Nat}
    (U₁ : AbsVal B a) (w₁ w₂ : Nat)
    (hc : AutoOK w enc B A Q W ε c U₁ w₁)
    (hcap : AbsVal.Caps B w a U₁)
    (hk : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ →
      x ∈ gsupp I A (wireEval c ρ) → AbsVal.Sat B w a U₁ x →
      compFitsW w enc A k (.cons x ρ) ∧
      (∀ y ∈ gsupp I A (wireEval k (.cons x ρ)), AbsVal.Sat B w t U y) ∧
      compQFit A Q k (.cons x ρ) ∧
      dynX A W k (.cons x ρ) ≤ w₂)
    (hw : w₁ + w₂ ≤ workCap) :
    AutoOK w enc B A Q W ε (.bind c k) U workCap := fun ρ hF hρ => by
  obtain ⟨fc, sc, qc, wc⟩ := hc ρ hF hρ
  have hkv := fun x (hx : x ∈ gsupp I A (wireEval c ρ)) =>
    hk ρ x hF hρ hx (sc x hx)
  refine ⟨⟨fc, fun x hx => ⟨valFitsW_of_sat B w a U₁ x hcap (sc x hx), (hkv x hx).1⟩⟩,
    fun y hy => ?_, ⟨qc, fun x hx => (hkv x hx).2.2.1⟩, ?_⟩
  · simp only [wireEval] at hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact (hkv x hx).2.1 y hyk
  · simp only [dynX]
    refine (Nat.add_le_add wc (csSup_le' ?_)).trans hw
    rintro _ ⟨x, hx, rfl⟩
    exact (hkv x hx).2.2.2

/-- **`bind` cut rule**: splits `c >>= k` at an arbitrary chosen intermediate `(U₁, w₁, w₂)`. -/
theorem autoOK_bind {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t} {U : AbsVal B t} {workCap : Nat}
    (U₁ : AbsVal B a) (w₁ w₂ : Nat)
    (hc : AutoOK w enc B A Q W ε c U₁ w₁)
    (hcap : AbsVal.Caps B w a U₁)
    (hk : AutoOK w enc B A Q W (.cons U₁ ε) k U w₂)
    (hw : w₁ + w₂ ≤ workCap) :
    AutoOK w enc B A Q W ε (.bind c k) U workCap :=
  autoOK_bind_ref U₁ w₁ w₂ hc hcap
    (fun ρ x hF hρ _ hx => hk (.cons x ρ) ⟨valFitsW_of_sat B w a U₁ x hcap hx, hF⟩ ⟨hx, hρ⟩) hw

/-- `ite` rule with path-sensitive condition hypotheses for both branches. -/
theorem autoOK_ite_cond {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {U : AbsVal B t} {workCap : Nat}
    (wb wc wd : Nat)
    (hb : AutoExprOK w enc B W.f ε b .top wb)
    (hc : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → b.eval ρ = true →
      compFitsW w enc A c ρ ∧ (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y) ∧
        compQFit A Q c ρ ∧ dynX A W c ρ ≤ wc)
    (hd : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → b.eval ρ = false →
      compFitsW w enc A d ρ ∧ (∀ y ∈ gsupp I A (wireEval d ρ), AbsVal.Sat B w t U y) ∧
        compQFit A Q d ρ ∧ dynX A W d ρ ≤ wd)
    (hw : wb + max wc wd ≤ workCap) :
    AutoOK w enc B A Q W ε (.ite b c d) U workCap := fun ρ hF hρ => by
  obtain ⟨fb, _, hwb⟩ := hb ρ hF hρ
  cases hbv : b.eval ρ with
  | true =>
      obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ hbv
      refine ⟨⟨fb, by simp only [hbv, ite_true]; exact fc⟩,
        fun y hy => by simp only [wireEval, hbv, ite_true] at hy; exact sc y hy,
        by simp only [compQFit, hbv, ite_true]; exact qc,
        by simp only [dynX, hbv, ite_true]
           exact (Nat.add_le_add hwb (hwc.trans (Nat.le_max_left _ _))).trans hw⟩
  | false =>
      obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ hbv
      refine ⟨⟨fb, by simp only [hbv, Bool.false_eq_true, ite_false]; exact fd⟩,
        fun y hy => by simp only [wireEval, hbv, Bool.false_eq_true, ite_false] at hy; exact sd y hy,
        by simp only [compQFit, hbv, Bool.false_eq_true, ite_false]; exact qd,
        by simp only [dynX, hbv, Bool.false_eq_true, ite_false]
           exact (Nat.add_le_add hwb (hwd.trans (Nat.le_max_right _ _))).trans hw⟩

/-- Standard `ite` cut rule. -/
theorem autoOK_ite {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {U : AbsVal B t} {workCap : Nat}
    (wb wc wd : Nat)
    (hb : AutoExprOK w enc B W.f ε b .top wb)
    (hc : AutoOK w enc B A Q W ε c U wc)
    (hd : AutoOK w enc B A Q W ε d U wd)
    (hw : wb + max wc wd ≤ workCap) :
    AutoOK w enc B A Q W ε (.ite b c d) U workCap :=
  autoOK_ite_cond wb wc wd hb (fun ρ hF hρ _ => hc ρ hF hρ) (fun ρ hF hρ _ => hd ρ hF hρ) hw

/-- `caseOpt` path-refinement rule: exposes `e.eval ρ = none` / `e.eval ρ = some x`. -/
theorem autoOK_caseOpt_ref {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {U : AbsVal B t} {workCap : Nat}
    (Ae : AbsVal B a) (we wn ws : Nat)
    (he : AutoExprOK w enc B W.f ε e (.any, Ae) we)
    (hn : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → e.eval ρ = none →
      compFitsW w enc A n ρ ∧ (∀ y ∈ gsupp I A (wireEval n ρ), AbsVal.Sat B w t U y) ∧
        compQFit A Q n ρ ∧ dynX A W n ρ ≤ wn)
    (hs : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → e.eval ρ = some x →
      ValFitsW w enc a x → AbsVal.Sat B w a Ae x →
      compFitsW w enc A s (.cons x ρ) ∧
        (∀ y ∈ gsupp I A (wireEval s (.cons x ρ)), AbsVal.Sat B w t U y) ∧
        compQFit A Q s (.cons x ρ) ∧ dynX A W s (.cons x ρ) ≤ ws)
    (hw : we + max wn ws ≤ workCap) :
    AutoOK w enc B A Q W ε (.caseOpt e n s) U workCap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | none =>
      obtain ⟨fn, sn, qn, hwn⟩ := hn ρ hF hρ hx
      refine ⟨⟨fe, by simp [hx, fn]⟩,
        fun y hy => by simp only [wireEval, hx] at hy; exact sn y hy,
        by simp only [compQFit, hx]; exact qn,
        by simp only [dynX, hx, Option.elim]
           exact (Nat.add_le_add hwe (hwn.trans (Nat.le_max_left _ _))).trans hw⟩
  | some x =>
      rw [hx] at se hve
      obtain ⟨fs, ss, qs, hws⟩ := hs ρ x hF hρ hx hve se
      refine ⟨⟨fe, by simp [hx, fs]⟩,
        fun y hy => by simp only [wireEval, hx] at hy; exact ss y hy,
        by simp only [compQFit, hx]; exact qs,
        by simp only [dynX, hx, Option.elim]
           exact (Nat.add_le_add hwe (hws.trans (Nat.le_max_right _ _))).trans hw⟩

/-- `caseOpt` cut rule. -/
theorem autoOK_caseOpt {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {U : AbsVal B t} {workCap : Nat}
    (Ae : AbsVal B a) (we wn ws : Nat)
    (he : AutoExprOK w enc B W.f ε e (.any, Ae) we)
    (hn : AutoOK w enc B A Q W ε n U wn)
    (hs : AutoOK w enc B A Q W (.cons Ae ε) s U ws)
    (hw : we + max wn ws ≤ workCap) :
    AutoOK w enc B A Q W ε (.caseOpt e n s) U workCap :=
  autoOK_caseOpt_ref Ae we wn ws he (fun ρ hF hρ _ => hn ρ hF hρ)
    (fun ρ x hF hρ _ hfx hx => hs (.cons x ρ) ⟨hfx, hF⟩ ⟨hx, hρ⟩) hw

/-- `caseSum` path-refinement rule: exposes `e.eval ρ = inl x` / `e.eval ρ = inr y`. -/
theorem autoOK_caseSum_ref {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {U : AbsVal B t} {workCap : Nat}
    (Al : AbsVal B a) (Ar : AbsVal B b) (we wl wr : Nat)
    (he : AutoExprOK w enc B W.f ε e (.any, Al, Ar) we)
    (hl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → e.eval ρ = .inl x →
      ValFitsW w enc a x → AbsVal.Sat B w a Al x →
      compFitsW w enc A l (.cons x ρ) ∧
        (∀ z ∈ gsupp I A (wireEval l (.cons x ρ)), AbsVal.Sat B w t U z) ∧
        compQFit A Q l (.cons x ρ) ∧ dynX A W l (.cons x ρ) ≤ wl)
    (hr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → e.eval ρ = .inr y →
      ValFitsW w enc b y → AbsVal.Sat B w b Ar y →
      compFitsW w enc A r (.cons y ρ) ∧
        (∀ z ∈ gsupp I A (wireEval r (.cons y ρ)), AbsVal.Sat B w t U z) ∧
        compQFit A Q r (.cons y ρ) ∧ dynX A W r (.cons y ρ) ≤ wr)
    (hw : we + max wl wr ≤ workCap) :
    AutoOK w enc B A Q W ε (.caseSum e l r) U workCap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | inl x =>
      rw [hx] at se hve
      obtain ⟨fl, sl, ql, hwl⟩ := hl ρ x hF hρ hx hve se
      refine ⟨⟨fe, by simp [hx, fl]⟩,
        fun z hz => by simp only [wireEval, hx] at hz; exact sl z hz,
        by simp only [compQFit, hx]; exact ql,
        by simp only [dynX, hx, Sum.elim]
           exact (Nat.add_le_add hwe (hwl.trans (Nat.le_max_left _ _))).trans hw⟩
  | inr y =>
      rw [hx] at se hve
      obtain ⟨fr, sr, qr, hwr⟩ := hr ρ y hF hρ hx hve se
      refine ⟨⟨fe, by simp [hx, fr]⟩,
        fun z hz => by simp only [wireEval, hx] at hz; exact sr z hz,
        by simp only [compQFit, hx]; exact qr,
        by simp only [dynX, hx, Sum.elim]
           exact (Nat.add_le_add hwe (hwr.trans (Nat.le_max_right _ _))).trans hw⟩

/-- `caseSum` cut rule. -/
theorem autoOK_caseSum {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {U : AbsVal B t} {workCap : Nat}
    (Al : AbsVal B a) (Ar : AbsVal B b) (we wl wr : Nat)
    (he : AutoExprOK w enc B W.f ε e (.any, Al, Ar) we)
    (hl : AutoOK w enc B A Q W (.cons Al ε) l U wl)
    (hr : AutoOK w enc B A Q W (.cons Ar ε) r U wr)
    (hw : we + max wl wr ≤ workCap) :
    AutoOK w enc B A Q W ε (.caseSum e l r) U workCap :=
  autoOK_caseSum_ref Al Ar we wl wr he
    (fun ρ x hF hρ _ hfx hx => hl (.cons x ρ) ⟨hfx, hF⟩ ⟨hx, hρ⟩)
    (fun ρ y hF hρ _ hfy hy => hr (.cons y ρ) ⟨hfy, hF⟩ ⟨hy, hρ⟩) hw

/-- `sample` rule. -/
theorem autoOK_sample {Γ : List (Ty S)} {ε : AbsEnv B Γ}
    (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    {U : AbsVal B (I.smp.sTy s)} {workCap : Nat}
    (Ae : AbsVal B (I.smp.sDom s)) (we ws : Nat)
    (he : AutoExprOK w enc B W.f ε e Ae we)
    (hs : ∀ x, ValFitsW w enc (I.smp.sDom s) x → AbsVal.Sat B w (I.smp.sDom s) Ae x →
      (∀ y ∈ support (I.smp.samp s x), AbsVal.Sat B w (I.smp.sTy s) U y) ∧ W.s s x ≤ ws)
    (hcap : AbsVal.Caps B w (I.smp.sTy s) U)
    (hw : we + ws ≤ workCap) :
    AutoOK w enc B A Q W ε (.sample s e) U workCap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  obtain ⟨hsat, hws⟩ := hs (e.eval ρ) hve se
  refine ⟨⟨fe, fun x hx => valFitsW_of_sat B w _ _ _ hcap (hsat x hx)⟩,
    fun y hy => by simp only [wireEval] at hy; exact hsat y (gsupp_coins_subset A _ hy),
    trivial, (Nat.add_le_add hwe hws).trans hw⟩

/-- `query` rule. -/
theorem autoOK_query {Γ : List (Ty S)} {ε : AbsEnv B Γ}
    (g : I.Tag) (e : Expr O Γ (I.dom g))
    {U : AbsVal B (I.cod g)} {workCap : Nat}
    (Ae : AbsVal B (I.dom g)) (we wq : Nat)
    (he : AutoExprOK w enc B W.f ε e Ae we)
    (hq : ∀ x, ValFitsW w enc (I.dom g) x → AbsVal.Sat B w (I.dom g) Ae x →
      Q g x ∧ W.q g x ≤ wq ∧ ∀ y, A g x y → AbsVal.Sat B w (I.cod g) U y)
    (hcap : AbsVal.Caps B w (I.cod g) U)
    (hw : we + wq ≤ workCap) :
    AutoOK w enc B A Q W ε (.query g e) U workCap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  obtain ⟨hqd, hwq, hans⟩ := hq (e.eval ρ) hve se
  refine ⟨⟨fe, fun y hy => valFitsW_of_sat B w _ _ _ hcap (hans y hy)⟩,
    fun y hy => by simp only [wireEval] at hy; exact hans y (gsupp_query_inr_subset A g _ hy),
    hqd, (Nat.add_le_add hwe hwq).trans hw⟩

/-- `iter` cut rule with an explicit indexed invariant family `sh`. -/
theorem autoOK_iter {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    {U : AbsVal B t} {workCap : Nat}
    (sh : Nat → AbsVal B t) (we wStep : Nat)
    (hn : Fits w n)
    (he : AutoExprOK w enc B W.f ε e (sh 0) we)
    (hb : ∀ j < n, AutoOK w enc B A Q W (.cons (sh j) ε) body (sh (j + 1)) wStep)
    (hcap : ∀ j < n, AbsVal.Caps B w t (sh j))
    (hout : AbsVal.Le B t (sh n) U)
    (hw : we + n * wStep ≤ workCap) :
    AutoOK w enc B A Q W ε (.iter n e body) U workCap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hstep : ∀ j a, j < n → AbsVal.Sat B w t (sh j) a →
      compFitsW w enc A body (.cons a ρ) ∧
      (∀ y ∈ gsupp I A (wireEval body (.cons a ρ)), AbsVal.Sat B w t (sh (j + 1)) y) ∧
      compQFit A Q body (.cons a ρ) ∧
      dynX A W body (.cons a ρ) ≤ wStep := fun j a hj ha =>
    hb j hj (.cons a ρ) ⟨valFitsW_of_sat B w t (sh j) a (hcap j hj) ha, hF⟩ ⟨ha, hρ⟩
  have hinv : ∀ j ≤ n, ∀ y ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      AbsVal.Sat B w t (sh j) y := by
    intro j hj y hy
    have := GsuppFits.gsupp_iterM_fits A
      (fun k a => k ≤ n → AbsVal.Sat B w t (sh k) a) 1
      (fun a => wireEval body (.cons a ρ))
      (fun k a ha y hy hk => (hstep k a (by omega) (ha (by omega))).2.1 y hy)
      j 0 (e.eval ρ) (fun _ => se) y hy
    simpa using this (by simpa using hj)
  refine ⟨⟨hn, fe, fun j hj a ha => ?_⟩, fun y hy => ?_,
    fun j hj a ha => (hstep j a hj (hinv j (Nat.le_of_lt hj) a ha)).2.2.1, ?_⟩
  · have hsa := hinv j (Nat.le_of_lt hj) a ha
    exact ⟨valFitsW_of_sat B w t (sh j) a (hcap j hj) hsa, (hstep j a hj hsa).1⟩
  · simp only [wireEval] at hy
    exact AbsVal.sat_mono B w t _ _ _ hout (hinv n (Nat.le_refl n) y hy)
  · simp only [dynX]
    refine (Nat.add_le_add hwe (Nat.mul_le_mul_left n (csSup_le' ?_))).trans hw
    rintro _ ⟨k, hk, a, ha, rfl⟩
    exact (hstep k a hk (hinv k (Nat.le_of_lt hk) a ha)).2.2.2

/-- `findM` cut rule. -/
theorem autoOK_findM {Γ : List (Ty S)} {a : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    {U : AbsVal B (.opt a)} {workCap : Nat}
    (L : Nat) (Ae : AbsVal B a) (wl wp : Nat)
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, Ae) wl)
    (hp : AutoOK w enc B A Q W (.cons Ae ε) p .top wp)
    (hout : AbsVal.Le B (.opt a) (.any, Ae) U)
    (hw : wl + min K L * wp ≤ workCap) :
    AutoOK w enc B A Q W ε (.findM K l p) U workCap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hpi := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩ ⟨sl.2 x (mem_take' hx), hρ⟩
  have hloop := loopX_le_of_mem K wp (l.eval ρ) (fun x hx => (hpi x hx).2.2.2)
  have hm : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  refine ⟨⟨hK, fl, fun x hx => (hpi x hx).1⟩, fun y hy => ?_,
    fun x hx => (hpi x hx).2.2.1,
    (Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wp hm))).trans hw⟩
  simp only [wireEval] at hy
  refine AbsVal.sat_mono B w (.opt a) (.any, Ae) U y hout ?_
  rcases y with _ | v
  · trivial
  · exact sl.2 v (mem_take' (gsupp_findML_mem A _ _ v hy))

/-- `anyM` cut rule. -/
theorem autoOK_anyM {Γ : List (Ty S)} {a : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    {workCap : Nat} (L : Nat) (Ae : AbsVal B a) (wl wp : Nat)
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, Ae) wl)
    (hp : AutoOK w enc B A Q W (.cons Ae ε) p .top wp)
    (hw : wl + min K L * wp ≤ workCap) :
    AutoOK w enc B A Q W ε (.anyM K l p) .top workCap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hpi := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩ ⟨sl.2 x (mem_take' hx), hρ⟩
  have hloop := loopX_le_of_mem K wp (l.eval ρ) (fun x hx => (hpi x hx).2.2.2)
  have hm : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  exact ⟨⟨hK, fl, fun x hx => (hpi x hx).1⟩, fun _ _ => trivial,
    fun x hx => (hpi x hx).2.2.1,
    (Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wp hm))).trans hw⟩

/-- `mapM` cut rule. -/
theorem autoOK_mapM {Γ : List (Ty S)} {a b : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {f : Comp O I (a :: Γ) b}
    {U : AbsVal B (.list b)} {workCap : Nat}
    (L : Nat) (Ae : AbsVal B a) (Uf : AbsVal B b) (wl wf : Nat)
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, Ae) wl)
    (hf : AutoOK w enc B A Q W (.cons Ae ε) f Uf wf)
    (hout : AbsVal.Le B (.list b) (min K L, Uf) U)
    (hw : wl + min K L * wf ≤ workCap) :
    AutoOK w enc B A Q W ε (.mapM K l f) U workCap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hfi := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hf (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩ ⟨sl.2 x (mem_take' hx), hρ⟩
  have hloop := loopX_le_of_mem K wf (l.eval ρ) (fun x hx => (hfi x hx).2.2.2)
  have hm : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  refine ⟨⟨hK, fl, fun x hx => (hfi x hx).1⟩, fun y hy => ?_,
    fun x hx => (hfi x hx).2.2.1,
    (Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wf hm))).trans hw⟩
  simp only [wireEval] at hy
  obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ _ y hy
  refine AbsVal.sat_mono B w (.list b) (min K L, Uf) U y hout ⟨?_, fun z hz => ?_⟩
  · rw [hlen, List.length_take]; exact hm
  · obtain ⟨x, hx, hz⟩ := hmem z hz
    exact (hfi x hx).2.1 z hz

/-- `consumeFirstM` cut rule. -/
theorem autoOK_consumeFirstM {Γ : List (Ty S)} {a : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool} {mk : Expr O (a :: Γ) a}
    {U : AbsVal B (.prod .bool (.list a))} {workCap : Nat}
    (L : Nat) (Ae Umk : AbsVal B a) (wl wp wmk : Nat)
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, Ae) wl)
    (hp : AutoOK w enc B A Q W (.cons Ae ε) p .top wp)
    (hmk : AutoExprOK w enc B W.f (.cons Ae ε) mk Umk wmk)
    (hout : AbsVal.Le B (.prod .bool (.list a)) (.top, (min K L, AbsVal.join B a Ae Umk)) U)
    (hw : wl + min K L * (wp + wmk) ≤ workCap) :
    AutoOK w enc B A Q W ε (.consumeFirstM K l p mk) U workCap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hpi := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩ ⟨sl.2 x (mem_take' hx), hρ⟩
  have hmki := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hmk (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩ ⟨sl.2 x (mem_take' hx), hρ⟩
  have hloop := loopX_le_of_mem K (wp + wmk) (l.eval ρ)
    (fun x hx => Nat.add_le_add (hpi x hx).2.2.2 (hmki x hx).2.2)
  have hm : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  refine ⟨⟨hK, fl, fun x hx => ⟨(hpi x hx).1, (hmki x hx).1⟩⟩, fun y hy => ?_,
    fun x hx => (hpi x hx).2.2.1,
    (Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right _ hm))).trans hw⟩
  simp only [wireEval] at hy
  obtain ⟨hlen, hmem⟩ := gsupp_consumeFirstML_mem A _ _ _ y hy
  refine AbsVal.sat_mono B w (.prod .bool (.list a)) _ U y hout ⟨trivial, ?_, fun z hz => ?_⟩
  · rw [hlen, List.length_take]; exact hm
  · obtain ⟨x, hx, rfl | rfl⟩ := hmem z hz
    · exact AbsVal.sat_join_left B w a _ _ _ (sl.2 _ (mem_take' hx))
    · exact AbsVal.sat_join_right B w a _ _ _ (hmki x hx).2.1

/-- `foldM` cut rule with an explicit indexed invariant family `sh`. -/
theorem autoOK_foldM {Γ : List (Ty S)} {a u : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {z : Expr O Γ u} {f : Comp O I (a :: u :: Γ) u}
    {U : AbsVal B u} {workCap : Nat}
    (L : Nat) (Ae : AbsVal B a) (sh : Nat → AbsVal B u) (wl wz wStep : Nat)
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, Ae) wl)
    (hz : AutoExprOK w enc B W.f ε z (sh 0) wz)
    (hf : ∀ j < min K (L + 1),
      AutoOK w enc B A Q W (.cons Ae (.cons (sh j) ε)) f (sh (j + 1)) wStep)
    (hcap : ∀ j < min K (L + 1), AbsVal.Caps B w u (sh j))
    (hout : ∀ j ≤ min K L, AbsVal.Le B u (sh j) U)
    (hw : wl + wz + K * wStep ≤ workCap) :
    AutoOK w enc B A Q W ε (.foldM K l z f) U workCap := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  obtain ⟨fz, sz, hwz⟩ := hz ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  let m := min K (L + 1)
  have hstep : ∀ j x acc, j < m → ValFitsW w enc a x → AbsVal.Sat B w a Ae x →
      AbsVal.Sat B w u (sh j) acc →
      compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
      (∀ y ∈ gsupp I A (wireEval f (.cons x (.cons acc ρ))), AbsVal.Sat B w u (sh (j + 1)) y) ∧
      compQFit A Q f (.cons x (.cons acc ρ)) ∧
      dynX A W f (.cons x (.cons acc ρ)) ≤ wStep := fun j x acc hj hfx hsx hacc =>
    hf j hj (.cons x (.cons acc ρ))
      ⟨hfx, valFitsW_of_sat B w u (sh j) acc (hcap j hj) hacc, hF⟩ ⟨hsx, hacc, hρ⟩
  have hinv : ∀ xs : List a.denote, (∀ x ∈ xs, ValFitsW w enc a x ∧ AbsVal.Sat B w a Ae x) →
      xs.length ≤ m →
      ∀ y ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) xs), AbsVal.Sat B w u (sh xs.length) y := by
    intro xs hxs hl' y hy
    have := GsuppFits.gsupp_foldML_fits A
      (fun k b => k ≤ m → AbsVal.Sat B w u (sh k) b)
      (fun x => ValFitsW w enc a x ∧ AbsVal.Sat B w a Ae x) 1
      (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      (fun k x b hx hb' b' hb'' hk =>
        (hstep k x b (by omega) hx.1 hx.2 (hb' (by omega))).2.1 b' hb'')
      xs 0 (z.eval ρ) hxs (fun _ => sz) y hy
    simpa using this (by simpa using hl')
  have hsl : ∀ j, ∀ v ∈ (l.eval ρ).take j, ValFitsW w enc a v ∧ AbsVal.Sat B w a Ae v :=
    fun j v hv => ⟨hvl.2 v (mem_take' hv), sl.2 v (mem_take' hv)⟩
  have hlenKL : ((l.eval ρ).take K).length ≤ min K L := by
    rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
  have hlenL : (l.eval ρ).length ≤ L := sl.1
  refine ⟨⟨hK, fl, fz, fun j hj x hx acc hacc => ?_⟩, fun y hy => ?_,
    fun j hj x hx acc hacc => ?_, ?_⟩
  · have hjl : j < (l.eval ρ).length := by
      rcases Nat.lt_or_ge j (l.eval ρ).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hx; cases hx
    have hjm : j < m := by omega
    have hlt : ((l.eval ρ).take j).length = j := by rw [List.length_take]; omega
    have hsa := hinv _ (hsl j) (by omega) acc hacc
    rw [hlt] at hsa
    exact ⟨valFitsW_of_sat B w u (sh j) acc (hcap j hjm) hsa,
      (hstep j x acc hjm (hvl.2 x (List.mem_of_getElem? hx))
        (sl.2 x (List.mem_of_getElem? hx)) hsa).1⟩
  · simp only [wireEval] at hy
    exact AbsVal.sat_mono B w u _ _ _ (hout _ hlenKL) (hinv _ (hsl K) (by omega) y hy)
  · have hjl : j < (l.eval ρ).length := by
      rcases Nat.lt_or_ge j (l.eval ρ).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hx; cases hx
    have hjm : j < m := by omega
    have hlt : ((l.eval ρ).take j).length = j := by rw [List.length_take]; omega
    have hsa := hinv _ (hsl j) (by omega) acc hacc
    rw [hlt] at hsa
    exact (hstep j x acc hjm (hvl.2 x (List.mem_of_getElem? hx))
      (sl.2 x (List.mem_of_getElem? hx)) hsa).2.2.1
  · simp only [dynX]
    refine (Nat.add_le_add (Nat.add_le_add hwl hwz) (Nat.mul_le_mul_left K (csSup_le' ?_))).trans hw
    rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
    have htk : ((l.eval ρ).take k).length < m := by
      rw [List.length_take]; omega
    have hsa := hinv _ (hsl k) (Nat.le_of_lt htk) acc hacc
    exact (hstep ((l.eval ρ).take k).length x acc htk
      (hvl.2 x (mem_take' hx)) (sl.2 x (mem_take' hx)) hsa).2.2.2

end Compositional

/-! ## §5. Answer-Independent `WireQDom` for At-Most-One-Query Computations -/

section AtMostOneQuery

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Structural predicate: computation makes no target queries (and no loops/samples). -/
@[expose] def NoQueries : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .bind c k => NoQueries c ∧ NoQueries k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => NoQueries c ∧ NoQueries d
  | _, _, .query _ _ | _, _, .sample _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _
  | _, _, .anyM _ _ _ | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _
  | _, _, .foldM _ _ _ _ => False

/-- Structural predicate: every execution path makes at most one target query (no query ever
depends on the answer to a prior query). -/
@[expose] def AtMostOneQuery : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .query _ _ => True
  | _, _, .bind c k =>
      (NoQueries c ∧ AtMostOneQuery k) ∨ (AtMostOneQuery c ∧ NoQueries k)
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      AtMostOneQuery c ∧ AtMostOneQuery d
  | _, _, .sample _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => False

theorem wireQDom_of_noQueries (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), NoQueries c →
      ∀ (ρ : Env Γ), WireQDom I A Q (wireEval c ρ)
  | _, _, .ret _, _, _ => trivial
  | _, _, .bind c k, h, ρ => by
      dsimp only [wireEval]
      exact (wireQDom_bind_iff I (wireEval c ρ) (fun x => wireEval k (.cons x ρ))).2
        ⟨wireQDom_of_noQueries A Q c h.1 ρ,
         fun x _ => wireQDom_of_noQueries A Q k h.2 (.cons x ρ)⟩
  | _, _, .ite b c d, h, ρ => by
      dsimp only [wireEval]
      split
      · exact wireQDom_of_noQueries A Q c h.1 ρ
      · exact wireQDom_of_noQueries A Q d h.2 ρ
  | _, _, .caseOpt e n s, h, ρ => by
      dsimp only [wireEval]
      cases e.eval ρ with
      | none => exact wireQDom_of_noQueries A Q n h.1 ρ
      | some x => exact wireQDom_of_noQueries A Q s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      dsimp only [wireEval]
      cases e.eval ρ with
      | inl x => exact wireQDom_of_noQueries A Q l h.1 (.cons x ρ)
      | inr x => exact wireQDom_of_noQueries A Q r h.2 (.cons x ρ)
  | _, _, .query _ _, h, _ | _, _, .sample _ _, h, _ | _, _, .iter _ _ _, h, _
  | _, _, .findM _ _ _, h, _ | _, _, .anyM _ _ _, h, _ | _, _, .mapM _ _ _, h, _
  | _, _, .consumeFirstM _ _ _ _, h, _ | _, _, .foldM _ _ _ _, h, _ => nomatch h

private theorem gsupp_noQueries_sub (A₁ A₂ : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), NoQueries c →
      ∀ (ρ : Env Γ) {y : t.denote},
        y ∈ gsupp I A₁ (wireEval c ρ) → y ∈ gsupp I A₂ (wireEval c ρ)
  | _, _, .ret e, _, ρ, y, hy => by
      cases mem_gsupp_pure hy
      simp [wireEval, gsupp]
  | _, _, .bind c k, h, ρ, y, hy => by
      obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
      have hx' := gsupp_noQueries_sub A₁ A₂ c h.1 ρ hx
      have hyk' := gsupp_noQueries_sub A₁ A₂ k h.2 (.cons x ρ) hyk
      simp only [wireEval, gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind,
        Option.elimM] at hx' hyk' ⊢
      rw [mem_support_bind_iff]
      exact ⟨some x, hx', hyk'⟩
  | _, _, .ite b c d, h, ρ, y, hy => by
      dsimp only [wireEval] at hy ⊢
      by_cases hb : b.eval ρ = true
      · rw [ite_eq_left hb] at hy ⊢
        exact gsupp_noQueries_sub A₁ A₂ c h.1 ρ hy
      · rw [ite_eq_right hb] at hy ⊢
        exact gsupp_noQueries_sub A₁ A₂ d h.2 ρ hy
  | _, _, .caseOpt e n s, h, ρ, y, hy => by
      dsimp only [wireEval] at hy ⊢
      cases hx : e.eval ρ with
      | none =>
          rw [hx] at hy
          exact gsupp_noQueries_sub A₁ A₂ n h.1 ρ hy
      | some x =>
          rw [hx] at hy
          exact gsupp_noQueries_sub A₁ A₂ s h.2 (.cons x ρ) hy
  | _, _, .caseSum e l r, h, ρ, y, hy => by
      dsimp only [wireEval] at hy ⊢
      cases hx : e.eval ρ with
      | inl x =>
          rw [hx] at hy
          exact gsupp_noQueries_sub A₁ A₂ l h.1 (.cons x ρ) hy
      | inr x =>
          rw [hx] at hy
          exact gsupp_noQueries_sub A₁ A₂ r h.2 (.cons x ρ) hy
  | _, _, .query _ _, h, _, _, _ | _, _, .sample _ _, h, _, _, _
  | _, _, .iter _ _ _, h, _, _, _ | _, _, .findM _ _ _, h, _, _, _
  | _, _, .anyM _ _ _, h, _, _, _ | _, _, .mapM _ _ _, h, _, _, _
  | _, _, .consumeFirstM _ _ _ _, h, _, _, _ | _, _, .foldM _ _ _ _, h, _, _, _ => nomatch h

/-- Any `AtMostOneQuery` computation whose `WireQDom` holds under the empty answer predicate
`fun _ _ _ => False` automatically satisfies `WireQDom` for **every** answer predicate `A`. -/
theorem wireQDom_of_false_ans (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), AtMostOneQuery c →
      ∀ (ρ : Env Γ),
        WireQDom I (fun _ _ _ => False) Q (wireEval c ρ) →
        WireQDom I A Q (wireEval c ρ)
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .query g e, _, ρ, h => by
      dsimp only [wireEval] at h ⊢
      exact ⟨h.1, fun _ _ => trivial⟩
  | _, _, .bind c k, h, ρ, hq => by
      dsimp only [wireEval] at hq ⊢
      rw [wireQDom_bind_iff] at hq ⊢
      rcases h with ⟨hnc, hok⟩ | ⟨hoc, hnk⟩
      · refine ⟨wireQDom_of_noQueries A Q c hnc ρ, fun x hx => ?_⟩
        exact wireQDom_of_false_ans A Q k hok (.cons x ρ)
          (hq.2 x (gsupp_noQueries_sub A (fun _ _ _ => False) c hnc ρ hx))
      · exact ⟨wireQDom_of_false_ans A Q c hoc ρ hq.1,
          fun x _ => wireQDom_of_noQueries A Q k hnk (.cons x ρ)⟩
  | _, _, .ite b c d, h, ρ, hq => by
      dsimp only [wireEval] at hq ⊢
      by_cases hb : b.eval ρ = true
      · rw [ite_eq_left hb] at hq ⊢
        exact wireQDom_of_false_ans A Q c h.1 ρ hq
      · rw [ite_eq_right hb] at hq ⊢
        exact wireQDom_of_false_ans A Q d h.2 ρ hq
  | _, _, .caseOpt e n s, h, ρ, hq => by
      dsimp only [wireEval] at hq ⊢
      cases hx : e.eval ρ with
      | none =>
          rw [hx] at hq
          exact wireQDom_of_false_ans A Q n h.1 ρ hq
      | some x =>
          rw [hx] at hq
          exact wireQDom_of_false_ans A Q s h.2 (.cons x ρ) hq
  | _, _, .caseSum e l r, h, ρ, hq => by
      dsimp only [wireEval] at hq ⊢
      cases hx : e.eval ρ with
      | inl x =>
          rw [hx] at hq
          exact wireQDom_of_false_ans A Q l h.1 (.cons x ρ) hq
      | inr x =>
          rw [hx] at hq
          exact wireQDom_of_false_ans A Q r h.2 (.cons x ρ) hq
  | _, _, .sample _ _, h, _, _ | _, _, .iter _ _ _, h, _, _
  | _, _, .findM _ _ _, h, _, _ | _, _, .anyM _ _ _, h, _, _
  | _, _, .mapM _ _ _, h, _, _ | _, _, .consumeFirstM _ _ _ _, h, _, _
  | _, _, .foldM _ _ _ _, h, _, _ => nomatch h

end AtMostOneQuery

/-! ## §6. Linear-Size Bidirectional Checking Mode (`checkExpr`, `checkComp`)

Whereas bottom-up synthesis (`analyzeExpr` / `analyzeComp`) joins abstract outputs via
`AbsVal.join` and work via `Nat.max` at every branch (which can duplicate symbolic state bounds
across deeply nested `ite`/`caseOpt`/`caseSum` trees), top-down checking (`checkExpr` /
`checkComp`) pushes the target output bound `U`, accumulated path work `used`, and total work cap
`cap` down to every leaf in strictly linear `O(|AST|)` size — zero `AbsVal.join`, zero nested
`Nat.max`, and unchanged state fields discharge directly by `AbsVal.le_refl` without unfolding. -/

section BidirectionalCheck

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

/-- Top-down linear-size expression checker: verifies `exprFitsW`, `AbsVal.Sat B w t U`, and
`used + exprWork ≤ cap` in a single `O(|AST|)` pass without introducing `AbsVal.join` or `Nat.max`
across branches. -/
@[expose] def checkExpr (w : Nat) (H : OpAbsHooks O B) :
    {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Expr O Γ t → AbsVal B t → Nat → Nat → Prop
  | _, _, ε, .letE e body, U, used, cap =>
      let re := analyzeExpr w H ε e
      re.2.2 ∧ checkExpr w H (.cons re.1 ε) body U (used + re.2.1) cap
  | _, _, ε, .ite b e₁ e₂, U, used, cap =>
      let rb := analyzeExpr w H ε b
      rb.2.2 ∧
        checkExpr w H ε e₁ U (used + rb.2.1) cap ∧
        checkExpr w H ε e₂ U (used + rb.2.1) cap
  | _, _, ε, .caseOpt (t := ta) e n s, U, used, cap =>
      let re := analyzeExpr w H ε e
      re.2.2 ∧ match re.1.1 with
        | .bot => True
        | .none => checkExpr w H ε n U (used + re.2.1) cap
        | .some => checkExpr w H (.cons (show AbsVal B ta from re.1.2) ε) s U (used + re.2.1) cap
        | .any =>
            checkExpr w H ε n U (used + re.2.1) cap ∧
            checkExpr w H (.cons (show AbsVal B ta from re.1.2) ε) s U (used + re.2.1) cap
  | _, _, ε, .caseSum e l r, U, used, cap =>
      let re := analyzeExpr w H ε e
      re.2.2 ∧ match re.1.1 with
        | .bot => True
        | .inl => checkExpr w H (.cons re.1.2.1 ε) l U (used + re.2.1) cap
        | .inr => checkExpr w H (.cons re.1.2.2 ε) r U (used + re.2.1) cap
        | .any =>
            checkExpr w H (.cons re.1.2.1 ε) l U (used + re.2.1) cap ∧
            checkExpr w H (.cons re.1.2.2 ε) r U (used + re.2.1) cap
  | _, .prod ta _, ε, .pair a b, U, used, cap =>
      let ra := analyzeExpr w H ε a
      ra.2.2 ∧ AbsVal.Le B ta ra.1 U.1 ∧ checkExpr w H ε b U.2 (used + ra.2.1) cap
  | _, t, ε, e, U, used, cap =>
      let r := analyzeExpr w H ε e
      r.2.2 ∧ AbsVal.Le B t r.1 U ∧ used + r.2.1 ≤ cap

private theorem checkExpr_sound_aux (w : Nat)
    (opW : (o : O.Op) → (O.dom o).denote → Nat) (H : OpAbsHooks O B) (hH : H.Sound w opW) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ε : AbsEnv B Γ)
      (U : AbsVal B t) (used cap : Nat),
      checkExpr w H ε e U used cap →
      ∀ (ρ : Env Γ), EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ →
        exprFitsW w enc e ρ ∧
        AbsVal.Sat B w t U (e.eval ρ) ∧
        used + exprWork opW e ρ ≤ cap := by
  intro Γ t e
  induction e with
  | letE e body ihe ihb =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w opW H hH e ε h.1 ρ hF hρ
      have hve := exprFitsW_val w enc e ρ hF fe
      obtain ⟨fb, sb, wb⟩ := ihb (.cons (analyzeExpr w H ε e).1 ε) U
        (used + (analyzeExpr w H ε e).2.1) cap h.2
        (.cons (e.eval ρ) ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
      refine ⟨⟨fe, fb⟩, sb, ?_⟩
      dsimp only [exprWork]; omega
  | ite b e₁ e₂ ihb ih1 ih2 =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fb, _, wb⟩ := analyzeExpr_sound w opW H hH b ε h.1 ρ hF hρ
      obtain ⟨f1, s1, w1⟩ := ih1 ε U (used + (analyzeExpr w H ε b).2.1) cap h.2.1 ρ hF hρ
      obtain ⟨f2, s2, w2⟩ := ih2 ε U (used + (analyzeExpr w H ε b).2.1) cap h.2.2 ρ hF hρ
      refine ⟨⟨fb, by cases b.eval ρ <;> assumption⟩,
        by dsimp only [Expr.eval]; cases b.eval ρ <;> assumption, ?_⟩
      dsimp only [exprWork]; omega
  | caseOpt e n s ihe ihn ihs =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w opW H hH e ε h.1 ρ hF hρ
      have hve := exprFitsW_val w enc e ρ hF fe
      have hbr := h.2
      rcases hre : (analyzeExpr w H ε e).1 with ⟨tg, pay⟩
      rw [hre] at se hbr
      cases tg with
      | bot => cases hev : e.eval ρ <;> (rw [hev] at se; exact False.elim se)
      | none =>
          cases hev : e.eval ρ with
          | none =>
              obtain ⟨fn, sn, wn⟩ := ihn ε U (used + (analyzeExpr w H ε e).2.1) cap hbr ρ hF hρ
              refine ⟨⟨fe, by rw [hev]; exact fn⟩, by dsimp only [Expr.eval]; rw [hev]; exact sn, ?_⟩
              dsimp only [exprWork]; rw [hev]; dsimp only [Option.elim]; omega
          | some _ => rw [hev] at se; exact False.elim se
      | some =>
          cases hev : e.eval ρ with
          | none => rw [hev] at se; exact False.elim se
          | some v =>
              rw [hev] at se hve
              obtain ⟨fs, ss, ws⟩ := ihs (.cons pay ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fs⟩, by dsimp only [Expr.eval]; rw [hev]; exact ss, ?_⟩
              dsimp only [exprWork]; rw [hev]; dsimp only [Option.elim]; omega
      | any =>
          cases hev : e.eval ρ with
          | none =>
              obtain ⟨fn, sn, wn⟩ := ihn ε U (used + (analyzeExpr w H ε e).2.1) cap hbr.1 ρ hF hρ
              refine ⟨⟨fe, by rw [hev]; exact fn⟩, by dsimp only [Expr.eval]; rw [hev]; exact sn, ?_⟩
              dsimp only [exprWork]; rw [hev]; dsimp only [Option.elim]; omega
          | some v =>
              rw [hev] at se hve
              obtain ⟨fs, ss, ws⟩ := ihs (.cons pay ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr.2
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fs⟩, by dsimp only [Expr.eval]; rw [hev]; exact ss, ?_⟩
              dsimp only [exprWork]; rw [hev]; dsimp only [Option.elim]; omega
  | caseSum e l r ihe ihl ihr =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w opW H hH e ε h.1 ρ hF hρ
      have hve := exprFitsW_val w enc e ρ hF fe
      have hbr := h.2
      rcases hre : (analyzeExpr w H ε e).1 with ⟨tg, payL, payR⟩
      rw [hre] at se hbr
      cases tg with
      | bot => cases hev : e.eval ρ <;> (rw [hev] at se; exact False.elim se)
      | inl =>
          cases hev : e.eval ρ with
          | inl v =>
              rw [hev] at se hve
              obtain ⟨fl, sl, wl⟩ := ihl (.cons payL ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fl⟩, by dsimp only [Expr.eval]; rw [hev]; exact sl, ?_⟩
              dsimp only [exprWork]; rw [hev]; dsimp only [Sum.elim]; omega
          | inr _ => rw [hev] at se; exact False.elim se
      | inr =>
          cases hev : e.eval ρ with
          | inl _ => rw [hev] at se; exact False.elim se
          | inr v =>
              rw [hev] at se hve
              obtain ⟨fr, sr, wr⟩ := ihr (.cons payR ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fr⟩, by dsimp only [Expr.eval]; rw [hev]; exact sr, ?_⟩
              dsimp only [exprWork]; rw [hev]; dsimp only [Sum.elim]; omega
      | any =>
          cases hev : e.eval ρ with
          | inl v =>
              rw [hev] at se hve
              obtain ⟨fl, sl, wl⟩ := ihl (.cons payL ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr.1
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fl⟩, by dsimp only [Expr.eval]; rw [hev]; exact sl, ?_⟩
              dsimp only [exprWork]; rw [hev]; dsimp only [Sum.elim]; omega
          | inr v =>
              rw [hev] at se hve
              obtain ⟨fr, sr, wr⟩ := ihr (.cons payR ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr.2
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fr⟩, by dsimp only [Expr.eval]; rw [hev]; exact sr, ?_⟩
              dsimp only [exprWork]; rw [hev]; dsimp only [Sum.elim]; omega
  | pair a b iha ihb =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fa, sa, wa⟩ := analyzeExpr_sound w opW H hH a ε h.1 ρ hF hρ
      obtain ⟨fb, sb, wb⟩ := ihb ε U.2 (used + (analyzeExpr w H ε a).2.1) cap h.2.2 ρ hF hρ
      refine ⟨⟨fa, fb⟩, ⟨AbsVal.sat_mono B w _ _ _ _ h.2.1 sa, sb⟩, ?_⟩
      dsimp only [exprWork]; omega
  | _ =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w opW H hH _ ε h.1 ρ hF hρ
      have hcap : used + (analyzeExpr w H ε _).2.1 ≤ cap := h.2.2
      exact ⟨fe, AbsVal.sat_mono B w _ _ _ _ h.2.1 se, by omega⟩

/-- Derive `AutoExprOK` directly from linear-size top-down `checkExpr`. -/
theorem autoExpr_of_checkExpr (w : Nat)
    (opW : (o : O.Op) → (O.dom o).denote → Nat) (H : OpAbsHooks O B) (hH : H.Sound w opW)
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t}
    {U : AbsVal B t} {workCap : Nat}
    (h : checkExpr w H ε e U 0 workCap) :
    AutoExprOK w enc B opW ε e U workCap := fun ρ hF hρ => by
  obtain ⟨fe, se, we⟩ := checkExpr_sound_aux w opW H hH e ε U 0 workCap h ρ hF hρ
  exact ⟨fe, se, by omega⟩

/-- Top-down linear-size computation checker: pushes `(U, used, cap)` down through `.ret`, `.bind`,
`.ite`, `.caseOpt`, and `.caseSum` in strictly `O(|AST|)` size — zero `AbsVal.join`, zero nested
`Nat.max` across branches. -/
@[expose] def checkComp (w : Nat) (H : OpAbsHooks O B) (G : IfAbsHooks I B) :
    {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Comp O I Γ t → AbsVal B t → Nat → Nat → Prop
  | _, _, ε, .ret e, U, used, cap => checkExpr w H ε e U used cap
  | _, _, ε, .bind (t := ta) c k, U, used, cap =>
      let rc := analyzeComp w H G ε c
      rc.2.2 ∧ AbsVal.Caps B w ta rc.1 ∧ used + rc.2.1 ≤ cap ∧
      checkComp w H G (.cons rc.1 ε) k U (used + rc.2.1) cap
  | _, _, ε, .ite b c d, U, used, cap =>
      let rb := analyzeExpr w H ε b
      rb.2.2 ∧ match rb.1 with
        | BoolAbs.bot => True
        | BoolAbs.tt => checkComp w H G ε c U (used + rb.2.1) cap
        | BoolAbs.ff => checkComp w H G ε d U (used + rb.2.1) cap
        | BoolAbs.top =>
            checkComp w H G ε c U (used + rb.2.1) cap ∧
            checkComp w H G ε d U (used + rb.2.1) cap
  | _, _, ε, .caseOpt (t := ta) e n s, U, used, cap =>
      let re := analyzeExpr w H ε e
      re.2.2 ∧ match re.1.1 with
        | .bot => True
        | .none => checkComp w H G ε n U (used + re.2.1) cap
        | .some => checkComp w H G (.cons (show AbsVal B ta from re.1.2) ε) s U (used + re.2.1) cap
        | .any =>
            checkComp w H G ε n U (used + re.2.1) cap ∧
            checkComp w H G (.cons (show AbsVal B ta from re.1.2) ε) s U (used + re.2.1) cap
  | _, _, ε, .caseSum e l r, U, used, cap =>
      let re := analyzeExpr w H ε e
      re.2.2 ∧ match re.1.1 with
        | .bot => True
        | .inl => checkComp w H G (.cons re.1.2.1 ε) l U (used + re.2.1) cap
        | .inr => checkComp w H G (.cons re.1.2.2 ε) r U (used + re.2.1) cap
        | .any =>
            checkComp w H G (.cons re.1.2.1 ε) l U (used + re.2.1) cap ∧
            checkComp w H G (.cons re.1.2.2 ε) r U (used + re.2.1) cap
  | _, t, ε, c, U, used, cap =>
      let r := analyzeComp w H G ε c
      r.2.2 ∧ AbsVal.Le B t r.1 U ∧ used + r.2.1 ≤ cap

private theorem checkComp_sound_aux (w : Nat) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    (H : OpAbsHooks O B) (G : IfAbsHooks I B)
    (hH : H.Sound w W.f) (hS : G.SmpSound w W.s) (hQ : G.QuerySound w A Q W.q) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ε : AbsEnv B Γ)
      (U : AbsVal B t) (used cap : Nat),
      checkComp w H G ε c U used cap →
      ∀ (ρ : Env Γ), EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ →
        compFitsW w enc A c ρ ∧
        (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y) ∧
        compQFit A Q c ρ ∧
        used + dynX A W c ρ ≤ cap := by
  intro Γ t c
  induction c with
  | ret e =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fe, se, we⟩ := checkExpr_sound_aux w W.f H hH e ε U used cap h ρ hF hρ
      refine ⟨fe, fun y hy => ?_, trivial, we⟩
      dsimp only [wireEval] at hy
      cases mem_gsupp_pure hy
      exact se
  | bind c k ihc ihk =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fc, sc, qc, wc⟩ := analyzeComp_sound w A Q W H G hH hS hQ c ε h.1 ρ hF hρ
      have hused : used + (analyzeComp w H G ε c).2.1 ≤ cap := h.2.2.1
      have hk := fun x (hx : x ∈ gsupp I A (wireEval c ρ)) =>
        ihk (.cons (analyzeComp w H G ε c).1 ε) U (used + (analyzeComp w H G ε c).2.1) cap h.2.2.2 (.cons x ρ)
          ⟨valFitsW_of_sat B w _ _ x h.2.1 (sc x hx), hF⟩ ⟨sc x hx, hρ⟩
      refine ⟨⟨fc, fun x hx => ⟨valFitsW_of_sat B w _ _ x h.2.1 (sc x hx), (hk x hx).1⟩⟩,
        fun y hy => ?_, ⟨qc, fun x hx => (hk x hx).2.2.1⟩, ?_⟩
      · dsimp only [wireEval] at hy
        obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
        exact (hk x hx).2.1 y hyk
      · dsimp only [dynX]
        have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤
            cap - (used + (analyzeComp w H G ε c).2.1) := by
          refine csSup_le' ?_
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          have hwx := (hk x hx).2.2.2
          omega
        omega
  | ite b c d ihc ihd =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fb, sb, wb⟩ := analyzeExpr_sound w W.f H hH b ε h.1 ρ hF hρ
      have hbr := h.2
      cases htag : (analyzeExpr w H ε b).1 with
      | bot => rw [htag] at sb; exact False.elim sb
      | tt =>
          rw [htag] at sb hbr
          have hbt : b.eval ρ = true := sb
          obtain ⟨fc, sc, qc, wc⟩ := ihc ε U (used + (analyzeExpr w H ε b).2.1) cap hbr ρ hF hρ
          refine ⟨⟨fb, by rw [hbt]; exact fc⟩,
            fun y hy => by dsimp only [wireEval] at hy; rw [hbt] at hy; exact sc y hy,
            by dsimp only [compQFit]; rw [hbt]; exact qc,
            by dsimp only [dynX]; rw [hbt]; simp only [↓reduceIte]; omega⟩
      | ff =>
          rw [htag] at sb hbr
          have hbf : b.eval ρ = false := sb
          obtain ⟨fd, sd, qd, wd⟩ := ihd ε U (used + (analyzeExpr w H ε b).2.1) cap hbr ρ hF hρ
          refine ⟨⟨fb, by rw [hbf]; exact fd⟩,
            fun y hy => by dsimp only [wireEval] at hy; rw [hbf] at hy; exact sd y hy,
            by dsimp only [compQFit]; rw [hbf]; exact qd,
            by dsimp only [dynX]; rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
      | top =>
          rw [htag] at hbr
          cases hbv : b.eval ρ with
          | true =>
              obtain ⟨fc, sc, qc, wc⟩ := ihc ε U (used + (analyzeExpr w H ε b).2.1) cap hbr.1 ρ hF hρ
              refine ⟨⟨fb, by rw [hbv]; exact fc⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sc y hy,
                by dsimp only [compQFit]; rw [hbv]; exact qc,
                by dsimp only [dynX]; rw [hbv]; simp only [↓reduceIte]; omega⟩
          | false =>
              obtain ⟨fd, sd, qd, wd⟩ := ihd ε U (used + (analyzeExpr w H ε b).2.1) cap hbr.2 ρ hF hρ
              refine ⟨⟨fb, by rw [hbv]; exact fd⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sd y hy,
                by dsimp only [compQFit]; rw [hbv]; exact qd,
                by dsimp only [dynX]; rw [hbv]; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
  | caseOpt e n s ihn ihs =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε h.1 ρ hF hρ
      have hve := exprFitsW_val w enc e ρ hF fe
      have hbr := h.2
      rcases hre : (analyzeExpr w H ε e).1 with ⟨tg, pay⟩
      rw [hre] at se hbr
      cases tg with
      | bot => cases hev : e.eval ρ <;> (rw [hev] at se; exact False.elim se)
      | none =>
          cases hev : e.eval ρ with
          | none =>
              obtain ⟨fn, sn, qn, wn⟩ := ihn ε U (used + (analyzeExpr w H ε e).2.1) cap hbr ρ hF hρ
              refine ⟨⟨fe, by rw [hev]; exact fn⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hev] at hy; exact sn y hy,
                by dsimp only [compQFit]; rw [hev]; exact qn,
                by dsimp only [dynX]; rw [hev]; dsimp only [Option.elim]; omega⟩
          | some _ => rw [hev] at se; exact False.elim se
      | some =>
          cases hev : e.eval ρ with
          | none => rw [hev] at se; exact False.elim se
          | some v =>
              rw [hev] at se hve
              obtain ⟨fs, ss, qs, ws⟩ := ihs (.cons pay ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fs⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hev] at hy; exact ss y hy,
                by dsimp only [compQFit]; rw [hev]; exact qs,
                by dsimp only [dynX]; rw [hev]; dsimp only [Option.elim]; omega⟩
      | any =>
          cases hev : e.eval ρ with
          | none =>
              obtain ⟨fn, sn, qn, wn⟩ := ihn ε U (used + (analyzeExpr w H ε e).2.1) cap hbr.1 ρ hF hρ
              refine ⟨⟨fe, by rw [hev]; exact fn⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hev] at hy; exact sn y hy,
                by dsimp only [compQFit]; rw [hev]; exact qn,
                by dsimp only [dynX]; rw [hev]; dsimp only [Option.elim]; omega⟩
          | some v =>
              rw [hev] at se hve
              obtain ⟨fs, ss, qs, ws⟩ := ihs (.cons pay ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr.2
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fs⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hev] at hy; exact ss y hy,
                by dsimp only [compQFit]; rw [hev]; exact qs,
                by dsimp only [dynX]; rw [hev]; dsimp only [Option.elim]; omega⟩
  | caseSum e l r ihl ihr =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fe, se, we⟩ := analyzeExpr_sound w W.f H hH e ε h.1 ρ hF hρ
      have hve := exprFitsW_val w enc e ρ hF fe
      have hbr := h.2
      rcases hre : (analyzeExpr w H ε e).1 with ⟨tg, payL, payR⟩
      rw [hre] at se hbr
      cases tg with
      | bot => cases hev : e.eval ρ <;> (rw [hev] at se; exact False.elim se)
      | inl =>
          cases hev : e.eval ρ with
          | inl v =>
              rw [hev] at se hve
              obtain ⟨fl, sl, ql, wl⟩ := ihl (.cons payL ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fl⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hev] at hy; exact sl y hy,
                by dsimp only [compQFit]; rw [hev]; exact ql,
                by dsimp only [dynX]; rw [hev]; dsimp only [Sum.elim]; omega⟩
          | inr _ => rw [hev] at se; exact False.elim se
      | inr =>
          cases hev : e.eval ρ with
          | inl _ => rw [hev] at se; exact False.elim se
          | inr v =>
              rw [hev] at se hve
              obtain ⟨fr, sr, qr, wr⟩ := ihr (.cons payR ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fr⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hev] at hy; exact sr y hy,
                by dsimp only [compQFit]; rw [hev]; exact qr,
                by dsimp only [dynX]; rw [hev]; dsimp only [Sum.elim]; omega⟩
      | any =>
          cases hev : e.eval ρ with
          | inl v =>
              rw [hev] at se hve
              obtain ⟨fl, sl, ql, wl⟩ := ihl (.cons payL ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr.1
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fl⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hev] at hy; exact sl y hy,
                by dsimp only [compQFit]; rw [hev]; exact ql,
                by dsimp only [dynX]; rw [hev]; dsimp only [Sum.elim]; omega⟩
          | inr v =>
              rw [hev] at se hve
              obtain ⟨fr, sr, qr, wr⟩ := ihr (.cons payR ε) U
                (used + (analyzeExpr w H ε e).2.1) cap hbr.2
                (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩
              refine ⟨⟨fe, by rw [hev]; exact fr⟩,
                fun y hy => by dsimp only [wireEval] at hy; rw [hev] at hy; exact sr y hy,
                by dsimp only [compQFit]; rw [hev]; exact qr,
                by dsimp only [dynX]; rw [hev]; dsimp only [Sum.elim]; omega⟩
  | _ =>
      intro ε U used cap h ρ hF hρ
      obtain ⟨fc, sc, qc, wc⟩ := analyzeComp_sound w A Q W H G hH hS hQ _ ε h.1 ρ hF hρ
      have hcap : used + (analyzeComp w H G ε _).2.1 ≤ cap := h.2.2
      exact ⟨fc, fun y hy => AbsVal.sat_mono B w _ _ _ _ h.2.1 (sc y hy), qc, by omega⟩

/-- Derive `AutoOK` directly from linear-size top-down `checkComp`. -/
theorem autoOK_of_checkComp (w : Nat) {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    (H : OpAbsHooks O B) (G : IfAbsHooks I B)
    (hH : H.Sound w W.f) (hS : G.SmpSound w W.s) (hQ : G.QuerySound w A Q W.q)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (c : Comp O I Γ t)
    (U : AbsVal B t) (workCap : Nat)
    (h : checkComp w H G ε c U 0 workCap) :
    AutoOK w enc B A Q W ε c U workCap := fun ρ hF hρ => by
  obtain ⟨fc, sc, qc, wc⟩ := checkComp_sound_aux w A Q W H G hH hS hQ c ε U 0 workCap h ρ hF hρ
  exact ⟨fc, sc, qc, by omega⟩

end BidirectionalCheck

/-! ## §7. O(1) Structural Step Rules (`AutoExprOK` / `AutoOKAcc`) for Zero-Kernel-Reduction `MetaM` Proofs -/

section StructuralSteps

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {opW : (o : O.Op) → (O.dom o).denote → Nat}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

/-! ### Expression structural rules -/

theorem autoExpr_var_zero {Γ : List (Ty S)} {t : Ty S} {a : AbsVal B t} {ε : AbsEnv B Γ} :
    AutoExprOK w enc B opW (.cons a ε) (.var .zero : Expr O (t :: Γ) t) a 0
  | .cons _ _, _, hρ => ⟨trivial, hρ.1, Nat.le_refl 0⟩

theorem autoExpr_var_succ {Γ : List (Ty S)} {t u : Ty S} {b : AbsVal B u} {ε : AbsEnv B Γ}
    {v : Var Γ t} {a : AbsVal B t}
    (h : AutoExprOK w enc B opW ε (.var v) a 0) :
    AutoExprOK w enc B opW (.cons b ε) (.var (.succ v) : Expr O (u :: Γ) t) a 0
  | .cons _ ρ, hF, hρ => h ρ hF.2 hρ.2

theorem autoExpr_unit {Γ : List (Ty S)} {ε : AbsEnv B Γ} :
    AutoExprOK w enc B opW ε (.unit : Expr O Γ .unit) () 0 :=
  fun _ _ _ => ⟨trivial, trivial, Nat.le_refl 0⟩

theorem autoExpr_bool {Γ : List (Ty S)} {ε : AbsEnv B Γ} (b : Bool) :
    AutoExprOK w enc B opW ε (.bool b : Expr O Γ .bool) (BoolAbs.ofBool b) 0 :=
  fun _ _ _ => ⟨trivial, BoolAbs.sat_ofBool b, Nat.le_refl 0⟩

theorem autoExpr_nat {Γ : List (Ty S)} {ε : AbsEnv B Γ} (k : Nat) (hf : Fits w k) :
    AutoExprOK w enc B opW ε (.nat k : Expr O Γ .nat) ⟨k, true⟩ 0 :=
  fun _ _ _ => ⟨hf, Nat.le_refl k, Nat.le_refl 0⟩

theorem autoExpr_not {Γ : List (Ty S)} {ε : AbsEnv B Γ} {e : Expr O Γ .bool}
    {a : BoolAbs} {we : Nat} (he : AutoExprOK w enc B opW ε e a we) :
    AutoExprOK w enc B opW ε (.not e) a.not we := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  exact ⟨fe, BoolAbs.sat_not se, hwe⟩

theorem autoExpr_and {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .bool}
    {aa ab : BoolAbs} {wa wb : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb) :
    AutoExprOK w enc B opW ε (.and a b) (aa.and ab) (wa + wb) := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  obtain ⟨fb, sb, hwb⟩ := hb ρ hF hρ
  exact ⟨⟨fa, fb⟩, BoolAbs.sat_and sa sb, Nat.add_le_add hwa hwb⟩

theorem autoExpr_add {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .nat}
    {aa ab : NatAbs} {wa wb : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb)
    (hf : Fits w (aa.cap + ab.cap)) :
    AutoExprOK w enc B opW ε (.add a b) ⟨aa.cap + ab.cap, false⟩ (wa + wb) :=
  fun ρ hF hρ => by
    obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
    obtain ⟨fb, sb, hwb⟩ := hb ρ hF hρ
    have hsum : a.eval ρ + b.eval ρ ≤ aa.cap + ab.cap := Nat.add_le_add sa sb
    exact ⟨⟨fa, fb, Nat.lt_of_le_of_lt hsum hf⟩, hsum, Nat.add_le_add hwa hwb⟩

theorem autoExpr_sub {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .nat}
    {aa ab : NatAbs} {wa wb : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb) :
    AutoExprOK w enc B opW ε (.sub a b) ⟨aa.cap, false⟩ (wa + wb) :=
  fun ρ hF hρ => by
    obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
    obtain ⟨fb, _, hwb⟩ := hb ρ hF hρ
    exact ⟨⟨fa, fb⟩, (Nat.sub_le _ _).trans sa, Nat.add_le_add hwa hwb⟩

theorem autoExpr_eqN {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .nat}
    {aa ab : NatAbs} {wa wb : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb) :
    AutoExprOK w enc B opW ε (.eqN a b) .top (wa + wb) :=
  fun ρ hF hρ => by
    obtain ⟨fa, _, hwa⟩ := ha ρ hF hρ
    obtain ⟨fb, _, hwb⟩ := hb ρ hF hρ
    exact ⟨⟨fa, fb⟩, trivial, Nat.add_le_add hwa hwb⟩

theorem autoExpr_lt {Γ : List (Ty S)} {ε : AbsEnv B Γ} {a b : Expr O Γ .nat}
    {aa ab : NatAbs} {wa wb : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb) :
    AutoExprOK w enc B opW ε (.lt a b) .top (wa + wb) :=
  fun ρ hF hρ => by
    obtain ⟨fa, _, hwa⟩ := ha ρ hF hρ
    obtain ⟨fb, _, hwb⟩ := hb ρ hF hρ
    exact ⟨⟨fa, fb⟩, trivial, Nat.add_le_add hwa hwb⟩

theorem autoExpr_len {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {l : Expr O Γ (.list t)} {L wl : Nat} {ae : AbsVal B t}
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl) :
    AutoExprOK w enc B opW ε (.len l) ⟨L, false⟩ wl := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  exact ⟨fl, sl.1, hwl⟩

theorem autoExpr_take {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {n : Expr O Γ .nat} {l : Expr O Γ (.list t)}
    {an : NatAbs} {L wn wl : Nat} {ae : AbsVal B t}
    (hn : AutoExprOK w enc B opW ε n an wn)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl) :
    AutoExprOK w enc B opW ε (.take n l) (min an.cap L, ae) (wn + wl) := fun ρ hF hρ => by
  obtain ⟨fn, sn, hwn⟩ := hn ρ hF hρ
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  refine ⟨⟨fn, fl⟩, ⟨?_, fun x hx => sl.2 x (mem_take' hx)⟩, Nat.add_le_add hwn hwl⟩
  simp only [Expr.eval, List.length_take]
  exact min_le_min sn sl.1

theorem autoExpr_pair {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {a : Expr O Γ t} {b : Expr O Γ u} {aa : AbsVal B t} {ab : AbsVal B u} {wa wb : Nat}
    (ha : AutoExprOK w enc B opW ε a aa wa) (hb : AutoExprOK w enc B opW ε b ab wb) :
    AutoExprOK w enc B opW ε (.pair a b) (aa, ab) (wa + wb) := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  obtain ⟨fb, sb, hwb⟩ := hb ρ hF hρ
  exact ⟨⟨fa, fb⟩, ⟨sa, sb⟩, Nat.add_le_add hwa hwb⟩

theorem autoExpr_fst {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {p : Expr O Γ (.prod t u)} {aa : AbsVal B t} {ab : AbsVal B u} {wp : Nat}
    (hp : AutoExprOK w enc B opW ε p (aa, ab) wp) :
    AutoExprOK w enc B opW ε (.fst p) aa wp := fun ρ hF hρ => by
  obtain ⟨fp, sp, hwp⟩ := hp ρ hF hρ
  exact ⟨fp, sp.1, hwp⟩

theorem autoExpr_snd {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {p : Expr O Γ (.prod t u)} {aa : AbsVal B t} {ab : AbsVal B u} {wp : Nat}
    (hp : AutoExprOK w enc B opW ε p (aa, ab) wp) :
    AutoExprOK w enc B opW ε (.snd p) ab wp := fun ρ hF hρ => by
  obtain ⟨fp, sp, hwp⟩ := hp ρ hF hρ
  exact ⟨fp, sp.2, hwp⟩

theorem autoExpr_none {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} :
    AutoExprOK w enc B opW ε (.none : Expr O Γ (.opt t)) (.none, AbsVal.bot B t) 0 :=
  fun _ _ _ => ⟨trivial, trivial, Nat.le_refl 0⟩

theorem autoExpr_some {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ t} {a : AbsVal B t} {we : Nat}
    (he : AutoExprOK w enc B opW ε e a we) :
    AutoExprOK w enc B opW ε (.some e) (.some, a) we := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  exact ⟨fe, se, hwe⟩

theorem autoExpr_inl {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ t} {a : AbsVal B t} {we : Nat}
    (he : AutoExprOK w enc B opW ε e a we) :
    AutoExprOK w enc B opW ε (.inl e : Expr O Γ (.sum t u)) (.inl, a, AbsVal.bot B u) we :=
  fun ρ hF hρ => by
    obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
    exact ⟨fe, se, hwe⟩

theorem autoExpr_inr {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ u} {b : AbsVal B u} {we : Nat}
    (he : AutoExprOK w enc B opW ε e b we) :
    AutoExprOK w enc B opW ε (.inr e : Expr O Γ (.sum t u)) (.inr, AbsVal.bot B t, b) we :=
  fun ρ hF hρ => by
    obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
    exact ⟨fe, se, hwe⟩

theorem autoExpr_nil {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} :
    AutoExprOK w enc B opW ε (.nil : Expr O Γ (.list t)) (0, AbsVal.bot B t) 0 :=
  fun _ _ _ => ⟨trivial, ⟨Nat.le_refl 0, fun _ h => nomatch h⟩, Nat.le_refl 0⟩

theorem autoExpr_cons {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {x : Expr O Γ t} {xs : Expr O Γ (.list t)}
    {ax ae : AbsVal B t} {L wx wxs : Nat}
    (hx : AutoExprOK w enc B opW ε x ax wx)
    (hxs : AutoExprOK w enc B opW ε xs (L, ae) wxs)
    (hL : Fits w (L + 1)) :
    AutoExprOK w enc B opW ε (.cons x xs) (L + 1, AbsVal.join B t ax ae) (wx + wxs) :=
  fun ρ hF hρ => by
    obtain ⟨fx, sx, hwx⟩ := hx ρ hF hρ
    obtain ⟨fxs, sxs, hwxs⟩ := hxs ρ hF hρ
    refine ⟨⟨fx, fxs, Nat.lt_of_le_of_lt (Nat.add_le_add_right sxs.1 1) hL⟩,
      ⟨Nat.add_le_add_right sxs.1 1, fun y hy => ?_⟩, Nat.add_le_add hwx hwxs⟩
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact AbsVal.sat_join_left B w t ax ae _ sx
    · exact AbsVal.sat_join_right B w t ax ae _ (sxs.2 y hmem)

theorem autoExpr_tconst {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ t} {a : AbsVal B t} {we : Nat}
    (he : AutoExprOK w enc B opW ε e a we) :
    AutoExprOK w enc B opW ε (.tconst e) a we := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  exact ⟨fe, fun _ _ => se, hwe⟩

theorem autoExpr_tget {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {am : AbsVal B t} {ai : NatAbs} {wm wi : Nat}
    (hm : AutoExprOK w enc B opW ε m am wm) (hi : AutoExprOK w enc B opW ε i ai wi) :
    AutoExprOK w enc B opW ε (.tget m i) am (wm + wi) := fun ρ hF hρ => by
  obtain ⟨fm, sm, hwm⟩ := hm ρ hF hρ
  obtain ⟨fi, _, hwi⟩ := hi ρ hF hρ
  exact ⟨⟨fm, fi⟩, sm (i.eval ρ) (exprFitsW_val w enc i ρ hF fi), Nat.add_le_add hwm hwi⟩

theorem autoExpr_tset {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {v : Expr O Γ t}
    {am av : AbsVal B t} {ai : NatAbs} {wm wi wv : Nat}
    (hm : AutoExprOK w enc B opW ε m am wm)
    (hi : AutoExprOK w enc B opW ε i ai wi)
    (hv : AutoExprOK w enc B opW ε v av wv) :
    AutoExprOK w enc B opW ε (.tset m i v) (AbsVal.join B t am av) (wm + wi + wv) :=
  fun ρ hF hρ => by
    obtain ⟨fm, sm, hwm⟩ := hm ρ hF hρ
    obtain ⟨fi, _, hwi⟩ := hi ρ hF hρ
    obtain ⟨fv, sv, hwv⟩ := hv ρ hF hρ
    refine ⟨⟨fm, fi, fv⟩, fun j hj => ?_, Nat.add_le_add (Nat.add_le_add hwm hwi) hwv⟩
    simp only [Expr.eval]
    split
    · exact AbsVal.sat_join_right B w t am av _ sv
    · exact AbsVal.sat_join_left B w t am av _ (sm j hj)

theorem autoExpr_letE {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {a : Expr O Γ t} {b : Expr O (t :: Γ) u}
    {Ua : AbsVal B t} {Ub : AbsVal B u} {wa wb : Nat}
    (ha : AutoExprOK w enc B opW ε a Ua wa)
    (hb : AutoExprOK w enc B opW (.cons Ua ε) b Ub wb) :
    AutoExprOK w enc B opW ε (.letE a b) Ub (wa + wb) := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  have hva := exprFitsW_val w enc a ρ hF fa
  obtain ⟨fb, sb, hwb⟩ := hb (.cons (a.eval ρ) ρ) ⟨hva, hF⟩ ⟨sa, hρ⟩
  exact ⟨⟨fa, fb⟩, sb, Nat.add_le_add hwa hwb⟩

theorem autoExpr_ite_synth {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {e₁ e₂ : Expr O Γ t}
    {bt : BoolAbs} {a₁ a₂ : AbsVal B t} {wb w₁ w₂ : Nat}
    (hb : AutoExprOK w enc B opW ε b bt wb)
    (h₁ : AutoExprOK w enc B opW ε e₁ a₁ w₁)
    (h₂ : AutoExprOK w enc B opW ε e₂ a₂ w₂) :
    AutoExprOK w enc B opW ε (.ite b e₁ e₂) (AbsVal.join B t a₁ a₂) (wb + max w₁ w₂) :=
  fun ρ hF hρ => by
    obtain ⟨fb, _, hwb⟩ := hb ρ hF hρ
    obtain ⟨f₁, s₁, hw₁⟩ := h₁ ρ hF hρ
    obtain ⟨f₂, s₂, hw₂⟩ := h₂ ρ hF hρ
    refine ⟨⟨fb, by split <;> assumption⟩, ?_, Nat.add_le_add hwb (max_le_max hw₁ hw₂)⟩
    dsimp only [Expr.eval]
    split
    · exact AbsVal.sat_join_left B w t a₁ a₂ _ s₁
    · exact AbsVal.sat_join_right B w t a₁ a₂ _ s₂

theorem autoExpr_caseOpt_synth {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {tg : OptTag} {ae : AbsVal B t} {an as_ : AbsVal B u} {we wn ws : Nat}
    (he : AutoExprOK w enc B opW ε e (tg, ae) we)
    (hn : AutoExprOK w enc B opW ε n an wn)
    (hs : AutoExprOK w enc B opW (.cons ae ε) s as_ ws) :
    AutoExprOK w enc B opW ε (.caseOpt e n s) (AbsVal.join B u an as_) (we + max wn ws) :=
  fun ρ hF hρ => by
    obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
    have hve := exprFitsW_val w enc e ρ hF fe
    cases hv : e.eval ρ with
    | none =>
        obtain ⟨fn, sn, hwn⟩ := hn ρ hF hρ
        refine ⟨⟨fe, by rw [hv]; exact fn⟩, ?_, ?_⟩
        · dsimp only [Expr.eval]; rw [hv]
          exact AbsVal.sat_join_left B w u an as_ _ sn
        · dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
          exact Nat.add_le_add hwe (hwn.trans (Nat.le_max_left _ _))
    | some v =>
        rw [hv] at se hve
        have hsae : AbsVal.Sat B w t ae v := by
          cases tg <;> simp [AbsVal.Sat] at se
          · exact se
          · exact se
        obtain ⟨fs, ss, hws⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨hsae, hρ⟩
        refine ⟨⟨fe, by rw [hv]; exact fs⟩, ?_, ?_⟩
        · dsimp only [Expr.eval]; rw [hv]
          exact AbsVal.sat_join_right B w u an as_ _ ss
        · dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
          exact Nat.add_le_add hwe (hws.trans (Nat.le_max_right _ _))

theorem autoExpr_caseSum_synth {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u} {av₁ av₂ : AbsVal B v} {we wl wr : Nat}
    (he : AutoExprOK w enc B opW ε e (tg, al, ar) we)
    (hl : AutoExprOK w enc B opW (.cons al ε) l av₁ wl)
    (hr : AutoExprOK w enc B opW (.cons ar ε) r av₂ wr) :
    AutoExprOK w enc B opW ε (.caseSum e l r) (AbsVal.join B v av₁ av₂) (we + max wl wr) :=
  fun ρ hF hρ => by
    obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
    have hve := exprFitsW_val w enc e ρ hF fe
    cases hv : e.eval ρ with
    | inl x =>
        rw [hv] at se hve
        have hsal : AbsVal.Sat B w t al x := by
          cases tg <;> simp [AbsVal.Sat] at se
          · exact se
          · exact se
        obtain ⟨fl, sl, hwl⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨hsal, hρ⟩
        refine ⟨⟨fe, by rw [hv]; exact fl⟩, ?_, ?_⟩
        · dsimp only [Expr.eval]; rw [hv]
          exact AbsVal.sat_join_left B w v av₁ av₂ _ sl
        · dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
          exact Nat.add_le_add hwe (hwl.trans (Nat.le_max_left _ _))
    | inr y =>
        rw [hv] at se hve
        have hsar : AbsVal.Sat B w u ar y := by
          cases tg <;> simp [AbsVal.Sat] at se
          · exact se
          · exact se
        obtain ⟨fr, sr, hwr⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨hsar, hρ⟩
        refine ⟨⟨fe, by rw [hv]; exact fr⟩, ?_, ?_⟩
        · dsimp only [Expr.eval]; rw [hv]
          exact AbsVal.sat_join_right B w v av₁ av₂ _ sr
        · dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
          exact Nat.add_le_add hwe (hwr.trans (Nat.le_max_right _ _))

/-- O(1) `.op` structural step via `OpAbsHooks.Sound`: reduces `(out, io, ow)` AT the node so `H`
never leaks into downstream environments or work expressions. -/
theorem autoExpr_op_hook (H : OpAbsHooks O B) (hH : H.Sound w opW) (o : O.Op)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {e : Expr O Γ (O.dom o)}
    {a : AbsVal B (O.dom o)} {we : Nat}
    (he : AutoExprOK w enc B opW ε e a we)
    (out : AbsVal B (O.cod o)) (io ow : Nat)
    (hcond : H.opCond o a)
    (hout : H.opVal o a = out) (hio : H.opIo o a = io) (hwork : H.opWork o a = ow)
    (hcap : AbsVal.Caps B w (O.cod o) out)
    (hfit : Fits w (opFitsK * w * (io + 1))) :
    AutoExprOK w enc B opW ε (.op o e) out (we + ow) := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  obtain ⟨hsat, hio_le, hwop⟩ := hH o a (e.eval ρ) hve se hcond
  rw [hout] at hsat
  rw [hio] at hio_le
  rw [hwork] at hwop
  refine ⟨⟨fe, valFitsW_of_sat B w (O.cod o) out _ hcap hsat, ?_⟩, hsat,
    Nat.add_le_add hwe hwop⟩
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio_le 1)) hfit

theorem autoExpr_anyB {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {L wl wp : Nat} {ae : AbsVal B t} {bp : BoolAbs}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl)
    (hp : AutoExprOK w enc B opW (.cons ae ε) p bp wp) :
    AutoExprOK w enc B opW ε (.anyB K l p) .top (wl + min K L * wp) := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hp' := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩ ⟨sl.2 x (mem_take' hx), hρ⟩
  have hloop := loopX_le_of_mem K wp (l.eval ρ) (fun x hx => (hp' x hx).2.2)
  have hlen : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  exact ⟨⟨hK, fl, fun x hx => (hp' x hx).1⟩, trivial,
    Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wp hlen))⟩

theorem autoExpr_findB {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {L wl wp : Nat} {ae : AbsVal B t} {bp : BoolAbs}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl)
    (hp : AutoExprOK w enc B opW (.cons ae ε) p bp wp) :
    AutoExprOK w enc B opW ε (.findB K l p) (.any, ae) (wl + min K L * wp) := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hp' := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩ ⟨sl.2 x (mem_take' hx), hρ⟩
  refine ⟨⟨hK, fl, fun x hx => (hp' x hx).1⟩, ?_, ?_⟩
  · dsimp only [Expr.eval]
    cases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with
    | none => trivial
    | some x => exact sl.2 x (mem_take' (List.mem_of_find?_eq_some hf))
  · have hloop := loopX_le_of_mem K wp (l.eval ρ) (fun x hx => (hp' x hx).2.2)
    have hlen : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
    exact Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wp hlen))

theorem autoExpr_mapB {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list t)} {f : Expr O (t :: Γ) u}
    {L wl wf : Nat} {ae : AbsVal B t} {af : AbsVal B u}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, ae) wl)
    (hf : AutoExprOK w enc B opW (.cons ae ε) f af wf) :
    AutoExprOK w enc B opW ε (.mapB K l f) (min K L, af) (wl + min K L * wf) := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hf' := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hf (.cons x ρ) ⟨hvl.2 x (mem_take' hx), hF⟩ ⟨sl.2 x (mem_take' hx), hρ⟩
  have hlen : ((l.eval ρ).take K).length ≤ min K L := by
    rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
  refine ⟨⟨hK, fl, fun x hx => (hf' x hx).1⟩, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [Expr.eval]; rw [List.length_map]; exact hlen
  · intro y hy; dsimp only [Expr.eval] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (hf' x hx).2.1
  · have hloop := loopX_le_of_mem K wf (l.eval ρ) (fun x hx => (hf' x hx).2.2)
    have hm : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
    exact Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wf hm))

/-! ### Accumulator-style linear-size `Comp` structural rules (`AutoOKAcc`, zero `max` & zero `join`) -/

/-- Top-down accumulator version of `AutoOK`: tracks `used + dynX A W c ρ ≤ cap` so branching
nodes (`ite`, `caseOpt`, `caseSum`, `bind`) NEVER build `Nat.max` or `AbsVal.join`! -/
@[expose] def AutoOKAcc (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (B : BaseAbs S enc)
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (c : Comp O I Γ t)
    (U : AbsVal B t) (used cap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ →
    compFitsW w enc A c ρ ∧
    (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y) ∧
    compQFit A Q c ρ ∧
    used + dynX A W c ρ ≤ cap

theorem autoOK_of_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {cap : Nat}
    (h : AutoOKAcc w enc B A Q W ε c U 0 cap) :
    AutoOK w enc B A Q W ε c U cap := fun ρ hF hρ => by
  obtain ⟨fc, sc, qc, wc⟩ := h ρ hF hρ
  exact ⟨fc, sc, qc, by omega⟩

theorem autoOKAcc_ret {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t}
    {Ue U : AbsVal B t} {we used cap : Nat}
    (he : AutoExprOK w enc B W.f ε e Ue we)
    (hle : AbsVal.Le B t Ue U)
    (hw : used + we ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.ret e : Comp O I Γ t) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  refine ⟨fe, fun y hy => ?_, trivial, by dsimp only [dynX]; omega⟩
  dsimp only [wireEval] at hy
  cases mem_gsupp_pure hy
  exact AbsVal.sat_mono B w t Ue U _ hle se

theorem autoOKAcc_ret_pair {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {e₁ : Expr O Γ t} {e₂ : Expr O Γ u}
    {U₁ : AbsVal B t} {U₂ : AbsVal B u} {V₁ : AbsVal B t} {V₂ : AbsVal B u}
    {w₁ w₂ used cap : Nat}
    (h₁ : AutoExprOK w enc B W.f ε e₁ U₁ w₁)
    (h₂ : AutoExprOK w enc B W.f ε e₂ U₂ w₂)
    (hle₁ : AbsVal.Le B t U₁ V₁) (hle₂ : AbsVal.Le B u U₂ V₂)
    (hw : used + (w₁ + w₂) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.ret (.pair e₁ e₂) : Comp O I Γ (.prod t u)) (V₁, V₂) used cap :=
  autoOKAcc_ret (autoExpr_pair h₁ h₂) ⟨hle₁, hle₂⟩ hw

theorem autoOKAcc_bind {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    {U₁ : AbsVal B a} {U : AbsVal B t} {w₁ used cap : Nat}
    (hc : AutoOK w enc B A Q W ε c U₁ w₁)
    (hcap : AbsVal.Caps B w a U₁)
    (hk : AutoOKAcc w enc B A Q W (.cons U₁ ε) k U (used + w₁) cap)
    (hused : used + w₁ ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.bind c k) U used cap := fun ρ hF hρ => by
  obtain ⟨fc, sc, qc, wc⟩ := hc ρ hF hρ
  have hkv := fun x (hx : x ∈ gsupp I A (wireEval c ρ)) =>
    hk (.cons x ρ) ⟨valFitsW_of_sat B w a U₁ x hcap (sc x hx), hF⟩ ⟨sc x hx, hρ⟩
  refine ⟨⟨fc, fun x hx => ⟨valFitsW_of_sat B w a U₁ x hcap (sc x hx), (hkv x hx).1⟩⟩,
    fun y hy => ?_, ⟨qc, fun x hx => (hkv x hx).2.2.1⟩, ?_⟩
  · dsimp only [wireEval] at hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact (hkv x hx).2.1 y hyk
  · dsimp only [dynX]
    have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤
        cap - (used + w₁) := by
      refine csSup_le' ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hwx := (hkv x hx).2.2.2
      omega
    omega

theorem autoOKAcc_ite {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {bt : BoolAbs} {U : AbsVal B t} {wb used cap : Nat}
    (hb : AutoExprOK w enc B W.f ε b bt wb)
    (hc : AutoOKAcc w enc B A Q W ε c U (used + wb) cap)
    (hd : AutoOKAcc w enc B A Q W ε d U (used + wb) cap) :
    AutoOKAcc w enc B A Q W ε (.ite b c d) U used cap := fun ρ hF hρ => by
  obtain ⟨fb, _, hwb⟩ := hb ρ hF hρ
  cases hbv : b.eval ρ with
  | true =>
      obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ
      refine ⟨⟨fb, by rw [hbv]; exact fc⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sc y hy,
        by dsimp only [compQFit]; rw [hbv]; exact qc,
        by dsimp only [dynX]; rw [hbv]; simp only [↓reduceIte]; omega⟩
  | false =>
      obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ
      refine ⟨⟨fb, by rw [hbv]; exact fd⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sd y hy,
        by dsimp only [compQFit]; rw [hbv]; exact qd,
        by dsimp only [dynX]; rw [hbv]; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩

theorem autoOKAcc_caseOpt {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {tg : OptTag} {ae : AbsVal B a} {U : AbsVal B t} {we used cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (tg, ae) we)
    (hn : AutoOKAcc w enc B A Q W ε n U (used + we) cap)
    (hs : AutoOKAcc w enc B A Q W (.cons ae ε) s U (used + we) cap) :
    AutoOKAcc w enc B A Q W ε (.caseOpt e n s) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | none =>
      obtain ⟨fn, sn, qn, hwn⟩ := hn ρ hF hρ
      refine ⟨⟨fe, by rw [hx]; exact fn⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sn y hy,
        by dsimp only [compQFit]; rw [hx]; exact qn,
        by dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]; omega⟩
  | some v =>
      rw [hx] at se hve
      have hsae : AbsVal.Sat B w a ae v := by
        cases tg <;> simp [AbsVal.Sat] at se
        · exact se
        · exact se
      obtain ⟨fs, ss, qs, hws⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨hsae, hρ⟩
      refine ⟨⟨fe, by rw [hx]; exact fs⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact ss y hy,
        by dsimp only [compQFit]; rw [hx]; exact qs,
        by dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]; omega⟩

theorem autoOKAcc_caseSum {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {tg : SumTag} {al : AbsVal B a} {ar : AbsVal B b} {U : AbsVal B t} {we used cap : Nat}
    (he : AutoExprOK w enc B W.f ε e (tg, al, ar) we)
    (hl : AutoOKAcc w enc B A Q W (.cons al ε) l U (used + we) cap)
    (hr : AutoOKAcc w enc B A Q W (.cons ar ε) r U (used + we) cap) :
    AutoOKAcc w enc B A Q W ε (.caseSum e l r) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | inl x =>
      rw [hx] at se hve
      have hsal : AbsVal.Sat B w a al x := by
        cases tg <;> simp [AbsVal.Sat] at se
        · exact se
        · exact se
      obtain ⟨fl, sl, ql, hwl⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨hsal, hρ⟩
      refine ⟨⟨fe, by rw [hx]; exact fl⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sl y hy,
        by dsimp only [compQFit]; rw [hx]; exact ql,
        by dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]; omega⟩
  | inr y =>
      rw [hx] at se hve
      have hsar : AbsVal.Sat B w b ar y := by
        cases tg <;> simp [AbsVal.Sat] at se
        · exact se
        · exact se
      obtain ⟨fr, sr, qr, hwr⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨hsar, hρ⟩
      refine ⟨⟨fe, by rw [hx]; exact fr⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sr y hy,
        by dsimp only [compQFit]; rw [hx]; exact qr,
        by dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]; omega⟩

/-- O(1) `.query` structural step via `IfAbsHooks.QuerySound`: reduces `(out, qw)` AT the node
so `G` never leaks downstream. -/
theorem autoOK_query_hook (G : IfAbsHooks I B) (hQ : G.QuerySound w A Q W.q) (g : I.Tag)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {e : Expr O Γ (I.dom g)}
    {a : AbsVal B (I.dom g)} {we : Nat}
    (he : AutoExprOK w enc B W.f ε e a we)
    (out : AbsVal B (I.cod g)) (qw : Nat)
    (hdom : G.qDomCond g a)
    (hout : G.ansVal g a = out) (hwork : G.qWork g a = qw)
    (hcap : AbsVal.Caps B w (I.cod g) out) :
    AutoOK w enc B A Q W ε (.query g e) out (we + qw) :=
  autoOK_query g e a we qw he
    (fun x hv hs => by
      obtain ⟨hqd, hwq, hans⟩ := hQ g a x hv hs hdom
      rw [hout] at hans; rw [hwork] at hwq
      exact ⟨hqd, hwq, hans⟩)
    hcap (Nat.le_refl _)

/-- O(1) `.sample` structural step via `IfAbsHooks.SmpSound`: reduces `(out, sw)` AT the node. -/
theorem autoOK_sample_hook (G : IfAbsHooks I B) (hS : G.SmpSound w W.s) (s : I.smp.Samp)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {e : Expr O Γ (I.smp.sDom s)}
    {a : AbsVal B (I.smp.sDom s)} {we : Nat}
    (he : AutoExprOK w enc B W.f ε e a we)
    (out : AbsVal B (I.smp.sTy s)) (sw : Nat)
    (hcond : G.smpCond s a)
    (hout : G.smpVal s a = out) (hwork : G.smpWork s a = sw)
    (hcap : AbsVal.Caps B w (I.smp.sTy s) out) :
    AutoOK w enc B A Q W ε (.sample s e) out (we + sw) :=
  autoOK_sample s e a we sw he
    (fun x hv hs => by
      obtain ⟨hsat, hws⟩ := hS s a x hv hs hcond
      rw [hout] at hsat; rw [hwork] at hws
      exact ⟨hsat, hws⟩)
    hcap (Nat.le_refl _)

theorem autoExpr_mulK {Γ : List (Ty S)} {ε : AbsEnv B Γ} (k : Nat) {a : Expr O Γ .nat}
    {aa : NatAbs} {wa : Nat} (ha : AutoExprOK w enc B opW ε a aa wa)
    (hk : Fits w k) (hf : Fits w (k * aa.cap)) :
    AutoExprOK w enc B opW ε (.mulK k a) ⟨k * aa.cap, false⟩ wa := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  have hmul : k * a.eval ρ ≤ k * aa.cap := Nat.mul_le_mul_left k sa
  exact ⟨⟨hk, fa, Nat.lt_of_le_of_lt hmul hf⟩, hmul, hwa⟩

theorem autoExpr_divK {Γ : List (Ty S)} {ε : AbsEnv B Γ} (k : Nat) {a : Expr O Γ .nat}
    {aa : NatAbs} {wa : Nat} (ha : AutoExprOK w enc B opW ε a aa wa) (hk : Fits w k) :
    AutoExprOK w enc B opW ε (.divK k a) ⟨aa.cap, aa.short⟩ wa := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  exact ⟨⟨hk, fa⟩, (Nat.div_le_self _ _).trans sa, hwa⟩

theorem autoExpr_modK {Γ : List (Ty S)} {ε : AbsEnv B Γ} (k : Nat) {a : Expr O Γ .nat}
    {aa : NatAbs} {wa : Nat} (ha : AutoExprOK w enc B opW ε a aa wa) (hk : Fits w k) :
    AutoExprOK w enc B opW ε (.modK k a) ⟨aa.cap, aa.short⟩ wa := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  exact ⟨⟨hk, fa⟩, (Nat.mod_le _ _).trans sa, hwa⟩

theorem autoExpr_appendL {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {a b : Expr O Γ (.list t)} {La Lb wa wb : Nat} {aa ab : AbsVal B t}
    (hK : Fits w K)
    (ha : AutoExprOK w enc B opW ε a (La, aa) wa)
    (hb : AutoExprOK w enc B opW ε b (Lb, ab) wb) :
    AutoExprOK w enc B opW ε (.appendL K a b) (min K (La + Lb), AbsVal.join B t aa ab)
      (wa + wb) := fun ρ hF hρ => by
  obtain ⟨fa, sa, hwa⟩ := ha ρ hF hρ
  obtain ⟨fb, sb, hwb⟩ := hb ρ hF hρ
  refine ⟨⟨hK, fa, fb⟩, ⟨?_, fun y hy => ?_⟩, Nat.add_le_add hwa hwb⟩
  · simp only [Expr.eval, List.length_take, List.length_append]
    exact min_le_min (Nat.le_refl K) (Nat.add_le_add sa.1 sb.1)
  · rcases List.mem_append.1 (mem_take' hy) with hy | hy
    · exact AbsVal.sat_join_left B w t aa ab _ (sa.2 y hy)
    · exact AbsVal.sat_join_right B w t aa ab _ (sb.2 y hy)

theorem autoOK_ret_synth {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t}
    {Ue : AbsVal B t} {we : Nat}
    (he : AutoExprOK w enc B W.f ε e Ue we) :
    AutoOK w enc B A Q W ε (.ret e : Comp O I Γ t) Ue we :=
  autoOK_ret he

/-- Convert an arbitrary `AutoOK` proof into `AutoOKAcc` when `used + w₁ ≤ cap`. -/
theorem autoOKAcc_of_autoOK {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U₁ U : AbsVal B t} {w₁ used cap : Nat}
    (hc : AutoOK w enc B A Q W ε c U₁ w₁) (hle : AbsVal.Le B t U₁ U) (hw : used + w₁ ≤ cap) :
    AutoOKAcc w enc B A Q W ε c U used cap := fun ρ hF hρ => by
  obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ
  exact ⟨fc, fun y hy => AbsVal.sat_mono B w t U₁ U _ hle (sc y hy), qc, by omega⟩

theorem autoOK_bind_synth {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    {U₁ : AbsVal B a} {U₂ : AbsVal B t} {w₁ w₂ : Nat}
    (hc : AutoOK w enc B A Q W ε c U₁ w₁)
    (hcap : AbsVal.Caps B w a U₁)
    (hk : AutoOK w enc B A Q W (.cons U₁ ε) k U₂ w₂) :
    AutoOK w enc B A Q W ε (.bind c k) U₂ (w₁ + w₂) :=
  autoOK_bind U₁ w₁ w₂ hc hcap hk (Nat.le_refl _)

theorem autoOK_ite_synth {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {bt : BoolAbs} {Uc Ud : AbsVal B t} {wb wc wd : Nat}
    (hb : AutoExprOK w enc B W.f ε b bt wb)
    (hc : AutoOK w enc B A Q W ε c Uc wc)
    (hd : AutoOK w enc B A Q W ε d Ud wd) :
    AutoOK w enc B A Q W ε (.ite b c d) (AbsVal.join B t Uc Ud) (wb + max wc wd) :=
  autoOK_ite wb wc wd
    (hb.weaken (AbsEnv.le_refl B ε) (by cases bt <;> trivial) (Nat.le_refl _))
    (hc.weaken (AbsEnv.le_refl B ε) (AbsVal.le_join_left B t Uc Ud) (Nat.le_refl _))
    (hd.weaken (AbsEnv.le_refl B ε) (AbsVal.le_join_right B t Uc Ud) (Nat.le_refl _))
    (Nat.le_refl _)

theorem autoOK_caseOpt_synth {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {tg : OptTag} {ae : AbsVal B a} {Un Us : AbsVal B t} {we wn ws : Nat}
    (he : AutoExprOK w enc B W.f ε e (tg, ae) we)
    (hn : AutoOK w enc B A Q W ε n Un wn)
    (hs : AutoOK w enc B A Q W (.cons ae ε) s Us ws) :
    AutoOK w enc B A Q W ε (.caseOpt e n s) (AbsVal.join B t Un Us) (we + max wn ws) :=
  autoOK_caseOpt ae we wn ws
    (he.weaken (AbsEnv.le_refl B ε) ⟨by cases tg <;> trivial, AbsVal.le_refl B a ae⟩ (Nat.le_refl _))
    (hn.weaken (AbsEnv.le_refl B ε) (AbsVal.le_join_left B t Un Us) (Nat.le_refl _))
    (hs.weaken (AbsEnv.le_refl B _) (AbsVal.le_join_right B t Un Us) (Nat.le_refl _))
    (Nat.le_refl _)

theorem autoOK_caseSum_synth {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {tg : SumTag} {al : AbsVal B a} {ar : AbsVal B b} {Ul Ur : AbsVal B t} {we wl wr : Nat}
    (he : AutoExprOK w enc B W.f ε e (tg, al, ar) we)
    (hl : AutoOK w enc B A Q W (.cons al ε) l Ul wl)
    (hr : AutoOK w enc B A Q W (.cons ar ε) r Ur wr) :
    AutoOK w enc B A Q W ε (.caseSum e l r) (AbsVal.join B t Ul Ur) (we + max wl wr) :=
  autoOK_caseSum al ar we wl wr
    (he.weaken (AbsEnv.le_refl B ε)
      ⟨by cases tg <;> trivial, AbsVal.le_refl B a al, AbsVal.le_refl B b ar⟩ (Nat.le_refl _))
    (hl.weaken (AbsEnv.le_refl B _) (AbsVal.le_join_left B t Ul Ur) (Nat.le_refl _))
    (hr.weaken (AbsEnv.le_refl B _) (AbsVal.le_join_right B t Ul Ur) (Nat.le_refl _))
    (Nat.le_refl _)

theorem autoOK_findM_synth {Γ : List (Ty S)} {a : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    {L wl wp : Nat} {ae : AbsVal B a} {bp : BoolAbs}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hp : AutoOK w enc B A Q W (.cons ae ε) p bp wp) :
    AutoOK w enc B A Q W ε (.findM K l p) (.any, ae) (wl + min K L * wp) :=
  autoOK_findM L ae wl wp hK hl
    (hp.weaken (AbsEnv.le_refl B _) (by cases bp <;> trivial) (Nat.le_refl _))
    (AbsVal.le_refl B (.opt a) _) (Nat.le_refl _)

theorem autoOK_anyM_synth {Γ : List (Ty S)} {a : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    {L wl wp : Nat} {ae : AbsVal B a} {bp : BoolAbs}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hp : AutoOK w enc B A Q W (.cons ae ε) p bp wp) :
    AutoOK w enc B A Q W ε (.anyM K l p) .top (wl + min K L * wp) :=
  autoOK_anyM L ae wl wp hK hl
    (hp.weaken (AbsEnv.le_refl B _) (by cases bp <;> trivial) (Nat.le_refl _))
    (Nat.le_refl _)

theorem autoOK_mapM_synth {Γ : List (Ty S)} {a b : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {f : Comp O I (a :: Γ) b}
    {L wl wf : Nat} {ae : AbsVal B a} {af : AbsVal B b}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hf : AutoOK w enc B A Q W (.cons ae ε) f af wf) :
    AutoOK w enc B A Q W ε (.mapM K l f) (min K L, af) (wl + min K L * wf) :=
  autoOK_mapM L ae af wl wf hK hl hf (AbsVal.le_refl B (.list b) _) (Nat.le_refl _)

theorem autoOK_consumeFirstM_synth {Γ : List (Ty S)} {a : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool} {mk : Expr O (a :: Γ) a}
    {L wl wp wmk : Nat} {ae amk : AbsVal B a} {bp : BoolAbs}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, ae) wl)
    (hp : AutoOK w enc B A Q W (.cons ae ε) p bp wp)
    (hmk : AutoExprOK w enc B W.f (.cons ae ε) mk amk wmk) :
    AutoOK w enc B A Q W ε (.consumeFirstM K l p mk) (.top, (min K L, AbsVal.join B a ae amk))
      (wl + min K L * (wp + wmk)) :=
  autoOK_consumeFirstM L ae amk wl wp wmk hK hl
    (hp.weaken (AbsEnv.le_refl B _) (by cases bp <;> trivial) (Nat.le_refl _))
    hmk (AbsVal.le_refl B (.prod .bool (.list a)) _) (Nat.le_refl _)

theorem autoOKAcc_query_hook (G : IfAbsHooks I B) (hQ : G.QuerySound w A Q W.q) (g : I.Tag)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {e : Expr O Γ (I.dom g)}
    {a : AbsVal B (I.dom g)} {U : AbsVal B (I.cod g)} {we used cap : Nat}
    (he : AutoExprOK w enc B W.f ε e a we)
    (out : AbsVal B (I.cod g)) (qw : Nat)
    (hdom : G.qDomCond g a)
    (hout : G.ansVal g a = out) (hwork : G.qWork g a = qw)
    (hcap : AbsVal.Caps B w (I.cod g) out)
    (hle : AbsVal.Le B (I.cod g) out U)
    (hw : used + (we + qw) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.query g e) U used cap :=
  autoOKAcc_of_autoOK (autoOK_query_hook G hQ g he out qw hdom hout hwork hcap) hle hw

theorem autoOKAcc_sample_hook (G : IfAbsHooks I B) (hS : G.SmpSound w W.s) (s : I.smp.Samp)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {e : Expr O Γ (I.smp.sDom s)}
    {a : AbsVal B (I.smp.sDom s)} {U : AbsVal B (I.smp.sTy s)} {we used cap : Nat}
    (he : AutoExprOK w enc B W.f ε e a we)
    (out : AbsVal B (I.smp.sTy s)) (sw : Nat)
    (hcond : G.smpCond s a)
    (hout : G.smpVal s a = out) (hwork : G.smpWork s a = sw)
    (hcap : AbsVal.Caps B w (I.smp.sTy s) out)
    (hle : AbsVal.Le B (I.smp.sTy s) out U)
    (hw : used + (we + sw) ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.sample s e) U used cap :=
  autoOKAcc_of_autoOK (autoOK_sample_hook G hS s he out sw hcond hout hwork hcap) hle hw

theorem autoOKAcc_ite_tt {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {U : AbsVal B t} {wb used cap : Nat}
    (hb : AutoExprOK w enc B W.f ε b .tt wb)
    (hc : AutoOKAcc w enc B A Q W ε c U (used + wb) cap) :
    AutoOKAcc w enc B A Q W ε (.ite b c d) U used cap := fun ρ hF hρ => by
  obtain ⟨fb, sb, hwb⟩ := hb ρ hF hρ
  have hbt : b.eval ρ = true := sb
  obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ
  refine ⟨⟨fb, by rw [hbt]; exact fc⟩,
    fun y hy => by dsimp only [wireEval] at hy; rw [hbt] at hy; exact sc y hy,
    by dsimp only [compQFit]; rw [hbt]; exact qc,
    by dsimp only [dynX]; rw [hbt]; simp only [↓reduceIte]; omega⟩

theorem autoOKAcc_ite_ff {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {U : AbsVal B t} {wb used cap : Nat}
    (hb : AutoExprOK w enc B W.f ε b .ff wb)
    (hd : AutoOKAcc w enc B A Q W ε d U (used + wb) cap) :
    AutoOKAcc w enc B A Q W ε (.ite b c d) U used cap := fun ρ hF hρ => by
  obtain ⟨fb, sb, hwb⟩ := hb ρ hF hρ
  have hbf : b.eval ρ = false := sb
  obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ
  refine ⟨⟨fb, by rw [hbf]; exact fd⟩,
    fun y hy => by dsimp only [wireEval] at hy; rw [hbf] at hy; exact sd y hy,
    by dsimp only [compQFit]; rw [hbf]; exact qd,
    by dsimp only [dynX]; rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩

/-- Constant-invariant `Expr.foldrB` structural step rule (when step preserves `U`). -/
theorem autoExpr_foldrB_const {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {a u : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {z : Expr O Γ u} {f : Expr O (a :: u :: Γ) u}
    {L : Nat} {Ae : AbsVal B a} {Uz Uf : AbsVal B u} {wl wz wf : Nat}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B opW ε l (L, Ae) wl)
    (hz : AutoExprOK w enc B opW ε z Uz wz)
    (hcap : AbsVal.Caps B w u Uz)
    (hf : AutoExprOK w enc B opW (.cons Ae (.cons Uz ε)) f Uf wf)
    (hle : AbsVal.Le B u Uf Uz) :
    AutoExprOK w enc B opW ε (.foldrB K l z f) Uz (wl + wz + min K L * wf) := fun ρ hF hρ => by
  obtain ⟨fl, sl, hwl⟩ := hl ρ hF hρ
  obtain ⟨fz, sz, hwz⟩ := hz ρ hF hρ
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hstep : ∀ x acc, ValFitsW w enc a x → AbsVal.Sat B w a Ae x → AbsVal.Sat B w u Uz acc →
      exprFitsW w enc f (.cons x (.cons acc ρ)) ∧
      AbsVal.Sat B w u Uz (f.eval (.cons x (.cons acc ρ))) ∧
      exprWork opW f (.cons x (.cons acc ρ)) ≤ wf := fun x acc hfx hsx hacc => by
    obtain ⟨ff, sf, hwf⟩ := hf (.cons x (.cons acc ρ))
      ⟨hfx, valFitsW_of_sat B w u Uz acc hcap hacc, hF⟩ ⟨hsx, hacc, hρ⟩
    exact ⟨ff, AbsVal.sat_mono B w u Uf Uz _ hle sf, hwf⟩
  have hmain := foldr_idx_work
    (fun _ acc => AbsVal.Sat B w u Uz acc ∧ ValFitsW w enc u acc)
    (fun x => ValFitsW w enc a x ∧ AbsVal.Sat B w a Ae x)
    (fun x acc => f.eval (.cons x (.cons acc ρ)))
    (fun x acc => exprWork opW f (.cons x (.cons acc ρ)))
    (min K L) wf (z.eval ρ)
    ⟨sz, valFitsW_of_sat B w u Uz _ hcap sz⟩
    (fun _ x acc _ hx hacc => by
      have hs := hstep x acc hx.1 hx.2 hacc.1
      exact ⟨⟨hs.2.1, valFitsW_of_sat B w u Uz _ hcap hs.2.1⟩, hs.2.2⟩)
    ((l.eval ρ).take K)
    (fun x hx => ⟨hvl.2 x (List.mem_of_mem_take hx), sl.2 x (List.mem_of_mem_take hx)⟩)
    (by rw [List.length_take]; exact min_le_min le_rfl sl.1)
  have hfitB : ∀ j x, ((l.eval ρ).take K)[j]? = some x →
      exprFitsW w enc f (.cons x (.cons
        ((((l.eval ρ).take K).drop (j + 1)).foldr
          (fun x' acc' => f.eval (.cons x' (.cons acc' ρ))) (z.eval ρ)) ρ)) := by
    intro j x hx
    have hxm : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hx
    have hdrop := foldr_idx_work
      (fun _ b => AbsVal.Sat B w u Uz b ∧ ValFitsW w enc u b)
      (fun y => ValFitsW w enc a y ∧ AbsVal.Sat B w a Ae y)
      (fun y b => f.eval (.cons y (.cons b ρ)))
      (fun y b => exprWork opW f (.cons y (.cons b ρ)))
      (min K L) wf (z.eval ρ)
      ⟨sz, valFitsW_of_sat B w u Uz _ hcap sz⟩
      (fun _ y b _ hy hb => by
        have hs := hstep y b hy.1 hy.2 hb.1
        exact ⟨⟨hs.2.1, valFitsW_of_sat B w u Uz _ hcap hs.2.1⟩, hs.2.2⟩)
      (((l.eval ρ).take K).drop (j + 1))
      (fun y hy => ⟨hvl.2 y (mem_take' (List.mem_of_mem_drop hy)),
        sl.2 y (mem_take' (List.mem_of_mem_drop hy))⟩)
      (by
        rw [List.length_drop, List.length_take]
        have hlen1 : min K (l.eval ρ).length ≤ min K L := min_le_min le_rfl sl.1
        omega)
    exact (hstep x _ (hvl.2 x (mem_take' hxm)) (sl.2 x (mem_take' hxm)) hdrop.1.1).1
  refine ⟨⟨hK, fl, fz, hfitB⟩, hmain.1.1, ?_⟩
  simp only [exprWork]
  have hlen : ((l.eval ρ).take K).length ≤ min K L := by
    rw [List.length_take]; exact min_le_min le_rfl sl.1
  have hm := Nat.mul_le_mul_right wf hlen
  have h2 := hmain.2
  omega

/-- Constant-invariant `Comp.iter` structural synthesis rule. -/
theorem autoOK_iter_const {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    {Ue Ub : AbsVal B t} {we wb : Nat}
    (hn : Fits w n)
    (he : AutoExprOK w enc B W.f ε e Ue we)
    (hcap : AbsVal.Caps B w t Ue)
    (hb : AutoOK w enc B A Q W (.cons Ue ε) body Ub wb)
    (hle : AbsVal.Le B t Ub Ue) :
    AutoOK w enc B A Q W ε (.iter n e body) Ue (we + n * wb) :=
  autoOK_iter (fun _ => Ue) we wb hn he
    (fun _ _ => hb.weaken (AbsEnv.le_refl B _) hle le_rfl)
    (fun _ _ => hcap) (AbsVal.le_refl B t Ue) le_rfl

/-- Constant-invariant `Comp.foldM` structural synthesis rule. -/
theorem autoOK_foldM_const {Γ : List (Ty S)} {a u : Ty S} {ε : AbsEnv B Γ}
    {K : Nat} {l : Expr O Γ (.list a)} {z : Expr O Γ u} {f : Comp O I (a :: u :: Γ) u}
    {L : Nat} {Ae : AbsVal B a} {Uz Uf : AbsVal B u} {wl wz wf : Nat}
    (hK : Fits w K)
    (hl : AutoExprOK w enc B W.f ε l (L, Ae) wl)
    (hz : AutoExprOK w enc B W.f ε z Uz wz)
    (hcap : AbsVal.Caps B w u Uz)
    (hf : AutoOK w enc B A Q W (.cons Ae (.cons Uz ε)) f Uf wf)
    (hle : AbsVal.Le B u Uf Uz) :
    AutoOK w enc B A Q W ε (.foldM K l z f) Uz (wl + wz + K * wf) :=
  autoOK_foldM L Ae (fun _ => Uz) wl wz wf hK hl hz
    (fun _ _ => hf.weaken (AbsEnv.le_refl B _) hle le_rfl)
    (fun _ _ => hcap) (fun _ _ => AbsVal.le_refl B u Uz) le_rfl

end StructuralSteps

end Computational.Proofs.WordRAM.Compile.Auto.Analyzer

