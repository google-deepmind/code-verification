/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SrcOK, LExprOK appear in exported theorems
public import Computational.Proofs.WordRAM.Session.PureAuxExprTransfer  -- proof-setup: allow-public-import srcFitsW and macroWork appear in exported theorems

/-!
# Source-invariant `SrcOK` combinators for the challSimDF handlers (C8B)

**Not trusted.** C7B's `Fig8LiftReSOK.SrcOK` derives `SessOK` of a lifted compiled program
`liftReC (compilePureAuxComp M c)` from obligations on the *target* environments
`Env (mapCtx M.fSort auxT Γ)`. This file repackages its constructors so that all obligations are
on *source* environments `Env Γ`:

* `SrcInv f toDen R ρ`: `ρ = mapEnvAux f toDen aux ρs` for some `aux`, `ρs` with `R aux ρs`.
* `SrcPost f toDen R S ρ y`: additionally `y = toVal f toDen t v` with `S aux ρs v`, for the same
  witness `aux`, `ρs`.
* `LeafKit`: operator-macro facts (`hOpE` evaluation, `hOp` fit under `OpOK`), as consumed by
  `ChallSimDFSrcOK.lExprOK_of_src` (here only on admissible `aux`, `AuxOK`).
* `SrcLeaf`: the source-level leaf obligation on an expression `e`. It requires tabled-op freedom
  of the compiled lift, and `srcFitsW` plus source work `≤ B` on every `R`-environment.
* `SrcOK.{ret,bind,caseOpt,ite,query,conseq}_src`: the `SrcOK` rules in `SrcInv`/`SrcPost` form.
  `query_src` consumes a call-site certificate in the `SrcOK.query_of_call` shape, such as
  `ChallSimDFQueryCerts.queryCert_*`. Its `hpost` requires every admitted answer to be a `toVal`
  image.

The rules carry the invariant `R` in the post, at the same witness. Because of that, `bind`
needs no injectivity of `mapEnvAux`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK

open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SrcOK LExprOK LiftQFree)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr
  compilePureAuxExpr_eval)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy toVal mapEnvAux auxVar get_auxVar
  callMacroAux)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.PureAuxExprTransfer (srcFitsW macroWork
  exprFitsW_compilePureAuxExpr exprWork_compilePureAuxExpr)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)

/-! ## 1. Source-invariant combinators for `SrcOK`

`SrcInv f toDen R ρ`: the target environment `ρ` is the image `mapEnvAux f toDen aux ρs` of a
source environment `ρs` with `R aux ρs`. `SrcPost f toDen R S ρ y`: additionally the target value
`y` is `toVal v` of a source value `v` with `S aux ρs v`, at the *same* witness. Derivations in
the shape `SrcOK … (SrcInv R) c (SrcPost R S) B` compose by purely source-level reasoning. -/

section SrcInvDefs

variable {S₁ S₂ : Sig}

/-- The target environment is the `mapEnvAux` image of a source environment satisfying `R`. -/
@[expose] def SrcInv (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) {Γ : List (Ty S₁)}
    (R : auxT.denote → Env Γ → Prop) (ρ : Env (mapCtx f auxT Γ)) : Prop :=
  ∃ aux ρs, ρ = mapEnvAux f toDen aux ρs ∧ R aux ρs

/-- `SrcInv` plus: the target value is `toVal v` of a source value `v` with `S aux ρs v`. -/
@[expose] def SrcPost (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) {Γ : List (Ty S₁)} {t : Ty S₁}
    (R : auxT.denote → Env Γ → Prop) (S : auxT.denote → Env Γ → t.denote → Prop)
    (ρ : Env (mapCtx f auxT Γ)) (y : (mapTy f t).denote) : Prop :=
  ∃ aux ρs v, ρ = mapEnvAux f toDen aux ρs ∧ R aux ρs ∧ y = toVal f toDen t v ∧ S aux ρs v

theorem env_eta {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ = .cons (envHd ρ) (envTl ρ) := by
  cases ρ; rfl

theorem envTl_mapEnvAux (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) (aux : auxT.denote)
    {a : Ty S₁} {Γ : List (Ty S₁)} (ρs : Env (a :: Γ)) :
    envTl (mapEnvAux f toDen aux ρs) = mapEnvAux f toDen aux (envTl ρs) := by
  cases ρs; rfl

/-- Extending a `SrcInv` environment by a `SrcPost` value. -/
theorem srcInv_cons (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) {Γ : List (Ty S₁)} {a : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → a.denote → Prop}
    (ρ' : Env (mapCtx f auxT (a :: Γ))) (h : SrcPost f toDen R S (envTl ρ') (envHd ρ')) :
    SrcInv f toDen (fun aux ρs' => R aux (envTl ρs') ∧ S aux (envTl ρs') (envHd ρs')) ρ' := by
  obtain ⟨aux, ρs, v, h1, hR, h2, hS⟩ := h
  refine ⟨aux, .cons v ρs, ?_, hR, hS⟩
  rw [env_eta ρ', h1, h2]; rfl

/-- Dropping the head of a `SrcPost` over an extended environment. -/
theorem srcPost_tl (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) {Γ : List (Ty S₁)} {a t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {R' : auxT.denote → Env (a :: Γ) → Prop}
    {S : auxT.denote → Env Γ → t.denote → Prop}
    (hR : ∀ aux ρs', R' aux ρs' → R aux (envTl ρs'))
    (ρ' : Env (mapCtx f auxT (a :: Γ))) (y : (mapTy f t).denote)
    (h : SrcPost f toDen R' (fun aux ρs' v => S aux (envTl ρs') v) ρ' y) :
    SrcPost f toDen R S (envTl ρ') y := by
  obtain ⟨aux, ρs', v, h1, hR', h2, hS⟩ := h
  exact ⟨aux, envTl ρs', v, by rw [h1, envTl_mapEnvAux], hR _ _ hR', h2, hS⟩

end SrcInvDefs

section SrcInvComb

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    I₁ (withAtomicSmp I) auxT}
  {toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote}

variable (w enc M toDen) in
/-- Op-level data for leaf discharge: on admissible auxiliary values (`AuxOK`) the operator
macros evaluate as `toVal ∘ O₁.eval`, and they fit `w` under the op-level side condition
`OpOK`. -/
structure LeafKit where
  AuxOK : auxT.denote → Prop
  OpOK : auxT.denote → (o : O₁.Op) → (O₁.dom o).denote → Prop
  hOpE : ∀ (aux : auxT.denote), AuxOK aux → ∀ o x,
    (M.opMacro o).eval (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil)) =
      toVal M.fSort toDen (O₁.cod o) (O₁.eval o x)
  hOp : ∀ aux o x, OpOK aux o x →
    exprFitsW w enc (M.opMacro o) (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil))

variable (K decT hw0 Wd) in
/-- Source-level leaf obligation: tabled-op freedom of the compiled lift, plus admissibility of
`aux`, source fit and source work `≤ B` on every `R`-environment. -/
@[expose] def SrcLeaf (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    (R : auxT.denote → Env Γ → Prop) (e : Expr O₁ Γ t) (B : ℕ) : Prop :=
  LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M e) ∧
    ∀ aux ρs, R aux ρs → L.AuxOK aux ∧ srcFitsW w (L.OpOK aux) e ρs ∧
      exprWork (macroWork M toDen aux (fun o x => Wd.f (.inl (.inl o)) x)) e ρs ≤ B

theorem lExprOK_srcLeaf (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {e : Expr O₁ Γ t} {B : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e B)
    (Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop)
    (hQ : ∀ aux ρs, R aux ρs →
      Q (mapEnvAux M.fSort toDen aux ρs) (toVal M.fSort toDen t (e.eval ρs))) :
    LExprOK K decT hw0 enc Wd (SrcInv M.fSort toDen R) (compilePureAuxExpr M e) Q B :=
  ⟨hL.1, fun _ hP _ => by
    obtain ⟨aux, ρs, rfl, hR⟩ := hP
    obtain ⟨hA, hfit, hwork⟩ := hL.2 aux ρs hR
    refine ⟨exprFitsW_compilePureAuxExpr M toDen aux (L.hOpE aux hA) w enc (L.OpOK aux)
      (L.hOp aux) e ρs hfit, ?_, ?_⟩
    · rw [exprWork_compilePureAuxExpr M toDen aux (L.hOpE aux hA)]
      exact hwork
    · rw [compilePureAuxExpr_eval M toDen aux (L.hOpE aux hA) e ρs]
      exact hQ aux ρs hR⟩

theorem SrcOK.ret_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → t.denote → Prop}
    {e : Expr O₁ Γ t} {B : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e B) (hS : ∀ aux ρs, R aux ρs → S aux ρs (e.eval ρs)) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.ret e) (SrcPost M.fSort toDen R S) B :=
  .ret (lExprOK_srcLeaf L hL _ fun aux ρs hR => ⟨aux, ρs, _, rfl, hR, rfl, hS aux ρs hR⟩)

theorem SrcOK.bind_src {Γ : List (Ty S₁)} {a b : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {Sa : auxT.denote → Env Γ → a.denote → Prop}
    {Sb : auxT.denote → Env Γ → b.denote → Prop}
    {c : Comp O₁ I₁ Γ a} {k : Comp O₁ I₁ (a :: Γ) b} {Bc Bk : ℕ}
    (hc : SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) c (SrcPost M.fSort toDen R Sa) Bc)
    (hk : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs' => R aux (envTl ρs') ∧ Sa aux (envTl ρs') (envHd ρs'))) k
      (SrcPost M.fSort toDen (fun aux ρs' => R aux (envTl ρs') ∧ Sa aux (envTl ρs') (envHd ρs'))
        (fun aux ρs' v => Sb aux (envTl ρs') v)) Bk) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.bind c k)
      (SrcPost M.fSort toDen R Sb) (Bc + Bk) :=
  .bind (SrcPost M.fSort toDen R Sa) hc
    (hk.conseq (fun ρ' h => srcInv_cons M.fSort toDen ρ' h.2)
      (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)

theorem SrcOK.conseq_src {Γ : List (Ty S₁)} {t : Ty S₁}
    {R R' : auxT.denote → Env Γ → Prop} {S S' : auxT.denote → Env Γ → t.denote → Prop}
    {c : Comp O₁ I₁ Γ t} {B B' : ℕ}
    (h : SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) c (SrcPost M.fSort toDen R S) B)
    (hR : ∀ aux ρs, R' aux ρs → R aux ρs) (hS : ∀ aux ρs v, R aux ρs → S aux ρs v → S' aux ρs v)
    (hB : B ≤ B') :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R') c (SrcPost M.fSort toDen R S') B' :=
  h.conseq (fun _ ⟨aux, ρs, h1, h2⟩ => ⟨aux, ρs, h1, hR _ _ h2⟩)
    (fun _ _ _ ⟨aux, ρs, v, h1, h2, h3, h4⟩ => ⟨aux, ρs, v, h1, h2, h3, hS _ _ _ h2 h4⟩) hB

theorem SrcOK.caseOpt_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {a t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → t.denote → Prop}
    {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t} {Be Bb : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e Be)
    (hn : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs => R aux ρs ∧ e.eval ρs = none)) n
      (SrcPost M.fSort toDen (fun aux ρs => R aux ρs ∧ e.eval ρs = none) S) Bb)
    (hs : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = some (envHd ρs'))) s
      (SrcPost M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = some (envHd ρs'))
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.caseOpt e n s)
      (SrcPost M.fSort toDen R S) (Be + Bb) := by
  refine .caseOpt (SrcPost M.fSort toDen R (fun aux ρs v => e.eval ρs = some v))
    (lExprOK_srcLeaf L hL _ fun aux ρs hR x hx => ?_) ?_
    (hs.conseq (fun ρ' h => srcInv_cons M.fSort toDen ρ' h.2)
      (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)
  · change Option.map _ _ = _ at hx
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨aux, ρs, v, rfl, hR, rfl, hv⟩
  · refine hn.conseq (fun ρ ⟨⟨aux, ρs, h1, hR⟩, he⟩ => ⟨aux, ρs, h1, hR, ?_⟩)
      (fun _ _ _ ⟨aux, ρs, v, h1, h2, h3, h4⟩ => ⟨aux, ρs, v, h1, h2.1, h3, h4⟩) le_rfl
    subst h1
    rw [compilePureAuxExpr_eval M toDen aux (L.hOpE aux (hL.2 aux ρs hR).1)] at he
    change Option.map _ _ = none at he
    exact Option.map_eq_none_iff.mp he

theorem SrcOK.ite_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → t.denote → Prop}
    {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t} {Bb Bbody : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R b Bb)
    (hc : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = true)) c
      (SrcPost M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = true) S) Bbody)
    (hd : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = false)) d
      (SrcPost M.fSort toDen (fun aux ρs => R aux ρs ∧ b.eval ρs = false) S) Bbody) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.ite b c d)
      (SrcPost M.fSort toDen R S) (Bb + Bbody) := by
  refine .ite (lExprOK_srcLeaf L hL _ fun _ _ _ => trivial) ?_ ?_
  · refine hc.conseq (fun ρ ⟨⟨aux, ρs, h1, hR⟩, he⟩ => ⟨aux, ρs, h1, hR, ?_⟩)
      (fun _ _ _ ⟨aux, ρs, v, h1, h2, h3, h4⟩ => ⟨aux, ρs, v, h1, h2.1, h3, h4⟩) le_rfl
    subst h1
    rw [compilePureAuxExpr_eval M toDen aux (L.hOpE aux (hL.2 aux ρs hR).1)] at he
    exact he
  · refine hd.conseq (fun ρ ⟨⟨aux, ρs, h1, hR⟩, he⟩ => ⟨aux, ρs, h1, hR, ?_⟩)
      (fun _ _ _ ⟨aux, ρs, v, h1, h2, h3, h4⟩ => ⟨aux, ρs, v, h1, h2.1, h3, h4⟩) le_rfl
    subst h1
    rw [compilePureAuxExpr_eval M toDen aux (L.hOpE aux (hL.2 aux ρs hR).1)] at he
    exact he

theorem SrcOK.query_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} (g : I₁.Tag)
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → (I₁.cod g).denote → Prop}
    {e : Expr O₁ Γ (I₁.dom g)} {Be Bq : ℕ}
    {QPre : (mapTy M.fSort (I₁.dom g)).denote → auxT.denote → Prop}
    {QPost : (mapTy M.fSort (I₁.dom g)).denote → auxT.denote →
      (mapTy M.fSort (I₁.cod g)).denote → Prop}
    (hL : SrcLeaf K decT hw0 Wd L R e Be)
    (hcall : SessOK w enc A Wd
      (fun ρ : Env (mapTy M.fSort (I₁.dom g) :: mapCtx M.fSort auxT Γ) =>
        QPre (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ)))
      (liftReC C K Dh encPt encT decT lam I hw0 (callMacroAux M.fSort auxT Γ (M.queryMacro g)))
      (fun ρ y => QPost (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ)) y) Bq)
    (hpre : ∀ aux ρs, R aux ρs → QPre (toVal M.fSort toDen _ (e.eval ρs)) aux)
    (hpost : ∀ aux ρs y, R aux ρs → QPost (toVal M.fSort toDen _ (e.eval ρs)) aux y →
      ∃ v, y = toVal M.fSort toDen _ v ∧ S aux ρs v) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.query g e)
      (SrcPost M.fSort toDen R S) (Be + Bq) := by
  refine Fig8LiftReSOK.SrcOK.query_of_call g
    (SrcPost M.fSort toDen R (fun aux ρs v => v = e.eval ρs))
    (lExprOK_srcLeaf L hL _ fun aux ρs hR => ⟨aux, ρs, _, rfl, hR, rfl, rfl⟩) hcall ?_ ?_
  · rintro _ _ - ⟨aux, ρs, v, rfl, hR, rfl, rfl⟩
    rw [get_auxVar]
    exact hpre aux ρs hR
  · rintro _ _ y - ⟨aux, ρs, v, rfl, hR, rfl, rfl⟩ hq
    rw [get_auxVar] at hq
    obtain ⟨v', rfl, hS⟩ := hpost aux ρs y hR hq
    exact ⟨aux, ρs, v', rfl, hR, rfl, hS⟩

/-- `caseSum` on a `SrcLeaf` scrutinee, in `SrcInv`/`SrcPost` form. -/
theorem SrcOK.caseSum_src (L : LeafKit w enc M toDen) {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {R : auxT.denote → Env Γ → Prop} {S : auxT.denote → Env Γ → t.denote → Prop}
    {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    {Be Bb : ℕ}
    (hL : SrcLeaf K decT hw0 Wd L R e Be)
    (hl : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inl (envHd ρs'))) l
      (SrcPost M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inl (envHd ρs'))
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb)
    (hr : SrcOK K decT hw0 enc A Wd M
      (SrcInv M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inr (envHd ρs'))) r
      (SrcPost M.fSort toDen
        (fun aux ρs' => R aux (envTl ρs') ∧ e.eval (envTl ρs') = .inr (envHd ρs'))
        (fun aux ρs' v => S aux (envTl ρs') v)) Bb) :
    SrcOK K decT hw0 enc A Wd M (SrcInv M.fSort toDen R) (.caseSum e l r)
      (SrcPost M.fSort toDen R S) (Be + Bb) := by
  refine .caseSum (SrcPost M.fSort toDen R (fun _ ρs v => e.eval ρs = .inl v))
    (SrcPost M.fSort toDen R (fun _ ρs v => e.eval ρs = .inr v))
    (lExprOK_srcLeaf L hL _ fun aux ρs hR => ⟨fun x hx => ?_, fun y hy => ?_⟩)
    (hl.conseq (fun ρ' h => srcInv_cons M.fSort toDen ρ' h.2)
      (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)
    (hr.conseq (fun ρ' h => srcInv_cons M.fSort toDen ρ' h.2)
      (fun ρ' y _ h => srcPost_tl M.fSort toDen (fun _ _ h => h.1) ρ' y h) le_rfl)
  · change Sum.map _ _ _ = _ at hx
    cases hv : e.eval ρs with
    | inl v => rw [hv] at hx; cases hx; exact ⟨aux, ρs, v, rfl, hR, rfl, hv⟩
    | inr v => rw [hv] at hx; cases hx
  · change Sum.map _ _ _ = _ at hy
    cases hv : e.eval ρs with
    | inl v => rw [hv] at hy; cases hy
    | inr v => rw [hv] at hy; cases hy; exact ⟨aux, ρs, v, rfl, hR, rfl, hv⟩

end SrcInvComb

end Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK
