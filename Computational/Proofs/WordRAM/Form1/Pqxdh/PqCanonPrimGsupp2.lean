/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Guarded supports of canonical `AuthPTag` queries and of re-sampled canonical two-stage reductions

Untrusted, proof-side only.

Builds on `CanonGsuppTransfer` / `CanonSigDdhGsupp` (generic `CompSim`, `reSampC` and
`mapQueryComp` gsupp transfer) and adds only what those lack:

* `canonAuthPTagQuery_gsupp`: the **core per-query gsupp leaf** for `canonAuthPTagQuery W inj`,
  generic in the interface `I` and the injection `inj`. On every in-range tag the canonical query
  is `inj (canonAuthPTag W t) e'` (possibly followed by a value-preserving re-widening of the
  answer), with `e'.eval = e.eval`; so the canonical guarded support at guard `Ac` lies in the raw
  one at guard `Aa` as soon as the guards are related tag-by-tag (`CanonGuardOK`). The answer-side
  guards `Ac` (canonical) and `Aa` (raw) are kept separate.
* `canonAuthPTagQuery_gsupp_prim`: its instance at `pqAuthPrimIface` (`inj = Comp.query`).
* `gsupp_canonPrimReSamp_subset`: the composite `reSampC f ∘ canonAuthPrimC W` on one `Comp`.
* `gsupp_reSampR2_mapQueryRed2_*`: the six phases of `reSampR2 f (mapQueryRed2 fQ R)`.
* `ReachOK2QY.of_gsupp_subset`: generic `ReachOK2QY` transfer along phase-wise gsupp inclusion
  between two two-stage reductions with the same state / pause types.
* `reachOK2QY_reSampR2_mapQueryRed2` / `reachOK2QY_canonPrimR2`: base Reach-closure ⇒ canonical
  Reach-closure for `reSampR2 f (canonAuthPrimR2 W R)` (e.g. `canonAuShcrR2`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface pqAtomicSig pqAtomicOps PTag GameCodec
  TwoStageCostedReduction)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag pqAuthPrimIface msgKeysT)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (ReachOK2QY)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp mapQueryRed2
  canonAuthPTagQuery canonAuthPTag canonAuthPrimC canonAuthPrimR2 CanonWidths AuthPTagInRange
  PBT widenPBE widenPBE_eval widenSigDom widenSpqrRecvDom widenDmkDom widenAeadDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (mem_gsupp_bind_iff gsupp_pure
  gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (GsuppLeaf
  gsupp_mapQueryComp_subset_in)
open OracleComp OracleSpec

/-! ## 1. Evaluation of the domain wideners (local copies of `CanonComp`'s private lemmas) -/

private theorem widenSigDom_eval' {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) (ρ : Env Γ) :
    (widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold widenSigDom
  split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hm]

private theorem widenSpqrRecvDom_eval' {c M : ℕ+} (hc : c.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ) :
    (widenSpqrRecvDom c M e).eval ρ = e.eval ρ := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval hc]

private theorem widenDmkDom_eval' {s M : ℕ+} (hs : s.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) (ρ : Env Γ) :
    (widenDmkDom s M e).eval ρ = e.eval ρ := by
  unfold widenDmkDom
  split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get]
    rcases e.eval ρ with ⟨k, _ | bs⟩
    · rfl
    · simp only [Expr.eval, Env.get, widenPBE_eval hs]

private theorem widenAeadDom_eval' {a b A B : ℕ+} (ha : a.val ≤ A.val) (hb : b.val ≤ B.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) (ρ : Env Γ) :
    (widenAeadDom a b A B e).eval ρ = e.eval ρ := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [Expr.eval, Env.get, widenPBE_eval ha, widenPBE_eval hb]

/-! ## 2. Guarded support of `bind c (ret E)` -/

section BindRet

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem mem_gsupp_wireEval_bind_ret (A : AnsPred I) {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (c : Comp O I Γ t₁) (E : Expr O (t₁ :: Γ) t₂) (ρ : Env Γ) (y : t₂.denote) :
    y ∈ gsupp I A (wireEval (.bind c (.ret E)) ρ) ↔
      ∃ v ∈ gsupp I A (wireEval c ρ), y = E.eval (.cons v ρ) := by
  simp only [wireEval]
  rw [mem_gsupp_bind_iff]
  simp only [gsupp_pure, Set.mem_singleton_iff]

end BindRet

/-! ## 3. The core per-query leaf for `canonAuthPTagQuery` -/

/-- Tag-by-tag relation between a canonical-side answer guard `Pc` and a raw-side answer guard
`Pa` (both phrased on `AuthPTag`): on each tag `t`, a `Pc`-answer at the canonical tag
`canonAuthPTag W t` (same argument and answer values: widening is the identity on values) is a
`Pa`-answer at `t`. -/
@[expose] def CanonGuardOK (W : CanonWidths)
    (Pc Pa : ∀ t : AuthPTag, t.dom.denote → t.cod.denote → Prop) : AuthPTag → Prop
  | .inl (.sigSign m) => ∀ x y, Pc (.inl (.sigSign W.sig)) x y → Pa (.inl (.sigSign m)) x y
  | .inl (.sigVerify m) => ∀ x y, Pc (.inl (.sigVerify W.sig)) x y → Pa (.inl (.sigVerify m)) x y
  | .inl (.hkdfDerive96 m) => ∀ x y,
      Pc (.inl (.hkdfDerive96 W.hkdf)) x y → Pa (.inl (.hkdfDerive96 m)) x y
  | .inr (.spqrInitSend p c) => ∀ x y,
      Pc (.inr (.spqrInitSend W.spqrP W.spqrC)) x y → Pa (.inr (.spqrInitSend p c)) x y
  | .inr (.spqrInitRecv p c) => ∀ x y,
      Pc (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)) x y → Pa (.inr (.spqrInitRecv p c)) x y
  | .inr (.deriveMsgKeys s) => ∀ x y,
      Pc (.inr (.deriveMsgKeys W.dmk)) x y → Pa (.inr (.deriveMsgKeys s)) x y
  | .inr (.aeadEnc a m c) => ∀ x y,
      Pc (.inr (.aeadEnc W.encA W.encM W.encC)) x y → Pa (.inr (.aeadEnc a m c)) x y
  | .inr (.aeadDec a c m) => ∀ x y,
      Pc (.inr (.aeadDec W.decA W.decC W.decM)) x y → Pa (.inr (.aeadDec a c m)) x y
  | t => ∀ x y, Pc t x y → Pa t x y

/-- **Core per-query gsupp leaf**, generic in `I` and `inj`. Hypotheses: the guarded support of
`inj t e` at the canonical guard `Ac` is contained in `{y | Pc t (e.eval ρ) y}` (`hC`), and every
`Pa`-answer is guard-reachable for `inj t e` at the raw guard `Aa` (`hA`). Then, on in-range tags
with `CanonGuardOK`, the canonical query's guarded support at `Ac` lies in the raw query's at
`Aa`. -/
theorem canonAuthPTagQuery_gsupp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths)
    (inj : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag),
      Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (Ac Aa : AnsPred I) (Pc Pa : ∀ t : AuthPTag, t.dom.denote → t.cod.denote → Prop)
    (hC : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom)
      (ρ : Env Γ), gsupp I Ac (wireEval (inj t e) ρ) ⊆ {y | Pc t (e.eval ρ) y})
    (hA : ∀ {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom)
      (ρ : Env Γ) (y : t.cod.denote), Pa t (e.eval ρ) y → y ∈ gsupp I Aa (wireEval (inj t e) ρ))
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (hP : CanonGuardOK W Pc Pa t) (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    gsupp I Ac (wireEval (canonAuthPTagQuery W (fun t' e' => inj t' e') t e) ρ) ⊆
      gsupp I Aa (wireEval (inj t e) ρ) := by
  intro y hy
  rcases t with t | t
  · cases t with
    | sigSign m =>
        simp only [canonAuthPTagQuery] at hy
        have h1 := hC _ _ ρ hy
        simp only [Set.mem_ofPred_eq, widenSigDom_eval' ht] at h1
        exact hA _ e ρ y (hP _ _ h1)
    | sigVerify m =>
        simp only [canonAuthPTagQuery] at hy
        have h1 := hC _ _ ρ hy
        simp only [Set.mem_ofPred_eq, widenSigDom_eval' ht] at h1
        exact hA _ e ρ y (hP _ _ h1)
    | hkdfDerive96 m =>
        simp only [canonAuthPTagQuery] at hy
        have h1 := hC _ _ ρ hy
        simp only [Set.mem_ofPred_eq, widenPBE_eval ht] at h1
        exact hA _ e ρ y (hP _ _ h1)
    | x25519 => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | x25519Base => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | isCanonical => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | pow8 => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | sigPkGen => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | kemKeyGen => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | kemEncaps => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | kemDecaps => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
  · cases t with
    | rootCreateChain => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | chainKdfSeed => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | chainKdfNext => exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
    | spqrInitSend p c =>
        simp only [canonAuthPTagQuery] at hy
        split_ifs at hy with h
        · obtain ⟨rfl, rfl⟩ := h
          exact hA _ e ρ y (hP _ _ (hC _ e ρ hy))
        · obtain ⟨v, hv, rfl⟩ := (mem_gsupp_wireEval_bind_ret _ _ _ _ _).1 hy
          have h1 := hC (.inr (.spqrInitSend W.spqrP W.spqrC)) e ρ hv
          refine hA _ e ρ _ (hP _ _ ?_)
          rcases v with _ | ⟨st, s?, msg⟩
          · exact h1
          · simpa only [Set.mem_ofPred_eq, Expr.eval, Env.get, widenPBE_eval ht.1, widenPBE_eval ht.2] using h1
    | spqrInitRecv p c =>
        simp only [canonAuthPTagQuery] at hy
        split_ifs at hy with hp
        · subst hp
          have h1 := hC _ _ ρ hy
          simp only [Set.mem_ofPred_eq, widenSpqrRecvDom_eval' ht.2] at h1
          exact hA _ e ρ y (hP _ _ h1)
        · obtain ⟨v, hv, rfl⟩ := (mem_gsupp_wireEval_bind_ret _ _ _ _ _).1 hy
          have h1 := hC _ _ ρ hv
          simp only [Set.mem_ofPred_eq, widenSpqrRecvDom_eval' ht.2] at h1
          refine hA _ e ρ _ (hP _ _ ?_)
          rcases v with _ | ⟨st, s?⟩
          · exact h1
          · simpa only [Expr.eval, Env.get, widenPBE_eval ht.1] using h1
    | deriveMsgKeys s =>
        simp only [canonAuthPTagQuery] at hy
        have h1 := hC _ _ ρ hy
        simp only [Set.mem_ofPred_eq, widenDmkDom_eval' ht] at h1
        exact hA _ e ρ y (hP _ _ h1)
    | aeadEnc a m c =>
        simp only [canonAuthPTagQuery] at hy
        split_ifs at hy with hc
        · subst hc
          have h1 := hC _ _ ρ hy
          simp only [Set.mem_ofPred_eq, widenAeadDom_eval' ht.1 ht.2.1] at h1
          exact hA _ e ρ y (hP _ _ h1)
        · obtain ⟨v, hv, rfl⟩ := (mem_gsupp_wireEval_bind_ret _ _ _ _ _).1 hy
          have h1 := hC _ _ ρ hv
          simp only [Set.mem_ofPred_eq, widenAeadDom_eval' ht.1 ht.2.1] at h1
          refine hA _ e ρ _ (hP _ _ ?_)
          simpa only [Expr.eval, Env.get, widenPBE_eval ht.2.2] using h1
    | aeadDec a c m =>
        simp only [canonAuthPTagQuery] at hy
        split_ifs at hy with hm
        · subst hm
          have h1 := hC _ _ ρ hy
          simp only [Set.mem_ofPred_eq, widenAeadDom_eval' ht.1 ht.2.1] at h1
          exact hA _ e ρ y (hP _ _ h1)
        · obtain ⟨v, hv, rfl⟩ := (mem_gsupp_wireEval_bind_ret _ _ _ _ _).1 hy
          have h1 := hC _ _ ρ hv
          simp only [Set.mem_ofPred_eq, widenAeadDom_eval' ht.1 ht.2.1] at h1
          refine hA _ e ρ _ (hP _ _ ?_)
          rcases v with _ | pt
          · exact h1
          · simpa only [Expr.eval, Env.get, widenPBE_eval ht.2.2] using h1

/-- **Prim instance** of the core leaf: on `pqAuthPrimIface` (`inj = Comp.query`), `Pc = Ac` and
`Pa = Aa`, in the `GsuppLeaf` shape consumed by `gsupp_mapQueryComp_subset_in`. -/
theorem canonAuthPTagQuery_gsupp_prim (W : CanonWidths) (Ac Aa : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (hP : CanonGuardOK W Ac Aa t) (e : Expr pqAtomicOps Γ t.dom) :
    GsuppLeaf Aa Ac (.query (I := pqAuthPrimIface) t e)
      (canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') t e) :=
  fun ρ => canonAuthPTagQuery_gsupp W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
    Ac Aa Ac Aa
    (fun t' _e' _ρ' => Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset Ac t' _)
    (fun t' _e' _ρ' y hy => Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query Aa t' _ y hy)
    t ht hP e ρ

/-! ## 4. The composite on one `Comp` -/

/-- **Composite on one `Comp` (`pqAuthPrimIface`).** For a sampler re-implementation `f` with
smaller supports, the re-sampled canonical normalization of `c` at guard `Ac` lands in `c` at
guard `Aa`, provided all query tags of `c` are in range and satisfy `CanonGuardOK`. -/
theorem gsupp_canonPrimReSamp_subset (f : SampFn pqAuthPrimIface)
    (hf : ∀ s x, support (f s x) ⊆ support (pqAuthPrimIface.smp.samp s x))
    (W : CanonWidths) (Ac Aa : AnsPred pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hU : QueriesIn (fun g => AuthPTagInRange W g ∧ CanonGuardOK W Ac Aa g) c) (ρ : Env Γ) :
    gsupp (reSampI pqAuthPrimIface f) Ac (wireEval (reSampC f (canonAuthPrimC W c)) ρ) ⊆
      gsupp pqAuthPrimIface Aa (wireEval c ρ) :=
  (gsupp_reSampC_subset f hf Ac _ ρ).trans
    (gsupp_mapQueryComp_subset_in
      (fun g e => canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g => AuthPTagInRange W g ∧ CanonGuardOK W Ac Aa g) Aa Ac
      (fun g hg e => canonAuthPTagQuery_gsupp_prim W Ac Aa g hg.1 hg.2 e) c hU ρ)

/-! ## 5. Generic `ReachOK2QY` transfer along phase-wise gsupp inclusion -/

section Reach

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {I' : Iface S T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
  {rIn aIn aOut ch rIn2 out : Ty S}

/-- **Generic Reach transfer.** Let `R'` be `R` with its six phases replaced by computations over
another interface `I'` (same state / pause types). If every replaced phase has guarded supports at
`A'` inside those of the original at `A`, then `ReachOK2QY` transfers from `R` at `A` to `R'` at
`A'`, with the same invariants. -/
theorem ReachOK2QY.of_gsupp_subset
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (init' : Comp O I' [rIn] (.prod aIn R.σ))
    (handlePre' : Comp O I' [R.σ, Cd.Q] (.sum (.prod Cd.R R.σ) (.prod ch (.prod R.π R.σ))))
    (chDone' : Comp O I' [R.σ, aOut] ch)
    (resume' : Comp O I' [R.σ, R.π, rIn2] (.prod Cd.R R.σ))
    (handlePost' : Comp O I' [R.σ, Cd.Q] (.prod Cd.R R.σ))
    (finish' : Comp O I' [R.σ, aOut, rIn2] out)
    (A : AnsPred I) (A' : AnsPred I') {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    {Reach1 Reach2 : ℕ → R.σ.denote → Prop} {ReachP : R.π.denote → R.σ.denote → Prop}
    {q₁ q₂ : ℕ} {x : rIn.denote}
    (h : ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x)
    (hInit : ∀ ρ, gsupp I' A' (wireEval init' ρ) ⊆ gsupp I A (wireEval R.init ρ))
    (hPre : ∀ ρ, gsupp I' A' (wireEval handlePre' ρ) ⊆ gsupp I A (wireEval R.handlePre ρ))
    (hRes : ∀ ρ, gsupp I' A' (wireEval resume' ρ) ⊆ gsupp I A (wireEval R.resume ρ))
    (hPost : ∀ ρ, gsupp I' A' (wireEval handlePost' ρ) ⊆ gsupp I A (wireEval R.handlePost ρ)) :
    ReachOK2QY (⟨R.σ, R.π, init', handlePre', chDone', resume', handlePost', finish'⟩ :
        TwoStageCostedReduction O I' G Cd rIn aIn aOut ch rIn2 out)
      A' Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x where
  rInit v hv := h.rInit v (hInit _ hv)
  rPre n s hn hs t ht v hv := h.rPre n s hn hs t ht v (hPre _ hv)
  rCD := h.rCD
  rRes pv s hs y hy v hv := h.rRes pv s hs y hy v (hRes _ hv)
  rPost n s hn hs t ht v hv := h.rPost n s hn hs t ht v (hPost _ hv)

end Reach

/-! ## 6. Base Reach-closure ⇒ canonical Reach-closure -/

section Canon

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}

/-- **Generic `reSampR2 f (mapQueryRed2 fQ R)` Reach transfer**, for any interface `I`, sampler
re-implementation `f` with smaller supports, and query rewriting `fQ` whose per-query gsupp leaf
holds on a tag set `U` containing every query tag of the four Reach-relevant phases. -/
theorem reachOK2QY_reSampR2_mapQueryRed2 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (f : SampFn I)
    (hf : ∀ s x, support (f s x) ⊆ support (I.smp.samp s x))
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (U : I.Tag → Prop) (A A' : AnsPred I)
    (hq : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), U g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
      GsuppLeaf A A' (.query g e) (fQ g e))
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (hUi : QueriesIn U R.init) (hUp : QueriesIn U R.handlePre) (hUr : QueriesIn U R.resume)
    (hUq : QueriesIn U R.handlePost)
    {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    {Reach1 Reach2 : ℕ → R.σ.denote → Prop} {ReachP : R.π.denote → R.σ.denote → Prop}
    {q₁ q₂ : ℕ} {x : rIn.denote}
    (h : ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x) :
    ReachOK2QY (reSampR2 f (mapQueryRed2 @fQ R)) A' Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x :=
  ReachOK2QY.of_gsupp_subset R (reSampC f (mapQueryComp @fQ R.init))
    (reSampC f (mapQueryComp @fQ R.handlePre)) (reSampC f (mapQueryComp @fQ R.chDone))
    (reSampC f (mapQueryComp @fQ R.resume)) (reSampC f (mapQueryComp @fQ R.handlePost))
    (reSampC f (mapQueryComp @fQ R.finish)) A A' h
    (fun ρ => (gsupp_reSampC_subset f hf A' _ ρ).trans
      (gsupp_mapQueryComp_subset_in @fQ U A A' @hq _ hUi ρ))
    (fun ρ => (gsupp_reSampC_subset f hf A' _ ρ).trans
      (gsupp_mapQueryComp_subset_in @fQ U A A' @hq _ hUp ρ))
    (fun ρ => (gsupp_reSampC_subset f hf A' _ ρ).trans
      (gsupp_mapQueryComp_subset_in @fQ U A A' @hq _ hUr ρ))
    (fun ρ => (gsupp_reSampC_subset f hf A' _ ρ).trans
      (gsupp_mapQueryComp_subset_in @fQ U A A' @hq _ hUq ρ))

/-- **Canonical prim Reach transfer** (`canonAuShcrR2 = reSampR2 f (canonAuthPrimR2 W R)`): base
`ReachOK2QY` at the raw guard `Aa` gives canonical `ReachOK2QY` at the canonical guard `Ac`, when
the query tags of `init` / `handlePre` / `resume` / `handlePost` are in range and `CanonGuardOK`. -/
theorem reachOK2QY_canonPrimR2 (f : SampFn pqAuthPrimIface)
    (hf : ∀ s x, support (f s x) ⊆ support (pqAuthPrimIface.smp.samp s x))
    (W : CanonWidths) (Ac Aa : AnsPred pqAuthPrimIface)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hUi : QueriesIn (fun g => AuthPTagInRange W g ∧ CanonGuardOK W Ac Aa g) R.init)
    (hUp : QueriesIn (fun g => AuthPTagInRange W g ∧ CanonGuardOK W Ac Aa g) R.handlePre)
    (hUr : QueriesIn (fun g => AuthPTagInRange W g ∧ CanonGuardOK W Ac Aa g) R.resume)
    (hUq : QueriesIn (fun g => AuthPTagInRange W g ∧ CanonGuardOK W Ac Aa g) R.handlePost)
    {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    {Reach1 Reach2 : ℕ → R.σ.denote → Prop} {ReachP : R.π.denote → R.σ.denote → Prop}
    {q₁ q₂ : ℕ} {x : rIn.denote}
    (h : ReachOK2QY R Aa Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x) :
    ReachOK2QY (reSampR2 f (canonAuthPrimR2 W R)) Ac Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x :=
  reachOK2QY_reSampR2_mapQueryRed2 f hf
    (fun g e => canonAuthPTagQuery W (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g => AuthPTagInRange W g ∧ CanonGuardOK W Ac Aa g) Aa Ac
    (fun g hg e => canonAuthPTagQuery_gsupp_prim W Ac Aa g hg.1 hg.2 e) R hUi hUp hUr hUq h

end Canon


end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2
