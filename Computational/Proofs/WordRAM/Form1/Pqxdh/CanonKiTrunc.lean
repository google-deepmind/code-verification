/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AdvTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import

/-!
# Scoped declared-width answer truncation for `KeyInd` sig/gdh (`CanonKiTrunc`)

Untrusted, proofs only. A `KeyInd`-only variant of `canonAuthSigDdhC` that additionally truncates
(`CanonTruncE.truncE`) the answers of handshake `PTag`s (`.inl (.inl _)`) and `sign`
(`.inr (.inl _)`) to their declared widths. `FirstMsgPTag` and `ddh` are untouched.

1. `EqOnInv`: stateful-simulation equality from invariant states, with `bind`/loop congruences.
2. `reSampR_canonKiTruncR_runEqD`: `RunEqD` on support under any class inside `DeclGood`
   (answers of truncated tags are declared-width on a preserved invariant).
3. Cost: `cost_canonKiTruncQuery_ki` (`K_ki = 58 ≤ 120`), `canonKiTruncC_cost_le`,
   `canonKiTruncC_costAtS_le`.
4. Structure: `canonKiTruncC_queriesIn`/`canonKiTruncR_queriesIn`, `canonKiTruncC_queries`,
   `canonKiTruncC_pqMFOpB`/`_opBlobB`, `redOpsB_canonKiTruncR`, `dslCompSize_canonKiTruncC`
   (`≤ 20 ×`), `dslRedSize_canonKiTruncR`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc

open OracleComp OracleSpec
open _root_.ReductionDsl (Ty Env Expr Comp Iface GameCodec CostedReduction handlerImpl pqAtomicSig
  pqAtomicOps pqSigAndDdhIface)
open _root_.SignalPqxdh (PrimBaseSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths tightWidths AuthPTagInRange
  AuthSigDdhTagInRange CanonAuthSigDdhTag canonAuthSigDdhQuery canonAuthSigDdhC canonAuthSigDdhC_eval
  mapQueryComp mapQueryRed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE DeclLe truncE_eval_of_declLe)

/-! ## 1. Equality of stateful simulations on an invariant -/

section EqOnInv

variable {ι : Type} {T : OracleSpec ι} {σ : Type}
  (impl : QueryImpl T (StateT σ ProbComp)) (Inv : σ → Prop)

/-- Every query preserves `Inv`. -/
@[expose] def InvPres : Prop :=
  ∀ (q : T.Domain) (s : σ), Inv s → ∀ p ∈ support ((impl q).run s), Inv p.2

/-- The two computations simulate identically from every `Inv` state. -/
@[expose] def EqOnInv {α : Type} (a b : OracleComp T α) : Prop :=
  ∀ s, Inv s → (simulateQ impl a).run s = (simulateQ impl b).run s

variable {impl Inv}

theorem inv_of_mem_support_run (hP : InvPres impl Inv) {α : Type} (oa : OracleComp T α) :
    ∀ (s : σ), Inv s → ∀ p ∈ support ((simulateQ impl oa).run s), Inv p.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact hs
  | query_bind t mx ih =>
    intro s hs p hp
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨q, hq, hp⟩ := hp
    exact ih q.1 q.2 (hP t s hs q hq) p hp

theorem EqOnInv.refl {α : Type} (a : OracleComp T α) : EqOnInv impl Inv a a := fun _ _ => rfl

theorem EqOnInv.of_eq {α : Type} {a b : OracleComp T α} (h : a = b) : EqOnInv impl Inv a b :=
  h ▸ EqOnInv.refl a

theorem EqOnInv.bind (hP : InvPres impl Inv) {α β : Type} {a a' : OracleComp T α}
    {f f' : α → OracleComp T β} (ha : EqOnInv impl Inv a a')
    (hf : ∀ x, EqOnInv impl Inv (f x) (f' x)) : EqOnInv impl Inv (a >>= f) (a' >>= f') := by
  intro s hs
  simp only [simulateQ_bind, StateT.run_bind]
  rw [ha s hs]
  exact bind_congr_of_forall_mem_support _ fun p hp =>
    hf p.1 p.2 (inv_of_mem_support_run hP a' s hs p hp)

theorem EqOnInv.iterM (hP : InvPres impl Inv) {α : Type} {f f' : α → OracleComp T α}
    (hf : ∀ a, EqOnInv impl Inv (f a) (f' a)) :
    ∀ (n : ℕ) (a : α), EqOnInv impl Inv (_root_.ReductionDsl.iterM f n a)
      (_root_.ReductionDsl.iterM f' n a)
  | 0, _ => EqOnInv.refl _
  | n + 1, a => EqOnInv.bind hP (hf a) fun b => EqOnInv.iterM hP hf n b

theorem EqOnInv.findML (hP : InvPres impl Inv) {α : Type} {p p' : α → OracleComp T Bool}
    (hp : ∀ a, EqOnInv impl Inv (p a) (p' a)) :
    ∀ (l : List α), EqOnInv impl Inv (_root_.ReductionDsl.findML p l)
      (_root_.ReductionDsl.findML p' l)
  | [] => EqOnInv.refl _
  | x :: xs => EqOnInv.bind hP (hp x) fun b => by
      cases b
      · exact EqOnInv.findML hP hp xs
      · exact EqOnInv.refl _

theorem EqOnInv.anyML (hP : InvPres impl Inv) {α : Type} {p p' : α → OracleComp T Bool}
    (hp : ∀ a, EqOnInv impl Inv (p a) (p' a)) :
    ∀ (l : List α), EqOnInv impl Inv (_root_.ReductionDsl.anyML p l)
      (_root_.ReductionDsl.anyML p' l)
  | [] => EqOnInv.refl _
  | x :: xs => EqOnInv.bind hP (hp x) fun b => by
      cases b
      · exact EqOnInv.anyML hP hp xs
      · exact EqOnInv.refl _

theorem EqOnInv.mapML (hP : InvPres impl Inv) {α β : Type} {f f' : α → OracleComp T β}
    (hf : ∀ a, EqOnInv impl Inv (f a) (f' a)) :
    ∀ (l : List α), EqOnInv impl Inv (_root_.ReductionDsl.mapML f l)
      (_root_.ReductionDsl.mapML f' l)
  | [] => EqOnInv.refl _
  | x :: xs => EqOnInv.bind hP (hf x) fun _ =>
      EqOnInv.bind hP (EqOnInv.mapML hP hf xs) fun _ => EqOnInv.refl _

theorem EqOnInv.consumeFirstML (hP : InvPres impl Inv) {α : Type}
    {p p' : α → OracleComp T Bool} (mark : α → α) (hp : ∀ a, EqOnInv impl Inv (p a) (p' a)) :
    ∀ (l : List α), EqOnInv impl Inv (_root_.ReductionDsl.consumeFirstML p mark l)
      (_root_.ReductionDsl.consumeFirstML p' mark l)
  | [] => EqOnInv.refl _
  | x :: xs => EqOnInv.bind hP (hp x) fun b => by
      cases b
      · exact EqOnInv.bind hP (EqOnInv.consumeFirstML hP mark hp xs) fun _ => EqOnInv.refl _
      · exact EqOnInv.refl _

theorem EqOnInv.foldML (hP : InvPres impl Inv) {α β : Type} {f f' : α → β → OracleComp T β}
    (hf : ∀ a b, EqOnInv impl Inv (f a b) (f' a b)) :
    ∀ (b : β) (l : List α), EqOnInv impl Inv (_root_.ReductionDsl.foldML f b l)
      (_root_.ReductionDsl.foldML f' b l)
  | _, [] => EqOnInv.refl _
  | b, x :: xs => EqOnInv.bind hP (hf x b) fun b' => EqOnInv.foldML hP hf b' xs

end EqOnInv

/-! ## 2. Generic `reSampC ∘ mapQueryComp` / `reSampR ∘ mapQueryRed` agreement on an invariant -/

section MapQuery

variable {ι : Type} {T : OracleSpec ι} {σ : Type}
  {impl : QueryImpl T (StateT σ ProbComp)} {Inv : σ → Prop}

theorem reSampC_mapQueryComp_eqOnInv {I : Iface pqAtomicSig T} (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Rng : I.Tag → Prop} (hP : InvPres impl Inv)
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
        EqOnInv impl Inv ((reSampC f (fQ g e)).eval ρ) ((reSampC f (Comp.query g e)).eval ρ)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn Rng c → ∀ (ρ : Env Γ),
        EqOnInv impl Inv ((reSampC f (mapQueryComp @fQ c)).eval ρ) ((reSampC f c).eval ρ)
  | _, _, .ret _, _, _ => EqOnInv.refl _
  | _, _, .sample _ _, _, _ => EqOnInv.refl _
  | _, _, .query g e, hR, ρ => hfQ g hR e ρ
  | _, _, .bind c k, h, ρ =>
      EqOnInv.bind hP (reSampC_mapQueryComp_eqOnInv f fQ hP hfQ c h.1 ρ) fun x =>
        reSampC_mapQueryComp_eqOnInv f fQ hP hfQ k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [mapQueryComp, reSampC, Comp.eval]
      split
      · exact reSampC_mapQueryComp_eqOnInv f fQ hP hfQ c h.1 ρ
      · exact reSampC_mapQueryComp_eqOnInv f fQ hP hfQ d h.2 ρ
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [mapQueryComp, reSampC, Comp.eval]
      split
      · exact reSampC_mapQueryComp_eqOnInv f fQ hP hfQ n h.1 ρ
      · exact reSampC_mapQueryComp_eqOnInv f fQ hP hfQ s h.2 _
  | _, _, .caseSum e l r, h, ρ => by
      simp only [mapQueryComp, reSampC, Comp.eval]
      split
      · exact reSampC_mapQueryComp_eqOnInv f fQ hP hfQ l h.1 _
      · exact reSampC_mapQueryComp_eqOnInv f fQ hP hfQ r h.2 _
  | _, _, .iter n e body, hb, ρ =>
      EqOnInv.iterM hP (fun a => reSampC_mapQueryComp_eqOnInv f fQ hP hfQ body hb (.cons a ρ)) n _
  | _, _, .findM K l p, hp, ρ =>
      EqOnInv.findML hP (fun x => reSampC_mapQueryComp_eqOnInv f fQ hP hfQ p hp (.cons x ρ)) _
  | _, _, .anyM K l p, hp, ρ =>
      EqOnInv.anyML hP (fun x => reSampC_mapQueryComp_eqOnInv f fQ hP hfQ p hp (.cons x ρ)) _
  | _, _, .mapM K l g, hg, ρ =>
      EqOnInv.mapML hP (fun x => reSampC_mapQueryComp_eqOnInv f fQ hP hfQ g hg (.cons x ρ)) _
  | _, _, .consumeFirstM K l p mk, hp, ρ =>
      EqOnInv.consumeFirstML hP _
        (fun x => reSampC_mapQueryComp_eqOnInv f fQ hP hfQ p hp (.cons x ρ)) _
  | _, _, .foldM K l z g, hg, ρ =>
      EqOnInv.foldML hP
        (fun x acc => reSampC_mapQueryComp_eqOnInv f fQ hP hfQ g hg (.cons x (.cons acc ρ))) _ _

/-- Handler simulations agree on `Inv` when the handler bodies do. -/
theorem simulateQ_handlerImpl_eqOnInv {I' : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {σt : Ty pqAtomicSig}
    (h h' : Comp pqAtomicOps I' [σt, Cd.Q] (.prod Cd.R σt)) (hP : InvPres impl Inv)
    (hh : ∀ ρ, EqOnInv impl Inv (h.eval ρ) (h'.eval ρ)) {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    ∀ (s0 : σt.denote), EqOnInv impl Inv ((simulateQ (handlerImpl (C := Cd) h) oa).run s0)
      ((simulateQ (handlerImpl (C := Cd) h') oa).run s0) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s0; exact EqOnInv.refl _
  | query_bind t mx ih =>
    intro s0
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      StateT.run_bind]
    refine EqOnInv.bind hP ?_ fun p => ih p.1 p.2
    rcases t with n | t
    · exact EqOnInv.refl _
    · simp only [handlerImpl]
      exact EqOnInv.bind hP (hh _) fun _ => EqOnInv.refl _

theorem reSampR_mapQueryRed_eqOnInv {I : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {Rng : I.Tag → Prop} (hP : InvPres impl Inv)
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ),
        EqOnInv impl Inv ((reSampC f (fQ g e)).eval ρ) ((reSampC f (Comp.query g e)).eval ρ))
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) (hR : RedQueriesIn Rng R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    EqOnInv impl Inv ((reSampR f (mapQueryRed @fQ R)).eval Adv x) ((reSampR f R).eval Adv x) := by
  unfold CostedReduction.eval CostedReduction.impl
  dsimp only [reSampR, mapQueryRed]
  refine EqOnInv.bind hP (reSampC_mapQueryComp_eqOnInv f fQ hP hfQ R.init hR.init _) fun p => ?_
  refine EqOnInv.bind hP
    (simulateQ_handlerImpl_eqOnInv _ _ hP
      (fun ρ => reSampC_mapQueryComp_eqOnInv f fQ hP hfQ R.handle hR.handle ρ) _ _) fun q => ?_
  exact reSampC_mapQueryComp_eqOnInv f fQ hP hfQ R.finish hR.finish _

end MapQuery

/-! ## 3. Post-composition with a support-identity map -/

section BindPure

variable {ι : Type} {T : OracleSpec ι} {σ : Type}
  {impl : QueryImpl T (StateT σ ProbComp)} {Inv : σ → Prop}

/-- Post-composing with `φ` is invisible when `φ` fixes every reachable answer. -/
theorem EqOnInv.bind_pure_self {α : Type} (oa : OracleComp T α) (φ : α → α)
    (h : ∀ s, Inv s → ∀ p ∈ support ((simulateQ impl oa).run s), φ p.1 = p.1) :
    EqOnInv impl Inv (oa >>= fun x => pure (φ x)) oa := by
  intro s hs
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  conv_rhs => rw [← bind_pure ((simulateQ impl oa).run s)]
  exact bind_congr_of_forall_mem_support _ fun p hp => by simp [h s hs p hp]

end BindPure

/-! ## 4. The scoped `KeyInd` sig/gdh truncating normalizer -/

section KiTrunc

/-- Tags whose answers the `KeyInd` normalizer truncates: handshake `PTag`s (`.inl (.inl _)`) and
`sign` (`.inr (.inl _)`). Never `FirstMsgPTag` (`.inl (.inr _)`); `ddh` (`Bool`) is untouched. -/
@[expose] def KiTruncTag : pqAuthSigAndDdhIface.Tag → Prop
  | .inl (.inl _) => True
  | .inl (.inr _) => False
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- Run `c`, then truncate its answer to the declared width. -/
@[expose] def truncQ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t :=
  .bind c (.ret (truncE t (.var .zero)))

/-- `canonAuthSigDdhQuery`, post-composed with `truncE` on `KiTruncTag` tags only. -/
@[expose] def canonKiTruncQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} :
    (g : pqAuthSigAndDdhIface.Tag) → Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
      Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g)
  | .inl (.inl t), e => truncQ (canonAuthSigDdhQuery W (.inl (.inl t)) e)
  | .inl (.inr t), e => canonAuthSigDdhQuery W (.inl (.inr t)) e
  | .inr (.inl m), e => truncQ (canonAuthSigDdhQuery W (.inr (.inl m)) e)
  | .inr (.inr u), e => canonAuthSigDdhQuery W (.inr (.inr u)) e

@[expose] def canonKiTruncC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t :=
  mapQueryComp (fun g e => canonKiTruncQuery W g e) c

@[expose] def canonKiTruncR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out :=
  mapQueryRed (fun g e => canonKiTruncQuery W g e) R

variable {σ : Type} {impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp)}
  {Inv : σ → Prop}

/-- From `Inv` states, every `KiTruncTag` answer is inside its declared widths. -/
@[expose] def AnsDeclOn (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp))
    (Inv : σ → Prop) : Prop :=
  ∀ (g : pqAuthSigAndDdhIface.Tag), KiTruncTag g → ∀ (x : (pqAuthSigAndDdhIface.dom g).denote)
    (s : σ), Inv s → ∀ p ∈ support ((impl (pqAuthSigAndDdhIface.enc g x)).run s),
      DeclLe (pqAuthSigAndDdhIface.cod g) (pqAuthSigAndDdhIface.dec g x p.1)

/-- Implementations answering `KiTruncTag` queries inside declared widths on a preserved
invariant. -/
@[expose] def DeclGood : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ impl s =>
  ∃ Inv, InvPres impl Inv ∧ AnsDeclOn impl Inv ∧ Inv s

theorem declLe_of_mem_support_query (f : SampFn pqAuthSigAndDdhIface) (hA : AnsDeclOn impl Inv)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag) (hg : KiTruncTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) (ρ : Env Γ) (s : σ) (hs : Inv s)
    (p) (hp : p ∈ support ((simulateQ impl ((reSampC f (Comp.query g e)).eval ρ)).run s)) :
    DeclLe (pqAuthSigAndDdhIface.cod g) p.1 := by
  change p ∈ support ((simulateQ impl (pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
    liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec)
      (pqAuthSigAndDdhIface.enc g (e.eval ρ))))).run s) at hp
  rw [simulateQ_map, StateT.run_map, support_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hsim : ∀ i : (PrimBaseSpec + sigAndDdhSpec).Domain,
      simulateQ impl (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i)) = impl i :=
    fun i => by rw [simulateQ_query]; simp
  exact hA g hg _ s hs q (hsim (pqAuthSigAndDdhIface.enc g (e.eval ρ)) ▸ hq)

theorem reSampC_canonKiTruncQuery_eqOnInv (W : CanonWidths) (f : SampFn pqAuthSigAndDdhIface)
    (hA : AnsDeclOn impl Inv) {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) :
    EqOnInv impl Inv ((reSampC f (canonKiTruncQuery W g e)).eval ρ)
      ((reSampC f (Comp.query g e)).eval ρ) := by
  have hc : (reSampC f (canonAuthSigDdhQuery W g e)).eval ρ =
      (reSampC f (Comp.query g e)).eval ρ :=
    CanonCompInst.reSampC_canonAuthSigDdhC_eval W f (Comp.query g e) hg ρ
  have hT : KiTruncTag g → EqOnInv impl Inv
      ((reSampC f (truncQ (canonAuthSigDdhQuery W g e))).eval ρ)
      ((reSampC f (Comp.query g e)).eval ρ) := fun hk => by
    change EqOnInv impl Inv ((reSampC f (canonAuthSigDdhQuery W g e)).eval ρ >>= fun x =>
      pure ((truncE _ (.var .zero)).eval (.cons x ρ))) _
    rw [hc]
    exact EqOnInv.bind_pure_self _ (fun x => (truncE _ (.var .zero)).eval (.cons x ρ))
      fun s hs p hp => truncE_eval_of_declLe _ _ _
        (declLe_of_mem_support_query f hA g hk e ρ s hs p hp)
  rcases g with (t | t) | (m | u)
  · exact hT trivial
  · exact EqOnInv.of_eq hc
  · exact hT trivial
  · exact EqOnInv.of_eq hc

/-- **Eval agreement on support** for the truncating normalizer. -/
theorem reSampR_canonKiTruncR_eqOnInv {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (f : SampFn pqAuthSigAndDdhIface) (hP : InvPres impl Inv) (hA : AnsDeclOn impl Inv)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    EqOnInv impl Inv ((reSampR f (canonKiTruncR W R)).eval Adv x) ((reSampR f R).eval Adv x) :=
  reSampR_mapQueryRed_eqOnInv f (fun g e => canonKiTruncQuery W g e) hP
    (fun g hg e ρ => reSampC_canonKiTruncQuery_eqOnInv W f hA g hg e ρ) R hR Adv x

/-- **`RunEqD` on support** for the truncating normalizer, under any class inside `DeclGood`. -/
theorem reSampR_canonKiTruncR_runEqD {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (f : SampFn pqAuthSigAndDdhIface)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    {Good : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    (hG : ∀ σ impl s, Good σ impl s → DeclGood σ impl s) :
    RunEqD Good ((reSampR f (canonKiTruncR W R)).eval Adv x) ((reSampR f R).eval Adv x) := by
  intro σ impl s hg
  obtain ⟨Inv, hP, hA, hs⟩ := hG σ impl s hg
  rw [reSampR_canonKiTruncR_eqOnInv W f hP hA R hR Adv x s hs]

end KiTrunc

/-! ## 5. Cost: `K_ki = 58 ≤ 120` per query (`55 ×` canon + `3 ×` truncation) -/

section KiTruncCost

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPTagQuery widenSigDom PBT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (TightKiAuthPTag TightKiAuthSigDdhTag
  cost_widenPBE_le_succ mapQueryComp_cost_le_mul mapQueryComp_costAtS_le_mul pqSigDdhToAuthC_costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)

theorem truncQ_cost {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    (truncQ c).cost = c.cost + (truncE t (.var .zero) : Expr pqAtomicOps (t :: Γ) t).cost + 2 := by
  simp only [truncQ, Comp.cost]; omega

set_option maxRecDepth 8192 in
/-- Truncation overhead per `KiTruncTag`: `truncE` cost `+ 2 ≤ 3 ×` the raw query cost. -/
theorem truncE_cost_le_query {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : KiTruncTag g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (truncE (pqAuthSigAndDdhIface.cod g) (.var .zero) :
      Expr pqAtomicOps (pqAuthSigAndDdhIface.cod g :: Γ) _).cost + 2 ≤ 3 * (Comp.query g e).cost := by
  rcases g with (t | t) | (m | u)
  · have hm : ∀ m : ℕ+, 1 ≤ m.val := fun m => m.pos
    cases t <;> simp [truncE, Expr.cost, Comp.cost, _root_.ReductionDsl.AtomicPureOp.cost,
      AuthPTag.qCost, _root_.ReductionDsl.PTag.qCost] <;> omega
  · exact False.elim hg
  · have hm : 1 ≤ m.val := m.pos
    simp [truncE, Expr.cost, Comp.cost, _root_.ReductionDsl.AtomicPureOp.cost,
      _root_.SignalPqxdh.Costed.sigAndDdhOracle]
    omega
  · exact False.elim hg

/-- `55 ×` `KeyInd` canon multiplier (re-proof of `PqCanonFuels`' private
`cost_canonAuthPTagQuery_ki`). -/
theorem cost_canonAuthPTagQuery_ki {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht : TightKiAuthPTag t) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 55 * (e.cost + t.qCost) := by
  have hTW : tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 := by decide
  rcases t with t | _
  · cases t with
    | sigSign m | sigVerify m =>
        dsimp only [TightKiAuthPTag, AuthPTagInRange] at ht
        dsimp only [AuthPTag.dom, _root_.ReductionDsl.PTag.dom] at e
        dsimp only [canonAuthPTagQuery]; rw [hinj]
        by_cases h : m = tightWidths.sig
        · subst h; simp only [widenSigDom, ↓reduceDIte]; omega
        · have hw := cost_widenPBE_le_succ ht (.fst (.snd (.var .zero)) :
            Expr pqAtomicOps ((.prod (PBT 32) (.prod (PBT m) (PBT 64))) :: Γ) (PBT m))
          have hm1 : 1 ≤ m.val := m.pos
          simp only [widenSigDom, h, ↓reduceDIte, Expr.cost, AuthPTag.qCost,
            _root_.ReductionDsl.PTag.qCost] at hw ⊢
          omega
    | hkdfDerive96 m =>
        dsimp only [TightKiAuthPTag, AuthPTagInRange] at ht
        dsimp only [AuthPTag.dom, _root_.ReductionDsl.PTag.dom] at e
        dsimp only [canonAuthPTagQuery]; rw [hinj]
        have hw := cost_widenPBE_le_succ ht e
        have hm1 : 1 ≤ m.val := m.pos
        simp only [AuthPTag.qCost, _root_.ReductionDsl.PTag.qCost] at hw ⊢; omega
    | _ =>
        simp only [canonAuthPTagQuery, hinj]
        exact Nat.le_mul_of_pos_left _ (by decide)
  · exact False.elim ht

/-- `55 ×` `KeyInd` canon multiplier on `pqAuthSigAndDdhIface` (re-proof of `PqCanonFuels`'
private `cost_canonAuthSigDdhQuery_ki`). -/
theorem cost_canonAuthSigDdhQuery_ki {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : TightKiAuthSigDdhTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonAuthSigDdhQuery tightWidths g e).cost ≤ 55 * (Comp.query g e).cost := by
  have hSig : tightWidths.sig.val = 1569 := rfl
  rcases g with t0 | (m | ⟨⟩)
  · exact cost_canonAuthPTagQuery_ki
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
      (fun _ _ => rfl) t0 hg e
  · dsimp only [TightKiAuthSigDdhTag, AuthSigDdhTagInRange] at hg
    dsimp only [canonAuthSigDdhQuery, Comp.cost, _root_.SignalPqxdh.Costed.pqAuthChalIface,
      _root_.SignalPqxdh.Costed.sigAndDdhOracle] at e ⊢
    have hw := cost_widenPBE_le_succ hg e
    have hm1 : 1 ≤ m.val := m.pos
    omega
  · dsimp only [canonAuthSigDdhQuery]
    exact Nat.le_mul_of_pos_left _ (by decide)

/-- **Per-query cost: `K_ki = 58 ≤ 120`** (`55 ×` canon `+ 3 ×` truncation). -/
theorem cost_canonKiTruncQuery_ki {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : TightKiAuthSigDdhTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonKiTruncQuery tightWidths g e).cost ≤ 58 * (Comp.query g e).cost := by
  have h55 := cost_canonAuthSigDdhQuery_ki g hg e
  rcases g with (t | t) | (m | u)
  · have h3 := truncE_cost_le_query (.inl (.inl t)) trivial e
    change (truncQ (canonAuthSigDdhQuery tightWidths (.inl (.inl t)) e)).cost ≤ _
    rw [truncQ_cost]; omega
  · exact False.elim hg
  · have h3 := truncE_cost_le_query (.inr (.inl m)) trivial e
    change (truncQ (canonAuthSigDdhQuery tightWidths (.inr (.inl m)) e)).cost ≤ _
    rw [truncQ_cost]; omega
  · change (canonAuthSigDdhQuery tightWidths (.inr (.inr u)) e).cost ≤ _
    omega

theorem queriesIn_pqSigDdhToAuthC_ki {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqSigAndDdhIface Γ t}
    (h : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c)) :
    QueriesIn TightKiAuthSigDdhTag (pqSigDdhToAuthC c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => rcases g with _ | (_ | ⟨⟩) <;> exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

theorem canonKiTruncC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c)) :
    (canonKiTruncC tightWidths (pqSigDdhToAuthC c)).cost ≤ 58 * c.cost := by
  have h := mapQueryComp_cost_le_mul (K := 58) (by decide)
    (fun g e => canonKiTruncQuery tightWidths g e)
    (fun g hg e => cost_canonKiTruncQuery_ki g hg e)
    (pqSigDdhToAuthC c) (queriesIn_pqSigDdhToAuthC_ki hc)
  simpa [canonKiTruncC] using h

theorem pureEval?_canonAuthPTagQuery {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e ρ, (inj t e).pureEval? ρ = none)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    (canonAuthPTagQuery W inj t e).pureEval? ρ = none := by
  rcases t with t | t
  · cases t <;> exact hinj _ _ ρ
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact hinj _ _ ρ
    | spqrInitSend _ _ =>
        dsimp only [canonAuthPTagQuery]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact hinj _ _ ρ
        · simp only [Comp.pureEval?, hinj, Option.bind]
    | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        dsimp only [canonAuthPTagQuery]
        split_ifs with h
        · subst h; exact hinj _ _ ρ
        · simp only [Comp.pureEval?, hinj, Option.bind]

theorem pureEval?_canonAuthSigDdhQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) : (canonAuthSigDdhQuery W g e).pureEval? ρ = none := by
  rcases g with t0 | (_ | ⟨⟩)
  · exact pureEval?_canonAuthPTagQuery W
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
      (fun _ _ _ => rfl) t0 e ρ
  · dsimp only [canonAuthSigDdhQuery]; rfl
  · dsimp only [canonAuthSigDdhQuery]; rfl

theorem pureEval?_canonKiTruncQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) : (canonKiTruncQuery W g e).pureEval? ρ = none := by
  have h := pureEval?_canonAuthSigDdhQuery W g e ρ
  rcases g with (t | t) | (m | u)
  · simp only [canonKiTruncQuery, truncQ, Comp.pureEval?, h, Option.bind]
  · exact h
  · simp only [canonKiTruncQuery, truncQ, Comp.pureEval?, h, Option.bind]
  · exact h

theorem canonKiTruncC_costAtS_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c)) (ρ : Env Γ) :
    costAtS (canonKiTruncC tightWidths (pqSigDdhToAuthC c)) ρ ≤ 58 * costAtS c ρ := by
  have h := mapQueryComp_costAtS_le_mul (K := 58) (by decide)
    (fun g e => canonKiTruncQuery tightWidths g e)
    (fun g e ρ' => pureEval?_canonKiTruncQuery tightWidths g e ρ')
    (fun g hg e => cost_canonKiTruncQuery_ki g hg e)
    (pqSigDdhToAuthC c) (queriesIn_pqSigDdhToAuthC_ki hc) ρ
  simpa [canonKiTruncC, pqSigDdhToAuthC_costAtS] using h

end KiTruncCost

/-! ## 6. Queries, ops, size -/

section KiTruncStruct

open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB exprOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)
open _root_.ReductionDsl (bits)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (dslExprSize dslCompSize dslRedSize
  dslExprSize_pos)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthSigDdhC_queriesIn canonAuthSigDdhC_pqMFOpB canonAuthSigDdhC_queries mapQueryComp_queriesIn mapQueryComp_compOpsB mapQueryComp_queries canonAuthPTag)

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE_exprOpsB)

theorem canonKiTruncC_queriesIn (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    QueriesIn (CanonAuthSigDdhTag W) (canonKiTruncC W c) :=
  mapQueryComp_queriesIn _ (fun g e => by
    have h : QueriesIn (CanonAuthSigDdhTag W) (canonAuthSigDdhQuery W g e) :=
      canonAuthSigDdhC_queriesIn W (Comp.query g e)
    rcases g with (t | t) | (m | u)
    · exact ⟨h, trivial⟩
    · exact h
    · exact ⟨h, trivial⟩
    · exact h) c

theorem canonKiTruncR_queriesIn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    RedQueriesIn (CanonAuthSigDdhTag W) (canonKiTruncR W R) :=
  ⟨canonKiTruncC_queriesIn W R.init, canonKiTruncC_queriesIn W R.handle,
    canonKiTruncC_queriesIn W R.finish⟩

theorem canonKiTruncC_opsB (W : CanonWidths) (p : _root_.ReductionDsl.AtomicPureOp → Bool)
    (hp : ∀ k, p (.pbytesTakeK k k) = true)
    (hbase : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)),
      compOpsB p (canonAuthSigDdhQuery W g e) = exprOpsB p e)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB p (canonKiTruncC W c) = compOpsB p c :=
  mapQueryComp_compOpsB _ (fun g e => by
    have h := hbase g e
    rcases g with (t | t) | (m | u)
    · simp only [canonKiTruncQuery, truncQ, compOpsB, truncE_exprOpsB p hp, h, exprOpsB,
        Bool.and_true]
    · exact h
    · simp only [canonKiTruncQuery, truncQ, compOpsB, truncE_exprOpsB p hp, h, exprOpsB,
        Bool.and_true]
    · exact h) c

theorem canonKiTruncC_pqMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB pqMFOpB (canonKiTruncC W c) = compOpsB pqMFOpB c :=
  canonKiTruncC_opsB W pqMFOpB (fun _ => rfl)
    (fun g e => canonAuthSigDdhC_pqMFOpB W (Comp.query g e)) c

@[simp] theorem redOpsB_canonKiTruncR {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    redOpsB pqMFOpB (canonKiTruncR W R) = redOpsB pqMFOpB R := by
  show (compOpsB pqMFOpB (canonKiTruncC W R.init) &&
      (compOpsB pqMFOpB (canonKiTruncC W R.handle) &&
        compOpsB pqMFOpB (canonKiTruncC W R.finish))) = _
  simp [redOpsB, canonKiTruncC_pqMFOpB]

theorem canonKiTruncC_queries (W : CanonWidths) {wt : pqAuthSigAndDdhIface.Tag → Nat}
    {ws : pqAuthSigAndDdhIface.smp.Samp → Nat}
    (hwtL : ∀ t, wt (.inl (canonAuthPTag W t)) = wt (.inl t))
    (hwtR : ∀ m, wt (.inr (.inl W.sig)) = wt (.inr (.inl m)))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    (canonKiTruncC W c).queries wt ws = c.queries wt ws :=
  mapQueryComp_queries _ (fun g e => by
    have h : (canonAuthSigDdhQuery W g e).queries wt ws = wt g :=
      canonAuthSigDdhC_queries W hwtL hwtR (Comp.query g e)
    rcases g with (t | t) | (m | u)
    · simp only [canonKiTruncQuery, truncQ, Comp.queries, h, Nat.add_zero]
    · exact h
    · simp only [canonKiTruncQuery, truncQ, Comp.queries, h, Nat.add_zero]
    · exact h) c

end KiTruncStruct

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
