/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Comp  -- proof-setup: allow-public-import

/-!
# DSL → word-RAM compiler: the computation compiler (Phase R, Phase 2)

Untrusted. `compileComp w E EC cm : Gen` compiles a `Comp` (expression children via
`ExprCompile.compileExpr`); `compLen` / `compReq` are its length and frame window. The main theorem
`compileComp_ok` gives `CompOKG` (H4's strengthened contract, `SpecG.CompOKG`) for every `cm`, with
a time function bounded by `B * cm.cost + X ρ`.

`ret` and `bind` use H4's templates (`CompOKG_ret`, `CompOKG_bind`). The other constructors
(`ite caseOpt caseSum sample query iter findM anyM mapM consumeFirstM foldM`) are *holes*: their code
comes from `EC : ExtCodeC` and their correctness is the hypothesis `ExtOKC` (one field per hole,
stated compositionally in `GenOK` / `GenOKC`), exactly like `ExprCompile.ExtOK`.

**Extra time.** As for expressions, RAM time is the ground truth: ops, samplers and queries cost
what their templates take (`ExtCode.opX`, `ExtCodeC.sampX`, `ExtCodeC.queryX`), not their declared
DSL cost. Since the continuation of a `bind` (and the body of `iter` / `foldM`) runs on values drawn
from the guarded support, the extra time is not given by a recursive function but certified by a
derivation `CompXB A E EC cm X`: `X ρ` bounds the extra time of `cm` at `ρ` (sum over `bind`, the
taken arm of a branch, and `K` (resp. `n`) times a per-iteration bound for loops). Static closed
forms (`X ≤ c3(w) · W · #ops`) are obtained by exhibiting such a derivation per reduction.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompCompile

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.left BlockAt.right)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots wireSpec wireEval AnsPred
  gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_bind)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode ExtOK compileExpr exprLen
  exprReq exprExtra compileExpr_ok codeLet blockAt_cast loopX)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-! ## 1. Hole code and the extra-time derivation -/

/-- Code for the hole constructors, built from the children's generators and lengths. -/
structure ExtCodeC (O : Ops S) (I : Iface S T) where
  ite : Gen → Nat → Gen → Nat → Gen → Nat → Gen
  iteLen : Nat → Nat → Nat → Nat
  iteReq : Nat → Nat → Nat → Nat
  caseOpt : Gen → Nat → Gen → Nat → Gen → Nat → Gen
  caseOptLen : Nat → Nat → Nat → Nat
  caseOptReq : Nat → Nat → Nat → Nat
  caseSum : Gen → Nat → Gen → Nat → Gen → Nat → Gen
  caseSumLen : Nat → Nat → Nat → Nat
  caseSumReq : Nat → Nat → Nat → Nat
  sample : I.smp.Samp → Gen → Nat → Gen
  sampleLen : I.smp.Samp → Nat → Nat
  sampleReq : I.smp.Samp → Nat → Nat
  query : I.Tag → Gen → Nat → Gen
  queryLen : I.Tag → Nat → Nat
  queryReq : I.Tag → Nat → Nat
  iter : Nat → Gen → Nat → Gen → Nat → Gen
  iterLen : Nat → Nat → Nat → Nat
  iterReq : Nat → Nat → Nat → Nat
  findM : Nat → Gen → Nat → Gen → Nat → Gen
  findMLen : Nat → Nat → Nat → Nat
  findMReq : Nat → Nat → Nat → Nat
  anyM : Nat → Gen → Nat → Gen → Nat → Gen
  anyMLen : Nat → Nat → Nat → Nat
  anyMReq : Nat → Nat → Nat → Nat
  mapM : Nat → Gen → Nat → Gen → Nat → Gen
  mapMLen : Nat → Nat → Nat → Nat
  mapMReq : Nat → Nat → Nat → Nat
  consumeFirstM : Nat → Gen → Nat → Gen → Nat → Gen → Nat → Gen
  consumeFirstMLen : Nat → Nat → Nat → Nat → Nat
  consumeFirstMReq : Nat → Nat → Nat → Nat → Nat
  foldM : Nat → Gen → Nat → Gen → Nat → Gen → Nat → Gen
  foldMLen : Nat → Nat → Nat → Nat → Nat
  foldMReq : Nat → Nat → Nat → Nat → Nat
  /-- Extra time of `sample s` on argument `x` (beyond `B * sCost s`). -/
  sampX : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat
  /-- Extra time of `query g` on argument `x` (beyond `B * qCost g`), e.g. (de)serialization and
  the answer guard, bounded over the admissible answers. -/
  queryX : (g : I.Tag) → (I.dom g).denote → Nat

section Code

variable (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)

/-- **The computation compiler.** -/
@[expose] def compileComp : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Gen
  | _, _, .ret e => compileExpr w E e
  | _, _, .bind c k => codeLet (compileComp c) (compileComp k) (compLen c) (compLen k)
  | _, _, .ite b c d => EC.ite (compileExpr w E b) (exprLen E b) (compileComp c) (compLen c)
      (compileComp d) (compLen d)
  | _, _, .caseOpt e n s => EC.caseOpt (compileExpr w E e) (exprLen E e) (compileComp n)
      (compLen n) (compileComp s) (compLen s)
  | _, _, .caseSum e l r => EC.caseSum (compileExpr w E e) (exprLen E e) (compileComp l)
      (compLen l) (compileComp r) (compLen r)
  | _, _, .sample s e => EC.sample s (compileExpr w E e) (exprLen E e)
  | _, _, .query g e => EC.query g (compileExpr w E e) (exprLen E e)
  | _, _, .iter n e body => EC.iter n (compileExpr w E e) (exprLen E e) (compileComp body)
      (compLen body)
  | _, _, .findM K l p => EC.findM K (compileExpr w E l) (exprLen E l) (compileComp p) (compLen p)
  | _, _, .anyM K l p => EC.anyM K (compileExpr w E l) (exprLen E l) (compileComp p) (compLen p)
  | _, _, .mapM K l f => EC.mapM K (compileExpr w E l) (exprLen E l) (compileComp f) (compLen f)
  | _, _, .consumeFirstM K l p mk => EC.consumeFirstM K (compileExpr w E l) (exprLen E l)
      (compileComp p) (compLen p) (compileExpr w E mk) (exprLen E mk)
  | _, _, .foldM K l z f => EC.foldM K (compileExpr w E l) (exprLen E l) (compileExpr w E z)
      (exprLen E z) (compileComp f) (compLen f)
where
  /-- Code length of `compileComp`. -/
  compLen : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
    | _, _, .ret e => exprLen E e
    | _, _, .bind c k => compLen c + compLen k + 6
    | _, _, .ite b c d => EC.iteLen (exprLen E b) (compLen c) (compLen d)
    | _, _, .caseOpt e n s => EC.caseOptLen (exprLen E e) (compLen n) (compLen s)
    | _, _, .caseSum e l r => EC.caseSumLen (exprLen E e) (compLen l) (compLen r)
    | _, _, .sample s e => EC.sampleLen s (exprLen E e)
    | _, _, .query g e => EC.queryLen g (exprLen E e)
    | _, _, .iter n e body => EC.iterLen n (exprLen E e) (compLen body)
    | _, _, .findM K l p => EC.findMLen K (exprLen E l) (compLen p)
    | _, _, .anyM K l p => EC.anyMLen K (exprLen E l) (compLen p)
    | _, _, .mapM K l f => EC.mapMLen K (exprLen E l) (compLen f)
    | _, _, .consumeFirstM K l p mk => EC.consumeFirstMLen K (exprLen E l) (compLen p) (exprLen E mk)
    | _, _, .foldM K l z f => EC.foldMLen K (exprLen E l) (exprLen E z) (compLen f)

/-- Code length of `compileComp`. -/
abbrev compLen {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : Nat :=
  compileComp.compLen E EC cm

/-- Frame window needed by `compileComp`. -/
@[expose] def compReq : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => exprReq E e
  | _, _, .bind c k => max 3 (max (compReq c + 1) (compReq k + 2))
  | _, _, .ite b c d => EC.iteReq (exprReq E b) (compReq c) (compReq d)
  | _, _, .caseOpt e n s => EC.caseOptReq (exprReq E e) (compReq n) (compReq s)
  | _, _, .caseSum e l r => EC.caseSumReq (exprReq E e) (compReq l) (compReq r)
  | _, _, .sample s e => EC.sampleReq s (exprReq E e)
  | _, _, .query g e => EC.queryReq g (exprReq E e)
  | _, _, .iter n e body => EC.iterReq n (exprReq E e) (compReq body)
  | _, _, .findM K l p => EC.findMReq K (exprReq E l) (compReq p)
  | _, _, .anyM K l p => EC.anyMReq K (exprReq E l) (compReq p)
  | _, _, .mapM K l f => EC.mapMReq K (exprReq E l) (compReq f)
  | _, _, .consumeFirstM K l p mk => EC.consumeFirstMReq K (exprReq E l) (compReq p) (exprReq E mk)
  | _, _, .foldM K l z f => EC.foldMReq K (exprReq E l) (exprReq E z) (compReq f)

end Code

/-- **Extra-time derivation.** `CompXB A E EC cm X`: `X ρ` bounds the extra time (beyond
`B * cm.cost`) of the compiled `cm` at `ρ`. Sum over `bind` (the continuation's bound holds on the
guarded support of the first part), the taken arm for branches, the expression extras
(`exprExtra`) of the expression children, `sampX` / `queryX` for samplers and queries, and for
loops `n` (resp. per-entry) times a per-iteration bound valid at every reachable accumulator. -/
inductive CompXB (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → (Env Γ → Nat) → Prop
  | ret {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (X : Env Γ → Nat)
      (h : ∀ ρ, exprExtra E e ρ ≤ X ρ) : CompXB A E EC (.ret e) X
  | bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
      (Xc : Env Γ → Nat) (Xk : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hc : CompXB A E EC c Xc) (hk : CompXB A E EC k Xk)
      (h : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ) :
      CompXB A E EC (.bind c k) X
  | ite {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
      (Xc Xd X : Env Γ → Nat) (hc : CompXB A E EC c Xc) (hd : CompXB A E EC d Xd)
      (h : ∀ ρ, exprExtra E b ρ + (if b.eval ρ then Xc ρ else Xd ρ) ≤ X ρ) :
      CompXB A E EC (.ite b c d) X
  | caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
      (s : Comp O I (t :: Γ) u) (Xn : Env Γ → Nat) (Xs : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hn : CompXB A E EC n Xn) (hs : CompXB A E EC s Xs)
      (h : ∀ ρ, exprExtra E e ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)) ≤ X ρ) :
      CompXB A E EC (.caseOpt e n s) X
  | caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v)
      (r : Comp O I (u :: Γ) v) (Xl : Env (t :: Γ) → Nat) (Xr : Env (u :: Γ) → Nat)
      (X : Env Γ → Nat) (hl : CompXB A E EC l Xl) (hr : CompXB A E EC r Xr)
      (h : ∀ ρ, exprExtra E e ρ +
        Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ) ≤ X ρ) :
      CompXB A E EC (.caseSum e l r) X
  | sample {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (X : Env Γ → Nat)
      (h : ∀ ρ, exprExtra E e ρ + EC.sampX s (e.eval ρ) ≤ X ρ) : CompXB A E EC (.sample s e) X
  | query {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (X : Env Γ → Nat)
      (h : ∀ ρ, exprExtra E e ρ + EC.queryX g (e.eval ρ) ≤ X ρ) : CompXB A E EC (.query g e) X
  | iter {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
      (Xb : Env (t :: Γ) → Nat) (Y X : Env Γ → Nat) (hb : CompXB A E EC body Xb)
      (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
        (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y ρ)
      (h : ∀ ρ, exprExtra E e ρ + n * Y ρ ≤ X ρ) : CompXB A E EC (.iter n e body) X
  | findM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (p : Comp O I (t :: Γ) .bool) (Xp : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hp : CompXB A E EC p Xp)
      (h : ∀ ρ, exprExtra E l ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ)) ≤ X ρ) :
      CompXB A E EC (.findM K l p) X
  | anyM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (p : Comp O I (t :: Γ) .bool) (Xp : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hp : CompXB A E EC p Xp)
      (h : ∀ ρ, exprExtra E l ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ)) ≤ X ρ) :
      CompXB A E EC (.anyM K l p) X
  | mapM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (f : Comp O I (t :: Γ) u) (Xf : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hf : CompXB A E EC f Xf)
      (h : ∀ ρ, exprExtra E l ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ)) ≤ X ρ) :
      CompXB A E EC (.mapM K l f) X
  | consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (Xp : Env (t :: Γ) → Nat)
      (X : Env Γ → Nat) (hp : CompXB A E EC p Xp)
      (h : ∀ ρ, exprExtra E l ρ +
        loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + exprExtra E mk (.cons x ρ)) ≤ X ρ) :
      CompXB A E EC (.consumeFirstM K l p mk) X
  | foldM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u)
      (f : Comp O I (t :: u :: Γ) u) (Xf : Env (t :: u :: Γ) → Nat) (Y X : Env Γ → Nat)
      (hf : CompXB A E EC f Xf)
      (hY : ∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
        (ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
          ((l.eval ρ).take k)), Xf (.cons x (.cons acc ρ)) ≤ Y ρ)
      (h : ∀ ρ, exprExtra E l ρ + exprExtra E z ρ + K * Y ρ ≤ X ρ) :
      CompXB A E EC (.foldM K l z f) X

/-! ## 2. Correct generators for computations, and the hole hypotheses -/

section Correct

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Correct generator** for the computation `cm` (cf. `ExprCompile.GenOK`): constant length
`len`, and a time function bounded by `B * cm.cost + X ρ` such that the code is `CompOKG` at any
offset of any program, any frame, and any window `room ≥ req`. -/
@[expose] def GenOKC (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (X : Env Γ → Nat)
    (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ B * cm.cost + X ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompOKG w M enc A p o len cm offs dst room time

/-- Weakening of the extra-time bound. -/
theorem GenOKC.mono_X {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat}
    {X X' : Env Γ → Nat} {cm : Comp O I Γ t} (h : GenOKC w M enc A B g len req X cm)
    (hX : ∀ ρ, X ρ ≤ X' ρ) : GenOKC w M enc A B g len req X' cm := by
  obtain ⟨hl, time, hb, ok⟩ := h
  exact ⟨hl, time, fun ρ => by have := hb ρ; have := hX ρ; omega, ok⟩

/-- Correctness of the hole code: each field is that constructor's template lemma, with the extra
time of `CompXB`. -/
structure ExtOKC (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (E : ExtCode O) (EC : ExtCodeC O I) : Prop where
  ite_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t) (gb : Gen)
    (lb rb : Nat) (Xb : Env Γ → Nat) (gc : Gen) (lc rc : Nat) (Xc : Env Γ → Nat) (gd : Gen)
    (ld rd : Nat) (Xd : Env Γ → Nat),
    GenOK w M enc B gb lb rb Xb b → GenOKC w M enc A B gc lc rc Xc c →
    GenOKC w M enc A B gd ld rd Xd d →
    GenOKC w M enc A B (EC.ite gb lb gc lc gd ld) (EC.iteLen lb lc ld) (EC.iteReq rb rc rd)
      (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ) (Comp.ite b c d)
  caseOpt_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (ge : Gen) (le re : Nat) (Xe : Env Γ → Nat) (gn : Gen) (ln rn : Nat)
    (Xn : Env Γ → Nat) (gs : Gen) (ls rs : Nat) (Xs : Env (t :: Γ) → Nat),
    GenOK w M enc B ge le re Xe e → GenOKC w M enc A B gn ln rn Xn n →
    GenOKC w M enc A B gs ls rs Xs s →
    GenOKC w M enc A B (EC.caseOpt ge le gn ln gs ls) (EC.caseOptLen le ln ls)
      (EC.caseOptReq re rn rs)
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)))
      (Comp.caseOpt e n s)
  caseSum_ok : ∀ {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (ge : Gen) (le re : Nat)
    (Xe : Env Γ → Nat) (gl : Gen) (ll rl : Nat) (Xl : Env (t :: Γ) → Nat) (gr : Gen) (lr rr : Nat)
    (Xr : Env (u :: Γ) → Nat),
    GenOK w M enc B ge le re Xe e → GenOKC w M enc A B gl ll rl Xl l →
    GenOKC w M enc A B gr lr rr Xr r →
    GenOKC w M enc A B (EC.caseSum ge le gl ll gr lr) (EC.caseSumLen le ll lr)
      (EC.caseSumReq re rl rr)
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Comp.caseSum e l r)
  sample_ok : ∀ {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (ge : Gen)
    (le re : Nat) (Xe : Env Γ → Nat),
    GenOK w M enc B ge le re Xe e →
    GenOKC w M enc A B (EC.sample s ge le) (EC.sampleLen s le) (EC.sampleReq s re)
      (fun ρ => Xe ρ + EC.sampX s (e.eval ρ)) (Comp.sample s e)
  query_ok : ∀ {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (ge : Gen)
    (le re : Nat) (Xe : Env Γ → Nat),
    GenOK w M enc B ge le re Xe e →
    GenOKC w M enc A B (EC.query g ge le) (EC.queryLen g le) (EC.queryReq g re)
      (fun ρ => Xe ρ + EC.queryX g (e.eval ρ)) (Comp.query g e)
  iter_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (ge : Gen) (le re : Nat) (Xe : Env Γ → Nat) (gb : Gen)
    (lb rb : Nat) (Xb : Env (t :: Γ) → Nat) (Y : Env Γ → Nat),
    GenOK w M enc B ge le re Xe e → GenOKC w M enc A B gb lb rb Xb body →
    (∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
      (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
      Xb (.cons a ρ) ≤ Y ρ) →
    GenOKC w M enc A B (EC.iter n ge le gb lb) (EC.iterLen n le lb) (EC.iterReq n re rb)
      (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body)
  findM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gp : Gen)
    (lp rp : Nat) (Xp : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOKC w M enc A B gp lp rp Xp p →
    GenOKC w M enc A B (EC.findM K gl ll gp lp) (EC.findMLen K ll lp) (EC.findMReq K rl rp)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.findM K l p)
  anyM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gp : Gen)
    (lp rp : Nat) (Xp : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOKC w M enc A B gp lp rp Xp p →
    GenOKC w M enc A B (EC.anyM K gl ll gp lp) (EC.anyMLen K ll lp) (EC.anyMReq K rl rp)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.anyM K l p)
  mapM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOKC w M enc A B gf lf rf Xf f →
    GenOKC w M enc A B (EC.mapM K gl ll gf lf) (EC.mapMLen K ll lf) (EC.mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f)
  consumeFirstM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (gl : Gen) (ll rl : Nat)
    (Xl : Env Γ → Nat) (gp : Gen) (lp rp : Nat) (Xp : Env (t :: Γ) → Nat) (gm : Gen)
    (lm rm : Nat) (Xm : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOKC w M enc A B gp lp rp Xp p →
    GenOK w M enc B gm lm rm Xm mk →
    GenOKC w M enc A B (EC.consumeFirstM K gl ll gp lp gm lm) (EC.consumeFirstMLen K ll lp lm)
      (EC.consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk)
  foldM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat)
    (Xf : Env (t :: u :: Γ) → Nat) (Y : Env Γ → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOK w M enc B gz lz rz Xz z →
    GenOKC w M enc A B gf lf rf Xf f →
    (∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
        ((l.eval ρ).take k)), Xf (.cons x (.cons acc ρ)) ≤ Y ρ) →
    GenOKC w M enc A B (EC.foldM K gl ll gz lz gf lf) (EC.foldMLen K ll lz lf)
      (EC.foldMReq K rl rz rf) (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f)

/-! ## 3. The main theorem -/

variable {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {B : Nat}

/-- `bind` generator: H4's `CompOKG_bind` on the `codeLet` layout. -/
theorem genC_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    {gc gk : Gen} {lc lk rc rk : Nat} {Xc : Env Γ → Nat} {Xk : Env (t :: Γ) → Nat}
    {X : Env Γ → Nat} (hC : GenOKC w M enc A B gc lc rc Xc c)
    (hK : GenOKC w M enc A B gk lk rk Xk k)
    (hX : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ)
    (hB6 : 6 ≤ B) :
    GenOKC w M enc A B (codeLet gc gk lc lk) (lc + lk + 6) (max 3 (max (rc + 1) (rk + 2))) X
      (Comp.bind c k) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC
  obtain ⟨hlK, tk, hbK, okK⟩ := hK
  refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; try omega,
    fun ρ => tc ρ + (B * k.cost + (X ρ - Xc ρ)) + 6, fun ρ => ?_, ?_⟩
  · have := hbC ρ; have := (hX ρ).1
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    omega
  intro p offs dst room o hr hblk
  simp only [codeLet] at hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + lc) hblk.left.right (by rw [hlC])
  have h3 := blockAt_cast (o + lc + lk) hblk.right
    (by simp only [List.length_append, hlC, hlK]; omega)
  exact CompOKG_bind c k offs dst room o lc lk tc tk (fun ρ => B * k.cost + (X ρ - Xc ρ))
    (by omega)
    (fun ρ x hx => by have := hbK (.cons x ρ); have := (hX ρ).2 x hx; omega)
    (okC p offs (dst + 1) (room - 1) o (by omega) h1)
    (okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega) h2) h3

/-- **Correctness of the computation compiler.** For every `B` with `28 ≤ B` and
`9 w + 18 ≤ 64 B`, given the expression holes `hE`, the computation holes `hEC`, and an extra-time
derivation `CompXB A E EC cm X`, the compiled code of `cm` is a correct generator with time
`≤ B * cm.cost + X ρ`, length `compLen E EC cm` and window `compReq E EC cm`. -/
theorem compileComp_ok (E : ExtCode O) (EC : ExtCodeC O I) (hE : ExtOK w M enc B E)
    (hEC : ExtOKC w M enc A B E EC) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E EC cm X) :
    GenOKC w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') =>
    compileExpr_ok (M := M) (enc := enc) E hE hB hw e
  induction hX with
  | ret e X h =>
    obtain ⟨hl, time, hb, ok⟩ := hExpr e
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKG_ret e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    omega
  | bind c k Xc Xk X _ _ h ihc ihk => exact genC_bind c k ihc ihk h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    exact (hEC.ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b) ihc ihd).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    exact (hEC.caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e) ihn ihs).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    exact (hEC.caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e) ihl ihr).mono_X h
  | sample s e X h => exact (hEC.sample_ok s e _ _ _ _ (hExpr e)).mono_X h
  | query g e X h => exact (hEC.query_ok g e _ _ _ _ (hExpr e)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    exact (hEC.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e) ihb hY).mono_X h
  | findM K l p Xp X _ h ihp =>
    exact (hEC.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l) ihp).mono_X h
  | anyM K l p Xp X _ h ihp =>
    exact (hEC.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l) ihp).mono_X h
  | mapM K l f Xf X _ h ihf =>
    exact (hEC.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l) ihf).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    exact (hEC.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l) ihp
      (hExpr mk)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    exact (hEC.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l) (hExpr z) ihf hY).mono_X h

end Correct

end Computational.Proofs.WordRAM.Compile.CompCompile
