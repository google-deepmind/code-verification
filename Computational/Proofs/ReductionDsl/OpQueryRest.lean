/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core
public import Computational.Proofs.ReductionDsl.OpQuery

/-!
# Unused "rest" query tags for `ReductionDsl` interfaces

Untrusted. `Iface.addRest I' Rt` extends an interface `I' : Iface S T'` with a family `Rt.R` of
extra query tags that the program never uses. They exist so that the wire spec of the interface
(`Σ g : Tag, dom g`) is in bijection with the trusted oracle `T'`: after `withOpQ` sends the
tabled ops to some of the trusted primitive queries, the remaining primitive queries become
`Rt` tags.

`Comp.inlR` retags a program over `I'` as a program over `I'.addRest Rt` (each query `g` becomes
`.inl g`). It preserves `eval` (`Comp.inlR_eval`), `cost`, `size` and weighted `queries` exactly.
The same holds for single-stage and two-stage reductions (`inlRed`, `inlRed2`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.OpQuery

open OracleSpec OracleComp
open _root_.ReductionDsl

/-- A family of extra query tags into `T'`, with codecs and per-tag cost. -/
structure RestQ (S : Sig) {ι' : Type} (T' : OracleSpec ι') where
  R : Type
  dom : R → Ty S
  cod : R → Ty S
  q : (r : R) → (dom r).denote → ι'
  dec : (r : R) → (x : (dom r).denote) → T' (q r x) → (cod r).denote
  cost : R → ℕ

/-- The empty rest family. -/
@[expose] def RestQ.empty (S : Sig) {ι' : Type} (T' : OracleSpec ι') : RestQ S T' where
  R := Empty
  dom := Empty.elim
  cod := Empty.elim
  q := fun r => r.elim
  dec := fun r => r.elim
  cost := Empty.elim

/-- Sum of two rest families. -/
@[expose] def RestQ.sum {S : Sig} {ι' : Type} {T' : OracleSpec ι'} (A B : RestQ S T') :
    RestQ S T' where
  R := A.R ⊕ B.R
  dom := Sum.elim A.dom B.dom
  cod := Sum.elim A.cod B.cod
  q := fun r => match r with | .inl r => A.q r | .inr r => B.q r
  dec := fun r => match r with | .inl r => A.dec r | .inr r => B.dec r
  cost := Sum.elim A.cost B.cost

variable {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}

/-- `I'` extended by the unused tags `Rt.R` (as `.inr`); original tags become `.inl`. -/
@[expose] def Iface.addRest (I' : Iface S T') (Rt : RestQ S T') : Iface S T' where
  fwdU := I'.fwdU
  uCost := I'.uCost
  Tag := I'.Tag ⊕ Rt.R
  dom := Sum.elim I'.dom Rt.dom
  cod := Sum.elim I'.cod Rt.cod
  enc := fun g => match g with
    | .inl g => I'.enc g
    | .inr r => Rt.q r
  dec := fun g => match g with
    | .inl g => I'.dec g
    | .inr r => Rt.dec r
  qCost := Sum.elim I'.qCost Rt.cost
  smp := I'.smp

variable (I' : Iface S T') (Rt : RestQ S T')

@[simp] theorem Iface.addRest_fwdU : (Iface.addRest I' Rt).fwdU = I'.fwdU := rfl
@[simp] theorem Iface.addRest_uCost : (Iface.addRest I' Rt).uCost = I'.uCost := rfl
@[simp] theorem Iface.addRest_smp : (Iface.addRest I' Rt).smp = I'.smp := rfl
@[simp] theorem Iface.addRest_qCost_inl (g : I'.Tag) :
    (Iface.addRest I' Rt).qCost (.inl g) = I'.qCost g := rfl
@[simp] theorem Iface.addRest_qCost_inr (r : Rt.R) :
    (Iface.addRest I' Rt).qCost (.inr r) = Rt.cost r := rfl
theorem Iface.addRest_enc_inl (g : I'.Tag) (x : (I'.dom g).denote) :
    (Iface.addRest I' Rt).enc (.inl g) x = I'.enc g x := rfl
theorem Iface.addRest_enc_inr (r : Rt.R) (x : (Rt.dom r).denote) :
    (Iface.addRest I' Rt).enc (.inr r) x = Rt.q r x := rfl

/-- Retag a program over `I'` as a program over `I'.addRest Rt`. -/
@[expose] def Comp.inlR : {Γ : List (Ty S)} → {t : Ty S} → Comp O I' Γ t →
    Comp O (Iface.addRest I' Rt) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (Comp.inlR c) (Comp.inlR k)
  | _, _, .ite b c d => .ite b (Comp.inlR c) (Comp.inlR d)
  | _, _, .caseOpt e n s => .caseOpt e (Comp.inlR n) (Comp.inlR s)
  | _, _, .caseSum e l r => .caseSum e (Comp.inlR l) (Comp.inlR r)
  | _, _, .sample s e => .sample (I := Iface.addRest I' Rt) s e
  | _, _, .query g e => .query (I := Iface.addRest I' Rt) (.inl g) e
  | _, _, .iter n e body => .iter n e (Comp.inlR body)
  | _, _, .findM K l p => .findM K l (Comp.inlR p)
  | _, _, .anyM K l p => .anyM K l (Comp.inlR p)
  | _, _, .mapM K l f => .mapM K l (Comp.inlR f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (Comp.inlR p) mk
  | _, _, .foldM K l z f => .foldM K l z (Comp.inlR f)

variable {I' Rt}

/-- Retagging preserves the semantics exactly. -/
@[simp] theorem Comp.inlR_eval {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t) (ρ : Env Γ) :
    (Comp.inlR I' Rt c).eval ρ = c.eval ρ := by
  induction c with
  | ret e => rfl
  | bind c k ihc ihk => simp only [Comp.inlR, Comp.eval, ihc, ihk]
  | ite b c d ihc ihd => simp only [Comp.inlR, Comp.eval, ihc, ihd]
  | caseOpt e n s ihn ihs => simp only [Comp.inlR, Comp.eval, ihn, ihs]
  | caseSum e l r ihl ihr => simp only [Comp.inlR, Comp.eval, ihl, ihr]
  | sample s e => rfl
  | query g e => rfl
  | iter n e body ih => simp only [Comp.inlR, Comp.eval, ih]
  | findM K l p ih => simp only [Comp.inlR, Comp.eval, ih]
  | anyM K l p ih => simp only [Comp.inlR, Comp.eval, ih]
  | mapM K l f ih => simp only [Comp.inlR, Comp.eval, ih]
  | consumeFirstM K l p mk ih => simp only [Comp.inlR, Comp.eval, ih]
  | foldM K l z f ih => simp only [Comp.inlR, Comp.eval, ih]

/-- Retagging preserves the static cost exactly. -/
@[simp] theorem Comp.inlR_cost {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t) :
    (Comp.inlR I' Rt c).cost = c.cost := by
  induction c <;> simp only [Comp.inlR, Comp.cost, Iface.addRest_qCost_inl, Iface.addRest_smp, *]
  all_goals rfl

/-- Retagging preserves the syntax-tree size exactly. -/
@[simp] theorem Comp.inlR_size {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t) :
    (Comp.inlR I' Rt c).size = c.size := by
  induction c <;> simp only [Comp.inlR, Comp.size, *]
  all_goals rfl

/-- Retagging preserves weighted query counts (the weight of `.inl g` is that of `g`). -/
theorem Comp.inlR_queries (w : (Iface.addRest I' Rt).Tag → ℕ) (ws : I'.smp.Samp → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t) :
    (Comp.inlR I' Rt c).queries w ws = c.queries (fun g => w (.inl g)) ws := by
  induction c <;> simp only [Comp.inlR, Comp.queries, *]

/-! ## Reductions -/

variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

variable (I' Rt) in
/-- Retag of a single-stage reduction. -/
@[expose] def inlRed (R : CostedReduction O I' G C rIn aIn aOut out) :
    CostedReduction O (Iface.addRest I' Rt) G C rIn aIn aOut out where
  σ := R.σ
  init := Comp.inlR I' Rt R.init
  handle := Comp.inlR I' Rt R.handle
  finish := Comp.inlR I' Rt R.finish

variable (I' Rt) in
/-- Retag of a two-stage reduction. -/
@[expose, reducible] def inlRed2 (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O (Iface.addRest I' Rt) G C rIn aIn aOut ch rIn2 out where
  σ := R.σ
  π := R.π
  init := Comp.inlR I' Rt R.init
  handlePre := Comp.inlR I' Rt R.handlePre
  chDone := Comp.inlR I' Rt R.chDone
  resume := Comp.inlR I' Rt R.resume
  handlePost := Comp.inlR I' Rt R.handlePost
  finish := Comp.inlR I' Rt R.finish

theorem handlerImpl_inlR {σ : Ty S} (h : Comp O I' [σ, C.Q] (.prod C.R σ)) :
    handlerImpl (C := C) (Comp.inlR I' Rt h) = handlerImpl (C := C) h := by
  funext q
  rcases q with n | t
  · rfl
  · simp only [handlerImpl, Comp.inlR_eval]

/-- Retagging preserves single-stage reduction semantics. -/
@[simp] theorem inlRed_eval (R : CostedReduction O I' G C rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (inlRed I' Rt R).eval A x = R.eval A x := by
  simp only [CostedReduction.eval, CostedReduction.impl, inlRed, Comp.inlR_eval, handlerImpl_inlR]
  rfl

@[simp] theorem inlRed_totalCost (R : CostedReduction O I' G C rIn aIn aOut out) (q : ℕ) :
    (inlRed I' Rt R).totalCost q = R.totalCost q := by
  simp only [CostedReduction.totalCost, inlRed, Comp.inlR_cost, Iface.addRest_uCost]

@[simp] theorem inlRed_size (R : CostedReduction O I' G C rIn aIn aOut out) :
    (inlRed I' Rt R).size = R.size := by
  simp only [CostedReduction.size, inlRed, Comp.inlR_size]

theorem inlRed_totalQueries (R : CostedReduction O I' G C rIn aIn aOut out)
    (w : (Iface.addRest I' Rt).Tag → ℕ) (ws : I'.smp.Samp → ℕ) (q : ℕ) :
    (inlRed I' Rt R).totalQueries w ws q = R.totalQueries (fun g => w (.inl g)) ws q := by
  simp only [CostedReduction.totalQueries, inlRed, Comp.inlR_queries]

theorem runFuel_inlR {σ : Ty S} (h : Comp O I' [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) :
    ∀ (f : ℕ) (s : σ.denote),
      runFuel (C := C) (Comp.inlR I' Rt h) dflt oa f s = runFuel (C := C) h dflt oa f s := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro f s; rw [runFuel_pure', runFuel_pure']
  | query_bind q mx ih =>
    intro f s
    rcases q with n | t
    · rw [runFuel_inl', runFuel_inl']
      exact bind_congr fun u => ih u f s
    · cases f with
      | zero => rw [runFuel_inr_zero', runFuel_inr_zero']
      | succ f =>
        rw [runFuel_inr_succ', runFuel_inr_succ', Comp.inlR_eval]
        exact bind_congr fun p => ih _ f p.2

theorem inlRed2_run1 (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out) {α : Type}
    (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ∀ (f : ℕ) (s : R.σ.denote), (inlRed2 I' Rt R).run1 dflt oa f s = R.run1 dflt oa f s := by
  induction oa using OracleComp.inductionOn with
  | pure x => intro f s; rw [run1_pure', run1_pure']
  | query_bind q mx ih =>
    intro f s
    rcases q with n | t
    · rw [run1_inl', run1_inl']
      exact bind_congr fun u => ih u f s
    · cases f with
      | zero => rw [run1_inr_zero', run1_inr_zero']
      | succ f =>
        rw [run1_inr_succ', run1_inr_succ']
        simp only [inlRed2, Comp.inlR_eval]
        refine bind_congr fun res => ?_
        rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · exact ih _ f s'
        · rfl

/-- Retagging preserves stage-1 semantics. -/
@[simp] theorem inlRed2_eval1 (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    (inlRed2 I' Rt R).eval1 A x fuel dflt = R.eval1 A x fuel dflt := by
  simp only [TwoStageCostedReduction.eval1]
  rw [Comp.inlR_eval]
  refine bind_congr fun r => ?_
  rw [inlRed2_run1]
  refine bind_congr fun m => ?_
  rcases m with ⟨b, s'⟩ | ⟨t, c, p, s', k⟩
  · simp only [Comp.inlR_eval]
  · rfl

/-- Retagging preserves stage-2 semantics. -/
@[simp] theorem inlRed2_eval2 (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    (inlRed2 I' Rt R).eval2 m y fuel dflt = R.eval2 m y fuel dflt := by
  rcases m with ⟨b, s⟩ | ⟨t, c, p, s, k⟩
  · simp only [TwoStageCostedReduction.eval2, pure_bind, inlRed2, Comp.inlR_eval]
  · simp only [TwoStageCostedReduction.eval2, inlRed2, Comp.inlR_eval, runFuel_inlR]

@[simp] theorem inlRed2_totalCost (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out)
    (q : ℕ) : (inlRed2 I' Rt R).totalCost q = R.totalCost q := by
  simp only [TwoStageCostedReduction.totalCost, inlRed2, Comp.inlR_cost, Iface.addRest_uCost]

@[simp] theorem inlRed2_size (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out) :
    (inlRed2 I' Rt R).size = R.size := by
  simp only [TwoStageCostedReduction.size, inlRed2, Comp.inlR_size]

theorem inlRed2_totalQueries (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out)
    (w : (Iface.addRest I' Rt).Tag → ℕ) (ws : I'.smp.Samp → ℕ) (q : ℕ) :
    (inlRed2 I' Rt R).totalQueries w ws q = R.totalQueries (fun g => w (.inl g)) ws q := by
  simp only [TwoStageCostedReduction.totalQueries, inlRed2, Comp.inlR_queries]

end Computational.Proofs.ReductionDsl.OpQuery
