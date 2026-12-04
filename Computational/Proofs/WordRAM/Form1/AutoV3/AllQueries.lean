/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core
-- proof-setup: allow-public-import (`restrictAnsAt`/`specAnsAt` in exported signatures)
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc

/-!
# Generic `AllQueriesP` Query-Predicate Combinators & `e2e_allq_walk` (`Form1/AutoV3/AllQueries`)

Untrusted, proof-only, `std3`-axiom-clean. Provides the tree-inductive query predicate
`AllQueriesP` over `OracleComp (unifSpec + G)` and `Comp.eval`, its structural combinators, and
the head-dispatched walker `e2e_allq_walk` (exercised by `Hop1AdapterList`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (restrictAnsAt specAnsAt)

/-- Generic tree-inductive predicate holding on every `.inr t` query along `oa`. Specializes
definitionally to `MainSecurity.AllQueriesFit` and `AllKiQueriesFit`. -/
@[expose] def AllQueriesP {ι : Type} {G : OracleSpec ι} (P : G.Domain → Prop) {α : Type}
    (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => P t ∧ ∀ u, r u)
    oa

theorem allQueriesP_pure {ι : Type} {G : OracleSpec ι} (P : G.Domain → Prop) {α : Type}
    (a : α) : AllQueriesP (G := G) P (pure a) :=
  trivial

theorem allQueriesP_query_inl {ι : Type} {G : OracleSpec ι} (P : G.Domain → Prop)
    (u : unifSpec.Domain) :
    AllQueriesP (G := G) P
      (liftM ((unifSpec + G).query (.inl u)) : OracleComp (unifSpec + G) (unifSpec.Range u)) :=
  fun _ => trivial

theorem allQueriesP_query_inr {ι : Type} {G : OracleSpec ι} (P : G.Domain → Prop)
    (t : G.Domain) (ht : P t) :
    AllQueriesP (G := G) P
      (liftM ((unifSpec + G).query (.inr t)) : OracleComp (unifSpec + G) (G.Range t)) :=
  ⟨ht, fun _ => trivial⟩

theorem allQueriesP_bind {ι : Type} {G : OracleSpec ι} {P : G.Domain → Prop}
    {α β : Type} {oa : OracleComp (unifSpec + G) α} {f : α → OracleComp (unifSpec + G) β}
    (hoa : AllQueriesP P oa) (hf : ∀ x, AllQueriesP P (f x)) :
    AllQueriesP P (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hf a
  | query_bind q mx ih =>
      rw [bind_assoc]
      cases q with
      | inl u => exact fun v => ih v (hoa v)
      | inr t => exact ⟨hoa.1, fun v => ih v (hoa.2 v)⟩

theorem allQueriesP_map {ι : Type} {G : OracleSpec ι} {P : G.Domain → Prop}
    {α β : Type} (f : α → β) {oa : OracleComp (unifSpec + G) α} (hoa : AllQueriesP P oa) :
    AllQueriesP P (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesP_bind hoa fun x => allQueriesP_pure P (f x)

theorem allQueriesP_mono {ι : Type} {G : OracleSpec ι} {P Q : G.Domain → Prop}
    (hPQ : ∀ t, P t → Q t) {α : Type} {oa : OracleComp (unifSpec + G) α}
    (hoa : AllQueriesP P oa) : AllQueriesP Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
      cases q with
      | inl _ => exact fun u => ih u (hoa u)
      | inr t => exact ⟨hPQ t hoa.1, fun u => ih u (hoa.2 u)⟩

theorem allQueriesP_restrictAnsAt {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansBudget : G.Domain → Nat) {P : G.Domain → Prop} {α : Type}
    {oa : OracleComp (unifSpec + G) α} (hoa : AllQueriesP P oa) :
    AllQueriesP (G := specAnsAt G ansBudget) P
      (simulateQ (restrictAnsAt (spec := G) ansBudget) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
      rw [simulateQ_query_bind]
      cases q with
      | inl u =>
          dsimp only [restrictAnsAt]
          exact allQueriesP_bind
            (allQueriesP_query_inl (G := specAnsAt G ansBudget) P u)
            fun v => ih v (hoa v)
      | inr t =>
          dsimp only [restrictAnsAt]
          exact allQueriesP_bind
            (allQueriesP_map Subtype.val
              (allQueriesP_query_inr (G := specAnsAt G ansBudget) P t hoa.1))
            fun v => ih v (hoa.2 v)

theorem allQueriesP_simulateQ_stateT {ι₁ ι₂ σ α : Type}
    {G₁ : OracleSpec ι₁} {G₂ : OracleSpec ι₂}
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    {impl : QueryImpl (unifSpec + G₁) (StateT σ (OracleComp (unifSpec + G₂)))}
    (hinl : ∀ u s, AllQueriesP P₂ ((impl (.inl u)).run s))
    (hinr : ∀ t s, P₁ t → AllQueriesP P₂ ((impl (.inr t)).run s))
    {oa : OracleComp (unifSpec + G₁) α} (hoa : AllQueriesP P₁ oa) (s : σ) :
    AllQueriesP P₂ ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => exact allQueriesP_pure P₂ _
  | query_bind q mx ih =>
      rw [simulateQ_query_bind, StateT.run_bind]
      cases q with
      | inl u => exact allQueriesP_bind (hinl u s) fun z => ih z.1 (hoa z.1) z.2
      | inr t => exact allQueriesP_bind (hinr t s hoa.1) fun z => ih z.1 (hoa.2 z.1) z.2

theorem allQueriesP_comp_ret {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) :
    AllQueriesP (G := G) P ((Comp.ret (I := I) e).eval ρ) :=
  allQueriesP_pure P _

theorem allQueriesP_comp_bind {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {t u : Ty S₀}
    {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ}
    (hc : AllQueriesP (G := G) P (c.eval ρ))
    (hk : ∀ x, AllQueriesP (G := G) P (k.eval (.cons x ρ))) :
    AllQueriesP (G := G) P ((Comp.bind c k).eval ρ) :=
  allQueriesP_bind hc hk

theorem allQueriesP_comp_bind_ret_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {t u : Ty S₀}
    {e : Expr O Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {v : t.denote}
    (hv : e.eval ρ = v) (hk : AllQueriesP (G := G) P (k.eval (.cons v ρ))) :
    AllQueriesP (G := G) P ((Comp.bind (.ret e) k).eval ρ) := by
  dsimp only [Comp.eval]; rw [pure_bind, hv]; exact hk

theorem allQueriesP_comp_ite {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hc : b.eval ρ = true → AllQueriesP (G := G) P (c.eval ρ))
    (hd : b.eval ρ = false → AllQueriesP (G := G) P (d.eval ρ)) :
    AllQueriesP (G := G) P ((Comp.ite b c d).eval ρ) := by
  dsimp only [Comp.eval]
  cases hb : b.eval ρ with
  | true => simp only [↓reduceIte]; exact hc hb
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hd hb

theorem allQueriesP_comp_caseOpt {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {u t : Ty S₀}
    {e : Expr O Γ (.opt u)} {n : Comp O I Γ t} {s : Comp O I (u :: Γ) t} {ρ : Env Γ}
    (hn : AllQueriesP (G := G) P (n.eval ρ))
    (hs : ∀ x, e.eval ρ = some x → AllQueriesP (G := G) P (s.eval (.cons x ρ))) :
    AllQueriesP (G := G) P ((Comp.caseOpt e n s).eval ρ) := by
  dsimp only [Comp.eval]
  cases he : e.eval ρ with
  | none => exact hn
  | some x => exact hs x he

theorem allQueriesP_comp_caseSum {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    {ρ : Env Γ}
    (hl : ∀ x, e.eval ρ = .inl x → AllQueriesP (G := G) P (l.eval (.cons x ρ)))
    (hr : ∀ y, e.eval ρ = .inr y → AllQueriesP (G := G) P (r.eval (.cons y ρ))) :
    AllQueriesP (G := G) P ((Comp.caseSum e l r).eval ρ) := by
  dsimp only [Comp.eval]
  cases he : e.eval ρ with
  | inl x => exact hl x he
  | inr y => exact hr y he

theorem allQueriesP_comp_caseSum_inl {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    {ρ : Env Γ} {x : u₁.denote} (he : e.eval ρ = .inl x)
    (hl : AllQueriesP (G := G) P (l.eval (.cons x ρ))) :
    AllQueriesP (G := G) P ((Comp.caseSum e l r).eval ρ) := by
  dsimp only [Comp.eval]; rw [he]; exact hl

theorem allQueriesP_comp_caseSum_inr {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {u₁ u₂ t : Ty S₀}
    {e : Expr O Γ (.sum u₁ u₂)} {l : Comp O I (u₁ :: Γ) t} {r : Comp O I (u₂ :: Γ) t}
    {ρ : Env Γ} {y : u₂.denote} (he : e.eval ρ = .inr y)
    (hr : AllQueriesP (G := G) P (r.eval (.cons y ρ))) :
    AllQueriesP (G := G) P ((Comp.caseSum e l r).eval ρ) := by
  dsimp only [Comp.eval]; rw [he]; exact hr

theorem allQueriesP_map_liftM_query {ι : Type} {G : OracleSpec ι}
    {P : G.Domain → Prop} {α : Type} :
    ∀ (z : (unifSpec + G).Domain) (f : (unifSpec + G).Range z → α) {q : G.Domain},
      z = .inr q → P q →
      AllQueriesP (G := G) P
        (f <$> (liftM ((unifSpec + G).query z) : OracleComp (unifSpec + G) _))
  | _, f, _, rfl, hP => allQueriesP_map f (allQueriesP_query_inr P _ hP)

theorem allQueriesP_comp_query {S₀ : Sig} {O : Ops S₀} {ι : Type} {G : OracleSpec ι}
    {I : Iface S₀ (unifSpec + G)} {P : G.Domain → Prop}
    {Γ : List (Ty S₀)} {g : I.Tag} {e : Expr O Γ (I.dom g)} {ρ : Env Γ}
    {q : G.Domain} (hq : I.enc g (e.eval ρ) = .inr q) (hP : P q) :
    AllQueriesP (G := G) P ((Comp.query (I := I) g e).eval ρ) :=
  allQueriesP_map_liftM_query (I.enc g (e.eval ρ)) (I.dec g (e.eval ρ)) hq hP

/-! ## Head-Dispatched Walker (`e2e_allq_walk`) -/

syntax "e2e_allq_walk" (" using " tacticSeq)? : tactic

private meta def tryCloseClean (g : Lean.MVarId) (tac : Lean.TSyntax `tactic) :
    Lean.Elab.TermElabM Bool := do
  let s ← Lean.saveState
  let prevLog ← Lean.Core.getMessageLog
  Lean.Core.resetMessageLog
  try
    let rem ← Lean.Elab.Term.withoutErrToSorry <|
      Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic tac)
    let newLog ← Lean.Core.getMessageLog
    if rem.isEmpty && !newLog.hasErrors then
      let pf ← Lean.instantiateMVars (Lean.mkMVar g)
      if !pf.hasSorry then
        Lean.Core.setMessageLog (prevLog ++ newLog)
        return true
    Lean.restoreState s
    return false
  catch _ =>
    Lean.restoreState s
    return false

meta def allqWalk : Nat → Lean.MVarId → Option (Lean.TSyntax `tactic) →
    Lean.Elab.TermElabM (List Lean.MVarId)
  | 0, g, _ => return [g]
  | fuel + 1, g, leaf? => g.withContext do
      let ty ← Lean.Meta.whnfR (← g.getType)
      unless ty.isAppOf ``AllQueriesP do
        return [g]
      let args := ty.getAppArgs
      if args.isEmpty then return [g]
      let oa ← Lean.Meta.whnfR args.back!
      unless oa.isAppOf ``Comp.eval do
        if let some leaf := leaf? then
          if ← tryCloseClean g leaf then return []
        return [g]
      let oaArgs := oa.getAppArgs
      if oaArgs.size < 2 then return [g]
      let c ← Lean.Meta.whnfR oaArgs[oaArgs.size - 2]!
      match c.getAppFn.constName? with
      | some ``Comp.ret =>
          let rem ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic
            (← `(tactic| exact allQueriesP_comp_ret _ _)))
          return rem
      | some ``Comp.ite =>
          let gs ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic
            (← `(tactic| refine allQueriesP_comp_ite (fun _ => ?_) (fun _ => ?_))))
          return (← gs.mapM (allqWalk fuel · leaf?)).flatten
      | some ``Comp.caseOpt =>
          let gs ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic
            (← `(tactic| refine allQueriesP_comp_caseOpt ?_ (fun _ _ => ?_))))
          return (← gs.mapM (allqWalk fuel · leaf?)).flatten
      | some ``Comp.caseSum =>
          let gs ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic
            (← `(tactic| refine allQueriesP_comp_caseSum (fun _ _ => ?_) (fun _ _ => ?_))))
          return (← gs.mapM (allqWalk fuel · leaf?)).flatten
      | some ``Comp.bind =>
          let cArgs := c.getAppArgs
          if cArgs.size < 2 then return [g]
          let c1 ← Lean.Meta.whnfR cArgs[cArgs.size - 2]!
          match c1.getAppFn.constName? with
          | some ``Comp.ret =>
              let gs ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.evalTactic
                (← `(tactic| refine allQueriesP_comp_bind_ret_eq rfl ?_)))
              return (← gs.mapM (allqWalk fuel · leaf?)).flatten
          | _ =>
              if let some leaf := leaf? then
                if ← tryCloseClean g leaf then return []
              return [g]
      | _ =>
          if let some leaf := leaf? then
            if ← tryCloseClean g leaf then return []
          return [g]

elab_rules : tactic
  | `(tactic| e2e_allq_walk) => do
      let g ← Lean.Elab.Tactic.getMainGoal
      let rem ← liftM <| allqWalk 1024 g none
      Lean.Elab.Tactic.replaceMainGoal rem
  | `(tactic| e2e_allq_walk using $leaf:tacticSeq) => do
      let leaf ← `(tactic| ($leaf))
      let g ← Lean.Elab.Tactic.getMainGoal
      let rem ← liftM <| allqWalk 1024 g (some leaf)
      Lean.Elab.Tactic.replaceMainGoal rem

end Computational.Proofs.WordRAM.Form1.AutoV3.AllQueries
