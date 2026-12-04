/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import lift-and-compile holes and `capQ` appear in exported signatures

/-!
# Query-bound transfer through *capped* lift-and-compile, one and two stages (SC1, G2)

Untrusted, proofs only. The capped game equalities of `LiftCompile` give query bounds on the
capped trusted RAM runs `simulateQ ans (capQ ps b d (compiled eval))` directly from the DSL. No
cap-removal hypothesis is needed. This is exactly the shape of the Composition adversary maps
`MP.run W dW qW c X = simulateQ (MP.sim W) (capQ (modelCls …) ![qW, c] (modelDflt …) X)` when
`ans = MP.sim W`.

* `liftCompileB_capQ_isQueryBoundP` (one stage): `liftCompileB_capQ_eq` at `implT = ofLift`.
* `liftCompile2B_capQ_stage2_isQueryBoundP` (two stages, the **`Φ` trick**): run
  `liftCompile2B_capQ_game_eq` into the doubled spec `T + T`. Stage 1 is renamed into the left
  copy (`implT = inlI`), and the continuation `Φ c f := simulateQ inrI (f y)` renames stage 2 into
  the right copy. Count the right-copy `p`-queries. Stage 1 contributes none, so per-suspension
  bounds pass through the bind in both directions. A DSL stage-2 bound at every DSL stage-1
  output gives the same bound on every capped RAM stage 2 at every capped RAM stage-1 output.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMSnapshot TransducerWireSpec TwoStageWireSpec capQ)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction TwoStageCostedReduction)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl withOpQ liftRed liftRed2
  AnsOK)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB RedHolesRB AllGameQueries)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Session.LiftCompile (BridgeCompat wireBridgeT
  liftCompileB_capQ_eq liftCompile2B_capQ_game_eq)

namespace Computational.Proofs.WordRAM.Form1.LiftCapTransfer2

open OracleComp OracleSpec

/-! ## 1. Generic: bind with a query-free prefix, renaming into `T + T` -/

section Generic

variable {ι : Type} {T : OracleSpec ι}

/-- A `q`-query-free prefix: per-output bounds give the bind bound. -/
theorem isQueryBoundP_bind_of_zero {α β : Type} {q : ι → Prop} [DecidablePred q] {n : ℕ}
    {X : OracleComp T α} {g : α → OracleComp T β} (hX : IsQueryBoundP X q 0)
    (hg : ∀ o ∈ support X, IsQueryBoundP (g o) q n) : IsQueryBoundP (X >>= g) q n := by
  induction X using OracleComp.inductionOn with
  | pure x => simpa using hg x (by simp)
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hX
    rw [bind_assoc, isQueryBoundP_query_bind_iff]
    have hq : ¬ q t := hX.1.resolve_right (Nat.lt_irrefl 0)
    refine ⟨Or.inl hq, fun u => ?_⟩
    simp only [hq, ↓reduceIte] at hX ⊢
    exact ih u (hX.2 u) fun o ho =>
      hg o ((mem_support_bind_iff _ _ _).mpr ⟨u, mem_support_query t u, ho⟩)

/-- A `q`-query-free prefix: the bind bound gives per-output bounds. -/
theorem isQueryBoundP_of_bind_of_zero {α β : Type} {q : ι → Prop} [DecidablePred q] {n : ℕ}
    {X : OracleComp T α} {g : α → OracleComp T β} (hX : IsQueryBoundP X q 0)
    (h : IsQueryBoundP (X >>= g) q n) : ∀ o ∈ support X, IsQueryBoundP (g o) q n := by
  induction X using OracleComp.inductionOn with
  | pure x => intro o ho; simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; simpa using h
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hX
    rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
    have hq : ¬ q t := hX.1.resolve_right (Nat.lt_irrefl 0)
    simp only [hq, ↓reduceIte] at hX h
    intro o ho
    obtain ⟨u, -, hu⟩ := (mem_support_bind_iff _ _ _).mp ho
    exact ih u (hX.2 u) (h.2 u) o hu

/-- `p` on the right copy only. -/
@[expose] def onR (p : ι → Prop) : ι ⊕ ι → Prop
  | .inl _ => False
  | .inr t => p t

instance instDecidablePredOnR (p : ι → Prop) [DecidablePred p] : DecidablePred (onR p) :=
  fun i => by cases i <;> simp only [onR] <;> infer_instance

end Generic

end Computational.Proofs.WordRAM.Form1.LiftCapTransfer2
