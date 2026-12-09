/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Game.State
public import Computational.Specifications.Pqxdh.Game.KeyIndState
public import Computational.Specifications.Pqxdh.Game.KeyIndOracle

/-!
# Multi-Session Key-Indistinguishability Game Infrastructure for PQXDH

**Trusted: the statement.** Re-exports `Pqxdh/Game/{State,KeyIndState,KeyIndOracle}` and defines
the `KeyInd` query-budget predicates (`QueryBudget`, `KeyIndAdversary.Bounded`, etc.). See
`Computational/docs/TRUSTED_BASE.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

open OracleComp OracleSpec ENNReal

/-! ## Query-budget predicates -/

/-- Predicate identifying offline random-oracle queries (`.roQuery`) in `unifSpec + keyIndSpec S`. -/
def isKeyIndRoQuery {S : Setup} : (Nat ⊕ KeyIndQuery S) → Prop
  | .inr (.roQuery _) => True
  | _                 => False

instance {S : Setup} : DecidablePred (@isKeyIndRoQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isKeyIndRoQuery]; infer_instance
  · cases q <;> simp only [isKeyIndRoQuery] <;> infer_instance

/-- Predicate identifying initiator handshake queries (`.initiateOPK` / `.initiateNoOPK`). -/
def isKeyIndSendQuery {S : Setup} : (Nat ⊕ KeyIndQuery S) → Prop
  | .inr (.initiateOPK _ _ _)   => True
  | .inr (.initiateNoOPK _ _ _) => True
  | _                           => False

instance {S : Setup} : DecidablePred (@isKeyIndSendQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isKeyIndSendQuery]; infer_instance
  · cases q <;> simp only [isKeyIndSendQuery] <;> infer_instance

/-- Predicate identifying responder handshake queries (`.acceptOPK` / `.acceptNoOPK`). -/
def isKeyIndRecvQuery {S : Setup} : (Nat ⊕ KeyIndQuery S) → Prop
  | .inr (.acceptOPK _ _ _ _)   => True
  | .inr (.acceptNoOPK _ _ _ _) => True
  | _                           => False

instance {S : Setup} : DecidablePred (@isKeyIndRecvQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isKeyIndRecvQuery]; infer_instance
  · cases q <;> simp only [isKeyIndRecvQuery] <;> infer_instance

/-- Online (non-random-oracle) game queries in `KeyIndQuery S`: every `.inr q` except
`.roQuery _`. -/
def isKeyIndOnlineQuery {S : Setup} : (Nat ⊕ KeyIndQuery S) → Prop
  | .inr (.roQuery _) => False
  | .inr _            => True
  | .inl _            => False

instance {S : Setup} : DecidablePred (@isKeyIndOnlineQuery S) := fun q => by
  rcases q with _ | q
  · simp only [isKeyIndOnlineQuery]; infer_instance
  · cases q <;> simp only [isKeyIndOnlineQuery] <;> infer_instance

/-- Explicit oracle-query budget for a game adversary: `q_ro` `HkdfRO` queries, `q_roRoot`
`RootKdfRO` queries, `q_total` total game-oracle queries (`isGameQuery`), and `q_on` online non-RO
queries (`isKeyIndOnlineQuery`). Passed explicitly to reductions so they never inspect `A`. -/
structure QueryBudget where
  q_ro     : Nat
  q_roRoot : Nat
  q_total  : Nat
  q_on     : Nat
  deriving DecidableEq, Repr

/-- True on game-oracle queries (`.inr _`) and false on uniform random sampling (`.inl _`). -/
def isGameQuery {ι : Type} : (Nat ⊕ ι) → Bool
  | .inr _ => true
  | .inl _ => false

/-- True on game-oracle queries `.inr t` of kind `i` (`kind t = i`) and false on uniform random
sampling (`.inl _`); used to state per-kind query bounds (`CostBoundedByKind`). -/
def isGameQueryOfKind {ι : Type} {n : Nat} (kind : ι → Fin n) (i : Fin n) : (Nat ⊕ ι) → Bool
  | .inr t => decide (kind t = i)
  | .inl _ => false

/-- Typeclass asserting that an adversary `A` respects a `QueryBudget` together with the
session-slot bounds from `Setup`. -/
class HasQueryBound (Adv : Type) where
  QueryBounded : Adv → QueryBudget → Prop

export HasQueryBound (QueryBounded)

instance {S : Setup} : HasQueryBound (KeyIndAdversary S) where
  QueryBounded A b :=
    OracleComp.IsQueryBoundP A.run isKeyIndRoQuery b.q_ro ∧
    OracleComp.IsQueryBoundP A.run isKeyIndSendQuery S.N_send_tot ∧
    OracleComp.IsQueryBoundP A.run isKeyIndRecvQuery S.N_recv_tot ∧
    OracleComp.IsQueryBoundP A.run (fun q => isGameQuery q = true) b.q_total ∧
    OracleComp.IsQueryBoundP A.run isKeyIndOnlineQuery b.q_on

/-- Adversary paired with a proof that it respects query budget `b`. `A` has unrestricted
computation steps; efficiency enters via explicit step-cost bounds on the reductions. -/
def BoundedAdv (Adv : Type) [HasQueryBound Adv] (b : QueryBudget) : Type :=
  { A : Adv // QueryBounded A b }

end SignalPqxdh
