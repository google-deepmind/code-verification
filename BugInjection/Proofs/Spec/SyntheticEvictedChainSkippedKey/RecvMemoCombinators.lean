/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagDefs
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoSetup
public import BugInjection.Proofs.Spec.Common443.CompRMemoKnown
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# Certified DAG Shape and `SafeEntry` Predicate

Defines `dagShape`, proves `dagShape_unfold`, and defines the `SafeEntry` memo-entry classifier
shared with `RecvMemoRealTermAt`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoCombinators

open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (assumedInjective)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs
  (DagOp evalDagShapeAux evalDagShapeAux_irrel)

/-- Reconstructs the canonical `.shape` of DAG node `id` from `opOf` using fuel `dagSize`. -/
def dagShape (opOf : Nat → DagOp) (dagSize id : Nat) : Bytes :=
  evalDagShapeAux opOf dagSize id

theorem dagShape_unfold {opOf : Nat → DagOp} {dagSize id : Nat}
    (htopo : ∀ i < dagSize, (opOf i).childrenLt i = true)
    (hid : id < dagSize) :
    dagShape opOf dagSize id =
      evalDagShapeAux opOf (dagSize + 1) id := by
  let opSafe : Nat → DagOp := fun i => if i < dagSize then opOf i else .lit []
  have htopoSafe : ∀ i, (opSafe i).childrenLt i = true := by
    intro i; dsimp only [opSafe]
    split_ifs with hi
    · exact htopo i hi
    · rfl
  have heq : ∀ f j, j < dagSize → j < f → evalDagShapeAux opOf f j = evalDagShapeAux opSafe f j := by
    intro f
    induction f with
    | zero => intro j _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ f ih =>
      intro j hj hlt
      have hc := htopo j hj
      have hop : opSafe j = opOf j := by simp [opSafe, hj]
      cases hop' : opOf j <;> rw [hop'] at hc hop <;>
        simp only [DagOp.childrenLt, Bool.and_eq_true, decide_eq_true_eq] at hc <;>
        simp only [evalDagShapeAux, hop, hop']
      · rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      · rw [ih _ (by omega) (by omega)]
      · rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      · rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      · rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      · rw [ih _ (by omega) (by omega)]
      · rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      · rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      · rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
  unfold dagShape
  rw [heq dagSize id hid hid, heq (dagSize + 1) id hid (by omega)]
  exact evalDagShapeAux_irrel opSafe htopoSafe dagSize (dagSize + 1) id hid (by omega)

/-- Classifies a memo entry `(term, shape, bytes)` as a short plaintext (`< 8` bytes), a
non-`assumedInjective` entry (short or ending in the local-state `[0x01, 0x00]` suffix), or a
certified DAG node below `dagSize`. -/
def SafeEntry (dagSize : Nat) (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (pts : List Bytes) (x : Bytes × Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧
    (x.2.2.length < 8 ∨
     (38 ≤ x.2.2.length ∧ x.2.2.drop (x.2.2.length - 2) = [0x01#8, 0x00#8]))) ∨
  (∃ id < dagSize, x.2.1 = dagShape opOf dagSize id ∧ x.2.2 = bytesOf id ∧
    (assumedInjective x.1 = true → (opOf id).isAI = true))

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoCombinators
