/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.I0Laws
public import BugInjection.Proofs.Spec.Common443.CompRI0ShaInj
import DY.Bytes.Basic
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg

/-!
# Concrete DAG Certificate Types and Evaluators (`RecvNoCollision/DagDefs.lean`)

Defines `DagOp`, topological fuel-based `dagShape`, concrete byte evaluator `dagNodeOk`,
collision checker `bucketNoCollision`, and `SafeEntry`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs

open DY
open scoped DY.Libsignal.Composed
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (canonicalVariation sha256CompressFunction)
open DY.Libsignal.Composed.Refinement
  (randTerm litOf clamp trWireBytes assumedInjective)
open ByteSpecs (hmacWith)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compKyberEncaps bytesToNat)
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj (eq_of_bytesToNat_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprI0 rcprLookupPub rcprLookupDh rcprAesPermFast)

inductive DagOp where
  | rand (ts sz : Nat)
  | lit (bs : HwBytes)
  | concat (l r : Nat)
  | dhPk (s : Nat)
  | dh (pk sk : Nat)
  | kdf (a b : Nat)
  | symEncPt (k iv ptTs : Nat) (ptBs : HwBytes)
  | trunc8 (a : Nat)
  | trWire (ver : UInt8) (rk : Nat) (cnt prev : UInt32) (ct pq : Nat) (addr : HwBytes)
  | kemEncap (p e : Nat)
  | kemSS (p e : Nat)

def DagOp.isAI : DagOp → Bool
  | .lit _ | .concat _ _ | .trWire .. => false
  | _ => true

def DagOp.childrenLt (id : Nat) : DagOp → Bool
  | .rand _ _ | .lit _ => true
  | .concat l r => decide (l < id) && decide (r < id)
  | .dhPk s => decide (s < id)
  | .dh s1 s2 => decide (s1 < id) && decide (s2 < id)
  | .kdf a b => decide (a < id) && decide (b < id)
  | .symEncPt k iv _ _ => decide (k < id) && decide (iv < id)
  | .trunc8 a => decide (a < id)
  | .trWire _ rk _ _ ct pq _ => decide (rk < id) && decide (ct < id) && decide (pq < id)
  | .kemEncap p e => decide (p < id) && decide (e < id)
  | .kemSS p e => decide (p < id) && decide (e < id)

def evalDagShapeAux (opOf : Nat → DagOp) : Nat → Nat → Bytes
  | 0, _ => litOf []
  | fuel + 1, id =>
    match opOf id with
    | .rand ts sz => randTerm ts sz
    | .lit bs => litOf bs
    | .concat l r => DY.Concat.concat (evalDagShapeAux opOf fuel l) (evalDagShapeAux opOf fuel r)
    | .dhPk s => DY.DiffieHellman.dhPk (evalDagShapeAux opOf fuel s)
    | .dh pk sk => DY.DiffieHellman.dh (evalDagShapeAux opOf fuel pk) (evalDagShapeAux opOf fuel sk)
    | .kdf a b => DY.KdfExtract.kdfExtract (evalDagShapeAux opOf fuel a) (evalDagShapeAux opOf fuel b)
    | .symEncPt k iv ptTs _ =>
        DY.SymEnc.symEnc (evalDagShapeAux opOf fuel k) (evalDagShapeAux opOf fuel iv) (randTerm ptTs 32)
    | .trunc8 a => DY.Trunc.trunc8 (evalDagShapeAux opOf fuel a)
    | .trWire ver rk cnt prev ct pq addr =>
        DY.TrWire.trWireMsg ver (evalDagShapeAux opOf fuel rk) cnt prev
          (evalDagShapeAux opOf fuel ct) (evalDagShapeAux opOf fuel pq)
          { canonicalVariation with
            fields := .extra 6 (.bytes addr) 0 0 :: canonicalVariation.fields }
    | .kemEncap p e =>
        ({ pk := evalDagShapeAux opOf fuel p, entropy := evalDagShapeAux opOf fuel e } :
          DY.PQKem.Encap.SubF Bytes).pack
    | .kemSS p e =>
        ({ pk := evalDagShapeAux opOf fuel p, entropy := evalDagShapeAux opOf fuel e } :
          DY.PQKem.SharedSecret.SubF Bytes).pack

theorem evalDagShapeAux_irrel (opOf : Nat → DagOp)
    (htopo : ∀ i, (opOf i).childrenLt i = true) :
    ∀ (f₁ f₂ id : Nat), id < f₁ → id < f₂ →
      evalDagShapeAux opOf f₁ id = evalDagShapeAux opOf f₂ id
  | 0, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, 0, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f₁ + 1, f₂ + 1, id, h1, h2 => by
    have hc := htopo id
    have ih : ∀ c, c < id → evalDagShapeAux opOf f₁ c = evalDagShapeAux opOf f₂ c :=
      fun c hlt => evalDagShapeAux_irrel opOf htopo f₁ f₂ c (by omega) (by omega)
    cases hop : opOf id <;> rw [hop] at hc <;>
      simp only [DagOp.childrenLt, Bool.and_eq_true, decide_eq_true_eq] at hc <;>
      simp only [evalDagShapeAux, hop]
    · rw [ih _ hc.1, ih _ hc.2]
    · rw [ih _ hc]
    · rw [ih _ hc.1, ih _ hc.2]
    · rw [ih _ hc.1, ih _ hc.2]
    · rw [ih _ hc.1, ih _ hc.2]
    · rw [ih _ hc]
    · rw [ih _ hc.1.1, ih _ hc.1.2, ih _ hc.2]
    · rw [ih _ hc.1, ih _ hc.2]
    · rw [ih _ hc.1, ih _ hc.2]

def packBytesKey (bs : HwBytes) : Nat :=
  bs.length + 2048 * bytesToNat bs

def bucketNoCollision (entries : List (Nat × Bool × Nat)) : Bool :=
  entries.all fun (id₁, ai₁, k₁) =>
    !ai₁ || entries.all fun (id₂, _, k₂) =>
      decide (k₁ ≠ k₂) || decide (id₁ = id₂)

theorem bucketNoCollision_sound {entries : List (Nat × Bool × Nat)}
    (h : bucketNoCollision entries = true)
    {id₁ id₂ : Nat} {ai₁ ai₂ : Bool} {k : Nat}
    (h₁ : (id₁, ai₁, k) ∈ entries) (h₂ : (id₂, ai₂, k) ∈ entries)
    (hai : ai₁ = true ∨ ai₂ = true) : id₁ = id₂ := by
  unfold bucketNoCollision at h
  rcases hai with rfl | rfl
  · have h1 := List.all_eq_true.mp h (id₁, true, k) h₁
    simp only [Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 (id₂, ai₂, k) h₂
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or, decide_eq_true_eq] at h2
    exact h2
  · have h1 := List.all_eq_true.mp h (id₂, true, k) h₂
    simp only [Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 (id₁, ai₁, k) h₁
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_or, decide_eq_true_eq] at h2
    exact h2.symm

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

def SafeEntry (dagSize : Nat) (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (pts : List Bytes) (x : Bytes × Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧
    (x.2.2.length < 8 ∨
     (38 ≤ x.2.2.length ∧ x.2.2.drop (x.2.2.length - 2) = [0x01#8, 0x00#8]))) ∨
  (∃ id < dagSize, x.2.1 = dagShape opOf dagSize id ∧ x.2.2 = bytesOf id ∧
    (assumedInjective x.1 = true → (opOf id).isAI = true))

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs
