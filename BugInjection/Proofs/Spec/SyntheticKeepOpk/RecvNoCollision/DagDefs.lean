/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.DefsI0
public import BugInjection.Proofs.Spec.Common443.CompRI0ShaInj
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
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
# Concrete DAG Certificate Types and Shared Helpers (`DagDefs.lean`)

Provides `DagOp`, `dagOpBytesOk`, `dagNodeOk`, `evalDagShapeAux`, `packBytesKey`,
`bytesBucketIdx`, `bucketNoCollision`, `endsWith0100`, `dagShape`, `SafeEntry`, `SafeEntry2`,
`randTerm_eq_dagShape`, `append_inj_right_len`, `trWireBytes_canonical_pq_inj`, and
`keepOpkLookupDh_comm`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open DY (Bytes)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (canonicalVariation sha256CompressFunction WireFields paddedVarint encodeField)
open DY.Libsignal.TripleRatchet.Refinement (trWireBytes_canonical)
open DY.Libsignal.Composed.Refinement
  (randTerm litOf clamp trWireBytes assumedInjective)
open DY.X25519 (isLowOrderKey)
open ByteSpecs (hmacWith)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (bytesToNat)
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj (eq_of_bytesToNat_eq)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0
  (keepOpkI0 keepOpkSecretIdx keepOpkPointIdx keepOpkPubOfOpt keepOpkLookupPub
   keepOpkDhByIdx keepOpkLookupDh keepOpkAesPerm keepOpkKyberEncaps)

private theorem keepOpkPubOfOpt_not_lowOrder : ∀ o : Option (Fin 10),
    isLowOrderKey ((keepOpkPubOfOpt o).map BitVec.toNat) = false
  | none => by decide
  | some i => by revert i; decide

private theorem keepOpkLookupPub_not_lowOrder (s : HwBytes) :
    isLowOrderKey ((keepOpkLookupPub s).map BitVec.toNat) = false :=
  keepOpkPubOfOpt_not_lowOrder (keepOpkSecretIdx s)

private theorem keepOpkPointIdx_keepOpkPubOfOpt : ∀ o : Option (Fin 10),
    keepOpkPointIdx (keepOpkPubOfOpt o) = o
  | none => by decide
  | some i => by revert i; decide

private theorem keepOpkPointIdx_keepOpkLookupPub (s : HwBytes) :
    keepOpkPointIdx (keepOpkLookupPub s) = keepOpkSecretIdx s :=
  keepOpkPointIdx_keepOpkPubOfOpt (keepOpkSecretIdx s)

private theorem keepOpkDhByIdx_comm (i j : Fin 10) : keepOpkDhByIdx i j = keepOpkDhByIdx j i := by
  revert i j; decide

theorem keepOpkLookupDh_comm (a b : HwBytes) :
    keepOpkLookupDh a (keepOpkLookupPub b) = keepOpkLookupDh b (keepOpkLookupPub a) := by
  unfold keepOpkLookupDh
  rw [keepOpkLookupPub_not_lowOrder, keepOpkLookupPub_not_lowOrder,
      keepOpkPointIdx_keepOpkLookupPub, keepOpkPointIdx_keepOpkLookupPub]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases keepOpkSecretIdx a <;> cases keepOpkSecretIdx b <;>
    first | rfl | exact keepOpkDhByIdx_comm _ _

/-! ## 1. Concrete DAG Node Types & Bucket Evaluators -/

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

def dagOpBytesOk (bytesOf : Nat → HwBytes) (id : Nat) (op : DagOp) : Bool :=
  let v := bytesOf id
  match op with
  | .rand _ sz => decide (sz ≠ 0)
  | .lit bs => v == bs
  | .concat l r => v == bytesOf l ++ bytesOf r
  | .dhPk s => v == keepOpkLookupPub (clamp (bytesOf s))
  | .dh pk sk => v == keepOpkLookupDh (clamp (bytesOf sk)) (bytesOf pk)
  | .kdf a b => v == hmacWith (sha256CompressFunction keepOpkI0) (bytesOf a) (bytesOf b)
  | .symEncPt k iv _ ptBs => v == keepOpkAesPerm (bytesOf k) ((bytesOf iv).take 16) ptBs
  | .trunc8 a => v == (bytesOf a).take 8
  | .trWire ver rk cnt prev ct pq addr =>
      v == trWireBytes addr canonicalVariation
        { version := ver.toNat, ratchetKey := bytesOf rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := bytesOf ct } (bytesOf pq)
  | .kemEncap _ e =>
      decide ((bytesOf e).length = 32) && v == (keepOpkKyberEncaps (bytesOf e)).take 1568
  | .kemSS _ e =>
      decide ((bytesOf e).length = 32) && v == (keepOpkKyberEncaps (bytesOf e)).drop 1568

def dagNodeOk (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes) (id : Nat) : Bool :=
  let op := opOf id
  let v := bytesOf id
  op.childrenLt id &&
  decide (v.length < 2048) &&
  dagOpBytesOk bytesOf id op &&
  (!op.isAI || (decide (8 ≤ v.length) &&
    !(decide (38 ≤ v.length) && (v.drop (v.length - 2) == [0x01#8, 0x00#8]))))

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

theorem packBytesKey_inj {a b : HwBytes}
    (ha : a.length < 2048) (hb : b.length < 2048)
    (heq : packBytesKey a = packBytesKey b) : a = b := by
  unfold packBytesKey at heq
  have hlen : a.length = b.length := by omega
  have hnat : bytesToNat a = bytesToNat b := by omega
  exact eq_of_bytesToNat_eq hlen hnat

def bytesBucketIdx (bs : HwBytes) : Nat :=
  match bs with
  | [] => 0
  | b :: _ => b.toNat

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

def endsWith0100 (bs : HwBytes) : Bool :=
  decide (2 ≤ bs.length) && (bs.drop (bs.length - 2) == [0x01#8, 0x00#8])

theorem dag_no_ai_0100_of_all {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
    (hall : (List.range dagSize).all (fun id => !(opOf id).isAI || !endsWith0100 (bytesOf id)) = true)
    {id : Nat} (hid : id < dagSize) (hai : (opOf id).isAI = true) :
    ¬ ([0x01#8, 0x00#8] <:+ bytesOf id) := by
  have hok := List.all_eq_true.mp hall id (List.mem_range.mpr hid)
  rw [hai, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hok
  rintro ⟨pfx, heq⟩
  have h2 : 2 ≤ (bytesOf id).length := by
    rw [← heq, List.length_append]; simp
  have hd : (bytesOf id).drop ((bytesOf id).length - 2) = [0x01#8, 0x00#8] := by
    rw [← heq]
    have hsub : (pfx ++ [0x01#8, 0x00#8]).length - 2 = pfx.length := by
      rw [List.length_append]; simp
    rw [hsub, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl pfx.length),
      List.nil_append, Nat.sub_self, List.drop_zero]
  unfold endsWith0100 at hok
  simp [h2, hd] at hok

def dagShape (opOf : Nat → DagOp) (dagSize id : Nat) : Bytes :=
  evalDagShapeAux opOf dagSize id

theorem dagShape_unfold {opOf : Nat → DagOp} {dagSize id : Nat}
    (htopo : ∀ i < dagSize, (opOf i).childrenLt i = true)
    (hid : id < dagSize) :
    dagShape opOf dagSize id = evalDagShapeAux opOf (dagSize + 1) id := by
  let opSafe : Nat → DagOp := fun i => if i < dagSize then opOf i else .lit []
  have htopoSafe : ∀ i, (opSafe i).childrenLt i = true := by
    intro i; dsimp only [opSafe]; split_ifs with hi
    · exact htopo i hi
    · rfl
  have heq : ∀ f j, j < dagSize → j < f → evalDagShapeAux opOf f j = evalDagShapeAux opSafe f j := by
    intro f; induction f with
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

def SafeEntry2 (dagSize : Nat) (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes)
    (pts : List Bytes) (x : Bytes × Bytes × HwBytes) : Prop :=
  (x.1 ∈ pts ∧ x.2.2.length < 8) ∨
  (assumedInjective x.1 = false ∧
    (x.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ x.2.2)) ∨
  (∃ id < dagSize, x.2.1 = dagShape opOf dagSize id ∧ x.2.2 = bytesOf id ∧
    (assumedInjective x.1 = true → (opOf id).isAI = true))

private theorem topo_of_nodes {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
    (hNodes : ∀ i < dagSize, dagNodeOk opOf bytesOf i = true) :
    ∀ i < dagSize, (opOf i).childrenLt i = true := by
  intro i hi
  have h := hNodes i hi
  unfold dagNodeOk at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem randTerm_eq_dagShape {dagSize : Nat} {opOf : Nat → DagOp} {bytesOf : Nat → HwBytes}
    (hNodes : ∀ i < dagSize, dagNodeOk opOf bytesOf i = true)
    {ts sz id : Nat} (hid : id < dagSize) (hop : opOf id = .rand ts sz) :
    randTerm ts sz = dagShape opOf dagSize id := by
  rw [dagShape_unfold (topo_of_nodes hNodes) hid]; simp only [evalDagShapeAux, hop]

theorem append_inj_right_len {α : Type} {l₁ r₁ l₂ r₂ : List α}
    (h : l₁ ++ r₁ = l₂ ++ r₂) (hr : r₁.length = r₂.length) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have hlen : (l₁ ++ r₁).length = (l₂ ++ r₂).length := congrArg List.length h
  rw [List.length_append, List.length_append, hr] at hlen
  exact List.append_inj h (Nat.add_right_cancel hlen)

private theorem paddedVarint_len_check :
    ((List.range 2048).all fun n =>
      (paddedVarint n 0).length == (if n < 128 then 1 else 2)) = true := by
  decide +kernel

private theorem paddedVarint_len_lt2048 {n : Nat} (hn : n < 2048) :
    (paddedVarint n 0).length = (if n < 128 then 1 else 2) :=
  beq_iff_eq.mp (List.all_eq_true.mp paddedVarint_len_check n (List.mem_range.mpr hn))

theorem trWireBytes_canonical_pq_inj {addr pq pq₀ : HwBytes} {f : WireFields}
    (hlen₀ : (trWireBytes addr canonicalVariation f pq₀).length < 2048)
    (heq : trWireBytes addr canonicalVariation f pq =
           trWireBytes addr canonicalVariation f pq₀) :
    pq = pq₀ := by
  have htot : (trWireBytes addr canonicalVariation f pq).length < 2048 := heq ▸ hlen₀
  rw [trWireBytes_canonical] at heq htot hlen₀
  rw [trWireBytes_canonical] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  have hmid := (append_inj_right_len (List.append_cancel_left heq) rfl).1
  have hpv42 : (paddedVarint 42 0).length = 1 := paddedVarint_len_lt2048 (by decide)
  by_cases hpq : pq = [] <;> by_cases hpq₀ : pq₀ = []
  · rw [hpq, hpq₀]
  · simp only [hpq, hpq₀, ↓reduceIte, encodeField] at hmid
    have h0 := congrArg List.length hmid
    simp only [List.length_nil, List.length_append, hpv42] at h0; omega
  · simp only [hpq, hpq₀, ↓reduceIte, encodeField] at hmid
    have h0 := congrArg List.length hmid
    simp only [List.length_nil, List.length_append, hpv42] at h0; omega
  · have hp_lt : pq.length < 2048 := by
      simp only [hpq, ↓reduceIte, List.length_append, encodeField] at htot; omega
    have hp₀_lt : pq₀.length < 2048 := by
      simp only [hpq₀, ↓reduceIte, List.length_append, encodeField] at hlen₀; omega
    simp only [hpq, hpq₀, ↓reduceIte, encodeField, List.append_assoc] at hmid
    have hvp := List.append_cancel_left hmid
    have hlen := congrArg List.length hvp
    rw [List.length_append, List.length_append,
        paddedVarint_len_lt2048 hp_lt, paddedVarint_len_lt2048 hp₀_lt] at hlen
    have hl_eq : pq.length = pq₀.length := by
      by_cases h1 : pq.length < 128 <;> by_cases h2 : pq₀.length < 128 <;>
        simp only [h1, h2, ↓reduceIte] at hlen <;> omega
    rw [hl_eq] at hvp
    exact List.append_cancel_left hvp

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs
