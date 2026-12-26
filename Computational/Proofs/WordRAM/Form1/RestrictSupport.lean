/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM

/-!
# Form-1 bridge: answer-restricted support

Untrusted. `supportWhere P oa` is the set of outcomes of `oa` along paths on which every `spec`
answer `a` to query `q` satisfies `P q a` (coins unrestricted). It has the same `construct` shape as
an answer-length-restricted support (`P q a := |encode ⟨q, a⟩| ≤ |encode q| + nAns`), and equals the
support after rerouting every query to the answer-restricted spec `specWhere spec P`
(`supportWhere_eq_support_simulateQ`), which is the form the T1 phase lemmas
(`PhaseSim.codeSpec_ramRunWithin_eq_sim`, generic in `impl`) are stated in.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.RestrictSupport

open OracleComp OracleSpec

variable {ι : Type} {spec : OracleSpec ι}

/-- The spec with answers restricted to `P`. -/
@[expose, reducible] def specWhere (spec : OracleSpec ι) (P : ∀ q : spec.Domain, spec.Range q → Prop) :
    OracleSpec ι :=
  fun q => {a : spec.Range q // P q a}

/-- Reroute every `spec` query to the restricted spec (coins unchanged) and forget the proof. -/
@[expose] def implWhere (P : ∀ q : spec.Domain, spec.Range q → Prop) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specWhere spec P)) :=
  QueryImpl.mk fun
  | .inl u => (query (spec := unifSpec + specWhere spec P) (.inl u) :
      OracleComp (unifSpec + specWhere spec P) (unifSpec.Range u))
  | .inr q => Subtype.val <$> (query (spec := unifSpec + specWhere spec P) (.inr q) :
      OracleComp (unifSpec + specWhere spec P) {a : spec.Range q // P q a})

/-- **Answer-restricted support.** -/
@[expose] def supportWhere (P : ∀ q : spec.Domain, spec.Range q → Prop) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) : Set α :=
  OracleComp.construct (C := fun _ => Set α)
    (fun a => {a})
    (fun t _ r => match t with
      | .inl _ => ⋃ u, r u
      | .inr q => ⋃ (a : spec.Range q) (_ : P q a), r a)
    oa

variable (P : ∀ q : spec.Domain, spec.Range q → Prop)

@[simp] theorem supportWhere_pure {α : Type} (a : α) :
    supportWhere P (pure a : OracleComp (unifSpec + spec) α) = {a} := rfl

/-- The restricted support is the support after rerouting to the restricted spec. -/
theorem supportWhere_eq_support_simulateQ {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportWhere P oa = support (simulateQ (implWhere P) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | q
    · change (⋃ v, supportWhere P (mx v)) = _
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        implWhere, support_bind, ih]
      ext x; simp
    · change (⋃ (a : spec.Range q) (_ : P q a), supportWhere P (mx a)) = _
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        implWhere, ih]
      ext x
      simp only [Set.mem_iUnion, mem_support_bind_iff, id, liftM, monadLift_self, exists_prop]
      have key : ∀ y : spec.Range q, y ∈ support (Subtype.val <$>
          (query (spec := unifSpec + specWhere spec P) (.inr q) :
            OracleComp (unifSpec + specWhere spec P) {a : spec.Range q // P q a})) ↔ P q y := by
        intro y
        rw [support_map]
        constructor
        · rintro ⟨⟨a, ha⟩, -, rfl⟩; exact ha
        · intro h; exact ⟨⟨y, h⟩, mem_support_query (spec := unifSpec + specWhere spec P) _ _, rfl⟩
      constructor
      · rintro ⟨a, ha, hx⟩; exact ⟨a, (key a).2 ha, hx⟩
      · rintro ⟨a, ha, hx⟩; exact ⟨a, (key a).1 ha, hx⟩

/-- The restricted support is contained in the raw support. -/
theorem supportWhere_subset_support {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportWhere P oa ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | q
    · change (⋃ v, supportWhere P (mx v)) ⊆ _
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨v, hv⟩ := hx
      rw [mem_support_bind_iff]
      exact ⟨v, by simp, ih v hv⟩
    · change (⋃ (a : spec.Range q) (_ : P q a), supportWhere P (mx a)) ⊆ _
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨a, -, hv⟩ := hx
      rw [mem_support_bind_iff]
      exact ⟨a, by simp, ih a hv⟩

/-- Monotonicity in the answer predicate. -/
theorem supportWhere_mono {P P' : ∀ q : spec.Domain, spec.Range q → Prop}
    (hPP : ∀ q a, P q a → P' q a) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportWhere P oa ⊆ supportWhere P' oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | q
    · change (⋃ v, supportWhere P (mx v)) ⊆ ⋃ v, supportWhere P' (mx v)
      exact Set.iUnion_mono fun v => ih v
    · change (⋃ (a : spec.Range q) (_ : P q a), supportWhere P (mx a)) ⊆
        ⋃ (a : spec.Range q) (_ : P' q a), supportWhere P' (mx a)
      intro x hx
      simp only [Set.mem_iUnion] at hx ⊢
      obtain ⟨a, ha, hv⟩ := hx
      exact ⟨a, hPP q a ha, ih a hv⟩

/-- With the trivial predicate, the restricted support is the raw support. -/
theorem supportWhere_true {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportWhere (fun _ _ => True) oa = support oa := by
  refine Set.Subset.antisymm (supportWhere_subset_support _ oa) ?_
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    rcases t with u | q
    · change _ ⊆ ⋃ v, supportWhere (fun _ _ => True) (mx v)
      intro x hx
      rw [mem_support_bind_iff] at hx
      obtain ⟨v, -, hv⟩ := hx
      exact Set.mem_iUnion.2 ⟨v, ih v hv⟩
    · change _ ⊆ ⋃ (a : spec.Range q) (_ : True), supportWhere (fun _ _ => True) (mx a)
      intro x hx
      rw [mem_support_bind_iff] at hx
      obtain ⟨a, -, hv⟩ := hx
      simp only [Set.mem_iUnion]
      exact ⟨a, trivial, ih a hv⟩

/-- Bind rule (membership form). -/
theorem mem_supportWhere_bind {α β : Type} {oa : OracleComp (unifSpec + spec) α}
    {f : α → OracleComp (unifSpec + spec) β} {y : β} :
    y ∈ supportWhere P (oa >>= f) ↔ ∃ x ∈ supportWhere P oa, y ∈ supportWhere P (f x) := by
  simp only [supportWhere_eq_support_simulateQ, simulateQ_bind, mem_support_bind_iff]

/-! ## The trusted answer-bounded support -/

section AnsLe

variable [_root_.MainSecurity.BitCodec spec.Domain]
  [_root_.MainSecurity.BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- The trusted `supportAnsLe nAns` is `supportWhere` at the short-answer predicate. -/
theorem supportAnsLe_eq_supportWhere (nAns : Nat) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) :
    _root_.MainSecurity.supportAnsLe (spec := spec) nAns oa =
      supportWhere (fun q a =>
        (_root_.MainSecurity.BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
          (_root_.MainSecurity.BitCodec.encode q).length + nAns) oa := rfl

/-- The trusted answer-bounded support is contained in the raw support. -/
theorem supportAnsLe_subset_support (nAns : Nat) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) :
    _root_.MainSecurity.supportAnsLe (spec := spec) nAns oa ⊆ support oa := by
  rw [supportAnsLe_eq_supportWhere]
  exact supportWhere_subset_support _ oa

end AnsLe

end Computational.Proofs.WordRAM.Form1.RestrictSupport
