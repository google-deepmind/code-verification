/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore

/-!
# Native Word-RAM Relocation, `RAMPhaseHaltsStep` Upgrade, and In-RAM Query Capping (`NativeRelocCap`)

Untrusted, proofs only (`0` `ReductionDsl` imports). Shared machine-level foundation for
`TransducerLink1` and `TransducerLink2`:

1. **Answer-bounded equivalence (`ShortAns`, `specAnsLe`, `restrictAnsLe`, `eqOnAnsLe`) and
   `supportAnsLe` bridge**:
   * `supportAnsLe_eq_support_restrictAnsLe`: identifies `OracleWordRAM.supportAnsLe` with
     `support (simulateQ (restrictAnsLe nAns) ·)`.
   * `supportAnsLe_nonempty`: non-emptiness of `supportAnsLe` whenever every query admits at least
     one `ShortAns` response (`ShortAnsNonempty`, witnessed by `default` on all protocol/primitive
     oracles).
2. **`RAMPhaseHalts` → `RAMPhaseHaltsStep` upgrade (`ramPhaseHaltsStep_of_ramPhaseHalts`)**:
   * Under `ShortAnsNonempty` and downward-closed `memOK`, endpoint phase halting (`RAMPhaseHalts`)
     directly upgrades to step-inductive halting (`RAMPhaseHaltsStep`, including `ramQueryPreOK`
     before every `.query` step) via monotonicity of `time`, `queries`, and `touched`.
3. **In-RAM query-counter soundness (`isQueryBoundP_ramRunWithin_of_cfgBudget`)**:
   * Any `RAMProgram` carrying a configuration invariant `Inv` and budget measure `B : RAMCfg r → ℕ`
     that never increases and strictly drops across `P`-queries satisfies syntactic `IsQueryBoundP`
     on **all** oracle trees (eliminating external `capQ` / `capQ₀` wrappers).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.NativeRelocCap

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCond RAMInstr RAMProgram RAMData RAMCfg RAMStep
  RAMMacros RAMSnapshot natToBits natFieldBits ramInstrBits ramProgramBits wordsFor packBits
  wordBits unpackWords writeWords ramStep ramInstrPreCost ramStepWithin ramRunWithin ramLoad
  ramRunPhase supportAnsLe RAMPhaseHalts evalOracleRAM evalRAMPhase)

/-! ## 1. Answer-bounded equivalence & `supportAnsLe` bridge -/

/-- Oracle answer `a` to query `q` fits within answer-bit allowance `nAns`. -/
@[expose, reducible] def ShortAns {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
    (BitCodec.encode q).length + nAns

/-- Every query `q : spec.Domain` admits at least one `ShortAns` response. -/
@[expose] def ShortAnsNonempty {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) : Prop :=
  ∀ q : spec.Domain, ∃ a : spec.Range q, ShortAns spec nAns q a

/-- Answer-restricted `OracleSpec` admitting only `ShortAns spec nAns q` responses. -/
@[expose, reducible] def specAnsLe {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) : OracleSpec ι :=
  fun q => { a : spec.Range q // ShortAns spec nAns q a }

/-- Reroute `unifSpec + spec` into `unifSpec + specAnsLe spec nAns`, forgetting subtype proofs. -/
@[expose] def restrictAnsLe {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specAnsLe spec nAns))
  | .inl u => (OracleSpec.query (spec := unifSpec + specAnsLe spec nAns) (.inl u) :
      OracleComp (unifSpec + specAnsLe spec nAns) (unifSpec.Range u))
  | .inr q => Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsLe spec nAns) (.inr q) :
      OracleComp (unifSpec + specAnsLe spec nAns) { a : spec.Range q // ShortAns spec nAns q a })

/-- Answer-bounded equivalence of two `OracleComp (unifSpec + spec)` computations. -/
@[expose] def eqOnAnsLe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) {α : Type} (oa₁ oa₂ : OracleComp (unifSpec + spec) α) : Prop :=
  simulateQ (restrictAnsLe (spec := spec) nAns) oa₁ =
    simulateQ (restrictAnsLe (spec := spec) nAns) oa₂

theorem eqOnAnsLe.refl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    eqOnAnsLe (spec := spec) nAns oa oa := rfl

theorem eqOnAnsLe.symm {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {nAns : ℕ} {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (h : eqOnAnsLe (spec := spec) nAns oa₁ oa₂) :
    eqOnAnsLe (spec := spec) nAns oa₂ oa₁ := Eq.symm h

theorem eqOnAnsLe.trans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {nAns : ℕ} {α : Type} {oa₁ oa₂ oa₃ : OracleComp (unifSpec + spec) α}
    (h₁ : eqOnAnsLe (spec := spec) nAns oa₁ oa₂)
    (h₂ : eqOnAnsLe (spec := spec) nAns oa₂ oa₃) :
    eqOnAnsLe (spec := spec) nAns oa₁ oa₃ := Eq.trans h₁ h₂

/-- `OracleWordRAM.supportAnsLe` coincides with the `support` of `simulateQ (restrictAnsLe nAns)`. -/
theorem supportAnsLe_eq_support_restrictAnsLe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportAnsLe (spec := spec) nAns oa =
      support (simulateQ (restrictAnsLe (spec := spec) nAns) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      change ({x} : Set α) = support (simulateQ (restrictAnsLe (spec := spec) nAns) (pure x))
      simp
  | query_bind t mx ih =>
      rcases t with u | q
      · change (⋃ v, supportAnsLe (spec := spec) nAns (mx v)) = _
        simp [restrictAnsLe, ih]
      · change (⋃ (r : spec.Range q) (_ : ShortAns spec nAns q r),
            supportAnsLe (spec := spec) nAns (mx r)) = _
        simp [restrictAnsLe, ih]
        ext z
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨r, hr, hz⟩; exact ⟨⟨r, hr⟩, hz⟩
        · rintro ⟨⟨r, hr⟩, hz⟩; exact ⟨r, hr, hz⟩

theorem eqOnAnsLe.bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {nAns : ℕ} {α β : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    {f₁ f₂ : α → OracleComp (unifSpec + spec) β}
    (h : eqOnAnsLe (spec := spec) nAns oa₁ oa₂)
    (hf : ∀ a ∈ supportAnsLe (spec := spec) nAns oa₁, eqOnAnsLe (spec := spec) nAns (f₁ a) (f₂ a)) :
    eqOnAnsLe (spec := spec) nAns (oa₁ >>= f₁) (oa₂ >>= f₂) := by
  unfold eqOnAnsLe at h ⊢
  rw [simulateQ_bind, simulateQ_bind, ← h]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun a ha => hf a ?_
  rw [supportAnsLe_eq_support_restrictAnsLe]
  exact ha

theorem supportAnsLe_bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) {α β : Type} (oa : OracleComp (unifSpec + spec) α)
    (f : α → OracleComp (unifSpec + spec) β) :
    supportAnsLe (spec := spec) nAns (oa >>= f) =
      ⋃ a ∈ supportAnsLe (spec := spec) nAns oa, supportAnsLe (spec := spec) nAns (f a) := by
  simp only [supportAnsLe_eq_support_restrictAnsLe, simulateQ_bind, support_bind]

theorem supportAnsLe_map {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + spec) α) :
    supportAnsLe (spec := spec) nAns (f <$> oa) = f '' supportAnsLe (spec := spec) nAns oa := by
  simp only [supportAnsLe_eq_support_restrictAnsLe, simulateQ_map, support_map]

theorem supportAnsLe_subset_support {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportAnsLe (spec := spec) nAns oa ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
      change ({x} : Set α) ⊆ support (pure x)
      simp
  | query_bind t mx ih =>
      rcases t with u | q
      · change (⋃ v, supportAnsLe (spec := spec) nAns (mx v)) ⊆ _
        intro z hz
        rw [Set.mem_iUnion] at hz
        obtain ⟨v, hv⟩ := hz
        rw [support_bind]
        exact Set.mem_iUnion.2 ⟨v, Set.mem_iUnion.2 ⟨by simp, ih v hv⟩⟩
      · change (⋃ (r : spec.Range q) (_ : ShortAns spec nAns q r),
            supportAnsLe (spec := spec) nAns (mx r)) ⊆ _
        intro z hz
        simp only [Set.mem_iUnion, exists_prop] at hz
        obtain ⟨r, _, hr⟩ := hz
        rw [support_bind]
        exact Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨by simp, ih r hr⟩⟩

theorem supportAnsLe_nonempty {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {nAns : ℕ} (hNE : ShortAnsNonempty spec nAns)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    (supportAnsLe (spec := spec) nAns oa).Nonempty := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact ⟨x, by change x ∈ ({x} : Set α); simp⟩
  | query_bind t mx ih =>
      rcases t with u | q
      · obtain ⟨z, hz⟩ := ih ((0 : Fin (u + 1)) : (unifSpec + spec).Range (.inl u))
        exact ⟨z, by
          change z ∈ ⋃ v, supportAnsLe (spec := spec) nAns (mx v)
          exact Set.mem_iUnion.2 ⟨(0 : Fin (u + 1)), hz⟩⟩
      · obtain ⟨r₀, hr₀⟩ := hNE q
        obtain ⟨z, hz⟩ := ih r₀
        exact ⟨z, by
          change z ∈ ⋃ (r : spec.Range q) (_ : ShortAns spec nAns q r),
            supportAnsLe (spec := spec) nAns (mx r)
          exact Set.mem_iUnion.2 ⟨r₀, Set.mem_iUnion.2 ⟨hr₀, hz⟩⟩⟩

/-- Every non-coin query emitted by `oa` along every branch encodes in at most `n` bits. -/
@[expose] def AllQueriesFit {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain] (n : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + G) α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => match q with
      | .inl _ => ∀ u, r u
      | .inr t => (BitCodec.encode t).length ≤ n ∧ ∀ u, r u)
    oa

/-! ## 2. Monotonicity of `ramStep` / `ramRunWithin` & `RAMPhaseHaltsStep` upgrade -/

/-- Pre-query resource guard when `p[c.pc]?` is `.query ptr len _ _`. -/
@[expose] def ramQueryPreOK {r : ℕ} (w : ℕ) (p : RAMProgram r) (Q S : ℕ)
    (memOK : Finset ℕ → Prop) (c : RAMCfg r) : Prop :=
  match p[c.pc]? with
  | some (.query ptr len _ _) =>
      let a := c.data.regs ptr
      let nw := wordsFor w (c.data.regs len)
      c.queries + 1 ≤ Q ∧
      (c.touched ∪ Finset.Ico a (a + nw)).card ≤ S ∧
      memOK (c.touched ∪ Finset.Ico a (a + nw))
  | _ => True

/-- Step-inductive halting certificate along `supportAnsLe nAns` branches (`RAMMacros.none`). -/
@[expose] def ramRunHalts {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S nAns : ℕ)
    (memOK : Finset ℕ → Prop) (post : List Bool → RAMSnapshot r → Prop) :
    ℕ → RAMCfg r → Prop
  | 0, _ => False
  | fuel + 1, c =>
      c.time ≤ maxTime ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧ memOK c.touched ∧
      ramQueryPreOK w p Q S memOK c ∧
      ∀ st ∈ supportAnsLe (spec := spec) nAns (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .fault => False
        | .next c' => ramRunHalts spec w p maxTime Q S nAns memOK post fuel c'
        | .halt out c' =>
            c'.time ≤ maxTime ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
            memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩

/-- Phase-level step-inductive halting obligation from `snap` on input bits `bs`. -/
@[expose] def RAMPhaseHaltsStep {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S nAns : ℕ)
    (memOK : Finset ℕ → Prop) (post : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∃ c₀, ramLoad w snap bs = some c₀ ∧
    ramRunHalts spec w p T Q S nAns memOK post T c₀

theorem ramStep_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {M : RAMMacros} {p : RAMProgram r} {c : RAMCfg r}
    {st : RAMStep r} (hst : st ∈ support (ramStep (spec := spec) w M p c)) :
    (∀ c', st = .next c' → c.time ≤ c'.time ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) ∧
    (∀ out c', st = .halt out c' →
      c.time ≤ c'.time ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) := by
  unfold ramStep at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst; subst hst; simp
  · rw [hp] at hst
    cases instr with
    | const d v =>
        dsimp only at hst
        split_ifs at hst <;> simp only [support_pure, Set.mem_singleton_iff] at hst <;>
          subst hst <;> simp
    | copy d s =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        subst hst; simp
    | bin f d i j =>
        dsimp only at hst
        split_ifs at hst <;> simp only [support_pure, Set.mem_singleton_iff] at hst <;>
          subst hst <;> simp
    | load d a =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        subst hst
        refine ⟨fun c' h => ?_, by simp⟩
        cases h; dsimp only; exact ⟨by omega, le_rfl, Finset.subset_insert _ _⟩
    | store a s =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        subst hst
        refine ⟨fun c' h => ?_, by simp⟩
        cases h; dsimp only; exact ⟨by omega, le_rfl, Finset.subset_insert _ _⟩
    | jump t =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        subst hst; simp
    | branch cnd t =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        subst hst; simp
    | rand d s =>
        dsimp only at hst
        rw [mem_support_bind_iff] at hst
        obtain ⟨v, -, hv⟩ := hst
        split_ifs at hv <;> simp only [support_pure, Set.mem_singleton_iff] at hv <;>
          subst hv <;> simp
    | query ptr len out outLen =>
        dsimp only at hst
        split_ifs at hst
        · split at hst
          · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp
          · rw [mem_support_bind_iff] at hst
            obtain ⟨ans, -, hans⟩ := hst
            split_ifs at hans
            · simp only [support_pure, Set.mem_singleton_iff] at hans
              subst hans
              refine ⟨fun c' h => ?_, by simp⟩
              cases h; dsimp only
              exact ⟨by omega, by omega,
                Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left⟩
            · simp only [support_pure, Set.mem_singleton_iff] at hans; subst hans; simp
        · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp
    | «macro» id ptr len out outLen =>
        dsimp only at hst
        split_ifs at hst
        · rw [mem_support_bind_iff] at hst
          obtain ⟨mb, -, hmb⟩ := hst
          cases mb with
          | none => simp only [support_pure, Set.mem_singleton_iff] at hmb; subst hmb; simp
          | some bits =>
              dsimp only at hmb
              split_ifs at hmb
              · simp only [support_pure, Set.mem_singleton_iff] at hmb
                subst hmb
                refine ⟨fun c' h => ?_, by simp⟩
                cases h; dsimp only
                exact ⟨by omega, le_rfl,
                  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left⟩
              · simp only [support_pure, Set.mem_singleton_iff] at hmb; subst hmb; simp
        · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp
    | halt ptr len =>
        dsimp only at hst
        split_ifs at hst
        · simp only [support_pure, Set.mem_singleton_iff] at hst
          subst hst
          refine ⟨by simp, fun out c' h => ?_⟩
          cases h; dsimp only
          exact ⟨by omega, le_rfl, Finset.subset_union_left⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp

theorem ramStepWithin_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} {c : RAMCfg r}
    {st : RAMStep r} (hst : st ∈ support (ramStepWithin (spec := spec) w M maxTime p c)) :
    (∀ c', st = .next c' → c.time ≤ c'.time ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) ∧
    (∀ out c', st = .halt out c' →
      c.time ≤ c'.time ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) := by
  unfold ramStepWithin at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst; subst hst; simp
  · simp only [hp] at hst
    split_ifs at hst
    · rw [mem_support_bind_iff] at hst
      obtain ⟨s, hs0, hs1⟩ := hst
      have hm := ramStep_mono hs0
      cases s with
      | next c₁ =>
          dsimp only at hs1
          split_ifs at hs1 <;> simp only [support_pure, Set.mem_singleton_iff] at hs1 <;>
            subst hs1
          · exact ⟨fun c' h => by cases h; exact hm.1 c₁ rfl, by simp⟩
          · simp
      | halt out c₁ =>
          dsimp only at hs1
          split_ifs at hs1 <;> simp only [support_pure, Set.mem_singleton_iff] at hs1 <;>
            subst hs1
          · exact ⟨by simp, fun o' c' h => by cases h; exact hm.2 out c₁ rfl⟩
          · simp
      | fault =>
          simp only [support_pure, Set.mem_singleton_iff] at hs1; subst hs1; simp
    · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp

theorem ramRunWithin_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} :
    ∀ {fuel : ℕ} {c c_end : RAMCfg r} {out : List Bool},
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w M p maxTime fuel c) →
      c.time ≤ c_end.time ∧ c.queries ≤ c_end.queries ∧ c.touched ⊆ c_end.touched
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, c_end, out, h => by
      simp only [ramRunWithin, mem_support_bind_iff] at h
      obtain ⟨st, hst, hcont⟩ := h
      have hm := ramStepWithin_mono hst
      cases st with
      | next c' =>
          obtain ⟨ht1, hq1, hs1⟩ := hm.1 c' rfl
          obtain ⟨ht2, hq2, hs2⟩ := ramRunWithin_mono hcont
          exact ⟨le_trans ht1 ht2, le_trans hq1 hq2, Finset.Subset.trans hs1 hs2⟩
      | halt o' c' =>
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hcont
          rcases hcont with ⟨rfl, rfl⟩
          exact hm.2 out c_end rfl
      | fault => simp at hcont

private theorem mem_supportAnsLe_query_inr_bind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {nAns : ℕ} {α : Type} (q : spec.Domain) (a₀ : spec.Range q) (ha₀ : ShortAns spec nAns q a₀)
    (k : spec.Range q → OracleComp (unifSpec + spec) α) {z : α}
    (hz : z ∈ supportAnsLe (spec := spec) nAns (k a₀)) :
    z ∈ supportAnsLe (spec := spec) nAns
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= k) := by
  change z ∈ ⋃ (a : spec.Range q) (_ : ShortAns spec nAns q a), supportAnsLe (spec := spec) nAns (k a)
  exact Set.mem_iUnion.2 ⟨a₀, Set.mem_iUnion.2 ⟨ha₀, hz⟩⟩

private theorem query_step_has_short_next {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime nAns : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ptr len outR outLen : Fin r}
    (hNE : ShortAnsNonempty spec nAns)
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hNoFault : RAMStep.fault ∉
      supportAnsLe (spec := spec) nAns (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    ∃ c₁, RAMStep.next c₁ ∈
        supportAnsLe (spec := spec) nAns (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) ∧
      c₁.queries = c.queries + 1 ∧
      c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ⊆
        c₁.touched := by
  by_contra hContra
  apply hNoFault
  unfold ramStepWithin
  simp only [hp]
  split_ifs with hpre
  · unfold ramStep
    simp only [hp]
    split_ifs with hFitsA
    · cases hDec : BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
      | none =>
          simp only [pure_bind]
          change RAMStep.fault ∈ ({RAMStep.fault} : Set _); simp
      | some qr =>
          obtain ⟨a₀, ha₀⟩ := hNE qr.1
          rw [bind_assoc]
          refine mem_supportAnsLe_query_inr_bind qr.1 a₀ ha₀ _ ?_
          split_ifs with hFitsOut
          · simp only [pure_bind]
            split_ifs with hTimeOut
            · exfalso
              apply hContra
              let bits₀ := BitCodec.encode (⟨qr.1, a₀⟩ : Σ q' : spec.Domain, spec.Range q')
              let ws₀ := packBits w bits₀
              let c₁ : RAMCfg r :=
                { pc := c.pc + 1
                  data := ⟨Function.update c.data.regs outLen bits₀.length,
                    writeWords c.data.mem (c.data.regs outR) ws₀⟩
                  time := c.time + 1 + wordsFor w (c.data.regs len) + ws₀.length
                  queries := c.queries + 1
                  touched := c.touched ∪
                    Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                    Finset.Ico (c.data.regs outR) (c.data.regs outR + ws₀.length) }
              refine ⟨c₁, ?_, rfl, Finset.subset_union_left⟩
              unfold ramStepWithin ramStep
              simp only [hp, hpre, ite_true, hFitsA, hDec, bind_assoc]
              refine mem_supportAnsLe_query_inr_bind qr.1 a₀ ha₀ _ ?_
              simp only [hFitsOut, and_self, ite_true, pure_bind, hTimeOut]
              exact Set.mem_singleton _
            · change RAMStep.fault ∈ ({RAMStep.fault} : Set _); simp
          · simp only [pure_bind]
            change RAMStep.fault ∈ ({RAMStep.fault} : Set _); simp
    · simp only [pure_bind]
      change RAMStep.fault ∈ ({RAMStep.fault} : Set _); simp
  · change RAMStep.fault ∈ ({RAMStep.fault} : Set _); simp

theorem ramRunHalts_of_supportAnsLe {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime Q S nAns : ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hNE : ShortAnsNonempty spec nAns)
    (hMemDown : ∀ {s₁ s₂ : Finset ℕ}, s₁ ⊆ s₂ → memOK s₂ → memOK s₁) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      (∀ o ∈ supportAnsLe (spec := spec) nAns
          (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c),
        ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ maxTime ∧ c_end.queries ≤ Q ∧
          c_end.touched.card ≤ S ∧ post out ⟨c_end.data, c_end.touched⟩ ∧ memOK c_end.touched) →
      ramRunHalts spec w p maxTime Q S nAns memOK post fuel c
  | 0, c, h => by
      have hNone : (none : Option (List Bool × RAMCfg r)) ∈
          supportAnsLe (spec := spec) nAns
            (ramRunWithin (spec := spec) w RAMMacros.none p maxTime 0 c) := by
        change none ∈ ({none} : Set _)
        simp
      obtain ⟨_, _, hEq, -⟩ := h none hNone
      cases hEq
  | fuel + 1, c, h => by
      obtain ⟨o₀, ho₀⟩ := supportAnsLe_nonempty hNE
        (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c)
      obtain ⟨out₀, c_end₀, rfl, ht₀, hq₀, hs₀, -, hm₀⟩ := h o₀ ho₀
      have hSub₀ := supportAnsLe_subset_support nAns _ ho₀
      obtain ⟨hct, hcq, hcs⟩ := ramRunWithin_mono hSub₀
      have hNoFault : RAMStep.fault ∉ supportAnsLe (spec := spec) nAns
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
        intro hf
        have hNone : (none : Option (List Bool × RAMCfg r)) ∈ supportAnsLe (spec := spec) nAns
            (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c) := by
          simp only [ramRunWithin]
          rw [supportAnsLe_bind]
          exact Set.mem_iUnion.2 ⟨.fault, Set.mem_iUnion.2 ⟨hf, by
            change none ∈ ({none} : Set _); simp⟩⟩
        obtain ⟨_, _, hEq, -⟩ := h none hNone
        cases hEq
      have hPreOK : ramQueryPreOK w p Q S memOK c := by
        unfold ramQueryPreOK
        rcases hp : p[c.pc]? with _ | instr
        · trivial
        · cases instr with
          | query ptr len outR outLen =>
              obtain ⟨c₁, hc₁, hq₁, hSub₁⟩ := query_step_has_short_next hNE hp hNoFault
              obtain ⟨o₁, ho₁⟩ := supportAnsLe_nonempty hNE
                (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c₁)
              have ho₁_all : o₁ ∈ supportAnsLe (spec := spec) nAns
                  (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c) := by
                simp only [ramRunWithin]
                rw [supportAnsLe_bind]
                exact Set.mem_iUnion.2 ⟨.next c₁, Set.mem_iUnion.2 ⟨hc₁, ho₁⟩⟩
              obtain ⟨out₁, c_end₁, rfl, -, hq_end₁, hs_end₁, -, hm_end₁⟩ := h o₁ ho₁_all
              obtain ⟨-, hq_m₁, hs_m₁⟩ :=
                ramRunWithin_mono (supportAnsLe_subset_support nAns _ ho₁)
              have hSubTot := Finset.Subset.trans hSub₁ hs_m₁
              exact ⟨by omega,
                le_trans (Finset.card_le_card hSubTot) hs_end₁,
                hMemDown hSubTot hm_end₁⟩
          | _ => trivial
      refine ⟨le_trans hct ht₀, le_trans hcq hq₀,
        le_trans (Finset.card_le_card hcs) hs₀, hMemDown hcs hm₀, hPreOK, ?_⟩
      intro st hst
      cases st with
      | fault => exact hNoFault hst
      | next c' =>
          refine ramRunHalts_of_supportAnsLe spec hNE hMemDown fun o ho => h o ?_
          simp only [ramRunWithin]
          rw [supportAnsLe_bind]
          exact Set.mem_iUnion.2 ⟨.next c', Set.mem_iUnion.2 ⟨hst, ho⟩⟩
      | halt out c' =>
          have hSome : some (out, c') ∈ supportAnsLe (spec := spec) nAns
              (ramRunWithin (spec := spec) w RAMMacros.none p maxTime (fuel + 1) c) := by
            simp only [ramRunWithin]
            rw [supportAnsLe_bind]
            exact Set.mem_iUnion.2 ⟨.halt out c', Set.mem_iUnion.2 ⟨hst, by
              change some (out, c') ∈ ({some (out, c')} : Set _); simp⟩⟩
          obtain ⟨out', c_end', hEq, ht', hq', hs', hp', hm'⟩ := h _ hSome
          cases hEq
          exact ⟨ht', hq', hs', hm', hp'⟩

/-! ## 3. Syntactic in-RAM per-class query counter theorem (`CfgQueryBudget`) -/

/-- Lift a `spec.Domain → Bool` query classifier to `(unifSpec + spec).Domain → Bool` (coins `false`). -/
@[expose] def liftPred {ι : Type} (P : ι → Bool) : ℕ ⊕ ι → Bool
  | .inl _ => false
  | .inr q => P q

/-- Invariant-guided configuration query-budget contract for `p` (`RAMMacros.none`):
on every `Inv`-reachable configuration `c`, `B` never increases across `.next` transitions, and
whenever `c` executes a non-faulting `.query` whose decoded query `q` satisfies `P q = true`,
`1 ≤ B c` and every resulting `.next c'` has `B c' + 1 ≤ B c`. -/
structure CfgQueryBudget {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ)
    (P : spec.Domain → Bool) (Inv : RAMCfg r → Prop) (B : RAMCfg r → ℕ) : Prop where
  inv_next :
    ∀ {c c' : RAMCfg r}, Inv c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
      Inv c'
  budget_mono :
    ∀ {c c' : RAMCfg r}, Inv c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
      B c' ≤ B c
  query_dec :
    ∀ {c : RAMCfg r} {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool},
      Inv c →
      p[c.pc]? = some (.query ptr len outR outLen) →
      c.time + ramInstrPreCost w RAMMacros.none (.query ptr len outR outLen) c.data.regs ≤ maxTime →
      Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) →
      BitCodec.decode (α := spec.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem) →
      P q = true →
      1 ≤ B c ∧
      ∀ {c' : RAMCfg r},
        RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
        B c' + 1 ≤ B c

theorem isQueryBoundP_mono_nat {ι : Type} {T : OracleSpec ι} {α : Type}
    {X : OracleComp T α} {P : ι → Prop} [DecidablePred P] {n₁ n₂ : ℕ}
    (h : IsQueryBoundP X P n₁) (hle : n₁ ≤ n₂) : IsQueryBoundP X P n₂ := by
  induction X using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => simp
  | query_bind i mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h ⊢
      refine ⟨h.1.imp_right fun hn => by omega, fun u => ih u (h.2 u) ?_⟩
      split_ifs <;> omega

private theorem isQueryBoundP_stepQuery_bind {ι : Type} {T : OracleSpec ι} {α : Type}
    (i : ι) (mx : T.Range i → OracleComp T α) (P : ι → Prop) [DecidablePred P] (n : ℕ)
    (h : (¬ P i ∨ 0 < n) ∧ ∀ u, IsQueryBoundP (mx u) P (if P i then n - 1 else n)) :
    IsQueryBoundP ((OracleSpec.query (spec := T) i : OracleComp T (T.Range i)) >>= mx) P n := by
  change IsQueryBoundP (liftM (T.query i) >>= mx) P n
  exact (isQueryBoundP_query_bind_iff _ _ _ _).2 h

theorem isQueryBoundP_ramRunWithin_of_cfgBudget {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}
    {P : spec.Domain → Bool} {Inv : RAMCfg r → Prop} {B : RAMCfg r → ℕ}
    (hB : CfgQueryBudget spec w p maxTime P Inv B) :
    ∀ (fuel : ℕ) {c : RAMCfg r}, Inv c →
      IsQueryBoundP (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c)
        (fun t => liftPred P t = true) (B c)
  | 0, _, _ => by simp [ramRunWithin]
  | fuel + 1, c, hInv => by
      simp only [ramRunWithin]
      have hNextB : ∀ c' : RAMCfg r,
          RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) →
          IsQueryBoundP (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c')
            (fun t => liftPred P t = true) (B c) := fun c' hst =>
        isQueryBoundP_mono_nat
          (isQueryBoundP_ramRunWithin_of_cfgBudget hB fuel (hB.inv_next hInv hst))
          (hB.budget_mono hInv hst)
      unfold ramStepWithin
      rcases hp : p[c.pc]? with _ | instr
      · simp
      · dsimp only
        split_ifs with hpre
        · cases instr with
          | const d v =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hF
              · simp only [pure_bind]; split_ifs with hT
                · simp only [pure_bind]; apply hNextB
                  unfold ramStepWithin ramStep; simp [hp, hpre, hF, hT]
                · simp
              · simp
          | copy d s =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              split_ifs with hT
              · simp only [pure_bind]; apply hNextB
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · simp
          | bin f d i j =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hF
              · simp only [pure_bind]; split_ifs with hT
                · simp only [pure_bind]; apply hNextB
                  unfold ramStepWithin ramStep; simp [hp, hpre, hF, hT]
                · simp
              · simp
          | load d a =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              split_ifs with hT
              · simp only [pure_bind]; apply hNextB
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · simp
          | store a s =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              split_ifs with hT
              · simp only [pure_bind]; apply hNextB
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · simp
          | jump t =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              split_ifs with hT
              · simp only [pure_bind]; apply hNextB
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · simp
          | branch cnd t =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              by_cases hT : c.time + 1 ≤ maxTime
              · simp only [hT, ite_true, pure_bind]; apply hNextB
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · simp [hT]
          | rand d s =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, bind_assoc]
              refine isQueryBoundP_stepQuery_bind (T := unifSpec + spec) (Sum.inl (c.data.regs s)) _ _ _
                ⟨Or.inl (by simp [liftPred]), fun v => ?_⟩
              simp only [liftPred, Bool.false_eq_true, ↓reduceIte]
              split_ifs with hF
              · simp only [pure_bind]; split_ifs with hT
                · simp only [pure_bind]; apply hNextB
                  unfold ramStepWithin ramStep
                  simp only [hp, hpre, ite_true, bind_assoc, mem_support_bind_iff]
                  exact ⟨v, by simp, by simp [hF, hT]⟩
                · simp
              · simp
          | query ptr len outR outLen =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hFA
              · cases hDec : BitCodec.decode (α := spec.Domain)
                    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                | none => simp
                | some qr =>
                    simp only [bind_assoc]
                    cases hPq : P qr.1 with
                    | false =>
                        refine isQueryBoundP_stepQuery_bind (T := unifSpec + spec) (Sum.inr qr.1) _ _ _
                          ⟨Or.inl (by simp [liftPred, hPq]), fun ans => ?_⟩
                        simp only [liftPred, hPq, Bool.false_eq_true, ↓reduceIte]
                        split_ifs with hFO
                        · simp only [pure_bind]; split_ifs with hT
                          · simp only [pure_bind]; apply hNextB
                            unfold ramStepWithin ramStep
                            simp only [hp, hpre, ite_true, hFA, hDec, bind_assoc,
                              mem_support_bind_iff]
                            exact ⟨ans, by simp, by simp [hFO, hT]⟩
                          · simp
                        · simp
                    | true =>
                        obtain ⟨hPos, hDecB⟩ := hB.query_dec hInv hp hpre hFA hDec hPq
                        refine isQueryBoundP_stepQuery_bind (T := unifSpec + spec) (Sum.inr qr.1) _ _ _
                          ⟨Or.inr hPos, fun ans => ?_⟩
                        simp only [liftPred, hPq, ↓reduceIte]
                        split_ifs with hFO
                        · simp only [pure_bind]; split_ifs with hT
                          · simp only [pure_bind]
                            let bits := BitCodec.encode (⟨qr.1, ans⟩ : Σ q' : spec.Domain, spec.Range q')
                            let ws := packBits w bits
                            let c₁ : RAMCfg r :=
                              { pc := c.pc + 1
                                data := ⟨Function.update c.data.regs outLen bits.length,
                                  writeWords c.data.mem (c.data.regs outR) ws⟩
                                time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                                queries := c.queries + 1
                                touched := c.touched ∪
                                  Finset.Ico (c.data.regs ptr)
                                    (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                                  Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                            have hNext : RAMStep.next c₁ ∈ support
                                (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
                              unfold ramStepWithin ramStep
                              simp only [hp, hpre, ite_true, hFA, hDec, bind_assoc,
                                mem_support_bind_iff]
                              exact ⟨ans, by simp, by simp [hFO, hT, c₁, ws, bits]⟩
                            have hLe : B c₁ ≤ B c - 1 := by
                              have := hDecB hNext
                              omega
                            exact isQueryBoundP_mono_nat
                              (isQueryBoundP_ramRunWithin_of_cfgBudget hB fuel
                                (hB.inv_next hInv hNext))
                              hLe
                          · simp
                        · simp
              · simp
          | «macro» id ptr len outR outLen =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hFA <;> simp [RAMMacros.none]
          | halt ptr len =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs with hFA
              · simp only [pure_bind]; split_ifs <;> simp
              · simp
        · simp

theorem isQueryBoundP_ramRunPhase_of_cfgBudget {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T cap : ℕ} {p : RAMProgram r}
    {P : spec.Domain → Bool} {Inv : RAMCfg r → Prop} {B : RAMCfg r → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hB : CfgQueryBudget spec w p T P Inv B)
    (hInit : ∀ c₀, ramLoad w snap bs = some c₀ → Inv c₀ ∧ B c₀ ≤ cap) :
    IsQueryBoundP (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs)
      (fun t => liftPred P t = true) cap := by
  unfold ramRunPhase
  cases hL : ramLoad w snap bs with
  | none => simp
  | some c₀ =>
      obtain ⟨hI, hCap⟩ := hInit c₀ hL
      exact isQueryBoundP_mono_nat (isQueryBoundP_ramRunWithin_of_cfgBudget hB T hI) hCap

theorem isQueryBoundP_evalRAMPhase_of_cfgBudget {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T cap : ℕ} {p : RAMProgram r}
    {P : spec.Domain → Bool} {Inv : RAMCfg r → Prop} {B : RAMCfg r → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hB : CfgQueryBudget spec w p T P Inv B)
    (hInit : ∀ c₀, ramLoad w snap bs = some c₀ → Inv c₀ ∧ B c₀ ≤ cap) :
    IsQueryBoundP (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)
      (fun t => liftPred P t = true) cap := by
  unfold evalRAMPhase
  refine isQueryBoundP_mono_nat
    (isQueryBoundP_bind (n := cap) (m := 0)
      (isQueryBoundP_ramRunPhase_of_cfgBudget hB hInit) ?_)
    (Nat.add_zero _).le
  intro o _
  cases o <;> simp

theorem isQueryBoundP_evalOracleRAM_of_cfgBudget {ι : Type} {spec : OracleSpec ι}
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T cap : ℕ} {p : RAMProgram r} {dOut : Out} {x : In}
    {P : spec.Domain → Bool} {Inv : RAMCfg r → Prop} {B : RAMCfg r → ℕ}
    (hB : CfgQueryBudget spec w p T P Inv B)
    (hInit : ∀ c₀, ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀ →
      Inv c₀ ∧ B c₀ ≤ cap) :
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x)
      (fun t => liftPred P t = true) cap := by
  unfold evalOracleRAM
  refine isQueryBoundP_mono_nat
    (isQueryBoundP_bind (n := cap) (m := 0)
      (isQueryBoundP_ramRunPhase_of_cfgBudget hB hInit) ?_)
    (Nat.add_zero _).le
  intro o _
  cases o with
  | none => simp
  | some oc =>
      dsimp only
      split <;> simp

/-! ## 4. Fuel-free execution engine (`ramExec`) -/

theorem ramInstrPreCost_pos {r : ℕ} (w : ℕ) (M : RAMMacros) (instr : RAMInstr r)
    (regs : Fin r → ℕ) : 1 ≤ ramInstrPreCost w M instr regs := by
  cases instr <;> (simp [ramInstrPreCost]; try omega)

theorem ramStep_next_time_gt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {M : RAMMacros} {p : RAMProgram r} {c c' : RAMCfg r}
    (hst : RAMStep.next c' ∈ support (ramStep (spec := spec) w M p c)) :
    c.time + 1 ≤ c'.time := by
  unfold ramStep at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst
  · rw [hp] at hst
    cases instr with
    | const d v =>
        dsimp only at hst
        split_ifs at hst <;> simp only [support_pure, Set.mem_singleton_iff] at hst <;>
          (cases hst; try (dsimp only; omega))
    | copy d s =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        cases hst; dsimp only; omega
    | bin f d i j =>
        dsimp only at hst
        split_ifs at hst <;> simp only [support_pure, Set.mem_singleton_iff] at hst <;>
          (cases hst; try (dsimp only; omega))
    | load d a =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        cases hst; dsimp only; omega
    | store a s =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        cases hst; dsimp only; omega
    | jump t =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        cases hst; dsimp only; omega
    | branch cnd t =>
        dsimp only at hst
        simp only [support_pure, Set.mem_singleton_iff] at hst
        cases hst; dsimp only; omega
    | rand d s =>
        dsimp only at hst
        rw [mem_support_bind_iff] at hst
        obtain ⟨v, -, hv⟩ := hst
        split_ifs at hv <;> simp only [support_pure, Set.mem_singleton_iff] at hv <;>
          (cases hv; try (dsimp only; omega))
    | query ptr len out outLen =>
        dsimp only at hst
        split_ifs at hst
        · split at hst
          · simp at hst
          · rw [mem_support_bind_iff] at hst
            obtain ⟨ans, -, hans⟩ := hst
            split_ifs at hans <;> simp only [support_pure, Set.mem_singleton_iff] at hans <;>
              (cases hans; try (dsimp only; omega))
        · simp at hst
    | «macro» id ptr len out outLen =>
        dsimp only at hst
        split_ifs at hst
        · rw [mem_support_bind_iff] at hst
          obtain ⟨mb, -, hmb⟩ := hst
          cases mb with
          | none => simp at hmb
          | some bits =>
              dsimp only at hmb
              split_ifs at hmb <;> simp only [support_pure, Set.mem_singleton_iff] at hmb <;>
                (cases hmb; try (dsimp only; omega))
        · simp at hst
    | halt ptr len =>
        dsimp only at hst
        split_ifs at hst <;> simp at hst

theorem ramStepWithin_next_time_gt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} {c c' : RAMCfg r}
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M maxTime p c)) :
    c.time + 1 ≤ c'.time ∧ c'.time ≤ maxTime := by
  unfold ramStepWithin at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst
  · simp only [hp] at hst
    split_ifs at hst
    · rw [mem_support_bind_iff] at hst
      obtain ⟨s, hs0, hs1⟩ := hst
      cases s with
      | next c₁ =>
          dsimp only at hs1
          split_ifs at hs1 with hc₁
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs1
            subst hs1
            exact ⟨ramStep_next_time_gt hs0, hc₁⟩
          · simp at hs1
      | halt _ _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
      | fault => simp at hs1
    · simp at hst

theorem ramStepWithin_eq_fault_of_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} {c : RAMCfg r}
    (hle : maxTime ≤ c.time) :
    ramStepWithin (spec := spec) w M maxTime p c = pure .fault := by
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | instr
  · rfl
  · dsimp only
    have hpos := ramInstrPreCost_pos w M instr c.data.regs
    have hgt : ¬ c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime := by omega
    simp [hgt]

theorem ramRunWithin_eq_none_of_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} :
    ∀ (fuel : ℕ) {c : RAMCfg r}, maxTime ≤ c.time →
      ramRunWithin (spec := spec) w M p maxTime fuel c = pure none
  | 0, _, _ => rfl
  | fuel + 1, _, hle => by
      simp [ramRunWithin, ramStepWithin_eq_fault_of_le hle]

/-- **Fuel independence of `ramRunWithin`:** once `maxTime ≤ c.time + fuel`, `ramRunWithin` is
completely independent of `fuel` (because every `.next` step strictly advances `c.time`). -/
theorem ramRunWithin_eq_of_le_time_add_fuel {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} :
    ∀ {fuel₁ fuel₂ : ℕ} {c : RAMCfg r},
      maxTime ≤ c.time + fuel₁ → maxTime ≤ c.time + fuel₂ →
      ramRunWithin (spec := spec) w M p maxTime fuel₁ c =
        ramRunWithin (spec := spec) w M p maxTime fuel₂ c
  | 0, fuel₂, c, h₁, _ => by
      have hle : maxTime ≤ c.time := by omega
      rw [ramRunWithin_eq_none_of_le 0 hle, ramRunWithin_eq_none_of_le fuel₂ hle]
  | fuel₁ + 1, 0, c, _, h₂ => by
      have hle : maxTime ≤ c.time := by omega
      rw [ramRunWithin_eq_none_of_le (fuel₁ + 1) hle, ramRunWithin_eq_none_of_le 0 hle]
  | fuel₁ + 1, fuel₂ + 1, c, h₁, h₂ => by
      simp only [ramRunWithin]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
      cases st with
      | next c' =>
          obtain ⟨hgt, -⟩ := ramStepWithin_next_time_gt hst
          exact ramRunWithin_eq_of_le_time_add_fuel (by omega) (by omega)
      | halt _ _ => rfl
      | fault => rfl

/-- Fuel-free macro-free execution against absolute deadline `maxTime`. -/
@[expose] def ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) (c : RAMCfg r) :
    OracleComp (unifSpec + spec) (Option (List Bool × RAMCfg r)) :=
  ramRunWithin (spec := spec) w RAMMacros.none p maxTime (maxTime - c.time) c

theorem ramRunWithin_eq_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime fuel : ℕ) (c : RAMCfg r)
    (h : maxTime ≤ c.time + fuel) :
    ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c = ramExec w p maxTime c :=
  ramRunWithin_eq_of_le_time_add_fuel h (by omega)

theorem ramRunPhase_eq_ramExec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T : ℕ) (snap : RAMSnapshot r) (bs : List Bool) :
    ramRunPhase (spec := spec) w RAMMacros.none p T snap bs =
      match ramLoad w snap bs with
      | none => pure none
      | some c₀ => ramExec (spec := spec) w p T c₀ := by
  unfold ramRunPhase
  cases hL : ramLoad w snap bs with
  | none => rfl
  | some c₀ =>
      have ht : c₀.time = 0 := by
        unfold ramLoad at hL
        dsimp only at hL
        split_ifs at hL
        cases hL; rfl
      exact ramRunWithin_eq_ramExec w p T T c₀ (by omega)

theorem ramExec_eq_none_of_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    (hle : maxTime ≤ c.time) :
    ramExec (spec := spec) w p maxTime c = pure none :=
  ramRunWithin_eq_none_of_le _ hle

/-- Fuel-free one-step unfolding of `ramExec` whenever `c.time < maxTime`. -/
theorem ramExec_step {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) (c : RAMCfg r)
    (hlt : c.time < maxTime) :
    ramExec (spec := spec) w p maxTime c =
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c >>= fun st =>
        match st with
        | .next c' => ramExec w p maxTime c'
        | .halt out c' => pure (some (out, c'))
        | .fault => pure none) := by
  unfold ramExec
  obtain ⟨k, hk⟩ : ∃ k, maxTime - c.time = k + 1 := ⟨maxTime - c.time - 1, by omega⟩
  rw [hk]
  simp only [ramRunWithin]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
  cases st with
  | next c' =>
      obtain ⟨hgt, -⟩ := ramStepWithin_next_time_gt hst
      exact ramRunWithin_eq_of_le_time_add_fuel (by omega) (by omega)
  | halt _ _ => rfl
  | fault => rfl

/-- Single deterministic `.next` transition under `ramExec`. -/
theorem ramExec_det_next {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure (.next c'))
    (hpost : c'.time ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' := by
  have hpos := ramInstrPreCost_pos w RAMMacros.none instr c.data.regs
  rw [ramExec_step w p maxTime c (by omega)]
  unfold ramStepWithin
  simp [hp, hpre, hstep, hpost]

/-- Single deterministic `.halt` transition under `ramExec`. -/
theorem ramExec_det_halt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {out : List Bool}
    {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure (.halt out c'))
    (hpost : c'.time ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c = pure (some (out, c')) := by
  have hpos := ramInstrPreCost_pos w RAMMacros.none instr c.data.regs
  rw [ramExec_step w p maxTime c (by omega)]
  unfold ramStepWithin
  simp [hp, hpre, hstep, hpost]

/-! ## 5. Program segments (`ProgAt`), description-bit bounds, and binary-tree return dispatch -/

/-- `seg` is embedded contiguously inside `p` starting at instruction offset `off`. -/
@[expose] def ProgAt {r : ℕ} (p : RAMProgram r) (off : ℕ) (seg : RAMProgram r) : Prop :=
  ∀ i (hi : i < seg.length), p[off + i]? = some seg[i]

theorem ProgAt.of_eq {r : ℕ} (p : RAMProgram r) : ProgAt p 0 p := by
  intro i hi
  simp [hi]

theorem ProgAt.at_zero {r : ℕ} {p : RAMProgram r} {off : ℕ} {x : RAMInstr r} {xs : RAMProgram r}
    (h : ProgAt p off (x :: xs)) : p[off]? = some x := by
  simpa using h 0 (Nat.zero_lt_succ _)

theorem ProgAt.split_append {r : ℕ} {p : RAMProgram r} {off : ℕ} {s₁ s₂ : RAMProgram r}
    (h : ProgAt p off (s₁ ++ s₂)) :
    ProgAt p off s₁ ∧ ProgAt p (off + s₁.length) s₂ := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have h' := h i (by simp; omega)
    simpa [List.getElem_append_left hi] using h'
  · have h' := h (s₁.length + j) (by simp; omega)
    have hidx : off + (s₁.length + j) = off + s₁.length + j := by omega
    rw [hidx] at h'
    simpa [List.getElem_append_right (Nat.le_add_right s₁.length j)] using h'

theorem natToBits_length_le : ∀ (k n : ℕ), n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
      have : n = 0 := by simpa using hn
      subst this; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, n + 1, hn => by
      rw [natToBits]
      simp only [List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn
        omega
      exact Nat.succ_le_succ (natToBits_length_le k ((n + 1) / 2) hdiv)

theorem natFieldBits_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) : natFieldBits n ≤ 2 * k + 2 := by
  unfold natFieldBits
  have := natToBits_length_le k n h
  omega

theorem natToBits_length_mono : ∀ {a b : ℕ}, a ≤ b → (natToBits a).length ≤ (natToBits b).length
  | 0, _, _ => by simp [natToBits]
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
      simp only [natToBits, List.length_cons]
      exact Nat.succ_le_succ (natToBits_length_mono (Nat.div_le_div_right h))

theorem natFieldBits_mono {a b : ℕ} (h : a ≤ b) : natFieldBits a ≤ natFieldBits b := by
  unfold natFieldBits
  have := natToBits_length_mono h
  omega

/-- Binary-tree return dispatcher: dispatches on `c.data.regs regRet = idxBase + k`
(`k < leaves.length`) to leaf `leaves[k] = (outR, retPC)`, copying `regVal` into `outR` and
jumping to `retPC` in `≤ 2 * fuel + 2` steps with zero memory accesses or oracle queries. -/
@[expose] def binTreeAux {r : ℕ} (regRet regTmp regVal : Fin r) :
    ℕ → ℕ → ℕ → List (Fin r × ℕ) → RAMProgram r
  | _, _, _, [] => [.macro 0 regTmp regTmp regTmp regTmp]
  | _, _, _, [(outR, retPC)] => [.copy outR regVal, .jump retPC]
  | 0, _, _, _ :: _ :: _ => [.macro 0 regTmp regTmp regTmp regTmp]
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest =>
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      let rightLeaves := leaves.drop m
      let leftLeaves := leaves.take m
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) rightLeaves
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC leftLeaves
      [.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL

private theorem binTreeAux_length_add_two_le {r : ℕ} (regRet regTmp regVal : Fin r) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      leaves ≠ [] →
      (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length + 2 ≤
        6 * leaves.length
  | _, _, _, [], hne => absurd rfl hne
  | _, _, _, [(_outR, _retPC)], _ => by simp [binTreeAux]
  | 0, _, _, _ :: _ :: _, _ => by simp [binTreeAux]; omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, _ => by
      rcases l₁ with ⟨o₁, r₁⟩
      let leaves := (o₁, r₁) :: l₂ :: rest
      let m := leaves.length / 2
      have hm_pos : 1 ≤ m := by simp [m, leaves]; omega
      have hm_lt : m < leaves.length := by simp [m, leaves]; omega
      have hneR : leaves.drop m ≠ [] := by
        intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
      have hneL : leaves.take m ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at this; simp at this; omega
      have hR := binTreeAux_length_add_two_le regRet regTmp regVal fuel (idxBase + m) (basePC + 2)
        (leaves.drop m) hneR
      have hL := binTreeAux_length_add_two_le regRet regTmp regVal fuel idxBase
        (basePC + 2 + (binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2)
          (leaves.drop m)).length) (leaves.take m) hneL
      rw [List.length_take_of_le (Nat.le_of_lt hm_lt)] at hL
      rw [List.length_drop] at hR
      have hUnf : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).length =
          2 + (binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2)
            (leaves.drop m)).length +
          (binTreeAux regRet regTmp regVal fuel idxBase
            (basePC + 2 + (binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2)
              (leaves.drop m)).length) (leaves.take m)).length := by
        simp [leaves, m, binTreeAux]
        omega
      have hLenEq : leaves.length = ((o₁, r₁) :: l₂ :: rest).length := rfl
      rw [hUnf, ← hLenEq]
      omega

theorem binTreeAux_length_le {r : ℕ} (regRet regTmp regVal : Fin r)
    (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)) :
    (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length ≤
      6 * leaves.length + 1 := by
  cases leaves with
  | nil => simp [binTreeAux]
  | cons hd tl =>
      have := binTreeAux_length_add_two_le regRet regTmp regVal fuel idxBase basePC (hd :: tl)
        (List.cons_ne_nil _ _)
      omega

theorem binTreeAux_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r}
    (regRet regTmp regVal : Fin r) (hNe : regRet ≠ regTmp) (hNeV : regVal ≠ regTmp) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)) (k : ℕ)
      (_hk : k < leaves.length) (_hPow : leaves.length ≤ 2 ^ fuel)
      (_hFits : Fits w (idxBase + leaves.length))
      (_hProg : ProgAt p basePC (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves))
      (c : RAMCfg r),
      c.pc = basePC →
      c.data.regs regRet = idxBase + k →
      c.time + (2 * fuel + 2) ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = (leaves[k]).2 ∧
        c'.data.mem = c.data.mem ∧
        c'.queries = c.queries ∧
        c'.touched = c.touched ∧
        c'.time ≤ c.time + (2 * fuel + 2) ∧
        c'.data.regs (leaves[k]).1 = c.data.regs regVal ∧
        ∀ rg : Fin r, rg ≠ regTmp → rg ≠ (leaves[k]).1 → c'.data.regs rg = c.data.regs rg
  | _, _, _, [], k, hk, _, _, _, _, _, _, _ => by simp at hk
  | fuel, idxBase, basePC, [(outR, retPC)], k, hk, _, _, hProg, c, hpc, _, htime => by
      have hk0 : k = 0 := by simp at hk; exact hk
      subst hk0
      simp only [binTreeAux] at hProg
      have hp0 : p[basePC]? = some (.copy outR regVal) := hProg 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.jump retPC) := hProg 1 (by simp)
      let c₁ : RAMCfg r :=
        { c with pc := basePC + 1, data := c.data.set outR (c.data.regs regVal), time := c.time + 1 }
      let c₂ : RAMCfg r := { c₁ with pc := retPC, time := c₁.time + 1 }
      have h1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
        ramExec_det_next (hpc ▸ hp0) (by simp [ramInstrPreCost]; omega)
          (by unfold ramStep; simp [hpc, hp0]; rfl) (by dsimp [c₁]; omega)
      have h2 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
        ramExec_det_next (by dsimp [c₁]; exact hp1)
          (by dsimp [c₁]; simp [ramInstrPreCost]; omega)
          (by unfold ramStep; dsimp [c₁]; simp [hp1]; rfl) (by dsimp [c₂, c₁]; omega)
      refine ⟨c₂, h1.trans h2, rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; omega, ?_, ?_⟩
      · simp [c₂, c₁, RAMData.set]
      · intro rg _ hrgOut
        have hrgOut' : rg ≠ outR := hrgOut
        exact Function.update_of_ne hrgOut' _ _
  | 0, _, _, _ :: _ :: _, _, _, hPow, _, _, _, _, _, _ => by
      simp only [List.length_cons, Nat.pow_zero] at hPow
      omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, k, hk, hPow, hFits, hProg, c, hpc, hret, htime => by
      rcases l₁ with ⟨o₁, r₁⟩
      let leaves := (o₁, r₁) :: l₂ :: rest
      have hk_leaves : k < leaves.length := hk
      let m := leaves.length / 2
      have hm_lt : m < leaves.length := by simp [m, leaves]; omega
      have hSubL : (leaves.take m).length ≤ 2 ^ fuel := by
        rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]
        change leaves.length ≤ 2 ^ (fuel + 1) at hPow
        rw [Nat.pow_succ] at hPow; omega
      have hSubR : (leaves.drop m).length ≤ 2 ^ fuel := by
        rw [List.length_drop]
        have : leaves.length - m ≤ (leaves.length + 1) / 2 := by simp [m]; omega
        change leaves.length ≤ 2 ^ (fuel + 1) at hPow
        rw [Nat.pow_succ] at hPow; omega
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hProg' : ProgAt p basePC
          (([.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR) ++ codeL) := by
        simpa only [binTreeAux, List.append_assoc] using hProg
      obtain ⟨hPR0, hProgL0⟩ := ProgAt.split_append hProg'
      obtain ⟨hHead, hProgR0⟩ := ProgAt.split_append hPR0
      have hEqL : basePC +
          ([RAMInstr.const regTmp (idxBase + m),
            RAMInstr.branch (.lt regRet regTmp) leftPC] ++ codeR).length = leftPC := by
        simp [leftPC]; omega
      have hProgL : ProgAt p leftPC codeL := hEqL ▸ hProgL0
      have hProgR : ProgAt p (basePC + 2) codeR := hProgR0
      have hp0 : p[basePC]? = some (.const regTmp (idxBase + m)) := hHead 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.lt regRet regTmp) leftPC) := hHead 1 (by simp)
      have hFitsM : Fits w (idxBase + m) := by
        change Fits w (idxBase + leaves.length) at hFits
        unfold Fits at hFits ⊢; omega
      let c₁ : RAMCfg r :=
        { c with pc := basePC + 1, data := c.data.set regTmp (idxBase + m), time := c.time + 1 }
      have hStep0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ :=
        ramExec_det_next (hpc ▸ hp0) (by simp [ramInstrPreCost]; omega)
          (by unfold ramStep; simp [hpc, hp0, hFitsM]; rfl) (by dsimp [c₁]; omega)
      have hRet₁ : c₁.data.regs regRet = idxBase + k := by
        simp [c₁, RAMData.set, Function.update_of_ne hNe, hret]
      have hTmp₁ : c₁.data.regs regTmp = idxBase + m := by simp [c₁, RAMData.set]
      have hVal₁ : c₁.data.regs regVal = c.data.regs regVal := by
        simp [c₁, RAMData.set, Function.update_of_ne hNeV]
      by_cases hkm : k < m
      · have hLt : c₁.data.regs regRet < c₁.data.regs regTmp := by
          rw [hRet₁, hTmp₁]; omega
        let c₂ : RAMCfg r := { c₁ with pc := leftPC, time := c₁.time + 1 }
        have hStep1 : ramExec (spec := spec) w p maxTime c₁ =
            ramExec (spec := spec) w p maxTime c₂ :=
          ramExec_det_next (by dsimp [c₁]; exact hp1)
            (by dsimp [c₁]; simp [ramInstrPreCost]; omega)
            (by
              unfold ramStep
              have hp1' : p[c₁.pc]? = some (.branch (.lt regRet regTmp) leftPC) := hp1
              rw [hp1']
              simp only [decide_eq_true hLt, ↓reduceIte]
              rfl)
            (by dsimp [c₂, c₁]; omega)
        have hkL : k < (leaves.take m).length := by
          rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]; exact hkm
        have hFitsL : Fits w (idxBase + (leaves.take m).length) := by
          rw [List.length_take_of_le (Nat.le_of_lt hm_lt)]
          change Fits w (idxBase + leaves.length) at hFits
          unfold Fits at hFits ⊢; omega
        obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hout', hrg'⟩ :=
          binTreeAux_exec (spec := spec) (w := w) (maxTime := maxTime)
            regRet regTmp regVal hNe hNeV fuel idxBase leftPC (leaves.take m) k hkL
            hSubL hFitsL hProgL c₂ rfl hRet₁ (by dsimp [c₂, c₁]; omega)
        have hElem : (leaves.take m)[k] = leaves[k] := List.getElem_take
        rw [hElem] at hpc' hout'
        have ht'' : c'.time ≤ c.time + (2 * (fuel + 1) + 2) := by
          dsimp [c₂, c₁] at ht'; omega
        refine ⟨c', hStep0.trans (hStep1.trans hc'), hpc', hmem', hq', htc', ht'', ?_, ?_⟩
        · rw [hout']; exact hVal₁
        · intro rg h1 h2
          rw [hrg' rg h1 (by rw [hElem]; exact h2)]
          simp [c₂, c₁, RAMData.set, Function.update_of_ne h1]
      · have hNotLt : ¬ (c₁.data.regs regRet < c₁.data.regs regTmp) := by
          rw [hRet₁, hTmp₁]; omega
        let c₂ : RAMCfg r := { c₁ with pc := basePC + 2, time := c₁.time + 1 }
        have hStep1 : ramExec (spec := spec) w p maxTime c₁ =
            ramExec (spec := spec) w p maxTime c₂ :=
          ramExec_det_next (by dsimp [c₁]; exact hp1)
            (by dsimp [c₁]; simp [ramInstrPreCost]; omega)
            (by
              unfold ramStep
              have hp1' : p[c₁.pc]? = some (.branch (.lt regRet regTmp) leftPC) := hp1
              rw [hp1']
              simp only [decide_eq_false hNotLt, Bool.false_eq_true, ↓reduceIte]
              rfl)
            (by dsimp [c₂, c₁]; omega)
        have hkR : k - m < (leaves.drop m).length := by
          rw [List.length_drop]; omega
        have hFitsR : Fits w ((idxBase + m) + (leaves.drop m).length) := by
          rw [List.length_drop]
          have : (idxBase + m) + (leaves.length - m) = idxBase + leaves.length := by omega
          rw [this]; exact hFits
        have hRet₂ : c₂.data.regs regRet = (idxBase + m) + (k - m) := by
          change c₁.data.regs regRet = (idxBase + m) + (k - m)
          rw [hRet₁]; omega
        obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hout', hrg'⟩ :=
          binTreeAux_exec (spec := spec) (w := w) (maxTime := maxTime)
            regRet regTmp regVal hNe hNeV fuel (idxBase + m) (basePC + 2)
            (leaves.drop m) (k - m) hkR hSubR hFitsR hProgR c₂ rfl hRet₂
            (by dsimp [c₂, c₁]; omega)
        have hElem : (leaves.drop m)[k - m] = leaves[k] := by
          simp [Nat.add_sub_of_le (Nat.le_of_not_lt hkm)]
        rw [hElem] at hpc' hout'
        have ht'' : c'.time ≤ c.time + (2 * (fuel + 1) + 2) := by
          dsimp [c₂, c₁] at ht'; omega
        refine ⟨c', hStep0.trans (hStep1.trans hc'), hpc', hmem', hq', htc', ht'', ?_, ?_⟩
        · rw [hout']; exact hVal₁
        · intro rg h1 h2
          rw [hrg' rg h1 (by rw [hElem]; exact h2)]
          simp [c₂, c₁, RAMData.set, Function.update_of_ne h1]

end Computational.Proofs.WordRAM.Link.NativeRelocCap
