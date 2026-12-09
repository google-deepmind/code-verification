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
# Native Word-RAM Relocation, Fuel-Free Execution, and In-RAM Query Capping (`NativeRelocCap`)

Untrusted, proofs only (`0` `ReductionDsl` imports). Shared machine-level foundation for `Link/**`:
1. Monotonicity of `ramStep`/`ramStepWithin`/`ramRunWithin` and `ramQueryPreOK`.
2. Syntactic in-RAM per-class query counter theorem (`CfgQueryBudget`, `isQueryBoundP_*`).
3. Fuel-free execution engine (`ramExec`, `ramExec_step`, `ramExec_det_next`, `ramExec_det_halt`).
4. Program segments (`ProgAt`), `natFieldBits` bounds, and binary-tree dispatch (`binTreeAux`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.NativeRelocCap

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCond RAMInstr RAMProgram RAMData RAMCfg RAMStep
  RAMMacros RAMSnapshot natToBits natFieldBits ramInstrBits ramProgramBits wordsFor packBits
  wordBits unpackWords writeWords ramStep ramInstrPreCost ramStepWithin ramRunWithin ramLoad
  ramRunPhase evalOracleRAM evalRAMPhase)

/-! ## 1. Monotonicity of `ramStep` / `ramRunWithin` & `ramQueryPreOK` -/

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

section StepMono
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem ramStep_mono_core {r w : ℕ} {M : RAMMacros} {p : RAMProgram r} {c : RAMCfg r}
    {st : RAMStep r} (hst : st ∈ support (ramStep (spec := spec) w M p c)) :
    (∀ c', st = .next c' → c.time + 1 ≤ c'.time ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) ∧
    (∀ out c', st = .halt out c' →
      c.time ≤ c'.time ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) := by
  unfold ramStep at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst; subst hst; simp
  · rw [hp] at hst
    cases instr with
    | const _ _ | copy _ _ | bin _ _ _ _ | jump _ | branch _ _ =>
        dsimp only at hst; try split_ifs at hst
        all_goals (simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp)
    | load _ _ | store _ _ =>
        dsimp only at hst; simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst
        exact ⟨fun _ h => by cases h; exact ⟨by dsimp; omega, le_rfl, Finset.subset_insert _ _⟩,
          by simp⟩
    | rand _ _ =>
        dsimp only at hst; rw [mem_support_bind_iff] at hst; obtain ⟨_, -, hv⟩ := hst
        split_ifs at hv <;> (simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv; simp)
    | query _ _ _ _ =>
        dsimp only at hst; split_ifs at hst
        · split at hst
          · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp
          · rw [mem_support_bind_iff] at hst; obtain ⟨_, -, hans⟩ := hst
            split_ifs at hans
            all_goals (simp only [support_pure, Set.mem_singleton_iff] at hans; subst hans)
            · exact ⟨fun _ h => by
                cases h; exact ⟨by dsimp; omega, by dsimp; omega,
                  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left⟩, by simp⟩
            · simp
        · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp
    | «macro» _ _ _ _ _ =>
        dsimp only at hst; split_ifs at hst
        · rw [mem_support_bind_iff] at hst; obtain ⟨mb, -, hmb⟩ := hst
          cases mb with
          | none => simp only [support_pure, Set.mem_singleton_iff] at hmb; subst hmb; simp
          | some _ =>
              dsimp only at hmb; split_ifs at hmb
              all_goals (simp only [support_pure, Set.mem_singleton_iff] at hmb; subst hmb)
              · exact ⟨fun _ h => by
                  cases h; exact ⟨by dsimp; omega, le_rfl,
                    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left⟩, by simp⟩
              · simp
        · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp
    | halt _ _ =>
        dsimp only at hst; split_ifs at hst
        all_goals (simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst)
        · exact ⟨by simp, fun _ _ h => by
            cases h; exact ⟨by dsimp; omega, le_rfl, Finset.subset_union_left⟩⟩
        · simp

private theorem ramStepWithin_mono_core {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r}
    {c : RAMCfg r} {st : RAMStep r}
    (hst : st ∈ support (ramStepWithin (spec := spec) w M maxTime p c)) :
    (∀ c', st = .next c' →
      c.time + 1 ≤ c'.time ∧ c'.time ≤ maxTime ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) ∧
    (∀ out c', st = .halt out c' →
      c.time ≤ c'.time ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) := by
  unfold ramStepWithin at hst
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hst; subst hst; simp
  · simp only [hp] at hst; split_ifs at hst
    · rw [mem_support_bind_iff] at hst; obtain ⟨s, hs0, hs1⟩ := hst
      have hm := ramStep_mono_core hs0
      cases s with
      | next c₁ =>
          dsimp only at hs1; split_ifs at hs1 with hc₁
          all_goals (simp only [support_pure, Set.mem_singleton_iff] at hs1; subst hs1)
          · exact ⟨fun _ h => by cases h; obtain ⟨ht, hq, hs⟩ := hm.1 c₁ rfl; exact ⟨ht, hc₁, hq, hs⟩,
              by simp⟩
          · simp
      | halt out c₁ =>
          dsimp only at hs1; split_ifs at hs1
          all_goals (simp only [support_pure, Set.mem_singleton_iff] at hs1; subst hs1)
          · exact ⟨by simp, fun _ _ h => by cases h; exact hm.2 out c₁ rfl⟩
          · simp
      | fault => simp only [support_pure, Set.mem_singleton_iff] at hs1; subst hs1; simp
    · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; simp

theorem ramStepWithin_mono {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} {c : RAMCfg r}
    {st : RAMStep r} (hst : st ∈ support (ramStepWithin (spec := spec) w M maxTime p c)) :
    (∀ c', st = .next c' → c.time ≤ c'.time ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) ∧
    (∀ out c', st = .halt out c' →
      c.time ≤ c'.time ∧ c.queries ≤ c'.queries ∧ c.touched ⊆ c'.touched) :=
  let ⟨h1, h2⟩ := ramStepWithin_mono_core hst
  ⟨fun c' h => let ⟨ht, _, hq, hs⟩ := h1 c' h; ⟨by omega, hq, hs⟩, h2⟩

theorem ramStepWithin_next_time_gt {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r}
    {c c' : RAMCfg r}
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M maxTime p c)) :
    c.time + 1 ≤ c'.time ∧ c'.time ≤ maxTime :=
  let ⟨ht, hle, _, _⟩ := (ramStepWithin_mono_core hst).1 c' rfl; ⟨ht, hle⟩

theorem ramRunWithin_mono {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} :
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

end StepMono

/-! ## 3. Syntactic in-RAM per-class query counter theorem (`CfgQueryBudget`) -/

/-- Lift a `spec.Domain → Bool` query classifier to `(unifSpec + spec).Domain → Bool` (coins `false`). -/
@[expose] def liftPred {ι : Type} (P : ι → Bool) : ℕ ⊕ ι → Bool
  | .inl _ => false
  | .inr q => P q

/-- Invariant-guided configuration query-budget contract for `p` (`RAMMacros.none`). -/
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
      exact ⟨h.1.imp_right fun _ => by omega, fun u => ih u (h.2 u) (by split_ifs <;> omega)⟩

private theorem isQueryBoundP_stepQuery_bind {ι : Type} {T : OracleSpec ι} {α : Type}
    (i : ι) (mx : T.Range i → OracleComp T α) (P : ι → Prop) [DecidablePred P] (n : ℕ)
    (h : (¬ P i ∨ 0 < n) ∧ ∀ u, IsQueryBoundP (mx u) P (if P i then n - 1 else n)) :
    IsQueryBoundP ((OracleSpec.query (spec := T) i : OracleComp T (T.Range i)) >>= mx) P n :=
  (isQueryBoundP_query_bind_iff _ _ _ _).2 h

section CfgBudget
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem isQueryBoundP_ramRunWithin_of_cfgBudget
    {r w maxTime : ℕ} {p : RAMProgram r}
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
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              try (split_ifs with hF; swap; simp)
              simp only [pure_bind]; split_ifs with hT
              · simp only [pure_bind]; apply hNextB; unfold ramStepWithin ramStep; simp_all
              · simp
          | branch _ _ =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, pure_bind]
              by_cases hT : c.time + 1 ≤ maxTime
              · simp only [hT, ite_true, pure_bind]; apply hNextB
                unfold ramStepWithin ramStep; simp [hp, hpre, hT]
              · simp [hT]
          | rand d s =>
              rw [bind_assoc]; unfold ramStep; simp only [hp, bind_assoc]
              refine isQueryBoundP_stepQuery_bind (T := unifSpec + spec)
                (Sum.inl (c.data.regs s)) _ _ _ ⟨Or.inl (by simp [liftPred]), fun v => ?_⟩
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
                    have hStep : ∀ (ans : spec.Range qr.1)
                        (hFO : Fits w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q', spec.Range q')).length ∧
                          Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q', spec.Range q'))).length))
                        (hT : c.time + 1 + wordsFor w (c.data.regs len) +
                          (packBits w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q', spec.Range q'))).length ≤ maxTime),
                        let bits := BitCodec.encode (⟨qr.1, ans⟩ : Σ q', spec.Range q')
                        let ws := packBits w bits
                        RAMStep.next
                          { pc := c.pc + 1
                            data := ⟨Function.update c.data.regs outLen bits.length,
                              writeWords c.data.mem (c.data.regs outR) ws⟩
                            time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                            queries := c.queries + 1
                            touched := c.touched ∪
                              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                              Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) } ∈
                          support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
                      intro ans hFO hT
                      unfold ramStepWithin ramStep
                      simp only [hp, hpre, ite_true, hFA, hDec, bind_assoc, mem_support_bind_iff]
                      exact ⟨ans, by simp, by simp [hFO.1, hFO.2, hT]⟩
                    cases hPq : P qr.1 with
                    | false =>
                        refine isQueryBoundP_stepQuery_bind (T := unifSpec + spec)
                          (Sum.inr qr.1) _ _ _ ⟨Or.inl (by simp [liftPred, hPq]), fun ans => ?_⟩
                        simp only [liftPred, hPq, Bool.false_eq_true, ↓reduceIte]
                        split_ifs with hFO
                        · simp only [pure_bind]; split_ifs with hT
                          · simp only [pure_bind]; exact hNextB _ (hStep ans hFO hT)
                          · simp
                        · simp
                    | true =>
                        obtain ⟨hPos, hDecB⟩ := hB.query_dec hInv hp hpre hFA hDec hPq
                        refine isQueryBoundP_stepQuery_bind (T := unifSpec + spec)
                          (Sum.inr qr.1) _ _ _ ⟨Or.inr hPos, fun ans => ?_⟩
                        simp only [liftPred, hPq, ↓reduceIte]
                        split_ifs with hFO
                        · simp only [pure_bind]; split_ifs with hT
                          · simp only [pure_bind]
                            have hN := hStep ans hFO hT; have hLe := hDecB hN
                            exact isQueryBoundP_mono_nat
                              (isQueryBoundP_ramRunWithin_of_cfgBudget hB fuel
                                (hB.inv_next hInv hN)) (by omega)
                          · simp
                        · simp
              · simp
          | «macro» _ _ _ _ _ =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs <;> simp [RAMMacros.none]
          | halt _ _ =>
              rw [bind_assoc]; unfold ramStep; simp only [hp]
              split_ifs
              · simp only [pure_bind]; split_ifs <;> simp
              · simp
        · simp

theorem isQueryBoundP_ramRunPhase_of_cfgBudget
    {r w T cap : ℕ} {p : RAMProgram r}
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

theorem isQueryBoundP_evalRAMPhase_of_cfgBudget
    {r w T cap : ℕ} {p : RAMProgram r}
    {P : spec.Domain → Bool} {Inv : RAMCfg r → Prop} {B : RAMCfg r → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hB : CfgQueryBudget spec w p T P Inv B)
    (hInit : ∀ c₀, ramLoad w snap bs = some c₀ → Inv c₀ ∧ B c₀ ≤ cap) :
    IsQueryBoundP (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)
      (fun t => liftPred P t = true) cap := by
  unfold evalRAMPhase
  exact isQueryBoundP_mono_nat
    (isQueryBoundP_bind (n := cap) (m := 0) (isQueryBoundP_ramRunPhase_of_cfgBudget hB hInit)
      fun o _ => by cases o <;> simp)
    (Nat.add_zero _).le

theorem isQueryBoundP_evalOracleRAM_of_cfgBudget
    {In Out : Type} [BitCodec In] [BitCodec Out]
    {r w T cap : ℕ} {p : RAMProgram r} {dOut : Out} {x : In}
    {P : spec.Domain → Bool} {Inv : RAMCfg r → Prop} {B : RAMCfg r → ℕ}
    (hB : CfgQueryBudget spec w p T P Inv B)
    (hInit : ∀ c₀, ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀ →
      Inv c₀ ∧ B c₀ ≤ cap) :
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x)
      (fun t => liftPred P t = true) cap := by
  unfold evalOracleRAM
  exact isQueryBoundP_mono_nat
    (isQueryBoundP_bind (n := cap) (m := 0) (isQueryBoundP_ramRunPhase_of_cfgBudget hB hInit)
      fun o _ => by cases o with | none => simp | some _ => dsimp only; split <;> simp)
    (Nat.add_zero _).le

end CfgBudget

/-! ## 4. Fuel-free execution engine (`ramExec`) -/

theorem ramInstrPreCost_pos {r : ℕ} (w : ℕ) (M : RAMMacros) (instr : RAMInstr r)
    (regs : Fin r → ℕ) : 1 ≤ ramInstrPreCost w M instr regs := by
  cases instr <;> (simp [ramInstrPreCost]; try omega)

section RamExecSection
variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem ramStepWithin_eq_fault_of_le {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r}
    {c : RAMCfg r} (hle : maxTime ≤ c.time) :
    ramStepWithin (spec := spec) w M maxTime p c = pure .fault := by
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | instr
  · rfl
  · have := ramInstrPreCost_pos w M instr c.data.regs
    simp [show ¬ c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime by omega]

theorem ramRunWithin_eq_none_of_le {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} :
    ∀ (fuel : ℕ) {c : RAMCfg r}, maxTime ≤ c.time →
      ramRunWithin (spec := spec) w M p maxTime fuel c = pure none
  | 0, _, _ => rfl
  | fuel + 1, _, hle => by simp [ramRunWithin, ramStepWithin_eq_fault_of_le hle]

/-- **Fuel independence of `ramRunWithin`:** once `maxTime ≤ c.time + fuel`, `ramRunWithin` is
completely independent of `fuel`. -/
theorem ramRunWithin_eq_of_le_time_add_fuel {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r} :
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
          have := (ramStepWithin_next_time_gt hst).1
          exact ramRunWithin_eq_of_le_time_add_fuel (by omega) (by omega)
      | halt _ _ | fault => rfl

/-- Fuel-free macro-free execution against absolute deadline `maxTime`. -/
@[expose] def ramExec {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) (c : RAMCfg r) :
    OracleComp (unifSpec + spec) (Option (List Bool × RAMCfg r)) :=
  ramRunWithin (spec := spec) w RAMMacros.none p maxTime (maxTime - c.time) c

theorem ramRunWithin_eq_ramExec {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime fuel : ℕ)
    (c : RAMCfg r) (h : maxTime ≤ c.time + fuel) :
    ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c = ramExec w p maxTime c :=
  ramRunWithin_eq_of_le_time_add_fuel h (by omega)

theorem ramRunPhase_eq_ramExec {r : ℕ} (w : ℕ) (p : RAMProgram r) (T : ℕ)
    (snap : RAMSnapshot r) (bs : List Bool) :
    ramRunPhase (spec := spec) w RAMMacros.none p T snap bs =
      match ramLoad w snap bs with
      | none => pure none
      | some c₀ => ramExec (spec := spec) w p T c₀ := by
  unfold ramRunPhase
  cases hL : ramLoad w snap bs with
  | none => rfl
  | some c₀ =>
      have ht : c₀.time = 0 := by
        unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl
      exact ramRunWithin_eq_ramExec w p T T c₀ (by omega)

theorem ramExec_eq_none_of_le {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    (hle : maxTime ≤ c.time) :
    ramExec (spec := spec) w p maxTime c = pure none :=
  ramRunWithin_eq_none_of_le _ hle

/-- Fuel-free one-step unfolding of `ramExec` whenever `c.time < maxTime`. -/
theorem ramExec_step {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) (c : RAMCfg r)
    (hlt : c.time < maxTime) :
    ramExec (spec := spec) w p maxTime c =
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c >>= fun st =>
        match st with
        | .next c' => ramExec w p maxTime c'
        | .halt out c' => pure (some (out, c'))
        | .fault => pure none) := by
  unfold ramExec
  obtain ⟨k, hk⟩ : ∃ k, maxTime - c.time = k + 1 := ⟨maxTime - c.time - 1, by omega⟩
  rw [hk]; simp only [ramRunWithin]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
  cases st with
  | next c' =>
      have := (ramStepWithin_next_time_gt hst).1
      exact ramRunWithin_eq_of_le_time_add_fuel (by omega) (by omega)
  | halt _ _ | fault => rfl

/-- Single deterministic `.next` transition under `ramExec`. -/
theorem ramExec_det_next {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    {instr : RAMInstr r} (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure (.next c'))
    (hpost : c'.time ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' := by
  have := ramInstrPreCost_pos w RAMMacros.none instr c.data.regs
  rw [ramExec_step w p maxTime c (by omega)]; unfold ramStepWithin
  simp [hp, hpre, hstep, hpost]

/-- Single deterministic `.halt` transition under `ramExec`. -/
theorem ramExec_det_halt {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    {out : List Bool} {instr : RAMInstr r} (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure (.halt out c'))
    (hpost : c'.time ≤ maxTime) :
    ramExec (spec := spec) w p maxTime c = pure (some (out, c')) := by
  have := ramInstrPreCost_pos w RAMMacros.none instr c.data.regs
  rw [ramExec_step w p maxTime c (by omega)]; unfold ramStepWithin
  simp [hp, hpre, hstep, hpost]

end RamExecSection

/-! ## 5. Program segments (`ProgAt`), description-bit bounds, and binary-tree return dispatch -/

/-- `seg` is embedded contiguously inside `p` starting at instruction offset `off`. -/
@[expose] def ProgAt {r : ℕ} (p : RAMProgram r) (off : ℕ) (seg : RAMProgram r) : Prop :=
  ∀ i (hi : i < seg.length), p[off + i]? = some seg[i]

theorem ProgAt.of_eq {r : ℕ} (p : RAMProgram r) : ProgAt p 0 p := fun i hi => by simp [hi]

theorem ProgAt.split_append {r : ℕ} {p : RAMProgram r} {off : ℕ} {s₁ s₂ : RAMProgram r}
    (h : ProgAt p off (s₁ ++ s₂)) :
    ProgAt p off s₁ ∧ ProgAt p (off + s₁.length) s₂ := by
  refine ⟨fun i hi => by
      have h' := h i (by simp; omega)
      simpa [List.getElem_append_left hi] using h',
    fun j hj => ?_⟩
  have h' := h (s₁.length + j) (by simp; omega)
  rw [show off + (s₁.length + j) = off + s₁.length + j by omega] at h'
  simpa [List.getElem_append_right (Nat.le_add_right s₁.length j)] using h'

theorem natToBits_length_le : ∀ (k n : ℕ), n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
      have : n = 0 := by simpa using hn
      subst this; simp [natToBits]
  | _ + 1, 0, _ => by simp [natToBits]
  | k + 1, n + 1, hn => by
      rw [natToBits, List.length_cons]
      rw [Nat.pow_succ] at hn
      exact Nat.succ_le_succ (natToBits_length_le k ((n + 1) / 2) (by omega))

theorem natFieldBits_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) : natFieldBits n ≤ 2 * k + 2 := by
  unfold natFieldBits; have := natToBits_length_le k n h; omega

theorem natToBits_length_mono : ∀ {a b : ℕ}, a ≤ b → (natToBits a).length ≤ (natToBits b).length
  | 0, _, _ => by simp [natToBits]
  | _ + 1, 0, h => by omega
  | a + 1, b + 1, h => by
      simp only [natToBits, List.length_cons]
      exact Nat.succ_le_succ (natToBits_length_mono (Nat.div_le_div_right h))

theorem natFieldBits_mono {a b : ℕ} (h : a ≤ b) : natFieldBits a ≤ natFieldBits b := by
  unfold natFieldBits; have := natToBits_length_mono h; omega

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
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      [.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR ++ codeL

private theorem binTreeAux_length_add_two_le {r : ℕ} (regRet regTmp regVal : Fin r) :
    ∀ (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)),
      leaves ≠ [] →
      (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length + 2 ≤ 6 * leaves.length
  | _, _, _, [], hne => absurd rfl hne
  | _, _, _, [(_, _)], _ => by simp [binTreeAux]
  | 0, _, _, _ :: _ :: _, _ => by simp [binTreeAux]; omega
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, _ => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_lt : m < leaves.length := by simp [m, leaves]; omega
      have hR := binTreeAux_length_add_two_le regRet regTmp regVal fuel (idxBase + m) (basePC + 2)
        (leaves.drop m) (by intro h; have := congrArg List.length h; simp [leaves, m] at this; omega)
      have hL := binTreeAux_length_add_two_le regRet regTmp regVal fuel idxBase
        (basePC + 2 + (binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2)
          (leaves.drop m)).length) (leaves.take m)
        (by intro h; have := congrArg List.length h; rw [List.length_take_of_le hm_lt.le] at this
            simp [leaves, m] at this)
      rw [List.length_take_of_le hm_lt.le] at hL; rw [List.length_drop] at hR
      have hUnf : (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).length =
          2 + (binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2)
            (leaves.drop m)).length +
          (binTreeAux regRet regTmp regVal fuel idxBase
            (basePC + 2 + (binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2)
              (leaves.drop m)).length) (leaves.take m)).length := by
        simp [leaves, m, binTreeAux]; omega
      have hLen : leaves.length = (l₁ :: l₂ :: rest).length := rfl
      change (binTreeAux regRet regTmp regVal (fuel + 1) idxBase basePC leaves).length + 2 ≤ _
      rw [hUnf, ← hLen]; omega

theorem binTreeAux_length_le {r : ℕ} (regRet regTmp regVal : Fin r)
    (fuel idxBase basePC : ℕ) (leaves : List (Fin r × ℕ)) :
    (binTreeAux regRet regTmp regVal fuel idxBase basePC leaves).length ≤ 6 * leaves.length + 1 := by
  cases leaves with
  | nil => simp [binTreeAux]
  | cons hd tl =>
      have := binTreeAux_length_add_two_le regRet regTmp regVal fuel idxBase basePC (hd :: tl)
        (List.cons_ne_nil _ _)
      omega

theorem binTreeAux_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r}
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
  | _, _, _, [], _, hk, _, _, _, _, _, _, _ => by simp at hk
  | _, _, basePC, [(outR, retPC)], k, hk, _, _, hProg, c, hpc, _, htime => by
      obtain rfl : k = 0 := by simp at hk; exact hk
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
        ramExec_det_next hp1 (by simp [c₁, ramInstrPreCost]; omega)
          (by unfold ramStep; simp [c₁, hp1]; rfl) (by dsimp [c₂, c₁]; omega)
      exact ⟨c₂, h1.trans h2, rfl, rfl, rfl, rfl, by dsimp [c₂, c₁]; omega,
        by simp [c₂, c₁, RAMData.set], fun rg _ hrgOut => Function.update_of_ne hrgOut _ _⟩
  | 0, _, _, _ :: _ :: _, _, _, hPow, _, _, _, _, _, _ => by simp at hPow
  | fuel + 1, idxBase, basePC, l₁ :: l₂ :: rest, k, hk, hPow, hFits, hProg, c, hpc, hret, htime => by
      let leaves := l₁ :: l₂ :: rest
      let m := leaves.length / 2
      have hm_lt : m < leaves.length := by simp [m, leaves]; omega
      let codeR := binTreeAux regRet regTmp regVal fuel (idxBase + m) (basePC + 2) (leaves.drop m)
      let leftPC := basePC + 2 + codeR.length
      let codeL := binTreeAux regRet regTmp regVal fuel idxBase leftPC (leaves.take m)
      have hProg' : ProgAt p basePC
          (([.const regTmp (idxBase + m), .branch (.lt regRet regTmp) leftPC] ++ codeR) ++ codeL) := by
        simpa only [binTreeAux, List.append_assoc] using hProg
      obtain ⟨⟨hHead, hProgR⟩, hProgL0⟩ :=
        And.imp ProgAt.split_append id (ProgAt.split_append hProg')
      have hProgL : ProgAt p leftPC codeL :=
        (show basePC + ([RAMInstr.const regTmp (idxBase + m),
          .branch (.lt regRet regTmp) leftPC] ++ codeR).length = leftPC by
          simp [leftPC]; omega) ▸ hProgL0
      have hp0 : p[basePC]? = some (.const regTmp (idxBase + m)) := hHead 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.lt regRet regTmp) leftPC) := hHead 1 (by simp)
      have hFitsM : Fits w (idxBase + m) := by
        change Fits w (idxBase + leaves.length) at hFits; unfold Fits at hFits ⊢; omega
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
      have finish : ∀ (sub : List (Fin r × ℕ)) (idxS pcS kS : ℕ)
          (hkS : kS < sub.length) (hElem : sub[kS] = leaves[k])
          (c₂ : RAMCfg r) (hStep1 : ramExec (spec := spec) w p maxTime c₁ =
            ramExec (spec := spec) w p maxTime c₂),
          c₂.pc = pcS → c₂.data = c₁.data → c₂.time = c₁.time + 1 →
          c₂.queries = c₁.queries → c₂.touched = c₁.touched →
          sub.length ≤ 2 ^ fuel → Fits w (idxS + sub.length) →
          ProgAt p pcS (binTreeAux regRet regTmp regVal fuel idxS pcS sub) →
          c₂.data.regs regRet = idxS + kS →
          ∃ c' : RAMCfg r,
            ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
            c'.pc = (leaves[k]).2 ∧ c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧
            c'.touched = c.touched ∧ c'.time ≤ c.time + (2 * (fuel + 1) + 2) ∧
            c'.data.regs (leaves[k]).1 = c.data.regs regVal ∧
            ∀ rg : Fin r, rg ≠ regTmp → rg ≠ (leaves[k]).1 → c'.data.regs rg = c.data.regs rg := by
        intro sub idxS pcS kS hkS hElem c₂ hStep1 hpc2 hd2 ht2 hq2 htc2 hPowS hFitsS hProgS hRet2
        obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hout', hrg'⟩ :=
          binTreeAux_exec (spec := spec) (w := w) (maxTime := maxTime)
            regRet regTmp regVal hNe hNeV fuel idxS pcS sub kS hkS hPowS hFitsS hProgS c₂
            hpc2 hRet2 (by dsimp [c₁] at ht2; omega)
        rw [hElem] at hpc' hout'
        refine ⟨c', hStep0.trans (hStep1.trans hc'), hpc', by rw [hmem', hd2]; rfl,
          by rw [hq', hq2], by rw [htc', htc2], by dsimp [c₁] at ht2; omega,
          by rw [hout', hd2, hVal₁], fun rg h1 h2 => ?_⟩
        rw [hrg' rg h1 (by rw [hElem]; exact h2), hd2]
        simp [c₁, RAMData.set, Function.update_of_ne h1]
      change leaves.length ≤ 2 ^ (fuel + 1) at hPow; rw [Nat.pow_succ] at hPow
      by_cases hkm : k < m
      · have hLt : c₁.data.regs regRet < c₁.data.regs regTmp := by rw [hRet₁, hTmp₁]; omega
        let c₂ : RAMCfg r := { c₁ with pc := leftPC, time := c₁.time + 1 }
        refine finish (leaves.take m) idxBase leftPC k (by rw [List.length_take_of_le hm_lt.le]; exact hkm)
          List.getElem_take c₂
          (ramExec_det_next hp1 (by simp [c₁, ramInstrPreCost]; omega)
            (by unfold ramStep; rw [show p[c₁.pc]? = some (.branch (.lt regRet regTmp) leftPC) from hp1]
                simp only [decide_eq_true hLt, ↓reduceIte]; rfl) (by dsimp [c₂, c₁]; omega))
          rfl rfl rfl rfl rfl (by rw [List.length_take_of_le hm_lt.le]; omega)
          (by rw [List.length_take_of_le hm_lt.le]; change Fits w (idxBase + leaves.length) at hFits
              unfold Fits at hFits ⊢; omega)
          hProgL hRet₁
      · have hNotLt : ¬ c₁.data.regs regRet < c₁.data.regs regTmp := by rw [hRet₁, hTmp₁]; omega
        let c₂ : RAMCfg r := { c₁ with pc := basePC + 2, time := c₁.time + 1 }
        have hk_leaves : k < leaves.length := hk
        refine finish (leaves.drop m) (idxBase + m) (basePC + 2) (k - m)
          (by rw [List.length_drop]; omega)
          (by simp [Nat.add_sub_of_le (Nat.le_of_not_lt hkm)]) c₂
          (ramExec_det_next hp1 (by simp [c₁, ramInstrPreCost]; omega)
            (by unfold ramStep; rw [show p[c₁.pc]? = some (.branch (.lt regRet regTmp) leftPC) from hp1]
                simp only [decide_eq_false hNotLt, Bool.false_eq_true, ↓reduceIte]; rfl)
            (by dsimp [c₂, c₁]; omega))
          rfl rfl rfl rfl rfl (by rw [List.length_drop]; dsimp [m]; omega)
          (by rw [List.length_drop, show idxBase + m + (leaves.length - m) = idxBase + leaves.length by omega]
              exact hFits)
          hProgR (by dsimp [c₂]; rw [hRet₁]; omega)

end Computational.Proofs.WordRAM.Link.NativeRelocCap
