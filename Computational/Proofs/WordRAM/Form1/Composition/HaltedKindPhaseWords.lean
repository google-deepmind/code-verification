/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`WCost` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
-- proof-setup: allow-public-import (`ramMPrimWordsAt`, `RAMPhaseMPrimWordsAt` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
-- proof-setup: allow-public-import (`ramCanonQueriesWhere`, `RAMPhaseCanonQueriesWhere` in statements)
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport

/-!
# Per-path `MPrim` query/answer word budgets for RAM phases (`HaltedKindPhaseWords`, C11B)

Untrusted, proofs only. Turns a weighted per-path query cost (`WCost`, from
`HaltedKindPhaseHalt`) plus a canonical query-buffer invariant (`ramCanonQueriesWhere`) whose
buffer predicate bounds each head-`false` query's I/O words by its weight into the step-inductive
`ramMPrimWordsAt` (and the phase-level `RAMPhaseMPrimWordsAt`).

A `.query ptr len _ _` step charges `c'.time - c.time - 1 = wordsFor w len +
(packBits w (encode ⟨q, ans⟩)).length` (`ramStep`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMMacros RAMProgram RAMSnapshot
  RAMStep ShortAnsAt ramCanonQueriesWhere RAMPhaseCanonQueriesWhere ramInstrPreCost ramLoad
  ramRunPhase ramRunWithin ramStep ramStepWithin supportAnsAt wordsFor packBits packBitsAux
  unpackWords)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_mono
  wCost_of_bind wCost_query_inr_bind mem_supportWhere_query_inr_bind)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (ramMPrimWordsAt
  RAMPhaseMPrimWordsAt)

/-! ## 1. Word arithmetic -/

theorem wordsFor_mono_w (w : ℕ) {m n : ℕ} (h : m ≤ n) : wordsFor w m ≤ wordsFor w n := by
  unfold wordsFor
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_div_right (by omega)

theorem packBitsAux_length_le_fuel (w : ℕ) : ∀ (fuel : ℕ) (bs : List Bool),
    (packBitsAux w fuel bs).length ≤ fuel
  | 0, _ => by simp [packBitsAux]
  | fuel + 1, [] => by simp [packBitsAux]
  | fuel + 1, b :: bs => by
    simp only [packBitsAux, List.length_cons]
    exact Nat.succ_le_succ (packBitsAux_length_le_fuel w fuel _)

theorem packBits_length_le_wordsFor (w : ℕ) (bs : List Bool) :
    (packBits w bs).length ≤ wordsFor w bs.length :=
  packBitsAux_length_le_fuel w _ bs

/-! ## 2. Buffer predicates -/

section Buffers

variable {ι : Type} (spec : OracleSpec ι)
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Decode-form word predicate: every head-`false` buffer that decodes to `q` charges, for every
short answer `a`, at most `wt q` I/O words (`wordsFor w rawLen + |packBits w (encode ⟨q,a⟩)|`). -/
@[expose] def qBufWD (w : ℕ) (ansB wt : spec.Domain → ℕ) (rawLen : ℕ) (bs : List Bool) : Prop :=
  bs.head? = some false → ∀ (q : spec.Domain) (rest : List Bool),
    BitCodec.decode (α := spec.Domain) bs = some (q, rest) →
    ∀ a : spec.Range q, ShortAnsAt spec ansB q a →
      wordsFor w rawLen + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length ≤
        wt q

/-- Budget-form word predicate (CliHop1 style, no codec law needed): every head-`false` buffer
decoding to `q` has `wordsFor w rawLen + wordsFor w (|encode q| + ansB q) ≤ wt q`. -/
@[expose] def qBufW (w : ℕ) (ansB wt : spec.Domain → ℕ) (rawLen : ℕ) (bs : List Bool) : Prop :=
  bs.head? = some false → ∀ (q : spec.Domain) (rest : List Bool),
    BitCodec.decode (α := spec.Domain) bs = some (q, rest) →
      wordsFor w rawLen + wordsFor w ((BitCodec.encode q).length + ansB q) ≤ wt q

/-- Encode-form word predicate: head-`false` buffers are canonical encodings `encode q` whose
I/O charge is at most `wt q` for every short answer (needs `LawfulBitCodec` to use). -/
@[expose] def qBufWE (w : ℕ) (ansB wt : spec.Domain → ℕ) (rawLen : ℕ) (bs : List Bool) : Prop :=
  bs.head? = some false → ∃ q : spec.Domain, bs = BitCodec.encode q ∧
    ∀ a : spec.Range q, ShortAnsAt spec ansB q a →
      wordsFor w rawLen + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length ≤
        wt q

variable {spec}

theorem qBufW_imp_qBufWD (w : ℕ) (ansB wt : spec.Domain → ℕ) (rawLen : ℕ) (bs : List Bool)
    (h : qBufW spec w ansB wt rawLen bs) : qBufWD spec w ansB wt rawLen bs := by
  intro hh q rest hd a ha
  have h1 := h hh q rest hd
  have h2 := packBits_length_le_wordsFor w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))
  have h3 := wordsFor_mono_w w (show (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ≤
    (BitCodec.encode q).length + ansB q from ha)
  omega

theorem qBufWE_imp_qBufWD (hLaw : LawfulBitCodec spec.Domain) (w : ℕ) (ansB wt : spec.Domain → ℕ)
    (rawLen : ℕ) (bs : List Bool) (h : qBufWE spec w ansB wt rawLen bs) :
    qBufWD spec w ansB wt rawLen bs := by
  intro hh q rest hd a ha
  obtain ⟨q₀, rfl, hq₀⟩ := h hh
  have hd0 := hLaw q₀ []
  rw [List.append_nil, hd] at hd0
  simp only [Option.some.injEq, Prod.mk.injEq] at hd0
  obtain ⟨rfl, -⟩ := hd0
  exact hq₀ a ha

end Buffers

/-! ## 3. Monotonicity of `ramCanonQueriesWhere` in the buffer predicate -/

theorem ramCanonQueriesWhere_mono_qBuf {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) {qBufOK qBufOK' : ℕ → List Bool → Prop}
    (hq : ∀ n bs, qBufOK n bs → qBufOK' n bs) (p : RAMProgram r) (maxTime : ℕ)
    (ansBudget : spec.Domain → ℕ) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget fuel c →
      ramCanonQueriesWhere spec w qBufOK' p maxTime ansBudget fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hHere, hNext⟩ => by
    refine ⟨?_, fun st hst => ?_⟩
    · revert hHere
      split
      · exact fun h hg => hq _ _ (h hg)
      · exact fun _ => trivial
    · have h := hNext st hst
      revert h
      split
      · exact ramCanonQueriesWhere_mono_qBuf w hq p maxTime ansBudget fuel _
      · exact fun _ => trivial

theorem ramPhaseCanonQueriesWhere_mono_qBuf {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {qBufOK qBufOK' : ℕ → List Bool → Prop}
    (hq : ∀ n bs, qBufOK n bs → qBufOK' n bs) {p : RAMProgram r} {T : ℕ}
    {ansBudget : spec.Domain → ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere spec w qBufOK p T ansBudget snap bs) :
    RAMPhaseCanonQueriesWhere spec w qBufOK' p T ansBudget snap bs :=
  fun c₀ hc₀ => ramCanonQueriesWhere_mono_qBuf w hq p T ansBudget T c₀ (h c₀ hc₀)

/-! ## 4. Query-step case analysis with the time formula -/

section Steps

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}

private theorem ramStep_query_casesT (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r)
    {ptr len o ol : Fin r} (hpc : p[c.pc]? = some (.query ptr len o ol)) :
    (∀ s ∈ support (ramStep (spec := spec) w M p c), s = .fault) ∨
    ∃ (q : spec.Domain) (rest : List Bool) (k : spec.Range q → RAMStep r),
      BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest) ∧
      (∀ ans c', k ans = .next c' →
        c'.time = c.time + 1 + wordsFor w (c.data.regs len) +
          (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length) ∧
      ramStep (spec := spec) w M p c =
        ((query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
          fun ans => pure (k ans)) := by
  unfold ramStep
  simp only [hpc]
  split_ifs with hf
  · rcases hd : BitCodec.decode (α := spec.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rest⟩
    · left; simp
    · right
      have pull_if (P : Prop) [Decidable P] (x y : RAMStep r) :
          (if P then (pure x : OracleComp (unifSpec + spec) (RAMStep r)) else pure y) =
            pure (if P then x else y) := by split_ifs <;> rfl
      simp only [pull_if]
      refine ⟨q, rest, _, rfl, ?_, rfl⟩
      intro ans c' h
      split_ifs at h
      cases h
      rfl
  · left; simp

private theorem ramStepWithin_query_casesT (w : ℕ) (M : RAMMacros) (maxTime : ℕ)
    (p : RAMProgram r) (c : RAMCfg r) {ptr len o ol : Fin r}
    (hpc : p[c.pc]? = some (.query ptr len o ol)) :
    (∀ s ∈ support (ramStepWithin (spec := spec) w M maxTime p c), s = .fault) ∨
    ∃ (q : spec.Domain) (rest : List Bool) (k : spec.Range q → RAMStep r),
      c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime ∧
      BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest) ∧
      (∀ ans c', k ans = .next c' →
        c'.time = c.time + 1 + wordsFor w (c.data.regs len) +
          (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q'))).length) ∧
      ramStepWithin (spec := spec) w M maxTime p c =
        ((query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
          fun ans => pure (k ans)) := by
  unfold ramStepWithin
  simp only [hpc]
  split_ifs with hpre
  · rcases ramStep_query_casesT (spec := spec) w M p c hpc with hF | ⟨q, rest, k, hd, hk, hstep⟩
    · left
      intro s hs
      rw [mem_support_bind_iff] at hs
      obtain ⟨s₀, hs₀, hs⟩ := hs
      rw [hF s₀ hs₀] at hs
      simpa using hs
    · right
      rw [hstep, bind_assoc]
      refine ⟨q, rest, fun ans => match k ans with
        | .next c' => if c'.time ≤ maxTime then .next c' else .fault
        | .halt out c' => if c'.time ≤ maxTime then .halt out c' else .fault
        | .fault => .fault, by simpa [ramInstrPreCost, Nat.add_assoc] using hpre, hd, ?_, ?_⟩
      · intro ans c' h
        cases hka : k ans with
        | next c'' =>
          simp only [hka] at h
          split_ifs at h
          cases h
          exact hk ans _ hka
        | halt out c'' =>
          simp only [hka] at h
          split_ifs at h
        | fault => simp only [hka] at h; cases h
      · refine bind_congr fun ans => ?_
        rw [pure_bind]
        cases h : k ans with
        | next c' => simp only [h]; split_ifs <;> rfl
        | halt out c' => simp only [h]; split_ifs <;> rfl
        | fault => simp only [h]
  · left; simp

end Steps

/-! ## 5. `WCost` + canonical word buffers ⇒ `ramMPrimWordsAt` -/

section Words

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}

/-- **Words from cost (decode form).** -/
theorem ramMPrimWordsAt_of_wCost_canonD (ansB wt : spec.Domain → ℕ) (w : ℕ) (p : RAMProgram r)
    (maxTime : ℕ) :
    ∀ (fuel rem : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w (qBufWD spec w ansB wt) p maxTime ansB fuel c →
      WCost (ShortAnsAt spec ansB) wt (ramRunWithin w RAMMacros.none p maxTime fuel c) rem →
      ramMPrimWordsAt spec w p maxTime ansB fuel rem c := by
  intro fuel
  induction fuel with
  | zero => intro rem c _ _; simp [ramMPrimWordsAt]
  | succ fuel ih =>
    intro rem c hC hW
    obtain ⟨hHere, hNextC⟩ := hC
    simp only [ramRunWithin] at hW
    simp only [ramMPrimWordsAt]
    intro st hst
    have hC' := hNextC st hst
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge.supportAnsAt_eq_supportWhere]
      at hst
    rcases st with c' | ⟨out, c'⟩ | _
    · dsimp only at hC' ⊢
      split
      · rename_i ptr len o ol hpc
        simp only [hpc] at hHere
        rcases ramStepWithin_query_casesT (spec := spec) w RAMMacros.none maxTime p c hpc with
          hF | ⟨q, rest, k, hpre, hd, hk, hstep⟩
        · exact nomatch hF _ (supportWhere_subset_support _ _ hst)
        · rw [hstep, bind_assoc] at hW
          rw [hstep] at hst
          rw [wCost_query_inr_bind] at hW
          rw [mem_supportWhere_query_inr_bind] at hst
          obtain ⟨a, ha, hka⟩ := hst
          simp only [supportWhere, construct_pure, Set.mem_singleton_iff] at hka
          have hc := hW.2 a ha
          rw [pure_bind, ← hka] at hc
          have htime := hk a c' hka.symm
          split_ifs with hh
          · have hB := hHere hpre hh q rest hd a ha
            exact ⟨by omega, ih _ _ hC' (wCost_mono hc (by omega))⟩
          · exact ih _ _ hC' (wCost_mono hc (by omega))
      · obtain ⟨r', hr, h⟩ := wCost_of_bind hW hst
        exact ih _ _ hC' (wCost_mono h hr)
    · trivial
    · trivial

/-- **Words from cost (budget form, no codec law).** -/
theorem ramMPrimWordsAt_of_wCost_canon (ansB wt : spec.Domain → ℕ) (w : ℕ) (p : RAMProgram r)
    (maxTime : ℕ) (fuel rem : ℕ) (c : RAMCfg r)
    (hC : ramCanonQueriesWhere spec w (qBufW spec w ansB wt) p maxTime ansB fuel c)
    (hW : WCost (ShortAnsAt spec ansB) wt (ramRunWithin w RAMMacros.none p maxTime fuel c) rem) :
    ramMPrimWordsAt spec w p maxTime ansB fuel rem c :=
  ramMPrimWordsAt_of_wCost_canonD ansB wt w p maxTime fuel rem c
    (ramCanonQueriesWhere_mono_qBuf w (qBufW_imp_qBufWD w ansB wt) p maxTime ansB fuel c hC) hW

/-- **Words from cost (encode form, `LawfulBitCodec`).** -/
theorem ramMPrimWordsAt_of_wCost_canonE (hLaw : LawfulBitCodec spec.Domain)
    (ansB wt : spec.Domain → ℕ) (w : ℕ) (p : RAMProgram r)
    (maxTime : ℕ) (fuel rem : ℕ) (c : RAMCfg r)
    (hC : ramCanonQueriesWhere spec w (qBufWE spec w ansB wt) p maxTime ansB fuel c)
    (hW : WCost (ShortAnsAt spec ansB) wt (ramRunWithin w RAMMacros.none p maxTime fuel c) rem) :
    ramMPrimWordsAt spec w p maxTime ansB fuel rem c :=
  ramMPrimWordsAt_of_wCost_canonD ansB wt w p maxTime fuel rem c
    (ramCanonQueriesWhere_mono_qBuf w (qBufWE_imp_qBufWD hLaw w ansB wt) p maxTime ansB fuel c hC)
    hW

/-- **Phase level (decode form).** -/
theorem ramPhaseMPrimWordsAt_of_wCost_canonD (ansB wt : spec.Domain → ℕ) (w : ℕ)
    (p : RAMProgram r) (T rem : ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    (hC : RAMPhaseCanonQueriesWhere spec w (qBufWD spec w ansB wt) p T ansB snap bs)
    (hW : WCost (ShortAnsAt spec ansB) wt (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs)
      rem) :
    RAMPhaseMPrimWordsAt spec w p T rem ansB snap bs := by
  intro c₀ hload
  simp only [ramRunPhase, hload] at hW
  exact ramMPrimWordsAt_of_wCost_canonD ansB wt w p T T rem c₀ (hC c₀ hload) hW

/-- **Phase level (budget form).** `RAMPhaseCanonQueriesWhere` with `qBufW` + `WCost` on
`ramRunPhase` ⇒ `RAMPhaseMPrimWordsAt`. -/
theorem ramPhaseMPrimWordsAt_of_wCost_canon (ansB wt : spec.Domain → ℕ) (w : ℕ)
    (p : RAMProgram r) (T rem : ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    (hC : RAMPhaseCanonQueriesWhere spec w (qBufW spec w ansB wt) p T ansB snap bs)
    (hW : WCost (ShortAnsAt spec ansB) wt (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs)
      rem) :
    RAMPhaseMPrimWordsAt spec w p T rem ansB snap bs :=
  ramPhaseMPrimWordsAt_of_wCost_canonD ansB wt w p T rem snap bs
    (ramPhaseCanonQueriesWhere_mono_qBuf (qBufW_imp_qBufWD w ansB wt) hC) hW

end Words

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
