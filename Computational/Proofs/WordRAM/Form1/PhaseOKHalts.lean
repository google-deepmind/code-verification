/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Transducer  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.PhaseFromSpec

/-!
# Form-1 bridge: phase halting from the T1 phase obligation `PhaseOK` (G4 from T1)

Untrusted. `Transducer.phaseOK_coup` gives only a value coupling for `evalRAMPhase` (which maps a
fault to a default output). The form-1 resource predicate needs *halting*. This file derives it
from the same obligation `PhaseOK`:

* `phase3_sim_halts`: a prefix/body/suffix/`halt` phase whose body model does not fault after
  `impl` halts on every outcome after `impl`, within `tP + tB + tS + 1 + hw`.
* `phaseOK_sim_halts`: under any `impl` answering inside `Ans` (`AnswersIn`), a `PhaseOK` phase
  halts on every outcome after `impl`, within its fuel, with output/snapshot related by `Rel` to
  some value of the wire semantics after `impl`. No-fault is not an extra hypothesis: it follows
  from the `CompOK` equation (the guarded model equals the guarded wire semantics, which never
  faults inside `Ans`).
* `phaseOK_where_halts`: the same over the answer-restricted support `supportWhere P`, for any
  `P` implying `Ans` (the form of the answer-bounded trusted obligations).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PhaseOKHalts

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr ramLoad
  ramRunPhase wordsFor Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs FrameDiscipline wireSpec wireEval
  AnsPred)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn simulateQ_of_compOK_eq)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap ramLoad_pc
  support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK obind_map_det blockSpec_supp)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (specWhere implWhere supportWhere
  supportWhere_eq_support_simulateQ)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_halts)
open OracleComp OracleSpec

/-- Simulated support of an `Option.map`. -/
theorem mem_support_sim_map_some {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) {α β : Type} (k : α → β)
    (X : OracleComp spec (Option α)) (b : β) :
    some b ∈ support (simulateQ impl (Option.map k <$> X)) ↔
      ∃ a, some a ∈ support (simulateQ impl X) ∧ k a = b := by
  rw [simulateQ_map, support_map]
  constructor
  · rintro ⟨o, ho, he⟩
    rcases o with _ | a
    · cases he
    · exact ⟨a, ho, Option.some_inj.mp he⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨some a, ha, rfl⟩

theorem none_mem_support_sim_map {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) {α β : Type} (k : α → β)
    (X : OracleComp spec (Option α)) :
    none ∈ support (simulateQ impl (Option.map k <$> X)) ↔ none ∈ support (simulateQ impl X) := by
  rw [simulateQ_map, support_map]
  constructor
  · rintro ⟨o, ho, he⟩
    rcases o with _ | a
    · exact ho
    · cases he
  · intro h
    exact ⟨none, h, rfl⟩

section Generic

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))

/-- **Three-block phase halting after simulation.** Hypotheses as `Transducer.phase3_coup`
(without the value side), plus no-fault of the body model after `impl`. Every outcome after
`impl` is the halting output of a suffix exit `gS z.2` of a non-faulting body exit `z`. -/
theorem phase3_sim_halts (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {lP lB lS tP tB tS hw : Nat} {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop}
    {gP gS : RAMCfg r → RAMCfg r}
    (hP : BlockSpec (spec := spec) w M p 0 lP (fun c => c = c0) PostP tP
      (fun c => pure (some (gP c))))
    {V : Type} (Fz : OracleComp (unifSpec + spec) (Option (V × RAMCfg r)))
    (hB : BlockSpec (spec := spec) w M p lP lB (fun c => c = gP c0) PostB tB
      (fun _ => Option.map Prod.snd <$> Fz))
    (PreS : RAMCfg r → Prop)
    (hPreS : ∀ z, some z ∈ support Fz → z.2.pc = lP + lB → PreS z.2)
    (hS : BlockSpec (spec := spec) w M p (lP + lB) lS PreS PostS tS (fun c => pure (some (gS c))))
    (ptr len : Fin r) (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hF : tP + tB + tS + 1 + hw ≤ fuel)
    (hnn : none ∉ support (simulateQ impl Fz))
    (hfit : ∀ z, some z ∈ support Fz →
      Fits w ((gS z.2).data.regs ptr + wordsFor w ((gS z.2).data.regs len)))
    (hwords : ∀ z, some z ∈ support Fz → wordsFor w ((gS z.2).data.regs len) ≤ hw) :
    ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w M p fuel snap bs)),
      ∃ z, some z ∈ support (simulateQ impl Fz) ∧
        o = some (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2)) ∧
        (haltCfg w ptr len (gS z.2)).time ≤ tP + tB + tS + 1 + hw := by
  have hP' := blockSpec_supp hP
  have hB' := blockSpec_supp hB
  have hB0 : BlockSpec (spec := spec) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => PostB c c' ∧ some c' ∈ support (Option.map Prod.snd <$> Fz)) tB
      (fun _ => Option.map Prod.snd <$> Fz) := by
    rw [Nat.zero_add]; exact hB'
  have hPB := BlockSpec.seq hP' hB0 (by
    rintro c c' - rfl - ⟨-, hs⟩
    simpa [eq_comm] using hs)
  have hPB' := blockSpec_supp hPB
  have hS0 : BlockSpec (spec := spec) w M p (0 + (lP + lB)) lS PreS PostS tS
      (fun c => pure (some (gS c))) := by
    rw [Nat.zero_add]; exact hS
  have hPBS := BlockSpec.seq hPB' hS0 (by
    rintro c c' - rfl hc' ⟨-, hsupp⟩
    simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
    obtain ⟨o, ho, he⟩ := hsupp
    rcases o with _ | z
    · cases he
    · cases he
      exact hPreS z ho (by simpa using hc'))
  have hBlk := hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> Fz) (by
    rintro c ⟨-, rfl⟩
    simp only [obind_pure_some]
    exact obind_map_det Fz Prod.snd gS)
  have hsim : ∀ c', some c' ∈ support (simulateQ impl (Option.map (gS ∘ Prod.snd) <$> Fz)) →
      ∃ z, some z ∈ support (simulateQ impl Fz) ∧ gS z.2 = c' := fun c' hc' =>
    (mem_support_sim_map_some impl _ Fz c').mp hc'
  intro o ho
  obtain ⟨c', hc', -, rfl, htime⟩ := ramRunPhase_sim_halts impl w M p fuel snap bs hload hBlk
    (c0 := c0) rfl ptr len hhalt ((none_mem_support_sim_map impl _ Fz).not.mpr hnn)
    (fun c' hc' => by
      obtain ⟨z, hz, rfl⟩ := hsim c' hc'
      exact hfit z (support_simulateQ_subset impl _ hz))
    (fun c' hc' => by
      obtain ⟨z, hz, rfl⟩ := hsim c' hc'
      exact hwords z (support_simulateQ_subset impl _ hz))
    (hw := hw) (by omega) (o := o) ho
  obtain ⟨z, hz, rfl⟩ := hsim c' hc'
  exact ⟨z, hz, rfl, htime⟩

end Generic

section CompOKPhase

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Phase halting from `PhaseOK`, after simulation.** Under any `impl` answering inside `Ans`,
every outcome of a `PhaseOK` phase halts within `fuel`, and its output and final snapshot are
`Rel`-related to `m v` for a value `v` of the wire semantics after `impl`. -/
theorem phaseOK_sim_halts (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (p : RAMProgram numRegs) (fuel : Nat) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w M enc Ans p fuel snap bs cm ρ m Rel)
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl Ans) :
    ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧
        ∃ v ∈ support (simulateQ impl (wireEval cm ρ)),
          Rel (out, ⟨c.data, c.touched⟩) (m v) := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ, hB⟩ := hok ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hB.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 := by
    intro z hz
    refine ⟨?_, hJ (gP c0) ⟨hpre, hfits⟩ z.1 z.2 hz⟩
    have hz' : some z.2 ∈ support (Option.map Prod.snd <$> F (gP c0)) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    exact (hB.post (gP c0) ⟨hP1, hpre, hfits⟩ z.2 hz').1.1
  have hEq := simulateQ_of_compOK_eq impl Ans hA cm ρ (F (gP c0)) (hEqA (gP c0))
  have hnn : none ∉ support (simulateQ impl (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ impl (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨_, -, he⟩ := h1
    cases he
  have hval : ∀ z, some z ∈ support (simulateQ impl (F (gP c0))) →
      z.1 ∈ support (simulateQ impl (wireEval cm ρ)) := by
    intro z hz
    have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ impl (F (gP c0))) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨v, hv, he⟩ := h1
    cases he
    exact hv
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2
  intro o ho
  obtain ⟨z, hz, rfl, htime⟩ := phase3_sim_halts impl w M p fuel snap bs hload hP (F (gP c0)) hB1
    PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt hF hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho
  refine ⟨_, _, rfl, by omega, z.1, hval z hz, ?_⟩
  exact (hsufz z (support_simulateQ_subset impl _ hz)).2.2.2

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
/-- `implWhere P` answers inside `Ans` whenever `P` implies `Ans`. -/
theorem answersIn_implWhere (Ans : AnsPred I)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → Ans g x y) :
    AnswersIn (implWhere (spec := wireSpec I) P) Ans := by
  intro g x y hy
  simp only [implWhere, support_map, Set.mem_image] at hy
  obtain ⟨⟨y', hy'⟩, -, rfl⟩ := hy
  exact hPA g x y' hy'

/-- **Phase halting from `PhaseOK` over the answer-restricted support.** For any answer
restriction `P` implying `Ans` (e.g. "answer bits fit", given the codec facts that make short
answers lie inside `Ans`). -/
theorem phaseOK_where_halts (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (p : RAMProgram numRegs) (fuel : Nat) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → Ans g x y) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧
        ∃ v ∈ supportWhere P (wireEval cm ρ), Rel (out, ⟨c.data, c.touched⟩) (m v) := by
  simp only [supportWhere_eq_support_simulateQ]
  exact phaseOK_sim_halts w M enc Ans p fuel snap bs cm ρ m Rel h (implWhere P)
    (answersIn_implWhere Ans P hPA)

end CompOKPhase

end Computational.Proofs.WordRAM.Form1.PhaseOKHalts
