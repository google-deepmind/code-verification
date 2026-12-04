/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Compile.BlobAIQ  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.PhaseOKHalts  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.PhaseHaltsWhere  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: phase halting from the `gsupp`-strengthened obligation `PhaseOKG`

Untrusted. T1's handle and finish phases are stated with `CompileSim.PhaseOKG`, whose suffix
facts hold only for body values in the guarded support `gsupp I Ans (wireEval cm ρ)`. This file
is the `PhaseOKG` analogue of `PhaseOKHalts`:

* `supportWhere_subset_gsupp`: the answer-restricted support lies inside `gsupp I A` whenever
  the restriction `P` implies `A`.
* `phaseOKG_sim_halts`: under any `impl` answering inside `Ans`, a `PhaseOKG` phase halts on every
  outcome within its fuel, with output/snapshot `Rel`-related to `m v` for a value `v` of the wire
  semantics after `impl` that also lies in `gsupp I Ans (wireEval cm ρ)`.
* `phaseOKG_where_halts`: the same over `supportWhere P` for `P ⇒ Ans`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PhaseOKGHalts

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr ramLoad
  ramRunPhase wordsFor Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs FrameDiscipline wireSpec wireEval
  AnsPred ansGuard gsupp)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn simulateQ_of_compOK_eq)
open Computational.Proofs.WordRAM.Compile.PhaseSim (ramLoad_pc support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere supportWhere
  supportWhere_eq_support_simulateQ)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (phase3_sim_halts answersIn_implWhere)
open OracleComp OracleSpec

section Gsupp

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- The answer-restricted support lies in the guarded support when `P` implies `A`. -/
theorem supportWhere_subset_gsupp (A : AnsPred I)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → A g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) : supportWhere P oa ⊆ gsupp I A oa := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro y hy
    simp only [Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    exact Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_pure_self A _
  | query_bind t mx ih =>
    intro y hy
    rcases t with u | ⟨g, x⟩
    · change y ∈ ⋃ v, supportWhere P (mx v) at hy
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hy
      have hq : v ∈ gsupp I A (query (spec := unifSpec + wireSpec I) (.inl u)) := by
        simp [gsupp, ansGuard, OptionT.run_lift]
      exact Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_bind_of A hq (ih v hv)
    · change y ∈ ⋃ (a : (wireSpec I).Range ⟨g, x⟩) (_ : P ⟨g, x⟩ a), supportWhere P (mx a) at hy
      obtain ⟨a, ha, hv⟩ := Set.mem_iUnion₂.mp hy
      exact Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_bind_of A
        (Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query A g x a (hPA g x a ha))
        (ih a hv)

end Gsupp

section CompOKGPhase

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Phase halting from `PhaseOKG`, after simulation.** -/
theorem phaseOKG_sim_halts (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (p : RAMProgram numRegs) (fuel : Nat) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl Ans) :
    ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧
        ∃ v ∈ support (simulateQ impl (wireEval cm ρ)), v ∈ gsupp I Ans (wireEval cm ρ) ∧
          Rel (out, ⟨c.data, c.touched⟩) (m v) := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz
    ⟨hp.1, hp.2.2⟩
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
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  intro o ho
  obtain ⟨z, hz, rfl, htime⟩ := phase3_sim_halts impl w M p fuel snap bs hload hP (F (gP c0)) hB1
    PreS (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho
  have hzr := support_simulateQ_subset impl _ hz
  refine ⟨_, _, rfl, by omega, z.1, hval z hz, (hexit z hzr).2.2, ?_⟩
  exact (hsufz z hzr).2.2.2

/-- **Phase halting from `PhaseOKG` over the answer-restricted support**, for any `P ⇒ Ans`. -/
theorem phaseOKG_where_halts (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (p : RAMProgram numRegs) (fuel : Nat) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → Ans g x y) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧
        ∃ v ∈ supportWhere P (wireEval cm ρ), v ∈ gsupp I Ans (wireEval cm ρ) ∧
          Rel (out, ⟨c.data, c.touched⟩) (m v) := by
  simp only [supportWhere_eq_support_simulateQ]
  exact phaseOKG_sim_halts w M enc Ans p fuel snap bs cm ρ m Rel h (implWhere P)
    (answersIn_implWhere Ans P hPA)

end CompOKGPhase

end Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
