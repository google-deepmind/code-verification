/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PhaseSim  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.RestrictSupport  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: phase halting from a block spec (G4 from T1)

Untrusted. The T1 phase facts are `BlockSpec`s plus a no-fault fact *after* an implementation
`impl` (`none ∉ support (simulateQ impl (f c0))`). Here they give phase halting over the support
after `impl`, keeping the halting configuration (not only the decoded output as
`PhaseSim.evalRAMPhase_sim` does):

* `ramRunPhase_sim_eq`: after `simulateQ impl`, a phase = block model then `halt`.
* `ramRunPhase_sim_halts`: every outcome after `impl` is `some (haltOut, haltCfg c')` for a
  model exit `c'` with `haltCfg c'` within `t + 1 + hw` time.
* `ramRunPhase_where_halts`: the same over the answer-restricted support `supportWhere P`
  (`impl := implWhere P`), the form of the answer-bounded phase obligations.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PhaseFromSpec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr ramRunWithin
  ramLoad ramRunPhase unpackWords wordsFor Fits)
open Computational.Proofs.WordRAM.RamLib.Run (obind)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)
open Computational.Proofs.WordRAM.Compile.PhaseSim (support_simulateQ_subset
  codeSpec_ramRunWithin_eq_sim ramRunWithin_halt haltOut ramLoad_pc ramLoad_time)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (specWhere implWhere supportWhere
  supportWhere_eq_support_simulateQ)
open OracleComp OracleSpec

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- Configuration after `halt ptr len` from `c`. -/
@[expose] def haltCfg (w : Nat) (ptr len : Fin r) (c : RAMCfg r) : RAMCfg r :=
  { c with time := c.time + 1 + wordsFor w (c.data.regs len),
           touched := c.touched ∪ Finset.Ico (c.data.regs ptr)
             (c.data.regs ptr + wordsFor w (c.data.regs len)) }

section Sim

variable {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))

/-- **Phase after simulation, keeping the halting configuration.** -/
theorem ramRunPhase_sim_eq (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {L t hw : Nat} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hB : BlockSpec w M p 0 L Pre Post t f) (hPre : Pre c0) (ptr len : Fin r)
    (hhalt : p[L]? = some (.halt ptr len))
    (hnn : none ∉ support (simulateQ impl (f c0)))
    (hfit : ∀ c', some c' ∈ support (simulateQ impl (f c0)) →
      Fits w (c'.data.regs ptr + wordsFor w (c'.data.regs len)))
    (hwords : ∀ c', some c' ∈ support (simulateQ impl (f c0)) → wordsFor w (c'.data.regs len) ≤ hw)
    (hF : t + 1 + hw ≤ fuel) :
    simulateQ impl (ramRunPhase (spec := spec) w M p fuel snap bs) =
      simulateQ impl (Option.map (fun c' => (haltOut w ptr len c', haltCfg w ptr len c')) <$>
        f c0) := by
  have hc0t : c0.time = 0 := ramLoad_time hload
  have hbr := codeSpec_ramRunWithin_eq_sim impl hB (c := c0) ⟨ramLoad_pc hload, hPre⟩ hnn
    (fun o => o)
    (fun c' => pure (some (haltOut w ptr len c', haltCfg w ptr len c'))) fuel 1
    (by omega)
    (fun c' hc' F' hF' => by
      have hc'0 := support_simulateQ_subset impl _ hc'
      obtain ⟨⟨hpc, -⟩, htime⟩ := hB.post c0 ⟨ramLoad_pc hload, hPre⟩ c' hc'0
      have hhw : wordsFor w (c'.data.regs len) ≤ hw := hwords c' hc'
      obtain ⟨F'', rfl⟩ : ∃ F'', F' = F'' + 1 := ⟨F' - 1, by omega⟩
      have htf : c'.time + 1 + wordsFor w (c'.data.regs len) ≤ fuel := by omega
      rw [ramRunWithin_halt w M p fuel c' ptr len (by rw [hpc]; simpa using hhalt)
        (hfit c' hc') htf]
      simp [haltOut, haltCfg])
    fuel (by omega)
  have hrun : ramRunPhase (spec := spec) w M p fuel snap bs = ramRunWithin w M p fuel fuel c0 := by
    unfold ramRunPhase; rw [hload]
  rw [hrun, show ramRunWithin (spec := spec) w M p fuel fuel c0 =
    (fun o => o) <$> ramRunWithin (spec := spec) w M p fuel fuel c0 by simp, hbr]
  congr 1
  simp only [obind, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  rcases o with _ | c' <;> simp

/-- **Phase halting after simulation.** Every outcome is the halting output of a model exit,
within `t + 1 + hw` time, and the model exit satisfies `Post`. -/
theorem ramRunPhase_sim_halts (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {L t hw : Nat} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hB : BlockSpec w M p 0 L Pre Post t f) (hPre : Pre c0) (ptr len : Fin r)
    (hhalt : p[L]? = some (.halt ptr len))
    (hnn : none ∉ support (simulateQ impl (f c0)))
    (hfit : ∀ c', some c' ∈ support (simulateQ impl (f c0)) →
      Fits w (c'.data.regs ptr + wordsFor w (c'.data.regs len)))
    (hwords : ∀ c', some c' ∈ support (simulateQ impl (f c0)) → wordsFor w (c'.data.regs len) ≤ hw)
    (hF : t + 1 + hw ≤ fuel) :
    ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w M p fuel snap bs)),
      ∃ c', some c' ∈ support (simulateQ impl (f c0)) ∧ Post c0 c' ∧
        o = some (haltOut w ptr len c', haltCfg w ptr len c') ∧
        (haltCfg w ptr len c').time ≤ t + 1 + hw := by
  intro o ho
  rw [ramRunPhase_sim_eq impl w M p fuel snap bs hload hB hPre ptr len hhalt hnn hfit hwords hF,
    simulateQ_map, support_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rcases o' with _ | c'
  · exact absurd ho' hnn
  · have hc0t : c0.time = 0 := ramLoad_time hload
    obtain ⟨⟨-, hpost⟩, htime⟩ :=
      hB.post c0 ⟨ramLoad_pc hload, hPre⟩ c' (support_simulateQ_subset impl _ ho')
    have hhw := hwords c' ho'
    refine ⟨c', ho', hpost, rfl, ?_⟩
    simp only [haltCfg]
    omega

end Sim

/-- **Phase halting over the answer-restricted support.** As `ramRunPhase_sim_halts` with
`impl := implWhere P`, stated with `supportWhere P` on both sides. -/
theorem ramRunPhase_where_halts (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {L t hw : Nat} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hB : BlockSpec w M p 0 L Pre Post t f) (hPre : Pre c0) (ptr len : Fin r)
    (hhalt : p[L]? = some (.halt ptr len))
    (hnn : none ∉ supportWhere P (f c0))
    (hfit : ∀ c', some c' ∈ supportWhere P (f c0) →
      Fits w (c'.data.regs ptr + wordsFor w (c'.data.regs len)))
    (hwords : ∀ c', some c' ∈ supportWhere P (f c0) → wordsFor w (c'.data.regs len) ≤ hw)
    (hF : t + 1 + hw ≤ fuel) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := spec) w M p fuel snap bs),
      ∃ c', some c' ∈ supportWhere P (f c0) ∧ Post c0 c' ∧
        o = some (haltOut w ptr len c', haltCfg w ptr len c') ∧
        (haltCfg w ptr len c').time ≤ t + 1 + hw := by
  simp only [supportWhere_eq_support_simulateQ] at hnn hfit hwords ⊢
  exact ramRunPhase_sim_halts (implWhere P) w M p fuel snap bs hload hB hPre ptr len hhalt hnn hfit
    hwords hF

end Computational.Proofs.WordRAM.Form1.PhaseFromSpec
