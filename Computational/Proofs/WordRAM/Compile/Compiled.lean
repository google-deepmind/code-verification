/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import

/-!
# The compiled transducer computes the reduction

**Not trusted.**

Top-level corollary of `Phase.phaseOK_init` / `phaseOK_handle` / `phaseOK_finish` and
`Transducer.transducer_eval_eq_liftN`.

* `InitCode` / `HandleCode` / `FinishCode`: one phase program's layout facts (deserializer
  `DesOK`, glue, `CompOK` body, serializer `SerOK`, halt), with existential layout parameters and
  the shared width parameters `HB Δ qFuel tS` exposed.
* `gsupp_of_simulateQ`: under an implementation answering inside `Ans`, every simulated result lies
  in the guarded support. `coup_restrict_map` uses it to add a support fact to a phase coupling.
* `transducer_eval_eq_compiled`: the compiled transducer computes `R.eval`. The body's
  `compFitsW` comes from a user invariant `Reach n s` (fuel-indexed, closed under the guarded
  supports of `R.init` / `R.handle`), not from a hypothesis over every state.
* `WidthOK_of_steps` / `WidthOK_of_log`: the width side condition from one closed bound,
  `w ≥ log₂ (HB + (qFuel + 2)·T + T·(w + 1)) + 1`, with `T` bounding the phase times.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK SerOK WidthOK
  finLoadCode fits_mono pairLoadCode regLen regOut serPostCode serPreCode stStoreCode)

namespace Computational.Proofs.WordRAM.Compile.Compiled

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr Fits ramLoad
  evalRAMPhase TransducerWireSpec)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval wireBridge AnsPred
  ansGuard gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW CompOK)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn simulateQ_ansGuard_run)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl
  wireHandlerImpl transducer_eval_eq_liftN)
open Computational.Proofs.WordRAM.Compile.PhaseSim (support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup mkTransducer)
open OracleComp OracleSpec

/-! ## 1. Width condition from the step budget -/

/-! ## 2. Guarded support and coupling restriction -/

section Guarded

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
  (Ans : AnsPred I)

/-- Under an implementation answering inside `Ans`, simulated results are in the guarded support. -/
theorem gsupp_of_simulateQ (hA : AnswersIn impl Ans) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) {a : α} (ha : a ∈ support (simulateQ impl oa)) :
    a ∈ gsupp I Ans oa := by
  have h := simulateQ_ansGuard_run impl Ans hA oa
  have ha' : some a ∈ support (simulateQ impl (simulateQ (ansGuard I Ans) oa).run) := by
    rw [h, support_map]; exact ⟨a, ha, rfl⟩
  exact support_simulateQ_subset impl _ ha'

/-- **Coupling restriction.** A coupling with the lifted simulation of `m <$> W` can be
strengthened by any fact holding on `m v` for `v` in the guarded support of `W`. -/
theorem coup_restrict_map (hA : AnswersIn impl Ans) {α β γ : Type} {R : α → β → Prop}
    (x : OptionT (OracleComp spec') α) (W : OracleComp (unifSpec + wireSpec I) γ) (m : γ → β)
    (P : β → Prop) (hP : ∀ v ∈ gsupp I Ans W, P (m v))
    (h : Coup R x (simulateQ (liftImpl impl) (m <$> W))) :
    Coup (fun a b => R a b ∧ P b) x (simulateQ (liftImpl impl) (m <$> W)) := by
  obtain ⟨J, h1, h2, h3⟩ := h
  refine ⟨J, h1, h2, fun p hp => ⟨h3 p hp, ?_⟩⟩
  have hs : some p.2 ∈ support (Prod.snd <$> J).run := by
    rw [OptionT.run_map, support_map]; exact ⟨some p, hp, rfl⟩
  rw [h2, simulateQ_liftImpl, OptionT.run_lift] at hs
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hs
  obtain ⟨b, hb, hbe⟩ := hs
  rw [← hbe] at hb
  rw [simulateQ_map, support_map] at hb
  obtain ⟨v, hv, hve⟩ := hb
  rw [← hve]
  exact hP v (gsupp_of_simulateQ impl Ans hA W hv)

end Guarded

/-! ## 3. Phase programs -/

section Code

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

end Code

/-! ## 4. The top-level corollary -/

section Top

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

end Top

end Computational.Proofs.WordRAM.Compile.Compiled
