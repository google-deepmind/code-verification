/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.RamLib.Spec
public import Computational.Proofs.WordRAM.Compile.Simulation  -- proof-setup: allow-public-import

/-!
# Phase simulation: from block specs to phase couplings

Untrusted. `CodeSpec.ramRun_eq` needs `none ∉ support (f c)`, which fails for blocks that query the
target: the RAM faults on answers outside the answer predicate. Here the bridge is proved *after*
an implementation `impl` (e.g. `chal ∘ₛ wireBridge I`), under which such blocks never fault.

* `support_simulateQ_subset`: simulation only removes paths.
* `ramRun_runIn_sim` / `CodeSpec.ramRun_eq_sim`: the `ramRun` bridge after `simulateQ impl`.
* `ramRun_halt`: a `halt` instruction.
* `evalRAMPhase_sim`: a phase = load, block, `halt`; after `simulateQ impl` it is the block model
  followed by the halting output.
* `phase_coup`: the phase coupling of `Simulation.transducer_eval_eq_lift` from a block model of
  the shape `Option.map k <$> F` (`F` the joint value/configuration computation of `CompOK`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PhaseSim

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMSnapshot RAMInstr ramStep ramRun
  ramInstrPreCost ramStepWithin ramRunWithin ramLoad ramRunPhase evalRAMPhase unpackWords wordsFor Fits)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some runIn runInK InR runIn_out
  runIn_step runIn_deadline ramRun_succ ramRunWithin_succ)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup Coup.lift liftImpl simulateQ_liftImpl)
open OracleComp OracleSpec

/-! ## Simulation removes paths -/

theorem support_simulateQ_subset {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) {α : Type} (oa : OracleComp spec α) :
    support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q mx ih =>
    intro x hx
    simp only [simulateQ_query_bind, mem_support_bind_iff] at hx
    obtain ⟨u, -, hu⟩ := hx
    rw [mem_support_bind_iff]
    exact ⟨u, by simp; exact Set.mem_univ _, ih u hu⟩

/-! ## The `ramRun` bridge after simulation -/

section Bridge

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))

/-- **Simulated bridge (`ramRunWithin`).** As `Run.ramRunWithin_runIn`, but only the *simulated*
region run has to avoid `none`, and the continuation has to agree only after simulation. -/
theorem ramRunWithin_runIn_sim (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi T maxTime K : Nat)
    (hmax : T ≤ maxTime) {β : Type}
    (φ : Option (List Bool × RAMCfg r) → Option β)
    (g : RAMCfg r → OracleComp (unifSpec + spec) (Option β)) :
    ∀ (c : RAMCfg r) (F : Nat), T - c.time + K ≤ F →
      none ∉ support (simulateQ impl (runIn (spec := spec) w M p lo hi T c)) →
      (∀ c', some c' ∈ support (simulateQ impl (runIn (spec := spec) w M p lo hi T c)) →
        ∀ F', K ≤ F' → simulateQ impl (φ <$> ramRunWithin (spec := spec) w M p maxTime F' c') =
          simulateQ impl (g c')) →
      simulateQ impl (φ <$> ramRunWithin (spec := spec) w M p maxTime F c) =
        simulateQ impl (obind (runIn w M p lo hi T c) g) := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro F hF hnn hg
    by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < T
      · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
        have hstep := runIn_step (spec := spec) w M p lo hi T c hR hT
        rw [hstep] at hnn hg
        rw [ramRunWithin_succ, hstep]
        unfold obind ramStepWithin at *
        rcases hp : p[c.pc]? with _ | instr
        · exfalso; apply hnn; simp [hp, runInK]
        · simp only [hp] at hnn hg ⊢
          by_cases hpT : c.time + ramInstrPreCost w M instr c.data.regs ≤ T
          · have hpM : c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime := by omega
            simp only [hpT, hpM, ite_true, bind_assoc, map_bind, simulateQ_bind] at hnn hg ⊢
            refine bind_congr_of_forall_mem_support _ fun s hs => ?_
            cases s with
            | next c₁ =>
              by_cases hc₁T : c₁.time ≤ T
              · have hc₁M : c₁.time ≤ maxTime := by omega
                simp only [hc₁T, hc₁M, ite_true, pure_bind, runInK, simulateQ_pure]
                have hnn' : none ∉ support (simulateQ impl
                    (if c.time < c₁.time then runIn w M p lo hi T c₁ else pure none)) := fun hc =>
                  hnn (by
                    rw [mem_support_bind_iff]
                    exact ⟨.next c₁, hs, by dsimp only; simp only [hc₁T, ite_true, pure_bind, runInK, simulateQ_pure]; exact hc⟩)
                split_ifs at hnn' ⊢ with ht
                · have := ih (T - c₁.time) (by omega) c₁ rfl F (by omega) hnn' (fun c' hc' =>
                    hg c' (by
                      rw [mem_support_bind_iff]
                      exact ⟨.next c₁, hs, by dsimp only; simp only [hc₁T, ite_true, pure_bind, runInK, simulateQ_pure, ht]; exact hc'⟩))
                  simpa [obind] using this
                · simp at hnn'
              · exfalso; apply hnn
                rw [mem_support_bind_iff]
                exact ⟨.next c₁, hs, by simp [hc₁T, runInK]⟩
            | halt out c₁ =>
              exfalso; apply hnn
              rw [mem_support_bind_iff]
              refine ⟨.halt out c₁, hs, ?_⟩
              by_cases hc₁T : c₁.time ≤ T <;> simp [hc₁T, runInK]
            | fault =>
              exfalso; apply hnn
              rw [mem_support_bind_iff]
              exact ⟨.fault, hs, by simp [runInK]⟩
          · exfalso; apply hnn; simp [hpT, runInK]
      · rw [runIn_deadline w M p lo hi T c hR hT] at hnn; simp at hnn
    · rw [runIn_out w M p lo hi T c hR] at hg ⊢
      rw [obind_pure_some]
      exact hg c (by simp) F (by omega)

/-- **Simulated top-level bridge (`ramRunWithin`).** -/
theorem codeSpec_ramRunWithin_eq_sim {w : Nat} {M : RAMMacros} {p : RAMProgram r} {lo hi : Nat}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {t : Nat}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (h : CodeSpec w M p lo hi Pre Post t f) {c : RAMCfg r} (hc : Pre c)
    (hnn : none ∉ support (simulateQ impl (f c))) {β : Type}
    (φ : Option (List Bool × RAMCfg r) → Option β)
    (g : RAMCfg r → OracleComp (unifSpec + spec) (Option β)) (maxTime K : Nat)
    (hmax : c.time + t ≤ maxTime)
    (hg : ∀ c', some c' ∈ support (simulateQ impl (f c)) → ∀ F', K ≤ F' →
      simulateQ impl (φ <$> ramRunWithin w M p maxTime F' c') = simulateQ impl (g c'))
    (F : Nat) (hF : t + K ≤ F) :
    simulateQ impl (φ <$> ramRunWithin w M p maxTime F c) = simulateQ impl (obind (f c) g) := by
  have hrun := h.run c hc (c.time + t) le_rfl
  rw [← hrun] at hnn hg ⊢
  exact ramRunWithin_runIn_sim impl w M p lo hi (c.time + t) maxTime K hmax φ g c F (by omega) hnn hg

end Bridge

/-! ## `halt` -/

section Halt

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- A `halt ptr len` instruction at `pc` halts under `ramRunWithin` when the block fits a word and
the post-halt time fits `maxTime`. -/
theorem ramRunWithin_halt (w : Nat) (M : RAMMacros) (p : RAMProgram r) (maxTime : Nat)
    (c : RAMCfg r) (ptr len : Fin r)
    (hp : p[c.pc]? = some (.halt ptr len))
    (hfit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (htime : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime) (F : Nat) :
    ramRunWithin (spec := spec) w M p maxTime (F + 1) c =
      pure (some (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len),
        { c with time := c.time + 1 + wordsFor w (c.data.regs len),
                 touched := c.touched ∪ Finset.Ico (c.data.regs ptr)
                   (c.data.regs ptr + wordsFor w (c.data.regs len)) })) := by
  rw [ramRunWithin_succ]
  have hpre : c.time + ramInstrPreCost w M (.halt ptr len) c.data.regs ≤ maxTime := by
    simp [ramInstrPreCost]; omega
  simp [ramStepWithin, ramStep, hp, hpre, hfit, htime]

end Halt

/-! ## Phases: load, block, `halt` -/

section Phase

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))

/-- Output bits of `halt ptr len` from `c`. -/
@[expose] def haltOut (w : Nat) (ptr len : Fin r) (c : RAMCfg r) : List Bool :=
  unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)

/-- Snapshot after `halt ptr len` from `c`. -/
@[expose] def haltSnap (w : Nat) (ptr len : Fin r) (c : RAMCfg r) : RAMSnapshot r :=
  ⟨c.data, c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len))⟩

theorem ramLoad_pc {w : Nat} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (h : ramLoad w snap bs = some c) : c.pc = 0 := by
  unfold ramLoad at h
  dsimp only at h
  split_ifs at h
  cases h; rfl

theorem ramLoad_time {w : Nat} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (h : ramLoad w snap bs = some c) : c.time = 0 := by
  unfold ramLoad at h
  dsimp only at h
  split_ifs at h
  cases h; rfl

/-- **Phase after simulation.** A phase whose program is a block `[0, L)` followed by
`halt ptr len` at `L` is, after `simulateQ impl`, the block model followed by the halting output,
provided the simulated model never faults, every exit fits the halt, and `t + 1 + hw ≤ fuel` covers
the block time plus `1 + wordsFor w outLen`. -/
theorem evalRAMPhase_sim (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {L t hw : Nat} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hB : BlockSpec w M p 0 L Pre Post t f) (hPre : Pre c0) (ptr len : Fin r)
    (hhalt : p[L]? = some (.halt ptr len))
    (hnn : none ∉ support (simulateQ impl (f c0)))
    (hfit : ∀ c', some c' ∈ support (f c0) →
      Fits w (c'.data.regs ptr + wordsFor w (c'.data.regs len)))
    (hwords : ∀ c', some c' ∈ support (f c0) → wordsFor w (c'.data.regs len) ≤ hw)
    (hF : t + 1 + hw ≤ fuel) :
    simulateQ impl (evalRAMPhase (spec := spec) w M p fuel snap bs) =
      simulateQ impl ((fun o => match o with
        | some c' => (haltOut w ptr len c', haltSnap w ptr len c')
        | none => ([], RAMSnapshot.empty r)) <$> f c0) := by
  let ψ : Option (List Bool × RAMCfg r) → List Bool × RAMSnapshot r := fun o =>
    match o with
    | some (out, c) => (out, ⟨c.data, c.touched⟩)
    | none => ([], RAMSnapshot.empty r)
  have hev : evalRAMPhase (spec := spec) w M p fuel snap bs =
      (fun o => Option.getD o ([], RAMSnapshot.empty r)) <$>
        ((fun o => some (ψ o)) <$> ramRunWithin w M p fuel fuel c0) := by
    unfold evalRAMPhase ramRunPhase
    rw [hload, Functor.map_map, map_eq_bind_pure_comp]
    congr 1; funext o; rcases o with _ | ⟨out, c⟩ <;> rfl
  have hc0t : c0.time = 0 := ramLoad_time hload
  have hbr := codeSpec_ramRunWithin_eq_sim impl hB (c := c0) ⟨ramLoad_pc hload, hPre⟩ hnn
    (fun o => some (ψ o))
    (fun c' => pure (some (haltOut w ptr len c', haltSnap w ptr len c'))) fuel 1
    (by omega)
    (fun c' hc' F' hF' => by
      have hc'0 := support_simulateQ_subset impl _ hc'
      obtain ⟨⟨hpc, -⟩, htime⟩ := hB.post c0 ⟨ramLoad_pc hload, hPre⟩ c' hc'0
      have hhw : wordsFor w (c'.data.regs len) ≤ hw := hwords c' hc'0
      obtain ⟨F'', rfl⟩ : ∃ F'', F' = F'' + 1 := ⟨F' - 1, by omega⟩
      have htf : c'.time + 1 + wordsFor w (c'.data.regs len) ≤ fuel := by omega
      rw [ramRunWithin_halt w M p fuel c' ptr len (by rw [hpc]; simpa using hhalt)
        (hfit c' hc'0) htf]
      simp [ψ, haltOut, haltSnap])
    fuel (by omega)
  rw [hev, simulateQ_map, hbr, ← simulateQ_map]
  congr 1
  simp only [obind, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun o => ?_
  rcases o with _ | c' <;> simp

/-- **Lifted coupling from a joint computation.** If `x` and `y` are the two projections of `Z`
(with `y` total: `Z` never returns `none`, as forced by `hy`), they couple with `R` on `Z`'s
support. -/
theorem coup_of_joint {α β γ : Type} {R : α → β → Prop} (Z : OracleComp spec' (Option γ))
    (fx : γ → α) (fy : γ → β) (dx : α) {x : OracleComp spec' α} {y : OracleComp spec' β}
    (hx : x = (fun o => (o.map fx).getD dx) <$> Z) (hy : some <$> y = Option.map fy <$> Z)
    (hR : ∀ z, some z ∈ support Z → R (fx z) (fy z)) :
    Coup R (OptionT.lift x) (OptionT.lift y) := by
  have hnn : none ∉ support Z := by
    intro h
    have : (none : Option β) ∈ support (Option.map fy <$> Z) := by
      rw [support_map]; exact ⟨none, h, rfl⟩
    rw [← hy, support_map] at this
    obtain ⟨_, _, h⟩ := this; cases h
  have hrl : ∀ {δ : Type} (u : OracleComp spec' δ), (OptionT.lift u).run = some <$> u := by
    intro δ u; rw [OptionT.run_lift, map_eq_bind_pure_comp]; rfl
  refine ⟨OptionT.mk (Option.map (fun z => (fx z, fy z)) <$> Z), ?_, ?_, ?_⟩
  · apply OptionT.ext
    rw [OptionT.run_map, OptionT.run_mk, hrl, hx, Functor.map_map, Functor.map_map]
    simp only [map_eq_bind_pure_comp]
    refine bind_congr_of_forall_mem_support _ fun o ho => ?_
    rcases o with _ | z
    · exact absurd ho hnn
    · rfl
  · apply OptionT.ext
    rw [OptionT.run_map, OptionT.run_mk, hrl, hy, Functor.map_map]
    congr 1; funext o; rcases o with _ | z <;> rfl
  · intro q hq
    simp only [OptionT.run_mk, support_map, Set.mem_image] at hq
    obtain ⟨o, ho, hoq⟩ := hq
    rcases o with _ | z
    · cases hoq
    · cases hoq; exact hR z ho

/-- **Phase coupling.** A phase = block `[0, L)` then `halt ptr len`, whose block model from the
loaded configuration is `Option.map k <$> Fz` for a joint value/configuration computation `Fz`
(as produced by `CompOK`) with value projection `Y` after `simulateQ impl`, couples (under the
lifted `impl`) with `m <$> Y`, with any `R` that holds on `Fz`'s support. -/
theorem phase_coup (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {L t hw : Nat} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hB : BlockSpec w M p 0 L Pre Post t f) (hPre : Pre c0) (ptr len : Fin r)
    (hhalt : p[L]? = some (.halt ptr len)) (hF : t + 1 + hw ≤ fuel)
    {V β : Type} (Fz : OracleComp (unifSpec + spec) (Option (V × RAMCfg r)))
    (k : V × RAMCfg r → RAMCfg r) (Y : OracleComp (unifSpec + spec) V) (m : V → β)
    (hf : f c0 = Option.map k <$> Fz)
    (hEq : Option.map Prod.fst <$> simulateQ impl Fz = some <$> simulateQ impl Y)
    (hfit : ∀ z, some z ∈ support Fz →
      Fits w ((k z).data.regs ptr + wordsFor w ((k z).data.regs len)))
    (hwords : ∀ z, some z ∈ support Fz → wordsFor w ((k z).data.regs len) ≤ hw)
    {R : List Bool × RAMSnapshot r → β → Prop}
    (hR : ∀ z, some z ∈ support Fz →
      R (haltOut w ptr len (k z), haltSnap w ptr len (k z)) (m z.1)) :
    Coup R (simulateQ (liftImpl impl) (evalRAMPhase (spec := spec) w M p fuel snap bs))
      (simulateQ (liftImpl impl) (m <$> Y)) := by
  have hnnZ : none ∉ support (simulateQ impl Fz) := by
    intro h
    have : (none : Option V) ∈ support (Option.map Prod.fst <$> simulateQ impl Fz) := by
      rw [support_map]; exact ⟨none, h, rfl⟩
    rw [hEq, support_map] at this
    obtain ⟨_, _, h⟩ := this; cases h
  have hnn : none ∉ support (simulateQ impl (f c0)) := by
    rw [hf, simulateQ_map, support_map]
    rintro ⟨o, ho, h⟩
    rcases o with _ | z
    · exact hnnZ ho
    · cases h
  have hfit' : ∀ c', some c' ∈ support (f c0) →
      Fits w (c'.data.regs ptr + wordsFor w (c'.data.regs len)) := by
    intro c' hc'
    rw [hf, support_map] at hc'
    obtain ⟨o, ho, h⟩ := hc'
    rcases o with _ | z
    · cases h
    · cases h; exact hfit z ho
  have hwords' : ∀ c', some c' ∈ support (f c0) →
      wordsFor w (c'.data.regs len) ≤ hw := by
    intro c' hc'
    rw [hf, support_map] at hc'
    obtain ⟨o, ho, h⟩ := hc'
    rcases o with _ | z
    · cases h
    · cases h; exact hwords z ho
  rw [simulateQ_liftImpl, simulateQ_liftImpl,
    evalRAMPhase_sim impl w M p fuel snap bs hload hB hPre ptr len hhalt hnn hfit' hwords' hF]
  refine coup_of_joint (simulateQ impl Fz)
    (fun z => (haltOut w ptr len (k z), haltSnap w ptr len (k z))) (fun z => m z.1)
    ([], RAMSnapshot.empty r) ?_ ?_ (fun z hz => hR z (support_simulateQ_subset impl _ hz))
  · simp only [hf, simulateQ_map, Functor.map_map]
    congr 1; funext o; rcases o with _ | z <;> rfl
  · simp only [simulateQ_map, Functor.map_map]
    have := congrArg (fun z => Option.map m <$> z) hEq
    simp only [Functor.map_map] at this
    calc (fun a => some (m a)) <$> simulateQ impl Y
        = (fun a => Option.map m (some a)) <$> simulateQ impl Y := rfl
      _ = _ := this.symm
      _ = _ := by congr 1; funext o; rcases o with _ | z <;> rfl

end Phase

end Computational.Proofs.WordRAM.Compile.PhaseSim
