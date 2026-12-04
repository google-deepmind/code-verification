/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PhaseOKG`, `PhaseOK`, `WireIso`, `supportWhere` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
-- proof-setup: allow-public-import (`ramMPrimCountAt`, `RAMPhaseMPrimCountAt` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
-- proof-setup: allow-public-import (`Comp.queriesAt` in statements)
public import Computational.Proofs.ReductionDsl.KindedQueries
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Compile.BlobAIQ
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Weighted per-path `MPrim` query counts for compiled phases (`HaltedKindPhaseHalt`, C11B)

Untrusted, proofs only. Generic machinery for the `RAMPhaseMPrimCountAt` obligations of
`HaltedKindRedCodeResidual.phases_halt`:

1. `WCost Ok wt oa rem`: along every path of `oa` whose `spec` answers satisfy `Ok`, the summed
   query weights `wt q` stay within `rem`.
2. `GuardedQueriesWithin` (tag weights) ⇒ `WCost` on the wire, and a `Comp.queriesAt`-indexed
   (`ρ`-specialized) version of `wireEval_queriesWithin`.
3. Transport of `WCost` along a `WireIso` and through `implWhere`.
4. `WCost` on `ramRunWithin` ⇒ the step-inductive `ramMPrimCountAt`.
5. `PhaseOKG` / `PhaseOK` ⇒ `RAMPhaseMPrimCountAt W w p fuel (cm.queriesAt wtTag 0 ρ) ansB snap bs`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt
  evalRAMPhase ramLiftCoins ramLoad ramRunPhase ramRunWithin ramStep ramStepWithin supportAnsAt
  wordsFor unpackWords)
open _root_.ReductionDsl (Comp Env Iface Ops Sig Ty)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline ansGuard gsupp guardRun
  numRegs wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin WireQueriesWithin
  compQFit wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere supportWhere
  supportWhere_subset_support)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (ramMPrimCountAt
  RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc support_simulateQ_subset)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (answersInQ_implWhere compQFit_true
  shortAnsAt_wireIso_iff simulateQ_of_compOK_eq_q)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some)

/-! ## 1. Weighted, answer-filtered per-path query cost (`WCost`) -/

/-- Every path of `oa` whose `spec` answers satisfy `Ok` spends at most `rem` in query weights
`wt q` (coins are free). -/
@[expose] def WCost {ι : Type} {spec : OracleSpec ι} (Ok : ∀ q : spec.Domain, spec.Range q → Prop)
    (wt : spec.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) : ℕ → Prop :=
  OracleComp.construct
    (C := fun _ => ℕ → Prop)
    (fun _ _ => True)
    (fun q _ r rem => match q with
      | .inl _ => ∀ u, r u rem
      | .inr q => wt q ≤ rem ∧ ∀ a, Ok q a → r a (rem - wt q))
    oa

section WCostLemmas

variable {ι : Type} {spec : OracleSpec ι} {Ok : ∀ q : spec.Domain, spec.Range q → Prop}
  {wt : spec.Domain → ℕ}

theorem wCost_pure {α : Type} (a : α) (rem : ℕ) : WCost Ok wt (pure a : OracleComp _ α) rem := by
  simp [WCost]

theorem wCost_mono {α : Type} {oa : OracleComp (unifSpec + spec) α} {m n : ℕ}
    (h : WCost Ok wt oa m) (hle : m ≤ n) : WCost Ok wt oa n := by
  induction oa using OracleComp.inductionOn generalizing m n with
  | pure a => simp [WCost]
  | query_bind t mx ih =>
    simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v (h v) hle
    · exact ⟨by omega, fun a ha => ih a (h.2 a ha) (by omega)⟩

theorem wCost_map_iff {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + spec) α) (rem : ℕ) :
    WCost Ok wt (f <$> oa) rem ↔ WCost Ok wt oa rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [WCost]
  | query_bind t mx ih =>
    simp only [map_bind, WCost, construct_query_bind]
    rcases t with u | q
    · exact forall_congr' fun v => ih v rem
    · exact and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => ih a _

/-- Continuations inherit (at most) the remaining budget, along `Ok`-paths. -/
theorem wCost_of_bind {α β : Type} {oa : OracleComp (unifSpec + spec) α}
    {ob : α → OracleComp (unifSpec + spec) β} {rem : ℕ}
    (hb : WCost Ok wt (oa >>= ob) rem) {a : α} (ha : a ∈ supportWhere Ok oa) :
    ∃ r ≤ rem, WCost Ok wt (ob a) r := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure x =>
    simp only [supportWhere, construct_pure, Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨rem, le_rfl, by simpa using hb⟩
  | query_bind t mx ih =>
    rw [bind_assoc] at hb
    simp only [WCost, construct_query_bind] at hb
    simp only [supportWhere, construct_query_bind] at ha
    rcases t with u | q
    · simp only [Set.mem_iUnion] at ha
      obtain ⟨v, hv⟩ := ha
      exact ih v (hb v) hv
    · simp only [Set.mem_iUnion] at ha
      obtain ⟨y, hy, hv⟩ := ha
      obtain ⟨r, hr, h⟩ := ih y (hb.2 y hy) hv
      exact ⟨r, by omega, h⟩

theorem wCost_query_inr_bind {β : Type} (q : spec.Domain)
    {ob : spec.Range q → OracleComp (unifSpec + spec) β} {rem : ℕ} :
    WCost Ok wt ((query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= ob) rem ↔
      wt q ≤ rem ∧ ∀ a, Ok q a → WCost Ok wt (ob a) (rem - wt q) := by
  have hq : (query (spec := unifSpec + spec) (.inr q) :
      OracleComp (unifSpec + spec) (spec.Range q)) =
      liftM ((unifSpec + spec).query (.inr q)) := by simp
  rw [hq]
  simp only [WCost, construct_query_bind]

theorem mem_supportWhere_query_inr_bind {β : Type} (q : spec.Domain)
    {ob : spec.Range q → OracleComp (unifSpec + spec) β} {b : β} :
    b ∈ supportWhere Ok ((query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= ob) ↔
      ∃ a, Ok q a ∧ b ∈ supportWhere Ok (ob a) := by
  have hq : (query (spec := unifSpec + spec) (.inr q) :
      OracleComp (unifSpec + spec) (spec.Range q)) =
      liftM ((unifSpec + spec).query (.inr q)) := by simp
  rw [hq]
  simp only [supportWhere, construct_query_bind, Set.mem_iUnion, exists_prop]

/-- `WCost` along `Ok`-paths is `WCost` (any answers) after rerouting through `implWhere Ok`. -/
theorem wCost_where_iff {α : Type} (oa : OracleComp (unifSpec + spec) α) (rem : ℕ) :
    WCost (spec := specWhere spec Ok) (fun _ _ => True) wt (simulateQ (implWhere Ok) oa) rem ↔
      WCost Ok wt oa rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [WCost]
  | query_bind t mx ih =>
    rcases t with u | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, implWhere]
      have hq : (query (spec := unifSpec + specWhere spec Ok) (.inl u) :
          OracleComp (unifSpec + specWhere spec Ok) (unifSpec.Range u)) =
          liftM ((unifSpec + specWhere spec Ok).query (.inl u)) := by simp
      rw [hq]
      simp only [WCost, construct_query_bind]
      exact forall_congr' fun v => ih v rem
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, implWhere,
        liftM, monadLift_self, id_eq, bind_map_left]
      rw [wCost_query_inr_bind]
      simp only [WCost, construct_query_bind]
      refine and_congr_right fun _ => ?_
      constructor
      · intro h a ha
        exact (ih a _).1 (h ⟨a, ha⟩ trivial)
      · intro h a _
        exact (ih a.1 _).2 (h a.1 a.2)

end WCostLemmas

/-! ## 2. `WCost` from guarded wire bounds, and along a `WireIso` -/

section WCostWire

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `GuardedQueriesWithin` (tag weights `wt`) bounds the `P`-path cost with weights `wt ∘ Sigma.fst`
whenever `P` answers to `Q`-queries are `A`-answers. -/
theorem wCost_of_guarded {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {wt : I.Tag → ℕ} (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q g x → P ⟨g, x⟩ y → A g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ rem, GuardedQueriesWithin I A Q wt rem oa → WCost P (fun q => wt q.1) oa rem := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro rem _; simp [WCost]
  | query_bind t mx ih =>
    intro rem h
    rcases t with u | ⟨g, x⟩
    · unfold GuardedQueriesWithin at h
      rw [Computational.Proofs.WordRAM.Compile.CompileSim.run_simulateQ_ansGuard_inl] at h
      simp only [WireQueriesWithin, construct_query_bind] at h
      simp only [WCost, construct_query_bind]
      exact fun v => ih v rem (h v)
    · unfold GuardedQueriesWithin at h
      rw [Computational.Proofs.WordRAM.Compile.CompileSim.run_simulateQ_ansGuard_inr] at h
      simp only [WireQueriesWithin, construct_query_bind] at h
      obtain ⟨h1, hqx, hcont⟩ := h
      simp only [WCost, construct_query_bind]
      refine ⟨h1, fun y hy => ih y _ ?_⟩
      have hc := hcont y
      simp only [hPA g x y hqx hy, ↓reduceIte] at hc
      exact hc

end WCostWire

section WCostIso

variable {ιS ιS' : Type} {S₀ : OracleSpec ιS} {S' : OracleSpec ιS'}
  [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
  [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

/-- `WCost` transports forward along a `WireIso` when the target answer filter pulls back and the
target weights are dominated. -/
theorem wCost_simulateQ_wireIso (e : WireIso S₀ S')
    {Ok : ∀ q : S₀.Domain, S₀.Range q → Prop} {Ok' : ∀ q : S'.Domain, S'.Range q → Prop}
    {wt : S₀.Domain → ℕ} {wt' : S'.Domain → ℕ}
    (hOk : ∀ q a, Ok' (e.toQ q) a → Ok q (e.ansBack q a)) (hwt : ∀ q, wt' (e.toQ q) ≤ wt q)
    {α : Type} (oa : OracleComp (unifSpec + S₀) α) :
    ∀ rem, WCost Ok wt oa rem → WCost Ok' wt' (simulateQ e.impl oa) rem := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro rem _; simp [WCost]
  | query_bind t mx ih =>
    intro rem h
    simp only [WCost, construct_query_bind] at h
    rcases t with u | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        WireIso.impl_inl]
      have hq : (query (spec := unifSpec + S') (.inl u) :
          OracleComp (unifSpec + S') (unifSpec.Range u)) =
          liftM ((unifSpec + S').query (.inl u)) := by simp
      rw [hq]
      simp only [WCost]
      exact fun v => ih v rem (h v)
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        WireIso.impl, liftM, monadLift_self, id_eq, bind_map_left]
      rw [wCost_query_inr_bind]
      have hw := hwt q
      refine ⟨by omega, fun a ha => ?_⟩
      exact wCost_mono (ih _ _ (h.2 _ (hOk q a ha))) (by omega)

end WCostIso

/-! ## 3. `WCost` on `ramRunWithin` ⇒ `ramMPrimCountAt` -/

section RamCount

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}

private theorem ramStep_query_cases (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r)
    {ptr len o ol : Fin r} (hpc : p[c.pc]? = some (.query ptr len o ol)) :
    (∀ s ∈ support (ramStep (spec := spec) w M p c), s = .fault) ∨
    ∃ (q : spec.Domain) (rest : List Bool) (k : spec.Range q → RAMStep r),
      BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest) ∧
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
      exact ⟨q, rest, _, rfl, rfl⟩
  · left; simp

private theorem ramStepWithin_query_cases (w : ℕ) (M : RAMMacros) (maxTime : ℕ) (p : RAMProgram r)
    (c : RAMCfg r) {ptr len o ol : Fin r} (hpc : p[c.pc]? = some (.query ptr len o ol)) :
    (∀ s ∈ support (ramStepWithin (spec := spec) w M maxTime p c), s = .fault) ∨
    ∃ (q : spec.Domain) (rest : List Bool) (k : spec.Range q → RAMStep r),
      BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rest) ∧
      ramStepWithin (spec := spec) w M maxTime p c =
        ((query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
          fun ans => pure (k ans)) := by
  unfold ramStepWithin
  simp only [hpc]
  split_ifs with hpre
  · rcases ramStep_query_cases (spec := spec) w M p c hpc with hF | ⟨q, rest, k, hd, hstep⟩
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
        | .fault => .fault, hd, ?_⟩
      refine bind_congr fun ans => ?_
      rw [pure_bind]
      cases h : k ans with
      | next c' => simp only [h]; split_ifs <;> rfl
      | halt out c' => simp only [h]; split_ifs <;> rfl
      | fault => simp only [h]
  · left; simp

/-- **Count from cost.** If every `ShortAnsAt`-path of the run spends at most `rem` in weights `wt`,
and every decodable `false :: _` query buffer decodes to a query of weight `≥ 1`, then the
step-inductive `MPrim` counter holds. -/
theorem ramMPrimCountAt_of_wCost (ansB : spec.Domain → ℕ) (wt : spec.Domain → ℕ)
    (hHead : ∀ (bs : List Bool) (q : spec.Domain) (rest : List Bool),
      BitCodec.decode (α := spec.Domain) bs = some (q, rest) → bs.head? = some false → 1 ≤ wt q)
    (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) :
    ∀ (fuel rem : ℕ) (c : RAMCfg r),
      WCost (ShortAnsAt spec ansB) wt (ramRunWithin w RAMMacros.none p maxTime fuel c) rem →
      ramMPrimCountAt spec w p maxTime ansB fuel rem c := by
  intro fuel
  induction fuel with
  | zero => intro rem c _; simp [ramMPrimCountAt]
  | succ fuel ih =>
    intro rem c hW
    simp only [ramRunWithin] at hW
    simp only [ramMPrimCountAt]
    intro st hst
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge.supportAnsAt_eq_supportWhere]
      at hst
    rcases st with c' | ⟨out, c'⟩ | _
    · dsimp only
      split
      · rename_i ptr len o ol hpc
        rcases ramStepWithin_query_cases (spec := spec) w RAMMacros.none maxTime p c hpc with
          hF | ⟨q, rest, k, hd, hstep⟩
        · exact nomatch hF _ (supportWhere_subset_support _ _ hst)
        · rw [hstep, bind_assoc] at hW
          rw [hstep] at hst
          rw [wCost_query_inr_bind] at hW
          rw [mem_supportWhere_query_inr_bind] at hst
          obtain ⟨a, ha, hka⟩ := hst
          simp only [supportWhere, construct_pure, Set.mem_singleton_iff] at hka
          have hc := hW.2 a ha
          rw [pure_bind, ← hka] at hc
          split_ifs with hh
          · have h1 := hHead _ q rest hd hh
            exact ⟨by omega, ih _ _ (wCost_mono hc (by omega))⟩
          · exact ih _ _ (wCost_mono hc (by omega))
      · obtain ⟨r', hr, h⟩ := wCost_of_bind hW hst
        exact ih _ _ (wCost_mono h hr)
    · trivial
    · trivial

end RamCount

/-! ## 4. `ρ`-specialized guarded wire bound (`Comp.queriesAt`) -/

section QueriesAt

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **Guarded wire evaluation of `cm` at `ρ` stays within `cm.queriesAt wt wsmp ρ` and `Q`.** -/
theorem wireEval_queriesWithinAt (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (wt : I.Tag → ℕ) (wsmp : I.smp.Samp → ℕ) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) :
    ∀ (ρ : Env Γ), compQFit A Q cm ρ →
      GuardedQueriesWithin I A Q wt (cm.queriesAt wt wsmp ρ) (wireEval cm ρ) := by
  induction cm with
  | ret e => intro ρ _; exact GuardedQueriesWithin.pure _ _
  | bind c k ihc ihk =>
    intro ρ hc
    simp only [Comp.queriesAt]
    rcases hpe : c.pureEval? ρ with _ | x
    · exact GuardedQueriesWithin.bind (ihc ρ hc.1) fun x hx =>
        wireEval_queriesWithin A Q wt wsmp k (.cons x ρ) (hc.2 x hx)
    · have hpure := Computational.Proofs.WordRAM.Form1.GenOKCAt.wireEval_eq_pure_of_pureEval?
        c ρ hpe
      have hx : x ∈ gsupp I A (wireEval c ρ) := by
        rw [hpure]
        exact Computational.Proofs.WordRAM.Compile.BlobAIQ.mem_gsupp_pure_self A x
      refine GuardedQueriesWithin.bind (ihc ρ hc.1) fun y hy => ?_
      rw [hpure] at hy
      obtain rfl := Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hy
      exact ihk (.cons y ρ) (hc.2 y hx)
  | ite b c d ihc ihd =>
    intro ρ hc
    simp only [wireEval, Comp.queriesAt, compQFit] at hc ⊢
    split
    · exact ihc ρ (by simpa [*] using hc)
    · exact ihd ρ (by simpa [*] using hc)
  | caseOpt e n s ihn ihs =>
    intro ρ hc
    simp only [wireEval, Comp.queriesAt, compQFit] at hc ⊢
    rcases he : e.eval ρ with _ | x <;> simp only [he] at hc ⊢
    · exact ihn ρ hc
    · exact ihs (.cons x ρ) hc
  | caseSum e l r ihl ihr =>
    intro ρ hc
    simp only [wireEval, Comp.queriesAt, compQFit] at hc ⊢
    rcases he : e.eval ρ with x | y <;> simp only [he] at hc ⊢
    · exact ihl (.cons x ρ) hc
    · exact ihr (.cons y ρ) hc
  | sample s e =>
    intro ρ hc
    exact wireEval_queriesWithin A Q wt wsmp (.sample s e) ρ hc
  | query g e =>
    intro ρ hc
    exact wireEval_queriesWithin A Q wt wsmp (.query g e) ρ hc
  | iter n e body _ =>
    intro ρ hc
    exact wireEval_queriesWithin A Q wt wsmp (.iter n e body) ρ hc
  | findM K l p _ =>
    intro ρ hc
    exact wireEval_queriesWithin A Q wt wsmp (.findM K l p) ρ hc
  | anyM K l p _ =>
    intro ρ hc
    exact wireEval_queriesWithin A Q wt wsmp (.anyM K l p) ρ hc
  | mapM K l f _ =>
    intro ρ hc
    exact wireEval_queriesWithin A Q wt wsmp (.mapM K l f) ρ hc
  | consumeFirstM K l p mk _ =>
    intro ρ hc
    exact wireEval_queriesWithin A Q wt wsmp (.consumeFirstM K l p mk) ρ hc
  | foldM K l z f _ =>
    intro ρ hc
    exact wireEval_queriesWithin A Q wt wsmp (.foldM K l z f) ρ hc

end QueriesAt

/-! ## 5. `PhaseOKG` ⇒ weighted phase cost ⇒ `RAMPhaseMPrimCountAt` -/

section PhaseCount

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Copy of the (private) `PhaseQueriesLe.phase3_sim_eq`. -/
private theorem phase3_sim_eq' {r : ℕ} {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {lP lB lS tP tB tS hw : ℕ} {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop}
    {gP gS : RAMCfg r → RAMCfg r}
    (hP : BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c0) PostP tP
      (fun c => pure (some (gP c))))
    {V : Type} (Fz : OracleComp (unifSpec + wireSpec I) (Option (V × RAMCfg r)))
    (hB : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) PostB tB
      (fun _ => Option.map Prod.snd <$> Fz))
    (PreS : RAMCfg r → Prop)
    (hPreS : ∀ z, some z ∈ support Fz → z.2.pc = lP + lB → PreS z.2)
    (hS : BlockSpec (spec := wireSpec I) w M p (lP + lB) lS PreS PostS tS
      (fun c => pure (some (gS c))))
    (ptr len : Fin r) (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hF : tP + tB + tS + 1 + hw ≤ fuel)
    (hnn : none ∉ support (simulateQ impl Fz))
    (hfit : ∀ z, some z ∈ support Fz →
      Fits w ((gS z.2).data.regs ptr + wordsFor w ((gS z.2).data.regs len)))
    (hwords : ∀ z, some z ∈ support Fz → wordsFor w ((gS z.2).data.regs len) ≤ hw) :
    simulateQ impl (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) =
      Option.map (fun z : V × RAMCfg r => (haltOut w ptr len (gS z.2), haltCfg w ptr len (gS z.2))) <$>
        simulateQ impl Fz := by
  have hP' := blockSpec_supp hP
  have hB' := blockSpec_supp hB
  have hB0 : BlockSpec (spec := wireSpec I) w M p (0 + lP) lB (fun c => c = gP c0)
      (fun c c' => PostB c c' ∧ some c' ∈ support (Option.map Prod.snd <$> Fz)) tB
      (fun _ => Option.map Prod.snd <$> Fz) := by
    rw [Nat.zero_add]; exact hB'
  have hPB := BlockSpec.seq hP' hB0 (by
    rintro c c' - rfl - ⟨-, hs⟩
    simpa [eq_comm] using hs)
  have hPB' := blockSpec_supp hPB
  have hS0 : BlockSpec (spec := wireSpec I) w M p (0 + (lP + lB)) lS PreS PostS tS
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
    (Computational.Proofs.WordRAM.Form1.PhaseOKHalts.mem_support_sim_map_some impl _ Fz c').mp hc'
  rw [ramRunPhase_sim_eq impl w M p fuel snap bs hload hBlk (c0 := c0) rfl ptr len hhalt
    ((Computational.Proofs.WordRAM.Form1.PhaseOKHalts.none_mem_support_sim_map impl _ Fz).not.mpr hnn)
    (fun c' hc' => by
      obtain ⟨z, hz, rfl⟩ := hsim c' hc'
      exact hfit z (support_simulateQ_subset impl _ hz))
    (fun c' hc' => by
      obtain ⟨z, hz, rfl⟩ := hsim c' hc'
      exact hwords z (support_simulateQ_subset impl _ hz))
    (hw := hw) (by omega)]
  rw [simulateQ_map, simulateQ_map, Functor.map_map]
  congr 1
  funext o
  cases o <;> rfl

/-- **`PhaseOKG` ⇒ weighted `P`-path cost of the phase run** (wire level), from any guarded
weighted wire bound `B` on `wireEval cm ρ` (e.g. `cm.queries wt 0` or `cm.queriesAt wt 0 ρ`). -/
theorem phaseOKG_wCost_ramRunPhase (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y)
    (wt : I.Tag → ℕ) (B : ℕ) (hGQ : GuardedQueriesWithin I Ans Q_dom wt B (wireEval cm ρ)) :
    WCost P (fun q => wt q.1) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) B := by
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
  have hAQ := answersInQ_implWhere Ans Q_dom P hPA
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom wt Ans hAQ cm ρ (F (gP c0))
    (hEqA (gP c0)) hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨_, -, he⟩ := h1
    cases he
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := phase3_sim_eq' (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hW : WCost P (fun q => wt q.1) (wireEval cm ρ) B := wCost_of_guarded P hPA _ B hGQ
  rw [← wCost_where_iff] at hW
  have hWF : WCost (spec := specWhere (wireSpec I) P) (fun _ _ => True) (fun q => wt q.1)
      (simulateQ (implWhere P) (F (gP c0))) B := by
    rw [← wCost_map_iff (Option.map Prod.fst), hEq, wCost_map_iff]
    exact hW
  rw [← wCost_where_iff, hPhaseEq, wCost_map_iff]
  exact hWF

/-- **`PhaseOK` ⇒ weighted `P`-path cost of the phase run** (wire level); the `PhaseOK` analogue
of `phaseOKG_wCost_ramRunPhase`. -/
theorem phaseOK_wCost_ramRunPhase (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y)
    (wt : I.Tag → ℕ) (B : ℕ) (hGQ : GuardedQueriesWithin I Ans Q_dom wt B (wireEval cm ρ)) :
    WCost P (fun q => wt q.1) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) B := by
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
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 := fun z hz => by
    refine ⟨?_, hJ (gP c0) ⟨hpre, hfits⟩ z.1 z.2 hz⟩
    have hm : some z.2 ∈ support (Option.map Prod.snd <$> F (gP c0)) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    exact ((hB.post (gP c0) ⟨hP1, hpre, hfits⟩ z.2 hm).1).1
  have hAQ := answersInQ_implWhere Ans Q_dom P hPA
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom wt Ans hAQ cm ρ (F (gP c0))
    (hEqA (gP c0)) hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨_, -, he⟩ := h1
    cases he
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2
  have hPhaseEq := phase3_sim_eq' (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hW : WCost P (fun q => wt q.1) (wireEval cm ρ) B := wCost_of_guarded P hPA _ B hGQ
  rw [← wCost_where_iff] at hW
  have hWF : WCost (spec := specWhere (wireSpec I) P) (fun _ _ => True) (fun q => wt q.1)
      (simulateQ (implWhere P) (F (gP c0))) B := by
    rw [← wCost_map_iff (Option.map Prod.fst), hEq, wCost_map_iff]
    exact hW
  rw [← wCost_where_iff, hPhaseEq, wCost_map_iff]
  exact hWF

/-- **Weighted wire cost of a phase run ⇒ `RAMPhaseMPrimCountAt` along a `WireIso`.** `wtW` is the
target-side `MPrim` weight (`≥ 1` on head-`false` decodes), dominated by the tag weight `wt`. -/
theorem ramPhaseMPrimCountAt_of_wCost_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ) (wtW : W.Domain → ℕ)
    (hHead : ∀ (bs : List Bool) (q : W.Domain) (rest : List Bool),
      BitCodec.decode (α := W.Domain) bs = some (q, rest) → bs.head? = some false → 1 ≤ wtW q)
    (w : ℕ) (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (wt : I.Tag → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wt g) (B : ℕ)
    (h1 : WCost (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun q => wt q.1)
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) B) :
    RAMPhaseMPrimCountAt W w p fuel B ansW snap bs := by
  intro c0 hload
  simp only [ramRunPhase, hload] at h1
  have h2 := wCost_simulateQ_wireIso e (Ok' := ShortAnsAt W ansW) (wt' := wtW)
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).1 ha) (fun q => hwt q.1 q.2) _ B h1
  rw [← Computational.Proofs.WordRAM.Session.WireTransport.ramRunWithin_transport e] at h2
  exact ramMPrimCountAt_of_wCost ansW wtW hHead w p fuel fuel B c0 h2

/-- **`PhaseOKG` ⇒ `RAMPhaseMPrimCountAt` along a `WireIso`**, from any guarded weighted wire
bound `B` for `wireEval cm ρ`. -/
theorem ramPhaseMPrimCountAt_of_phaseOKG_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ) (wtW : W.Domain → ℕ)
    (hHead : ∀ (bs : List Bool) (q : W.Domain) (rest : List Bool),
      BitCodec.decode (α := W.Domain) bs = some (q, rest) → bs.head? = some false → 1 ≤ wtW q)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (wt : I.Tag → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wt g)
    (B : ℕ) (hGQ : GuardedQueriesWithin I Ans Q_dom wt B (wireEval cm ρ)) :
    RAMPhaseMPrimCountAt W w p fuel B ansW snap bs :=
  ramPhaseMPrimCountAt_of_wCost_wireIso e ansW wtW hHead w p fuel snap bs wt hwt B
    (phaseOKG_wCost_ramRunPhase w RAMMacros.none enc Ans Q_dom p fuel snap bs cm ρ m Rel h
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA wt B hGQ)

/-- **`PhaseOK` ⇒ `RAMPhaseMPrimCountAt` along a `WireIso`** (the `PhaseOK` analogue). -/
theorem ramPhaseMPrimCountAt_of_phaseOK_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ) (wtW : W.Domain → ℕ)
    (hHead : ∀ (bs : List Bool) (q : W.Domain) (rest : List Bool),
      BitCodec.decode (α := W.Domain) bs = some (q, rest) → bs.head? = some false → 1 ≤ wtW q)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (wt : I.Tag → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wt g)
    (B : ℕ) (hGQ : GuardedQueriesWithin I Ans Q_dom wt B (wireEval cm ρ)) :
    RAMPhaseMPrimCountAt W w p fuel B ansW snap bs :=
  ramPhaseMPrimCountAt_of_wCost_wireIso e ansW wtW hHead w p fuel snap bs wt hwt B
    (phaseOK_wCost_ramRunPhase w RAMMacros.none enc Ans Q_dom p fuel snap bs cm ρ m Rel h
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA wt B hGQ)

/-- **Ready-to-use (`PhaseOKG`, `ρ`-specialized count).** The `MPrim` count of the phase is bounded
by `cm.queriesAt wt 0 ρ` (no domain side condition on queries). -/
theorem ramPhaseMPrimCountAt_queriesAt_of_phaseOKG {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ) (wtW : W.Domain → ℕ)
    (hHead : ∀ (bs : List Bool) (q : W.Domain) (rest : List Bool),
      BitCodec.decode (α := W.Domain) bs = some (q, rest) → bs.head? = some false → 1 ≤ wtW q)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (wt : I.Tag → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wt g) :
    RAMPhaseMPrimCountAt W w p fuel (cm.queriesAt wt (fun _ => 0) ρ) ansW snap bs :=
  ramPhaseMPrimCountAt_of_phaseOKG_wireIso e ansW wtW hHead w enc Ans (fun _ _ => True) p fuel snap
    bs cm ρ m Rel h (fun g x y _ hy => hPA g x y hy) wt hwt _
    (wireEval_queriesWithinAt Ans (fun _ _ => True) wt (fun _ => 0) cm ρ (compQFit_true Ans cm ρ))

/-- **Ready-to-use (`PhaseOK`, `ρ`-specialized count).** -/
theorem ramPhaseMPrimCountAt_queriesAt_of_phaseOK {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ) (wtW : W.Domain → ℕ)
    (hHead : ∀ (bs : List Bool) (q : W.Domain) (rest : List Bool),
      BitCodec.decode (α := W.Domain) bs = some (q, rest) → bs.head? = some false → 1 ≤ wtW q)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (wt : I.Tag → ℕ) (hwt : ∀ g x, wtW (e.toQ ⟨g, x⟩) ≤ wt g) :
    RAMPhaseMPrimCountAt W w p fuel (cm.queriesAt wt (fun _ => 0) ρ) ansW snap bs :=
  ramPhaseMPrimCountAt_of_phaseOK_wireIso e ansW wtW hHead w enc Ans (fun _ _ => True) p fuel snap
    bs cm ρ m Rel h (fun g x y _ hy => hPA g x y hy) wt hwt _
    (wireEval_queriesWithinAt Ans (fun _ _ => True) wt (fun _ => 0) cm ρ (compQFit_true Ans cm ρ))

end PhaseCount

/-! ## 6. Head-`false` decodes in a sum spec are left queries -/

theorem decode_sum_head_false_isLeft {α β : Type} [BitCodec α] [BitCodec β] (bs : List Bool)
    (q : α ⊕ β) (rest : List Bool) (h : BitCodec.decode (α := α ⊕ β) bs = some (q, rest))
    (hh : bs.head? = some false) : q.isLeft = true := by
  rcases bs with _ | ⟨b, bs⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    change ((BitCodec.decode (α := α) bs).map fun (a, tail) => ((.inl a : α ⊕ β), tail)) =
      some (q, rest) at h
    rcases hd : BitCodec.decode (α := α) bs with _ | ⟨a, tail⟩ <;> rw [hd] at h
    · simp at h
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
