/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RAMPhaseCanonQueriesWhere`, `ramCanonQueriesWhere` in statements)
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
-- proof-setup: allow-public-import (`QueriesIn`, `CompOKG`, `JSpec`, `BlockAt` in statements)
public import Computational.Proofs.WordRAM.Compile.CompCompileOn
-- proof-setup: allow-public-import (`CompOps`, `ExprOps`, `ExtOKOn` in statements)
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
-- proof-setup: allow-public-import (`DesSerOK`, `DesSerOKG`, `GuardedQueriesWithin` in statements)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (`QFree` in statements)
public import Computational.Proofs.WordRAM.Compile.MacroExtDet
-- proof-setup: allow-public-import (`GenOKCF`, `costAtS` in statements)
public import Computational.Proofs.WordRAM.Form1.GenOKCAt
-- proof-setup: allow-public-import (`supportWhere` in statements)
public import Computational.Proofs.WordRAM.Form1.RestrictSupport
-- proof-setup: allow-public-import (`WireIso` in statements)
public import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# Canonical query-buffer invariant for the DSL → word-RAM compiler (`Compile/CanonQueries`, C11B)

Untrusted, proof-side only, shared between **`COMP-ADVK-1`** (`HaltedKind`, C11B/D1) and
**`COMP-SESS-1`** (`HaltedPrefix`, L3). Depends only on core `Compile/` + `Form1/` modules (no
`Composition/` baggage):

1. **§1. Fuel-free region invariant & zero-query semantic discharge:**
   `RunCanonFuel`, `RunCanonWhere`, `BlockCanonWhere`, `NoInrQ`, `runCanonWhere_mono_qBuf`,
   `ramCanonQueriesWhere_mono`, `ramPhaseCanonQueriesWhere_mono`,
   `ramCanonQueriesWhere_wireIso`, `ramPhaseCanonQueriesWhere_wireIso`,
   `ramCanonQueriesWhere_of_runCanonWhere`, `runCanonWhere_out`, `runCanonWhere_sub`,
   `runCanonWhere_sub_spec`, `runCanonWhere_of_qfree`, `runCanonWhere_of_noInrQ` (semantic zero-query
   discharge via `NoInrQ` — discharged directly from `BlockSpec`/`CompOKG` equations, NOT assumed!),
   `runCanonWhere_of_det`, `runCanonWhere_branch`, `runCanonWhere_jump`, `runCanonWhere_halt`,
   `runCanonWhere_det_seq`, `runCanonWhere_loop`, and `runCanonWhere_midLoop`.
2. **§2. Dynamic query-domain predicate (`WireQDom`) & zero-query `NoInrQ` lemmas:**
   `WireQDom A Q oa` (subsumes `GuardedQueriesWithin`, `compQFit`, and `QueriesIn`), plus
   `noInrQ_guardRun_iff`, `guardRun_of_noInrQ`, `noInrQ_wireCoins`, so any `CompOKG` block for a
   `.sample` / pure-coin computation directly satisfies `NoInrQ` and `none ∉ support` with **zero**
   per-sampler inspection and zero `hPA` predicate coupling.
3. **§3. Compiler canon contracts & straight-line / branch / `sample` / `query` combinators:**
   `ExprGenOKF` (`ExprOK` with arbitrary bound `F : Env Γ → ℕ`), `CompCanonG`, `GenCanonCF`,
   `GenCanonC` (`F ρ = B * cm.cost + X ρ`), `PrimCanonC`, `QueryCodeCanonOn`, `LoopCanonOK`,
   `compCanonG_of_compOKG_noInrQ`, `genCanon_ret`, `genCanon_bind`, `genCanon_ite`,
   `armBindCanon`, `genCanon_caseOpt`, `genCanon_caseSum`, `genCanon_prim`, `genCanon_sample`,
   `genCanon_queryAt`, `asmCompileComp_canonOn_on`, `asmCompileComp_canonAtOn_on`.
4. **§4. Phase-level entrypoints (`DesSerOK` / `DesSerOKG`, arbitrary `fuel`):**
   `ramPhaseCanonQueriesWhere_of_phase3`, `ramPhaseCanonQueriesWhere_of_desSerOKG`,
   `ramPhaseCanonQueriesWhere_of_desSerOK`, `ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso`,
   `ramPhaseCanonQueriesWhere_of_desSerOK_wireIso`, and `phaseProg` conveniences. Both `pc.pre`,
   `pc.suf`, and `[.halt]` are discharged directly from their deterministic `BlockSpec` equations
   (`runIn = pure (some (g c))`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CanonQueries

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMCond RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep ShortAnsAt ramCanonQueriesWhere
  ramInstrPreCost ramLoad ramStep ramStepWithin supportAnsAt unpackWords wordsFor)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompGen (CompOKG.congr PrimOKC SampOK codePrim
  eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG GuardedQueriesWithin
  WireQueriesWithin compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid disc_repr pre_of_mid
  straight_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast codeCaseOpt
  codeCaseSum codeIte codeLet compileExpr exprExtra exprLen exprReq loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  SampCodeOK asmExtCodeC)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr Slots
  ValFitsW ansGuard exprFitsW guardRun gsupp numRegs regFp regHp wireCoins wireEval wireEvalA
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree isQuery)
open Computational.Proofs.WordRAM.Compile.PhaseSim (ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Prims (execs)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKG_ret JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (caseOptArm caseSumArm framePre_congr
  iteHead iteHead_facts iteHead_length iteHead_safe payloadCopy payloadCopy_length
  payloadCopy_spec repr_opt_some repr_sum_inl repr_sum_inr sumHead sumHead_facts sumHead_length
  sumHead_safe)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_bind CompOKG_caseOpt
  CompOKG_caseSum CompOKG_ite armBind_keyP bind_keyC bind_keyK fits_bind fits_iteC keyC_gen)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length fits_one
  pre_fits r2 r3)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ramInstrPreCost_pos
  runIn_some_supportWhere_mono_T)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF costAtS costAtS_le_cost
  eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (mem_supportWhere_bind supportWhere
  supportWhere_pure supportWhere_subset_support)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto)
open Computational.Proofs.WordRAM.RamLib.Run (InR mem_support_ramStep_of_ramStepWithin
  ramInstrPreCost_le_of_next runIn runInK runIn_deadline runIn_out runIn_step)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramStepWithin_transport)

/-! ## §1. Core region invariant `RunCanonWhere` & zero-query `NoInrQ` discharge -/

section Core

/-- Pure-coin computation over `unifSpec + spec`: zero `.inr` oracle queries anywhere on its
syntax tree. Equivalent to `WCost (fun _ _ => True) (fun _ => 1) oa 0`. -/
@[expose] def NoInrQ {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp (unifSpec + spec) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop)
    (fun _ => True) (fun q _ r => match q with | .inl _ => ∀ u, r u | .inr _ => False) oa

theorem not_noInrQ_query_inr_bind {ι : Type} {spec : OracleSpec ι} {q : spec.Domain}
    {α : Type} (k : spec.Range q → OracleComp (unifSpec + spec) α) :
    ¬ NoInrQ (spec := spec) (query (spec := unifSpec + spec) (.inr q) >>= k) := id

theorem noInrQ_map_iff {ι : Type} {spec : OracleSpec ι} {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + spec) α) :
    NoInrQ (spec := spec) (f <$> oa) ↔ NoInrQ (spec := spec) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [NoInrQ]
  | query_bind t mx ih =>
    cases t with
    | inl u =>
      simp only [map_eq_bind_pure_comp, bind_assoc, NoInrQ, construct_query_bind]
      exact forall_congr' fun v => by simpa only [NoInrQ, map_eq_bind_pure_comp] using ih v
    | inr q => simp only [map_eq_bind_pure_comp, bind_assoc, NoInrQ, construct_query_bind]

theorem noInrQ_bind_iff {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (oa : OracleComp (unifSpec + spec) α) (ob : α → OracleComp (unifSpec + spec) β) :
    NoInrQ (spec := spec) (oa >>= ob) ↔
      NoInrQ (spec := spec) oa ∧ ∀ a ∈ support oa, NoInrQ (spec := spec) (ob a) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [NoInrQ]
  | query_bind t mx ih =>
    cases t with
    | inl u =>
      simp only [bind_assoc, NoInrQ, construct_query_bind]
      exact ⟨fun h => ⟨fun v => ((ih v).1 (h v)).1, fun a ha =>
          let ⟨v, _, hv⟩ := (mem_support_bind_iff _ _ _).1 ha; ((ih v).1 (h v)).2 a hv⟩,
        fun ⟨h1, h2⟩ v => (ih v).2 ⟨h1 v, fun a ha => h2 a ((mem_support_bind_iff _ _ _).2 ⟨v, by simp, ha⟩)⟩⟩
    | inr q => simp only [bind_assoc, NoInrQ, construct_query_bind]; exact ⟨False.elim, fun h => h.1⟩

/-- Step-indexed region canonical-query predicate on `[lo, hi)`: while `c.pc ∈ [lo, hi)`, every
affordable `.query` buffer satisfies `qBufOK` and `.next` steps along `supportWhere P` preserve
the invariant. -/
@[expose] def RunCanonFuel {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r)
    (lo hi maxTime : ℕ) : ℕ → RAMCfg r → Prop
  | 0, _ => True
  | fuel + 1, c =>
      InR lo hi c.pc →
      (match p[c.pc]? with
       | some (.query ptr len _ _) =>
           c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime →
           qBufOK (c.data.regs len) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len))
       | _ => True) ∧
      ∀ st ∈ supportWhere P (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with | .next c' => RunCanonFuel spec P w qBufOK p lo hi maxTime fuel c' | _ => True

/-- Fuel-free region canonical-query invariant (`∀ fuel, RunCanonFuel ... fuel c`). -/
@[expose] def RunCanonWhere {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r)
    (lo hi maxTime : ℕ) (c : RAMCfg r) : Prop :=
  ∀ fuel, RunCanonFuel spec P w qBufOK p lo hi maxTime fuel c

theorem ramCanonQueriesWhere_mono {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {q₁ q₂ : ℕ → List Bool → Prop} (hImp : ∀ n bs, q₁ n bs → q₂ n bs)
    (p : RAMProgram r) (maxTime : ℕ) (ansBudget : spec.Domain → ℕ) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere spec w q₁ p maxTime ansBudget fuel c →
      ramCanonQueriesWhere spec w q₂ p maxTime ansBudget fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hq, hst⟩ =>
    ⟨by rcases hp : p[c.pc]? with _ | ins; trivial; rw [hp] at hq; cases ins with
        | query _ _ _ _ => exact fun ht => hImp _ _ (hq ht) | _ => trivial,
     fun st hmem => by
       have hs := hst st hmem; cases st with
       | next c' => exact ramCanonQueriesWhere_mono spec hImp p maxTime ansBudget fuel c' hs | _ => trivial⟩

theorem ramPhaseCanonQueriesWhere_mono {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {q₁ q₂ : ℕ → List Bool → Prop} (hImp : ∀ n bs, q₁ n bs → q₂ n bs)
    {p : RAMProgram r} {ansBudget : spec.Domain → ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere spec w q₁ p T ansBudget snap bs) :
    RAMPhaseCanonQueriesWhere spec w q₂ p T ansBudget snap bs :=
  fun c₀ hload => ramCanonQueriesWhere_mono spec hImp p T ansBudget T c₀ (h c₀ hload)

/-- `ramCanonQueriesWhere` transports forward along any `WireIso`. -/
theorem ramCanonQueriesWhere_wireIso {ιS ιS' : Type} {S₀ : OracleSpec ιS} {S' : OracleSpec ιS'}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]
    (e : WireIso S₀ S') {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) (maxTime : ℕ) (ansW : S'.Domain → ℕ) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere S₀ w qBufOK p maxTime (ansW ∘ e.toQ) fuel c →
      ramCanonQueriesWhere S' w qBufOK p maxTime ansW fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hq, hst⟩ =>
      ⟨hq, fun st hmem => by
        rw [supportAnsAt_eq_supportWhere, ramStepWithin_transport e] at hmem
        have hmem₀ := supportWhere_wireIso_subset e (ShortAnsAt S₀ (ansW ∘ e.toQ)) (ShortAnsAt S' ansW)
          (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).mp ha) _ hmem
        rw [← supportAnsAt_eq_supportWhere] at hmem₀; have hs := hst st hmem₀
        cases st with | next c' => exact ramCanonQueriesWhere_wireIso e w qBufOK p maxTime ansW fuel c' hs | _ => trivial⟩

/-- `RAMPhaseCanonQueriesWhere` transports forward along any `WireIso`. -/
theorem ramPhaseCanonQueriesWhere_wireIso {ιS ιS' : Type} {S₀ : OracleSpec ιS} {S' : OracleSpec ιS'}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]
    (e : WireIso S₀ S') {r w T : ℕ} {qBufOK : ℕ → List Bool → Prop}
    {p : RAMProgram r} {ansW : S'.Domain → ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere S₀ w qBufOK p T (ansW ∘ e.toQ) snap bs) :
    RAMPhaseCanonQueriesWhere S' w qBufOK p T ansW snap bs :=
  fun c₀ hload => ramCanonQueriesWhere_wireIso e w qBufOK p T ansW T c₀ (h c₀ hload)

/-- On `[0, p.length)`, `RunCanonWhere` implies `ramCanonQueriesWhere` at every `fuel`. -/
theorem ramCanonQueriesWhere_of_runCanonWhere {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r)
    (maxTime : ℕ) (ansBudget : spec.Domain → ℕ) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      RunCanonWhere spec (ShortAnsAt spec ansBudget) w qBufOK p 0 p.length maxTime c →
      ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, h => by
      by_cases hlt : c.pc < p.length
      · have hR : InR 0 p.length c.pc := ⟨Nat.zero_le _, hlt⟩
        refine ⟨(h 1 hR).1, fun st hmem => ?_⟩; rw [supportAnsAt_eq_supportWhere] at hmem
        cases st with
        | next c' => exact ramCanonQueriesWhere_of_runCanonWhere spec w qBufOK p maxTime ansBudget fuel c' (fun f => (h (f + 1) hR).2 (.next c') hmem)
        | _ => trivial
      · have hnone : p[c.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        refine ⟨by simp [hnone], fun st hmem => ?_⟩
        rw [supportAnsAt_eq_supportWhere] at hmem; unfold ramStepWithin at hmem; simp [hnone] at hmem; subst hmem; trivial

theorem runCanonWhere_out {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) (lo hi maxTime : ℕ) (c : RAMCfg r) (hout : ¬ InR lo hi c.pc) :
    RunCanonWhere spec P w qBufOK p lo hi maxTime c
  | 0 => trivial
  | _ + 1 => fun hR => absurd hR hout

private theorem next_time_lt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) {c c' : RAMCfg r}
    (hstep : RAMStep.next c' ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) : c.time < c'.time := by
  rcases hp : p[c.pc]? with _ | instr
  · simp [ramStep, hp] at hstep
  · have := ramInstrPreCost_le_of_next w RAMMacros.none p hp hstep
    have := ramInstrPreCost_pos w RAMMacros.none instr c.data.regs; omega

/-- **Sub-region composition (`runCanonWhere_sub`):** stitch `[a, b) ⊆ [lo, hi)` with zero fuel bookkeeping. -/
theorem runCanonWhere_sub {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) {lo hi a b : ℕ} (_hsub : lo ≤ a ∧ b ≤ hi) (maxTime : ℕ) :
    ∀ (c : RAMCfg r),
      RunCanonWhere spec P w qBufOK p a b maxTime c →
      (∀ c₁, some c₁ ∈ supportWhere P (runIn (spec := spec) w RAMMacros.none p a b maxTime c) →
        RunCanonWhere spec P w qBufOK p lo hi maxTime c₁) →
      RunCanonWhere spec P w qBufOK p lo hi maxTime c := by
  suffices hfuel : ∀ (fuel : ℕ) (c : RAMCfg r), RunCanonWhere spec P w qBufOK p a b maxTime c →
      (∀ c₁, some c₁ ∈ supportWhere P (runIn (spec := spec) w RAMMacros.none p a b maxTime c) →
        RunCanonWhere spec P w qBufOK p lo hi maxTime c₁) →
      RunCanonFuel spec P w qBufOK p lo hi maxTime fuel c from fun c hA hK f => hfuel f c hA hK
  intro fuel; induction fuel with
  | zero => intro _ _ _; trivial
  | succ fuel ih =>
    intro c hA hK hIn
    by_cases hab : InR a b c.pc
    · refine ⟨(hA 1 hab).1, fun st hst => ?_⟩
      cases st with
      | halt _ _ | fault => trivial
      | next c' =>
        obtain ⟨hstep_raw, hc'M⟩ := mem_support_ramStep_of_ramStepWithin w RAMMacros.none maxTime p c c' (supportWhere_subset_support P _ hst)
        have hlt := next_time_lt w p hstep_raw
        refine ih c' (fun f => (hA (f + 1) hab).2 (.next c') hst) (fun c₁ hc₁ => hK c₁ ?_)
        rw [runIn_step w RAMMacros.none p a b maxTime c hab (by omega)]
        exact (mem_supportWhere_bind P).2 ⟨.next c', hst, by simpa only [runInK, ite_eq_left hlt] using hc₁⟩
    · exact hK c (by rw [runIn_out w RAMMacros.none p a b maxTime c hab]; simp) (fuel + 1) hIn

/-- Sub-region composition using an existing `BlockSpec` at `[a, a + len)` (arbitrary `maxTime`). -/
theorem runCanonWhere_sub_spec {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) {lo hi a len t : ℕ} (hsub : lo ≤ a ∧ a + len ≤ hi) (maxTime : ℕ)
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hSpec : BlockSpec (spec := spec) w RAMMacros.none p a len Pre Post t f)
    (c : RAMCfg r) (hpc : c.pc = a) (hPre : Pre c)
    (hCA : RunCanonWhere spec P w qBufOK p a (a + len) maxTime c)
    (hK : ∀ c₁, c₁.pc = a + len → some c₁ ∈ supportWhere P (f c) → Post c c₁ →
      RunCanonWhere spec P w qBufOK p lo hi maxTime c₁) :
    RunCanonWhere spec P w qBufOK p lo hi maxTime c :=
  runCanonWhere_sub spec P w qBufOK p hsub maxTime c hCA fun c₁ hc₁ => by
    have hc₁' := runIn_some_supportWhere_mono_T P w RAMMacros.none p a (a + len) (le_max_left maxTime (c.time + t)) c c₁ hc₁
    rw [hSpec.run c ⟨hpc, hPre⟩ (max maxTime (c.time + t)) (le_max_right maxTime (c.time + t))] at hc₁'
    obtain ⟨⟨hpc₁, hpost⟩, _⟩ := hSpec.post c ⟨hpc, hPre⟩ c₁ (supportWhere_subset_support P _ hc₁')
    exact hK c₁ hpc₁ hc₁' hpost

/-- Unpack an exit of a `JSpec` (`Option.map Prod.snd <$> F c`) into a witness pair `(v, c₁)`. -/
theorem exists_mem_support_of_jSpec_map {ι : Type} {spec : OracleSpec ι}
    {P : ∀ q : spec.Domain, spec.Range q → Prop} {α β : Type}
    {oa : OracleComp (unifSpec + spec) (Option (α × β))} {b : β}
    (hb : some b ∈ supportWhere P (Option.map Prod.snd <$> oa)) : ∃ a, some (a, b) ∈ support oa := by
  have hm := supportWhere_subset_support P _ hb; rw [support_map] at hm
  obtain ⟨_ | ab, ho, heo⟩ := hm
  · cases heo
  · simp only [Option.map_some, Option.some.injEq] at heo; subst heo; exact ⟨ab.1, ho⟩

private theorem ramStepWithin_compare_support {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}
    (w : ℕ) (M : RAMMacros) (maxTime tLim : ℕ) (p : RAMProgram r) {c c' : RAMCfg r}
    (hnext : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M maxTime p c)) :
    (c'.time ≤ tLim ∧ RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w M tLim p c)) ∨
    RAMStep.fault ∈ support (ramStepWithin (spec := spec) w M tLim p c) := by
  unfold ramStepWithin at hnext ⊢; rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hnext
  · simp only [hp] at hnext ⊢; split_ifs at hnext with hpreM
    · obtain ⟨s, hs, hk⟩ := (mem_support_bind_iff _ _ _).1 hnext
      have hsNext : s = .next c' := by
        cases s with
        | next c'' =>
          dsimp only at hk; split_ifs at hk
          · simp at hk; exact congrArg RAMStep.next hk.symm
          · simp at hk
        | halt _ _ => dsimp only at hk; split_ifs at hk <;> simp at hk
        | fault => simp at hk
      subst hsNext
      by_cases hpreL : c.time + ramInstrPreCost w M instr c.data.regs ≤ tLim
      · rw [ite_eq_left hpreL]; by_cases hct : c'.time ≤ tLim
        · exact Or.inl ⟨hct, (mem_support_bind_iff _ _ _).2 ⟨.next c', hs, by simp [hct]⟩⟩
        · exact Or.inr ((mem_support_bind_iff _ _ _).2 ⟨.next c', hs, by simp [hct]⟩)
      · exact Or.inr (by simp [hpreL])
    · simp at hnext

private theorem ramStep_query_cases_raw {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r)
    {ptr len o ol : Fin r} (hpc : p[c.pc]? = some (.query ptr len o ol)) :
    ramStep (spec := spec) w M p c = pure .fault ∨
    ∃ (q : spec.Domain) (k : spec.Range q → RAMStep r),
      ramStep (spec := spec) w M p c =
        ((query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>= fun ans => pure (k ans)) := by
  unfold ramStep; simp only [hpc]; split_ifs with hf
  · rcases hd : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rest⟩
    · exact Or.inl rfl
    · right
      have pull_if (Q : Prop) [Decidable Q] (x y : RAMStep r) :
          (if Q then (pure x : OracleComp (unifSpec + spec) (RAMStep r)) else pure y) = pure (if Q then x else y) := by split_ifs <;> rfl
      simp only [pull_if]; exact ⟨q, _, rfl⟩
  · exact Or.inl rfl

/-- **Zero-query semantic canon lemma (`runCanonWhere_of_noInrQ`).** -/
theorem runCanonWhere_of_noInrQ {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) (lo hi maxTime tLim : ℕ) :
    ∀ (c : RAMCfg r),
      none ∉ support (runIn (spec := spec) w RAMMacros.none p lo hi tLim c) →
      NoInrQ (runIn (spec := spec) w RAMMacros.none p lo hi tLim c) →
      RunCanonWhere spec P w qBufOK p lo hi maxTime c := by
  suffices hfuel : ∀ (fuel : ℕ) (c : RAMCfg r),
      none ∉ support (runIn (spec := spec) w RAMMacros.none p lo hi tLim c) →
      NoInrQ (runIn (spec := spec) w RAMMacros.none p lo hi tLim c) →
      RunCanonFuel spec P w qBufOK p lo hi maxTime fuel c from fun c hnn h0 f => hfuel f c hnn h0
  intro fuel; induction fuel with
  | zero => intro _ _ _; trivial
  | succ f ih =>
    intro c hNoNone hNoQ hIn
    have hT : c.time < tLim := by
      by_contra hnt; rw [runIn_deadline w RAMMacros.none p lo hi tLim c hIn hnt] at hNoNone; exact absurd (by simp) hNoNone
    rw [runIn_step w RAMMacros.none p lo hi tLim c hIn hT] at hNoNone hNoQ
    refine ⟨?_, fun st hst => ?_⟩
    · rcases hp : p[c.pc]? with _ | instr; · trivial
      cases instr with
      | query ptr len o ol =>
        intro _; exfalso
        have hpreL : c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ tLim := by
          by_contra hnp; apply hNoNone
          exact (mem_support_bind_iff _ _ _).2 ⟨.fault, by unfold ramStepWithin; simp [hp, hnp], by simp [runInK]⟩
        rcases ramStep_query_cases_raw spec w RAMMacros.none p c hp with hF | ⟨q, k, hstep⟩
        · have hsw : ramStepWithin (spec := spec) w RAMMacros.none tLim p c = pure .fault := by
            unfold ramStepWithin; simp only [hp, ite_eq_left hpreL, hF, pure_bind]
          rw [hsw, pure_bind] at hNoNone; exact absurd (by simp [runInK]) hNoNone
        · have hsw : ramStepWithin (spec := spec) w RAMMacros.none tLim p c =
              (query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>= fun ans =>
                pure (match k ans with
                  | .next c'' => if c''.time ≤ tLim then .next c'' else .fault
                  | .halt out c'' => if c''.time ≤ tLim then .halt out c'' else .fault
                  | .fault => .fault) := by
            unfold ramStepWithin; simp only [hp, ite_eq_left hpreL, hstep, bind_assoc]
            exact bind_congr fun ans => by rw [pure_bind]; cases k ans <;> simp only [] <;> split_ifs <;> rfl
          rw [hsw, bind_assoc] at hNoQ; exact not_noInrQ_query_inr_bind _ hNoQ
      | _ => trivial
    · cases st with
      | halt _ _ | fault => trivial
      | next c' =>
        have hst_raw := supportWhere_subset_support P _ hst
        have hlt := next_time_lt w p (mem_support_ramStep_of_ramStepWithin w RAMMacros.none maxTime p c c' hst_raw).1
        have hnextL : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none tLim p c) := by
          rcases ramStepWithin_compare_support spec w RAMMacros.none maxTime tLim p hst_raw with ⟨_, hmem⟩ | hfault
          · exact hmem
          · exact (hNoNone ((mem_support_bind_iff _ _ _).2 ⟨.fault, hfault, by simp [runInK]⟩)).elim
        have hNoNone' : none ∉ support (runIn (spec := spec) w RAMMacros.none p lo hi tLim c') := fun hn =>
          hNoNone ((mem_support_bind_iff _ _ _).2 ⟨.next c', hnextL, by simpa only [runInK, ite_eq_left hlt] using hn⟩)
        have hNoQ' := ((noInrQ_bind_iff _ _).1 hNoQ).2 (.next c') hnextL
        simp only [runInK, ite_eq_left hlt] at hNoQ'
        exact ih c' hNoNone' hNoQ'

/-- Deterministic `BlockSpec` (`pure (some (g c))`) ⇒ `RunCanonWhere`. -/
theorem runCanonWhere_of_det {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) {o len t : ℕ} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r}
    (hSpec : BlockSpec (spec := spec) w RAMMacros.none p o len Pre Post t (fun c => pure (some (g c))))
    (maxTime : ℕ) (c : RAMCfg r) (hpc : c.pc = o) (hPre : Pre c) :
    RunCanonWhere spec P w qBufOK p o (o + len) maxTime c :=
  runCanonWhere_of_noInrQ spec P w qBufOK p o (o + len) maxTime (c.time + t) c
    (by rw [hSpec.run c ⟨hpc, hPre⟩ (c.time + t) le_rfl]; simp)
    (by rw [hSpec.run c ⟨hpc, hPre⟩ (c.time + t) le_rfl]; exact trivial)

/-- Single `branch` instruction step for `RunCanonWhere`. -/
theorem runCanonWhere_branch {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) {lo hi maxTime pc tgt : ℕ} {cnd : RAMCond r}
    (hbr : p[pc]? = some (.branch cnd tgt)) (c : RAMCfg r) (hpc : c.pc = pc)
    (hNext : RunCanonWhere spec P w qBufOK p lo hi maxTime (goto c (if condHolds c cnd then tgt else pc + 1))) :
    RunCanonWhere spec P w qBufOK p lo hi maxTime c
  | 0 => trivial
  | f + 1 => fun _ => ⟨by simp [hpc, hbr], fun st hst => by
      unfold ramStepWithin at hst; simp only [hpc, hbr] at hst
      split_ifs at hst with hpre
      · simp only [ramStep, hpc, hbr, pure_bind] at hst
        by_cases hle : c.time + 1 ≤ maxTime
        · rw [ite_eq_left hle] at hst; simp only [supportWhere_pure, Set.mem_singleton_iff] at hst; subst hst
          cases cnd <;> simpa [goto, condHolds] using hNext f
        · rw [ite_eq_right hle] at hst; simp only [supportWhere_pure, Set.mem_singleton_iff] at hst; subst hst; trivial
      · simp only [supportWhere_pure, Set.mem_singleton_iff] at hst; subst hst; trivial⟩

/-- Single `jump` instruction step for `RunCanonWhere`. -/
theorem runCanonWhere_jump {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) {lo hi maxTime pc tgt : ℕ} (hj : p[pc]? = some (.jump tgt))
    (c : RAMCfg r) (hpc : c.pc = pc) (hNext : RunCanonWhere spec P w qBufOK p lo hi maxTime (goto c tgt)) :
    RunCanonWhere spec P w qBufOK p lo hi maxTime c
  | 0 => trivial
  | f + 1 => fun _ => ⟨by simp [hpc, hj], fun st hst => by
      unfold ramStepWithin at hst; simp only [hpc, hj] at hst; split_ifs at hst with hpre
      · simp only [ramStep, hpc, hj, pure_bind] at hst; split_ifs at hst <;>
          (simp only [supportWhere_pure, Set.mem_singleton_iff] at hst; subst hst)
        · simpa [goto] using hNext f
        · trivial
      · simp only [supportWhere_pure, Set.mem_singleton_iff] at hst; subst hst; trivial⟩

/-- Single `.halt` instruction trivially satisfies `RunCanonWhere`. -/
theorem runCanonWhere_halt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) {lo hi maxTime : ℕ} {ptr len : Fin r}
    (c : RAMCfg r) (hh : p[c.pc]? = some (.halt ptr len)) :
    RunCanonWhere spec P w qBufOK p lo hi maxTime c
  | 0 => trivial
  | _ + 1 => fun _ => ⟨by simp [hh], fun st hst => by
      unfold ramStepWithin at hst; simp only [hh] at hst; split_ifs at hst
      · unfold ramStep at hst; simp only [hh] at hst
        split_ifs at hst <;> simp only [pure_bind] at hst
        · split_ifs at hst <;> simp only [supportWhere_pure, Set.mem_singleton_iff] at hst <;> subst hst <;> trivial
        · simp only [supportWhere_pure, Set.mem_singleton_iff] at hst; subst hst; trivial
      · simp only [supportWhere_pure, Set.mem_singleton_iff] at hst; subst hst; trivial⟩

/-- Deterministic block sequential chaining (`[a, a + len) ⊆ [lo, hi)`). -/
theorem runCanonWhere_det_seq {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) {lo hi a len t : ℕ} (hsub : lo ≤ a ∧ a + len ≤ hi) (maxTime : ℕ)
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    (hSpec : BlockSpec (spec := spec) w RAMMacros.none p a len Pre Post t (fun c => pure (some (g c))))
    (c : RAMCfg r) (hpc : c.pc = a) (hPre : Pre c)
    (hK : (g c).pc = a + len → Post c (g c) → RunCanonWhere spec P w qBufOK p lo hi maxTime (g c)) :
    RunCanonWhere spec P w qBufOK p lo hi maxTime c :=
  runCanonWhere_sub_spec spec P w qBufOK p hsub maxTime hSpec c hpc hPre
    (runCanonWhere_of_det spec P w qBufOK p hSpec maxTime c hpc hPre)
    (fun c₁ hpc₁ hm hp => by simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hm; subst hm; exact hK hpc₁ hp)

end Core

/-! ## §2. Dynamic query-domain predicate (`WireQDom`) & `ansGuard` zero-query lemmas -/

section WireQDomSec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)

/-- Dynamic query-domain predicate: along every `A`-guarded path of `oa`, every oracle query
`⟨g, x⟩` satisfies `Q g x`. Subsumes `GuardedQueriesWithin`, `compQFit`, and `QueriesIn`. -/
@[expose] def WireQDom (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with | .inl _ => ∀ u, r u | .inr ⟨g, x⟩ => Q g x ∧ ∀ a, A g x a → r a) oa

@[simp] theorem wireQDom_pure {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α : Type} (a : α) : WireQDom I A Q (pure a) := trivial

theorem wireQDom_true {A : AnsPred I} {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    WireQDom I A (fun _ _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind t mx ih =>
    simp only [WireQDom, construct_query_bind]; rcases t with u | ⟨g, x⟩
    · exact fun v => ih v
    · exact ⟨trivial, fun a _ => ih a⟩

theorem wireQDom_mono {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hImp : ∀ g x, Q₁ g x → Q₂ g x) {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    (h : WireQDom I A Q₁ oa) : WireQDom I A Q₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind t mx ih =>
    simp only [WireQDom, construct_query_bind] at h ⊢; rcases t with u | ⟨g, x⟩
    · exact fun v => ih v (h v)
    · exact ⟨hImp g x h.1, fun a ha => ih a (h.2 a ha)⟩

theorem wireQDom_bind_iff {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α) (ob : α → OracleComp (unifSpec + wireSpec I) β) :
    WireQDom I A Q (oa >>= ob) ↔ WireQDom I A Q oa ∧ ∀ a ∈ gsupp I A oa, WireQDom I A Q (ob a) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [gsupp]
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩ <;> simp only [bind_assoc, WireQDom, construct_query_bind]
    · exact ⟨fun h => ⟨fun v => ((ih v).1 (h v)).1, fun a ha => by
          unfold gsupp at ha; rw [run_simulateQ_ansGuard_inl] at ha
          change some a ∈ support (liftM (OracleSpec.query (Sum.inl u)) >>= fun v => (simulateQ (ansGuard I A) (mx v)).run) at ha
          obtain ⟨v, -, hv⟩ := (mem_support_bind_iff _ _ _).1 ha; exact ((ih v).1 (h v)).2 a hv⟩,
        fun ⟨h1, h2⟩ v => (ih v).2 ⟨h1 v, fun a ha => h2 a (by
          change some a ∈ support (simulateQ (ansGuard I A) _).run; rw [run_simulateQ_ansGuard_inl]
          exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ha⟩)⟩⟩
    · exact ⟨fun ⟨hq, hr⟩ => ⟨⟨hq, fun y hy => ((ih y).1 (hr y hy)).1⟩, fun a ha => by
          have ha' : some a ∈ support (simulateQ (ansGuard I A) (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx)).run := ha
          rw [run_simulateQ_ansGuard_inr] at ha'; obtain ⟨y, -, hy⟩ := (mem_support_bind_iff _ _ _).1 ha'
          by_cases hA : A g x y <;> simp only [hA, ↓reduceIte] at hy
          · exact ((ih y).1 (hr y hA)).2 a hy
          · simp at hy⟩,
        fun ⟨⟨hq, hr⟩, h2⟩ => ⟨hq, fun y hy => (ih y).2 ⟨hr y hy, fun a ha => h2 a (by
          change some a ∈ support (simulateQ (ansGuard I A) _).run; rw [run_simulateQ_ansGuard_inr]
          exact (mem_support_bind_iff _ _ _).2 ⟨y, by rw [support_query]; exact Set.mem_univ y, by simp only [hy, ↓reduceIte]; exact ha⟩)⟩⟩⟩

theorem wireQDom_of_guarded {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {wt : I.Tag → ℕ} {B : ℕ} {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    (h : GuardedQueriesWithin I A Q wt B oa) : WireQDom I A Q oa := by
  induction oa using OracleComp.inductionOn generalizing B with
  | pure _ => exact trivial
  | query_bind t mx ih =>
    unfold GuardedQueriesWithin at h; rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl] at h; simp only [WireQueriesWithin, construct_query_bind] at h; exact fun v => ih v (h v)
    · rw [run_simulateQ_ansGuard_inr] at h; simp only [WireQueriesWithin, construct_query_bind] at h
      obtain ⟨_, hqx, hcont⟩ := h
      exact ⟨hqx, fun a ha => ih a (by have := hcont a; rwa [ite_eq_left ha] at this)⟩

theorem wireQDom_of_compQFit {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ)
    (h : compQFit A Q cm ρ) : WireQDom I A Q (wireEval cm ρ) :=
  wireQDom_of_guarded I (wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) cm ρ h)

theorem wireQDom_of_wireCoins {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α : Type} (oa : OracleComp unifSpec α) : WireQDom I A Q (simulateQ (wireCoins I) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WireQDom]
  | query_bind _ _ ih => simp only [simulateQ_query_bind, wireCoins]; exact fun v => ih v

theorem compQFit_of_queriesIn {A : AnsPred I} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → compQFit A (fun g _ => U g) cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .bind c k, ρ, h => ⟨compQFit_of_queriesIn c ρ h.1, fun x _ => compQFit_of_queriesIn k (.cons x ρ) h.2⟩
  | _, _, .ite b c d, ρ, h => by dsimp only [compQFit]; split_ifs; exact compQFit_of_queriesIn c ρ h.1; exact compQFit_of_queriesIn d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by dsimp only [compQFit]; cases e.eval ρ with | none => exact compQFit_of_queriesIn n ρ h.1 | some x => exact compQFit_of_queriesIn s (.cons x ρ) h.2
  | _, _, .caseSum e l r, ρ, h => by dsimp only [compQFit]; cases e.eval ρ with | inl x => exact compQFit_of_queriesIn l (.cons x ρ) h.1 | inr y => exact compQFit_of_queriesIn r (.cons y ρ) h.2
  | _, _, .query _ _, _, hg => hg
  | _, _, .iter _ _ b, ρ, hb => fun _ _ a _ => compQFit_of_queriesIn b (.cons a ρ) hb
  | _, _, .findM _ _ p, ρ, hp | _, _, .anyM _ _ p, ρ, hp | _, _, .mapM _ _ p, ρ, hp | _, _, .consumeFirstM _ _ p _, ρ, hp =>
      fun x _ => compQFit_of_queriesIn p (.cons x ρ) hp
  | _, _, .foldM _ _ _ f, ρ, hf => fun _ _ x _ acc _ => compQFit_of_queriesIn f (.cons x (.cons acc ρ)) hf

theorem wireQDom_of_queriesIn {A : AnsPred I} {U : I.Tag → Prop}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) (hU : QueriesIn U cm) :
    WireQDom I A (fun g _ => U g) (wireEval cm ρ) :=
  wireQDom_of_compQFit I cm ρ (compQFit_of_queriesIn I cm ρ hU)

theorem noInrQ_wireCoins {α : Type} (oa : OracleComp unifSpec α) :
    NoInrQ (spec := wireSpec I) (simulateQ (wireCoins I) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind _ _ ih => simp only [simulateQ_query_bind, wireCoins]; exact fun v => ih v

theorem ansGuard_run_of_noInrQ {A : AnsPred I} {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) (h : NoInrQ (spec := wireSpec I) oa) :
    (simulateQ (ansGuard I A) oa).run = some <$> oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t _ ih =>
    cases t with
    | inl u =>
      rw [run_simulateQ_ansGuard_inl]
      exact bind_congr fun v => ih v (h v)
    | inr _ => exact False.elim h

theorem noInrQ_of_ansGuard_run {A : AnsPred I} {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α)
    (h : NoInrQ (spec := wireSpec I) (simulateQ (ansGuard I A) oa).run) :
    NoInrQ (spec := wireSpec I) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind t _ ih =>
    cases t with
    | inl _ => rw [run_simulateQ_ansGuard_inl] at h; exact fun v => ih v (h v)
    | inr _ => rw [run_simulateQ_ansGuard_inr] at h; exact False.elim h

theorem noInrQ_of_guardRun {A : AnsPred I} {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α))
    (h : NoInrQ (spec := wireSpec I) (guardRun I A oa)) : NoInrQ (spec := wireSpec I) oa :=
  noInrQ_of_ansGuard_run I oa ((noInrQ_bind_iff _ _).1 h).1

theorem guardRun_of_noInrQ {A : AnsPred I} {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α))
    (h : NoInrQ (spec := wireSpec I) oa) : guardRun I A oa = oa := by
  unfold guardRun; rw [ansGuard_run_of_noInrQ I oa h, map_eq_bind_pure_comp, bind_assoc]; simp

end WireQDomSec

/-! ## §3. Compiler canon contracts & straight-line / branch / `sample` / `query` combinators -/

section Combinators

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Arbitrary-bound expression generator contract (`ExprOK` counterpart of `GenOKCF`). -/
@[expose] def ExprGenOKF {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : ℕ) (F : Env Γ → ℕ)
    (e : Expr O Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ p offs dst room o, req ≤ room → BlockAt p o (g offs dst o) →
      ExprOK w RAMMacros.none enc p o len e offs dst room time

theorem exprGenOKF_of_genOK {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : ℕ} {X : Env Γ → ℕ} {e : Expr O Γ t}
    (h : GenOK w RAMMacros.none enc B g len req X e) :
    ExprGenOKF (O := O) (w := w) (enc := enc) g len req (fun ρ => B * e.cost + X ρ) e := h

/-- Paired canonical-query invariant for a compiled `Comp` block on `[o, o + len)`. -/
@[expose] def CompCanonG (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (p : RAMProgram numRegs) (o len : ℕ) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (offs : Slots) (dst room : ℕ) (time : Env Γ → ℕ) : Prop :=
  ∀ ρ hb maxTime c, c.pc = o →
    FramePre w enc ρ offs hb dst room (time ρ) c →
    compFitsW w enc A cm ρ →
    WireQDom I A Q (wireEval cm ρ) →
    RunCanonWhere (wireSpec I) P w qBufOK p o (o + len) maxTime c

theorem CompCanonG.congr {P Q qBufOK w enc A p o len Γ t} {cm cm' : Comp O I Γ t}
    {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (h : CompCanonG P Q qBufOK w enc A p o len cm offs dst room time)
    (hW : ∀ ρ, wireEval cm ρ = wireEval cm' ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm' ρ → compFitsW w enc A cm ρ) :
    CompCanonG P Q qBufOK w enc A p o len cm' offs dst room time := by
  intro ρ hb maxTime c hpc hpre hfc' hQ'
  have henv : EnvFitsW w enc ρ := hpre.2.2.2.2.2.2
  exact h ρ hb maxTime c hpc hpre (hfit ρ henv hfc') (by rwa [hW ρ])

theorem CompCanonG.mono_time {P Q qBufOK w enc A p o len Γ t} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : ℕ} {t₁ t₂ : Env Γ → ℕ}
    (h : CompCanonG P Q qBufOK w enc A p o len cm offs dst room t₁)
    (hle : ∀ ρ, t₁ ρ ≤ t₂ ρ) :
    CompCanonG P Q qBufOK w enc A p o len cm offs dst room t₂ :=
  fun ρ hb maxTime c hpc hpre hfc hQ =>
    h ρ hb maxTime c hpc (FramePre.mono_head hpre (hle ρ)) hfc hQ

/-- Generator pairing `CompOKG` and `CompCanonG` under the **same** witness `time : Env Γ → ℕ`
bounded by an arbitrary `F : Env Γ → ℕ` (supports static `B * cm.cost + X ρ`, `GenOKCAt.costAtS`,
and `HaltedCompBounds.compCostAtL`). -/
@[expose] def GenCanonCF (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : ℕ) (F : Env Γ → ℕ)
    (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ), req ≤ room →
      BlockAt p o (g offs dst o) →
      CompOKG w RAMMacros.none enc A p o len cm offs dst room time ∧
      CompCanonG P Q qBufOK w enc A p o len cm offs dst room time

/-- Static `GenCanonC` (`F ρ = B * cm.cost + X ρ`). -/
abbrev GenCanonC (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : ℕ) (X : Env Γ → ℕ)
    (cm : Comp O I Γ t) : Prop :=
  GenCanonCF P Q qBufOK w enc A g len req (fun ρ => B * cm.cost + X ρ) cm

theorem GenCanonCF.mono {P Q qBufOK w enc A Γ t g len req} {F F' : Env Γ → ℕ}
    {cm : Comp O I Γ t} (h : GenCanonCF P Q qBufOK w enc A g len req F cm)
    (hle : ∀ ρ, F ρ ≤ F' ρ) :
    GenCanonCF P Q qBufOK w enc A g len req F' cm :=
  ⟨h.1, let ⟨time, htb, hok⟩ := h.2; ⟨time, fun ρ => (htb ρ).trans (hle ρ), hok⟩⟩

theorem GenCanonC.mono_X {P Q qBufOK w enc A B Γ t g len req} {X X' : Env Γ → ℕ}
    {cm : Comp O I Γ t} (h : GenCanonC P Q qBufOK w enc A B g len req X cm)
    (hX : ∀ ρ, X ρ ≤ X' ρ) :
    GenCanonC P Q qBufOK w enc A B g len req X' cm :=
  h.mono fun ρ => Nat.add_le_add_left (hX ρ) _

theorem GenCanonCF.toGenOKCF {P Q qBufOK w enc A Γ t g len req F} {cm : Comp O I Γ t}
    (h : GenCanonCF P Q qBufOK w enc A g len req F cm) :
    GenOKCF w RAMMacros.none enc A g len req F cm :=
  ⟨h.1, let ⟨time, htb, hok⟩ := h.2; ⟨time, htb, fun p offs dst room o hr hblk =>
    (hok p offs dst room o hr hblk).1⟩⟩

/-- Semantic single-primitive canon contract on a head variable (`PrimOKC` + `CompCanonG`). -/
@[expose] def PrimCanonC (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : Gen) (len req : ℕ) {d u : Ty S}
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → ℕ) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → ℕ,
    (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ), req ≤ room →
      BlockAt p o (g offs dst o) →
      CompOKG (O := O) w RAMMacros.none enc A p o len (cmP Δ) offs dst room time ∧
      CompCanonG (O := O) P Q qBufOK w enc A p o len (cmP Δ) offs dst room time

/-- Tag-relativized query-code canon contract (`QueryCodeCanonOn`). -/
@[expose] def QueryCodeCanonOn (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → PrimCanonC (O := O) P Q qBufOK w enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

/-- **`CompOKG` of any zero-query computation (`NoInrQ (wireEval cm ρ)`) ⇒ `CompCanonG`!**
Discharges **any** `.sample` (`SampOK`), `.ret`, or pure-coin loop with ZERO per-sampler inspection
and ZERO `hPA` assumption. -/
theorem compCanonG_of_compOKG_noInrQ
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {o len : ℕ} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (hOK : CompOKG w RAMMacros.none enc A p o len cm offs dst room time)
    (hZero : ∀ ρ, NoInrQ (spec := wireSpec I) (wireEval cm ρ)) :
    CompCanonG P Q qBufOK w enc A p o len cm offs dst room time := by
  intro ρ hb maxTime c hpc hpre hfits _
  obtain ⟨F, hEqA, hJ⟩ := hOK ρ hb
  have hrun : runIn (spec := wireSpec I) w RAMMacros.none p o (o + len) (c.time + time ρ) c =
      Option.map Prod.snd <$> F c :=
    hJ.run c hpc ⟨hpre, hfits⟩ (c.time + time ρ) le_rfl
  have hWA : wireEvalA I A cm ρ = some <$> wireEval cm ρ :=
    ansGuard_run_of_noInrQ I (wireEval cm ρ) (hZero ρ)
  have hEq : Option.map Prod.fst <$> guardRun I A (F c) = some <$> wireEval cm ρ :=
    (hEqA c).trans hWA
  have hNoQ_g : NoInrQ (spec := wireSpec I) (guardRun I A (F c)) := by
    refine (noInrQ_map_iff (Option.map Prod.fst) _).1 ?_
    rw [hEq, noInrQ_map_iff]
    exact hZero ρ
  have hNoQ_F : NoInrQ (spec := wireSpec I) (F c) := noInrQ_of_guardRun I (F c) hNoQ_g
  have hEqF : Option.map Prod.fst <$> F c = some <$> wireEval cm ρ := by
    rwa [guardRun_of_noInrQ I (F c) hNoQ_F] at hEq
  refine runCanonWhere_of_noInrQ (wireSpec I) P w qBufOK p o (o + len) maxTime
    (c.time + time ρ) c ?_ ?_
  · rw [hrun, support_map]
    rintro ⟨ov, hov, heo⟩
    cases ov with
    | some _ => cases heo
    | none =>
      have h1 : (none : Option t.denote) ∈ support (Option.map Prod.fst <$> F c) := by
        rw [support_map]; exact ⟨none, hov, rfl⟩
      rw [hEqF, support_map] at h1
      obtain ⟨_, -, he⟩ := h1; cases he
  · rw [hrun, noInrQ_map_iff]
    exact hNoQ_F

/-- **`ret e` combinator:** discharged directly from `ExprGenOKF` via `runCanonWhere_of_det`. -/
theorem genCanon_ret {P Q qBufOK w enc A Γ t} {gE : Gen} {lE rE : ℕ} {FE : Env Γ → ℕ}
    (e : Expr O Γ t) (hE : ExprGenOKF (O := O) (w := w) (enc := enc) gE lE rE FE e) :
    GenCanonCF (I := I) P Q qBufOK w enc A gE lE rE FE (.ret e) := by
  obtain ⟨hl, tE, hb, ok⟩ := hE
  refine ⟨hl, tE, hb, fun p offs dst room o hr hblk => ?_⟩
  have hok := ok p offs dst room o hr hblk
  refine ⟨CompOKG_ret e hok, fun ρ hb' maxTime c hpc hpre hfits _ => ?_⟩
  obtain ⟨g, hg⟩ := hok ρ hb' (spec := wireSpec I)
  exact runCanonWhere_of_det (wireSpec I) P w qBufOK p hg maxTime c hpc ⟨hpre, hfits⟩

private theorem framePre_child1 {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {hb dst room t1 T : ℕ} {c : RAMCfg numRegs}
    (hpre : FramePre w enc ρ offs hb dst room T c) (hr : 1 ≤ room) (ht : t1 ≤ T) :
    FramePre w enc ρ offs hb (dst + 1) (room - 1) t1 c :=
  FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hpre (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) ht

private theorem branchHeadCanon {P qBufOK w enc Γ t} (e : Expr O Γ t)
    {p : RAMProgram numRegs} {offs : Slots} {dst room o le lh len tgt maxTime hb T tA : ℕ}
    {tE : Env Γ → ℕ} {head : List (RAMInstr numRegs)} {cnd : RAMCond numRegs}
    (hr : 2 ≤ room) (hlh : head.length = lh) (hsub : le + lh < len)
    (hEok : ExprOK w RAMMacros.none enc p o le e offs (dst + 1) (room - 1) tE)
    (hH : BlockAt p (o + le) head) (hbr : p[o + (le + lh)]? = some (.branch cnd tgt))
    (ρ : Env Γ) (hT : tE ρ + tA ≤ T) (c₀ : RAMCfg numRegs) (hpc : c₀.pc = o)
    (hpre : FramePre w enc ρ offs hb dst room T c₀) (hfitE : exprFitsW w enc e ρ)
    (hK : ∀ c₁ : RAMCfg numRegs, c₁.pc = o + le →
      FrameDiscipline w enc t hb (dst + 1) (room - 1) (tE ρ) c₀ (e.eval ρ) c₁ →
      FramePre w enc ρ offs hb dst room tA c₁ →
      Prims.SafeAll w head c₁ ∧
      RunCanonWhere (wireSpec I) P w qBufOK p o (o + len) maxTime
        (goto (execs head c₁) (if condHolds (execs head c₁) cnd then tgt else o + (le + lh) + 1))) :
    RunCanonWhere (wireSpec I) P w qBufOK p o (o + len) maxTime c₀ := by
  obtain ⟨gE, hgE⟩ := hEok ρ hb (spec := wireSpec I)
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hgE c₀
    hpc ⟨framePre_child1 hpre (by omega) (by omega), hfitE⟩ fun hpc1 hpostE => ?_
  have hdE := hpostE.2.2
  have hmE := (Mid.ofDisc hdE).widen (dst := dst) (room := room) (by omega) (by omega)
  have hpreH : FramePre w enc ρ offs hb dst room tA (gE c₀) :=
    FramePre.mono_head (pre_of_mid hpre hmE (by omega) le_rfl le_rfl) (by omega)
  obtain ⟨hsafeH, hcont⟩ := hK (gE c₀) hpc1 hdE hpreH
  have hShead := straight_det (spec := wireSpec I) (w := w) (M := RAMMacros.none) head hH
  rw [hlh] at hShead
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hShead (gE c₀) hpc1 hsafeH fun hpc2 _ => ?_
  exact runCanonWhere_branch (wireSpec I) P w qBufOK p hbr _ (by omega) hcont

private theorem armPlainCanon {P Q qBufOK w enc A Γ t} (cm : Comp O I Γ t)
    {p : RAMProgram numRegs} {offs : Slots} {dst room lo hi o len maxTime hb : ℕ} {tC : Env Γ → ℕ}
    (hsub : lo ≤ o ∧ o + len ≤ hi)
    (hOK : CompOKG w RAMMacros.none enc A p o len cm offs dst room tC)
    (hCan : CompCanonG P Q qBufOK w enc A p o len cm offs dst room tC)
    (ρ : Env Γ) (c : RAMCfg numRegs) (hpc : c.pc = o) (hpre : FramePre w enc ρ offs hb dst room (tC ρ) c)
    (hfit : compFitsW w enc A cm ρ) (hQ : WireQDom I A Q (wireEval cm ρ))
    (hExit : ∀ c₁ : RAMCfg numRegs, c₁.pc = o + len → RunCanonWhere (wireSpec I) P w qBufOK p lo hi maxTime c₁) :
    RunCanonWhere (wireSpec I) P w qBufOK p lo hi maxTime c := by
  obtain ⟨_, -, hJ⟩ := hOK ρ hb
  exact runCanonWhere_sub_spec (wireSpec I) P w qBufOK p hsub maxTime hJ.toBlockSpec c hpc ⟨hpre, hfit⟩
    (hCan ρ hb maxTime c hpc hpre hfit hQ) fun c₁ hpc₁ _ _ => hExit c₁ hpc₁

/-- **`bind c k` combinator (`codeLet`).** -/
theorem genCanon_bind {P Q qBufOK w enc A Γ t u}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    {gc gk : Gen} {lc lk rc rk : ℕ} {Fc : Env Γ → ℕ} {Fk : Env (t :: Γ) → ℕ} (Y : Env Γ → ℕ)
    (hC : GenCanonCF (I := I) P Q qBufOK w enc A gc lc rc Fc c)
    (hK : GenCanonCF (I := I) P Q qBufOK w enc A gk lk rk Fk k)
    (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ) :
    GenCanonCF P Q qBufOK w enc A (codeLet gc gk lc lk) (lc + lk + 6)
      (max 3 (max (rc + 1) (rk + 2))) (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC; obtain ⟨hlK, tk, hbK, okK⟩ := hK
  have htkY : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ Y ρ := fun ρ x hx => (hbK (.cons x ρ)).trans (hY ρ x hx)
  refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; try omega,
    fun ρ => tc ρ + Y ρ + 6, fun ρ => by have := hbC ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeLet] at hblk
  have hCp := okC p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)
  have hKp := okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega) (by blk_get hblk)
  have h3 : BlockAt p (o + lc + lk) (copyFin (dst + 2) dst) := by blk_get hblk
  refine ⟨CompOKG_bind c k offs dst room o lc lk tc tk Y (by omega) htkY hCp.1 hKp.1 h3, ?_⟩
  intro ρ hb maxTime c₀ hpc hpre hfits hQ; dsimp only at hpre
  have hQ' := (wireQDom_bind_iff I (wireEval c ρ) (fun x => wireEval k (.cons x ρ))).1 hQ
  have hfitC := (fits_bind.1 hfits).1
  have hpreC := framePre_child1 hpre (by omega) (by omega : tc ρ ≤ tc ρ + Y ρ + 6)
  obtain ⟨_, -, hJc⟩ := hCp.1 ρ hb
  refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime
    hJc.toBlockSpec c₀ hpc ⟨hpreC, hfitC⟩ (hCp.2 ρ hb maxTime c₀ hpc hpreC hfitC hQ'.1) fun c₁ hpc₁ hm _ => ?_
  obtain ⟨x, hx⟩ := exists_mem_support_of_jSpec_map hm
  obtain ⟨hpc₁', -, hdC, hxg⟩ := hJc.post c₀ hpc ⟨hpreC, hfitC⟩ x c₁ hx
  have hkx := (fits_bind.1 hfits).2 x hxg
  have hpreK : FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk (.cons x ρ)) c₁ :=
    bind_keyK (by omega) (by have := htkY ρ x hxg; omega) hpre hdC hkx.1
  obtain ⟨_, -, hJk⟩ := hKp.1 (.cons x ρ) hb
  refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime
    hJk.toBlockSpec c₁ hpc₁' ⟨hpreK, hkx.2⟩ (hKp.2 (.cons x ρ) hb maxTime c₁ hpc₁' hpreK hkx.2 (hQ'.2 x hxg))
    fun c₂ hpc₂ hm₂ _ => ?_
  obtain ⟨v, hv⟩ := exists_mem_support_of_jSpec_map hm₂
  obtain ⟨hpc₂', -, hdK, -⟩ := hJk.post c₁ hpc₁' ⟨hpreK, hkx.2⟩ v c₂ hv
  have hS := straight_det (spec := wireSpec I) (w := w) (M := RAMMacros.none) (copyFin (dst + 2) dst) h3
  rw [copyFin_length] at hS
  exact runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hS c₂ hpc₂'
    (bind_keyC (by omega) hpreK hdK).1 fun hex _ =>
      runCanonWhere_out (wireSpec I) P w qBufOK p o (o + (lc + lk + 6)) maxTime _ (by simp only [InR]; omega)

/-- **`ite` combinator (`codeIte`).** Accepts arbitrary `ExprGenOKF` / `GenCanonCF` bounds. -/
theorem genCanon_ite {P Q qBufOK w enc A B Γ t} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb rb lc rc ld rd : ℕ} {Fb Fc Fd : Env Γ → ℕ}
    (hBc : ExprGenOKF (O := O) (w := w) (enc := enc) gb lb rb Fb b)
    (hC : GenCanonCF (I := I) P Q qBufOK w enc A gc lc rc Fc c)
    (hD : GenCanonCF (I := I) P Q qBufOK w enc A gd ld rd Fd d) (hB6 : 6 ≤ B) :
    GenCanonCF P Q qBufOK w enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => Fb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc; obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; try omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeIte] at hblk
  have hH : BlockAt p (o + lb) (iteHead dst) := by blk_get hblk
  have hbr : p[o + (lb + 4)]? = some (.branch (.lt r3 r2) (o + (lb + 4) + ld + 2)) := by blk_get hblk [iteHead_length]
  have hj : p[o + (lb + 4) + 1 + ld]? = some (.jump (o + (lb + 4) + (ld + 2 + lc))) := by blk_get hblk [iteHead_length]
  have hBok := okB p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)
  have hDp := okD p offs dst room (o + (lb + 4) + 1) (by omega) (by blk_get hblk [iteHead_length])
  have hCp := okC p offs dst room (o + (lb + 4) + ld + 2) (by omega) (by blk_get hblk [iteHead_length])
  refine ⟨CompOKG_ite b c d offs dst room o lb lc ld tB tC tD (by omega) hBok hH hbr hDp.1 hj hCp.1, ?_⟩
  intro ρ hb maxTime c₀ hpc hpre hfits hQ; dsimp only at hpre
  refine branchHeadCanon (tA := (if b.eval ρ then tC ρ else tD ρ) + 6) b (by omega) (iteHead_length dst) (by omega)
    hBok hH hbr ρ (by omega) c₀ hpc hpre (fits_iteC.1 hfits).1 fun c₁ _ hdX hpreH => ?_
  have hpfH := pre_fits hpreH
  refine ⟨iteHead_safe dst c₁ (hpfH.1 1 (by omega)).1 (hpfH.1 1 (by omega)).2 (by have := fits_one hpreH; unfold Fits at this ⊢; omega), ?_⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := iteHead_facts dst c₁
  have hkX : c₁.data.mem (c₁.data.regs regFp + (dst + 1)) = if b.eval ρ then 1 else 0 := disc_repr hdX
  have hpreA : ∀ tgt, FramePre w enc ρ offs hb dst room (if b.eval ρ then tC ρ else tD ρ) (goto (execs (iteHead dst) c₁) tgt) :=
    fun _ => FramePre.mono_head (framePre_congr f2 f3 f1 hpreH) (by omega)
  cases hbv : b.eval ρ
  · simp only [show condHolds (execs (iteHead dst) c₁) (.lt r3 r2) = false by simp [condHolds, f5, f4, hkX, hbv], Bool.false_eq_true, ↓reduceIte]
    exact armPlainCanon d ⟨by omega, by omega⟩ hDp.1 hDp.2 ρ _ rfl (by simpa [hbv] using hpreA _)
      (by have := (fits_iteC.1 hfits).2; simpa [hbv] using this) (by simpa [wireEval, hbv] using hQ)
      fun c₂ hpc₂ => runCanonWhere_jump (wireSpec I) P w qBufOK p hj c₂ hpc₂
        (runCanonWhere_out (wireSpec I) P w qBufOK p o _ maxTime _ (by simp only [InR, goto]; omega))
  · simp only [show condHolds (execs (iteHead dst) c₁) (.lt r3 r2) = true by simp [condHolds, f5, f4, hkX, hbv], ↓reduceIte]
    exact armPlainCanon c ⟨by omega, by omega⟩ hCp.1 hCp.2 ρ _ rfl (by simpa [hbv] using hpreA _)
      (by have := (fits_iteC.1 hfits).2; simpa [hbv] using this) (by simpa [wireEval, hbv] using hQ)
      fun c₂ hpc₂ => runCanonWhere_out (wireSpec I) P w qBufOK p o _ maxTime c₂ (by simp only [InR]; omega)

/-- Shared binder-arm canon helper inside an outer region `[lo, hi)`: runs
`payloadCopy dst i 2 ++ s[ls] ++ copyFin (dst + 3) dst` starting at `o` and calls `hExit`. -/
theorem armBindCanon {P Q qBufOK w enc A Γ t u}
    (ρ : Env Γ) (hb : ℕ) (v : t.denote) (s : Comp O I (t :: Γ) u)
    {p : RAMProgram numRegs} {offs : Slots} {dst room lo hi o i ls maxTime : ℕ}
    {tS : Env (t :: Γ) → ℕ} (hsub : lo ≤ o ∧ o + (9 + ls + 6) ≤ hi) (hroom : 4 ≤ room) (hi_le : i ≤ 1)
    (hpc : BlockAt p o (payloadCopy dst i 2))
    (hSok : CompOKG w RAMMacros.none enc A p (o + 9) ls s ((dst + 2) :: offs) (dst + 3) (room - 3) tS)
    (hScan : CompCanonG P Q qBufOK w enc A p (o + 9) ls s ((dst + 2) :: offs) (dst + 3) (room - 3) tS)
    (hfin : BlockAt p (o + 9 + ls) (copyFin (dst + 3) dst))
    (c : RAMCfg numRegs) (hcpc : c.pc = o) (hF : FramePre w enc ρ offs hb dst room (9 + tS (.cons v ρ) + 6) c)
    (hxh : c.data.mem (c.data.regs regFp + (dst + 1)) + i + 1 ≤ c.data.regs regHp)
    (hrx : Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i)))
    (hv : ValFitsW w enc t v) (hfitS : compFitsW w enc A s (.cons v ρ)) (hQS : WireQDom I A Q (wireEval s (.cons v ρ)))
    (hExit : ∀ c₃ : RAMCfg numRegs, c₃.pc = o + (9 + ls + 6) → RunCanonWhere (wireSpec I) P w qBufOK p lo hi maxTime c₃) :
    RunCanonWhere (wireSpec I) P w qBufOK p lo hi maxTime c := by
  have hpf := pre_fits hF
  have ⟨hsafeP, hmP, hrP⟩ := payloadCopy_spec dst room i 2 hb v c (by omega) (by omega)
    hpf.1 hpf.2.2.2.1 hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
    (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx
  have hP0 := straight_det (spec := wireSpec I) (w := w) (M := RAMMacros.none) (payloadCopy dst i 2) hpc
  rw [payloadCopy_length] at hP0
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hP0 c hcpc hsafeP fun hpc1 _ => ?_
  have hpreS : FramePre w enc (.cons v ρ) ((dst + 2) :: offs) hb (dst + 3) (room - 3) (tS (.cons v ρ)) (execs (payloadCopy dst i 2) c) := by
    have hF' := pre_of_mid (dst' := dst + 3) (room' := room - 3) hF hmP (Nat.zero_le _) (by omega) (by omega)
    obtain ⟨-, ho, -, -, -, -, -⟩ := hF; obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hF'
    refine ⟨⟨hrP, hF1⟩, fun o' ho' => by rcases List.mem_cons.mp ho' with h | h; omega; have := ho o' h; omega,
      hb1, hw1, hbh1, Nat.lt_of_le_of_lt (by omega) hfit1, ⟨hv, henv1⟩⟩
  obtain ⟨_, -, hJs⟩ := hSok (.cons v ρ) hb
  refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime
    hJs.toBlockSpec _ hpc1 ⟨hpreS, hfitS⟩ (hScan (.cons v ρ) hb maxTime _ hpc1 hpreS hfitS hQS) fun c₂ hpc₂ hm₂ _ => ?_
  obtain ⟨v', hv'⟩ := exists_mem_support_of_jSpec_map hm₂
  obtain ⟨hpc₂', -, hdS, -⟩ := hJs.post _ hpc1 ⟨hpreS, hfitS⟩ v' c₂ hv'
  have hC0 := straight_det (spec := wireSpec I) (w := w) (M := RAMMacros.none) (copyFin (dst + 3) dst) hfin
  rw [copyFin_length] at hC0
  exact runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime hC0 c₂ hpc₂'
    (keyC_gen (dst := dst) (by omega) (by omega) hpreS hdS (by have := (pre_fits hpreS).1 0 (by omega); unfold Fits at this ⊢; omega)).1
    fun _ _ => hExit _ (by omega)

/-- **`caseOpt` combinator (`codeCaseOpt`).** -/
theorem genCanon_caseOpt {P Q qBufOK w enc A B Γ t u}
    (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    {ge gn gs : Gen} {le ln ls re rn rs : ℕ} {Fe Fn : Env Γ → ℕ} {Fs : Env (t :: Γ) → ℕ}
    (hE : ExprGenOKF (O := O) (w := w) (enc := enc) ge le re Fe e)
    (hN : GenCanonCF (I := I) P Q qBufOK w enc A gn ln rn Fn n)
    (hS : GenCanonCF (I := I) P Q qBufOK w enc A gs ls rs Fs s) (hB21 : 21 ≤ B) :
    GenCanonCF P Q qBufOK w enc A (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Fe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B) (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => by
      have harm : caseOptArm e tN tS ρ ≤ Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
        unfold caseOptArm; cases e.eval ρ with | none => have := hbN ρ; simp; omega | some v => have := hbS (.cons v ρ); simp; omega
      have := hbE ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeCaseOpt] at hblk
  have hH : BlockAt p (o + le) (iteHead dst) := by blk_get hblk
  have hbr : p[o + (le + 4)]? = some (.branch (.lt r3 r2) (o + (le + 4) + ln + 2)) := by blk_get hblk [iteHead_length]
  have hj : p[o + (le + 4) + 1 + ln]? = some (.jump (o + (le + 4) + (ln + 2 + (9 + ls + 6)))) := by blk_get hblk [iteHead_length]
  have hpcB : BlockAt p (o + (le + 4) + ln + 2) (payloadCopy dst 0 2) := by blk_get hblk [iteHead_length]
  have hfin : BlockAt p (o + (le + 4) + ln + 2 + 9 + ls) (copyFin (dst + 3) dst) := by blk_get hblk [iteHead_length, payloadCopy_length]
  have hEok := okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)
  have hNp := okN p offs dst room (o + (le + 4) + 1) (by omega) (by blk_get hblk [iteHead_length])
  have hSp := okS p ((dst + 2) :: offs) (dst + 3) (room - 3) (o + (le + 4) + ln + 2 + 9) (by omega) (by blk_get hblk [iteHead_length, payloadCopy_length])
  refine ⟨CompOKG_caseOpt e n s offs dst room o le ln ls tE tN tS (by omega) hEok hH hbr hNp.1 hj hpcB hSp.1 hfin, ?_⟩
  intro ρ hb maxTime c₀ hpc hpre hfits hQ; dsimp only at hpre
  have hfitE : exprFitsW w enc e ρ := by simp only [compFitsW] at hfits; exact hfits.1
  refine branchHeadCanon (tA := 4 + (caseOptArm e tN tS ρ + 2)) e (by omega) (iteHead_length dst) (by omega)
    hEok hH hbr ρ (by omega) c₀ hpc hpre hfitE fun c₁ _ hdE hpreH => ?_
  have hpfH := pre_fits hpreH
  refine ⟨iteHead_safe dst c₁ (hpfH.1 1 (by omega)).1 (hpfH.1 1 (by omega)).2 (by have := fits_one hpreH; unfold Fits at this ⊢; omega), ?_⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := iteHead_facts dst c₁
  have hrep : Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (.opt t) (e.eval ρ) (c₁.data.mem (c₁.data.regs regFp + (dst + 1))) := disc_repr hdE
  have hpreA := FramePre.mono_head (framePre_congr f2 f3 f1 hpreH) (by omega : caseOptArm e tN tS ρ ≤ _)
  rcases hev : e.eval ρ with _ | v
  · rw [hev] at hrep; have hz : c₁.data.mem (c₁.data.regs regFp + (dst + 1)) = 0 := hrep
    simp only [show condHolds (execs (iteHead dst) c₁) (.lt r3 r2) = false by simp [condHolds, f5, f4, hz], Bool.false_eq_true, ↓reduceIte]
    exact armPlainCanon n ⟨by omega, by omega⟩ hNp.1 hNp.2 ρ _ rfl
      (FramePre.mono_head hpreA (by simp [caseOptArm, hev])) (by simp only [compFitsW, hev] at hfits; exact hfits.2)
      (by simpa [wireEval, hev] using hQ) fun c₂ hpc₂ =>
        runCanonWhere_jump (wireSpec I) P w qBufOK p hj c₂ hpc₂
          (runCanonWhere_out (wireSpec I) P w qBufOK p o _ maxTime _ (by simp only [InR, goto]; omega))
  · rw [hev] at hrep; obtain ⟨hpos, -, hxh, hrx⟩ := repr_opt_some hrep
    simp only [show condHolds (execs (iteHead dst) c₁) (.lt r3 r2) = true by simp [condHolds, f5, f4, hpos], ↓reduceIte]
    have hv : ValFitsW w enc t v := by have h1 := exprFitsW_val w enc e ρ hpre.2.2.2.2.2.2 hfitE; rwa [hev] at h1
    exact armBindCanon ρ hb v s (lo := o) (hi := o + (le + 4 + (ln + 2 + (9 + ls + 6)))) (i := 0)
      ⟨by omega, by omega⟩ (by omega) (Nat.zero_le _) hpcB hSp.1 hSp.2 hfin _ rfl
      (FramePre.mono_head hpreA (by simp [caseOptArm, hev]; omega))
      (by simp only [goto, f1, f2, f3]; omega) (by simpa [goto, f1, f2, f3] using hrx) hv
      (by simp only [compFitsW, hev] at hfits; exact hfits.2) (by simpa [wireEval, hev] using hQ)
      fun c₃ hpc₃ => runCanonWhere_out (wireSpec I) P w qBufOK p o _ maxTime c₃ (by simp only [InR]; omega)

/-- **`caseSum` combinator (`codeCaseSum`).** -/
theorem genCanon_caseSum {P Q qBufOK w enc A B Γ t u v}
    (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    {ge gl gr : Gen} {le ll lr re rl rr : ℕ} {Fe : Env Γ → ℕ} {Fl : Env (t :: Γ) → ℕ} {Fr : Env (u :: Γ) → ℕ}
    (hE : ExprGenOKF (O := O) (w := w) (enc := enc) ge le re Fe e)
    (hL : GenCanonCF (I := I) P Q qBufOK w enc A gl ll rl Fl l)
    (hR : GenCanonCF (I := I) P Q qBufOK w enc A gr lr rr Fr r) (hB24 : 24 ≤ B) :
    GenCanonCF P Q qBufOK w enc A (codeCaseSum ge gl gr le ll lr) (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Fe ρ + Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B) (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => by
      have harm : caseSumArm e tL tR ρ ≤ Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
        unfold caseSumArm; cases e.eval ρ with | inl a => have := hbL (.cons a ρ); simp; omega | inr b => have := hbR (.cons b ρ); simp; omega
      have := hbE ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeCaseSum] at hblk
  have hH : BlockAt p (o + le) (sumHead dst) := by blk_get hblk
  have hbr : p[o + (le + 7)]? = some (.branch (.lt r3 r2) (o + (le + 7) + (9 + ll + 6) + 2)) := by blk_get hblk [sumHead_length]
  have hpcL : BlockAt p (o + (le + 7) + 1) (payloadCopy dst 1 2) := by blk_get hblk [sumHead_length]
  have hfinL : BlockAt p (o + (le + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst) := by blk_get hblk [sumHead_length, payloadCopy_length]
  have hj : p[o + (le + 7) + 1 + (9 + ll + 6)]? = some (.jump (o + (le + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))) := by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length]
  have hpcR : BlockAt p (o + (le + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2) := by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length]
  have hfinR : BlockAt p (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst) := by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length]
  have hEok := okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)
  have hLp := okL p ((dst + 2) :: offs) (dst + 3) (room - 3) (o + (le + 7) + 1 + 9) (by omega) (by blk_get hblk [sumHead_length, payloadCopy_length])
  have hRp := okR p ((dst + 2) :: offs) (dst + 3) (room - 3) (o + (le + 7) + (9 + ll + 6) + 2 + 9) (by omega) (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])
  refine ⟨CompOKG_caseSum e l r offs dst room o le ll lr tE tL tR (by omega) hEok hH hbr hpcL hLp.1 hfinL hj hpcR hRp.1 hfinR, ?_⟩
  intro ρ hb maxTime c₀ hpc hpre hfits hQ; dsimp only at hpre
  have hfitE : exprFitsW w enc e ρ := by simp only [compFitsW] at hfits; exact hfits.1
  refine branchHeadCanon (tA := 7 + (caseSumArm e tL tR ρ + 2)) e (by omega) (sumHead_length dst) (by omega)
    hEok hH hbr ρ (by omega) c₀ hpc hpre hfitE fun c₁ _ hdE hpreH => ?_
  have hrep : Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (.sum t u) (e.eval ρ) (c₁.data.mem (c₁.data.regs regFp + (dst + 1))) := disc_repr hdE
  have hpfH := pre_fits hpreH
  have hxb : c₁.data.mem (c₁.data.regs regFp + (dst + 1)) + 2 ≤ c₁.data.regs regHp := by
    rcases hev : e.eval ρ with a | b <;> rw [hev] at hrep
    exact (repr_sum_inl hrep).2.2.1; exact (repr_sum_inr hrep).2.2.1
  refine ⟨sumHead_safe dst c₁ (hpfH.1 1 (by omega)).1 (hpfH.1 1 (by omega)).2
    (by have := fits_one hpreH; unfold Fits at this ⊢; omega)
    (by have := hpfH.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega), ?_⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := sumHead_facts dst c₁
  have hpreA := FramePre.mono_head (framePre_congr f2 f3 f1 hpreH) (by omega : caseSumArm e tL tR ρ ≤ _)
  rcases hev : e.eval ρ with a | b
  · rw [hev] at hrep; obtain ⟨-, -, hxh, htag, hrx⟩ := repr_sum_inl hrep
    simp only [show condHolds (execs (sumHead dst) c₁) (.lt r3 r2) = false by simp [condHolds, f5, f4, htag], Bool.false_eq_true, ↓reduceIte]
    exact armBindCanon ρ hb a l (lo := o) (hi := o + (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))) (i := 1)
      ⟨by omega, by omega⟩ (by omega) le_rfl hpcL hLp.1 hLp.2 hfinL _ rfl
      (FramePre.mono_head hpreA (by simp [caseSumArm, hev]; omega))
      (by simp only [goto, f1, f2, f3]; omega) (by simpa [goto, f1, f2, f3] using hrx)
      (by have h1 := exprFitsW_val w enc e ρ hpre.2.2.2.2.2.2 hfitE; rwa [hev] at h1)
      (by simp only [compFitsW, hev] at hfits; exact hfits.2) (by simpa [wireEval, hev] using hQ)
      fun c₃ hpc₃ => runCanonWhere_jump (wireSpec I) P w qBufOK p hj c₃ hpc₃
        (runCanonWhere_out (wireSpec I) P w qBufOK p o _ maxTime _ (by simp only [InR, goto]; omega))
  · rw [hev] at hrep; obtain ⟨-, -, hxh, htag, hrx⟩ := repr_sum_inr hrep
    simp only [show condHolds (execs (sumHead dst) c₁) (.lt r3 r2) = true by simp [condHolds, f5, f4, htag], ↓reduceIte]
    exact armBindCanon ρ hb b r (lo := o) (hi := o + (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))) (i := 1)
      ⟨by omega, by omega⟩ (by omega) le_rfl hpcR hRp.1 hRp.2 hfinR _ rfl
      (FramePre.mono_head hpreA (by simp [caseSumArm, hev]; omega))
      (by simp only [goto, f1, f2, f3]; omega) (by simpa [goto, f1, f2, f3] using hrx)
      (by have h1 := exprFitsW_val w enc e ρ hpre.2.2.2.2.2.2 hfitE; rwa [hev] at h1)
      (by simp only [compFitsW, hev] at hfits; exact hfits.2) (by simpa [wireEval, hev] using hQ)
      fun c₃ hpc₃ => runCanonWhere_out (wireSpec I) P w qBufOK p o _ maxTime c₃ (by simp only [InR]; omega)

/-- **Generic primitive canon combinator (`codePrim`).** -/
theorem genCanon_prim {P Q qBufOK w enc A Γ d u} (e : Expr O Γ d)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u)
    {gE gP : Gen} {lE rE lP rP : ℕ} {FE F : Env Γ → ℕ} {Y : d.denote → ℕ}
    (hE : ExprGenOKF (O := O) (w := w) (enc := enc) gE lE rE FE e)
    (hP : PrimCanonC (O := O) P Q qBufOK w enc A gP lP rP cmP Y)
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm ρ → compFitsW w enc A (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
    (hF : ∀ ρ, FE ρ + Y (e.eval ρ) + 6 ≤ F ρ) :
    GenCanonCF P Q qBufOK w enc A (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) F cm := by
  obtain ⟨hlP, hPΓ⟩ := hP; obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  obtain ⟨hl, time, htb, hok⟩ := genCanon_bind (Comp.ret e) (cmP Γ) (fun ρ => Y (e.eval ρ))
    (genCanon_ret e hE) (Fk := fun ρ : Env (d :: Γ) => match ρ with | .cons x _ => Y x)
    ⟨hlP, tP, fun ρ => by cases ρ with | cons x r => exact hbP x r, okP⟩
    (fun ρ x hx => by obtain rfl := eq_of_mem_gsupp_ret hx; exact le_rfl)
  refine ⟨hl, time, fun ρ => (htb ρ).trans (hF ρ), fun p offs dst room o hr hblk => ?_⟩
  have hp := hok p offs dst room o hr hblk
  exact ⟨CompOKG.congr hp.1 hW hfit, CompCanonG.congr hp.2 hW hfit⟩

/-- **`sample s e` combinator:** discharged from **ANY** `SampOK` (`PrimOKC`). -/
theorem genCanon_sample {P Q qBufOK w enc A B Γ} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ} {gS : I.smp.Samp → Gen} {lS rS : I.smp.Samp → ℕ}
    {XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → ℕ}
    (hS : SampOK (O := O) w RAMMacros.none enc A B gS lS rS XS)
    (hE : GenOK w RAMMacros.none enc B ge le re Xe e) :
    GenCanonC P Q qBufOK w enc A B (codePrim ge le (gS s)) (le + lS s + 6)
      (max 3 (max (re + 1) (rS s + 2))) (fun ρ => Xe ρ + (XS s (e.eval ρ) + 6)) (Comp.sample s e) :=
  genCanon_prim e (fun _ => Comp.sample s (.var .zero)) _ (exprGenOKF_of_genOK hE)
    (let ⟨hlS, hSΓ⟩ := hS s; ⟨hlS, fun Δ => let ⟨tS, hbS, okS⟩ := hSΓ Δ
      ⟨tS, hbS, fun p offs dst room o hr hblk => let hok := okS p offs dst room o hr hblk
        ⟨hok, compCanonG_of_compOKG_noInrQ hok (fun _ => noInrQ_wireCoins I _)⟩⟩⟩)
    (fun _ => by simp [wireEval, Expr.eval, Env.get])
    (fun ρ he ⟨hx, hs⟩ => ⟨hx, fun x hxs => by obtain rfl := eq_of_mem_gsupp_ret hxs; exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩⟩)
    (fun _ => by simp only [Comp.cost, Nat.mul_add]; omega)

/-- **`query g e` combinator** (tag-relativized via single `PrimCanonC` for `g`). -/
theorem genCanon_queryAt {P Q qBufOK w enc A B Γ} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ} {gQ : Gen} {lQ rQ : ℕ} {XQ : (I.dom g).denote → ℕ}
    (hP : PrimCanonC (O := O) P Q qBufOK w enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + XQ x))
    (hE : GenOK w RAMMacros.none enc B ge le re Xe e) :
    GenCanonC P Q qBufOK w enc A B (codePrim ge le gQ) (le + lQ + 6)
      (max 3 (max (re + 1) (rQ + 2))) (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6)) (Comp.query g e) :=
  genCanon_prim e (fun _ => Comp.query g (.var .zero)) _ (exprGenOKF_of_genOK hE) hP
    (fun _ => by simp only [wireEval, Expr.eval]; rfl)
    (fun ρ he ⟨hx, hs⟩ => ⟨hx, fun x hxs => by obtain rfl := eq_of_mem_gsupp_ret hxs; exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩⟩)
    (fun _ => by simp only [Comp.cost, Nat.mul_add]; omega)

/-- Loop-hole canon contract for `asmExtCodeC` (mirrors the 6 loop fields of `ExtOKC`,
instantiated in `Compile/CanonLoops.lean` for `concreteExtCodeC`). -/
structure LoopCanonOK
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    (EC : ExtCodeC O I) : Prop where
  iter_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (ge : Gen) (le re : ℕ) (Xe : Env Γ → ℕ) (gb : Gen)
    (lb rb : ℕ) (Xb : Env (t :: Γ) → ℕ) (Y : Env Γ → ℕ),
    GenOK w RAMMacros.none enc B ge le re Xe e →
    GenCanonC P Q qBufOK w enc A B gb lb rb Xb body →
    (∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
      (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
      Xb (.cons a ρ) ≤ Y ρ) →
    GenCanonC P Q qBufOK w enc A B (EC.iter n ge le gb lb) (EC.iterLen n le lb)
      (EC.iterReq n re rb) (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body)
  findM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : ℕ) (Xl : Env Γ → ℕ) (gp : Gen)
    (lp rp : ℕ) (Xp : Env (t :: Γ) → ℕ),
    GenOK w RAMMacros.none enc B gl ll rl Xl l →
    GenCanonC P Q qBufOK w enc A B gp lp rp Xp p →
    GenCanonC P Q qBufOK w enc A B (EC.findM K gl ll gp lp) (EC.findMLen K ll lp)
      (EC.findMReq K rl rp) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ)))
      (Comp.findM K l p)
  anyM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : ℕ) (Xl : Env Γ → ℕ) (gp : Gen)
    (lp rp : ℕ) (Xp : Env (t :: Γ) → ℕ),
    GenOK w RAMMacros.none enc B gl ll rl Xl l →
    GenCanonC P Q qBufOK w enc A B gp lp rp Xp p →
    GenCanonC P Q qBufOK w enc A B (EC.anyM K gl ll gp lp) (EC.anyMLen K ll lp)
      (EC.anyMReq K rl rp) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ)))
      (Comp.anyM K l p)
  mapM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (gl : Gen) (ll rl : ℕ) (Xl : Env Γ → ℕ) (gf : Gen)
    (lf rf : ℕ) (Xf : Env (t :: Γ) → ℕ),
    GenOK w RAMMacros.none enc B gl ll rl Xl l →
    GenCanonC P Q qBufOK w enc A B gf lf rf Xf f →
    GenCanonC P Q qBufOK w enc A B (EC.mapM K gl ll gf lf) (EC.mapMLen K ll lf)
      (EC.mapMReq K rl rf) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ)))
      (Comp.mapM K l f)
  consumeFirstM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (gl : Gen) (ll rl : ℕ)
    (Xl : Env Γ → ℕ) (gp : Gen) (lp rp : ℕ) (Xp : Env (t :: Γ) → ℕ) (gm : Gen)
    (lm rm : ℕ) (Xm : Env (t :: Γ) → ℕ),
    GenOK w RAMMacros.none enc B gl ll rl Xl l →
    GenCanonC P Q qBufOK w enc A B gp lp rp Xp p →
    GenOK w RAMMacros.none enc B gm lm rm Xm mk →
    GenCanonC P Q qBufOK w enc A B (EC.consumeFirstM K gl ll gp lp gm lm)
      (EC.consumeFirstMLen K ll lp lm) (EC.consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk)
  foldM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (gl : Gen) (ll rl : ℕ) (Xl : Env Γ → ℕ)
    (gz : Gen) (lz rz : ℕ) (Xz : Env Γ → ℕ) (gf : Gen) (lf rf : ℕ)
    (Xf : Env (t :: u :: Γ) → ℕ) (Y : Env Γ → ℕ),
    GenOK w RAMMacros.none enc B gl ll rl Xl l →
    GenOK w RAMMacros.none enc B gz lz rz Xz z →
    GenCanonC P Q qBufOK w enc A B gf lf rf Xf f →
    (∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (_root_.ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take k)), Xf (.cons x (.cons acc ρ)) ≤ Y ρ) →
    GenCanonC P Q qBufOK w enc A B (EC.foldM K gl ll gz lz gf lf) (EC.foldMLen K ll lz lf)
      (EC.foldMReq K rl rz rf) (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f)

/-- **Op- and tag-relativized static `compileComp` canon (`GenCanonC`) for `asmExtCodeC`.** -/
theorem asmCompileComp_canonOn_on
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hE : ExtOKOn Uo w RAMMacros.none enc B E)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B Uq qc)
    (hLoop : LoopCanonOK (O := O) P Q qBufOK w enc A B (asmExtCodeC sc qc mc))
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenCanonC P Q qBufOK w enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okOn (M := RAMMacros.none) (enc := enc) E hE hB hw e he
  revert hO hU
  induction hX with
  | ret e X h => intro hO _; exact (genCanon_ret e (exprGenOKF_of_genOK (hExpr e hO))).mono fun ρ => by have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    exact (genCanon_bind c k (fun ρ => B * k.cost + (X ρ - Xc ρ)) (ihc hO.1 hU.1) (ihk hO.2 hU.2)
      fun ρ x hx => by have := (h ρ).2 x hx; omega).mono fun ρ => by have := (h ρ).1; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    exact (genCanon_ite b c d (exprGenOKF_of_genOK (hExpr b hO.1)) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left c.cost d.cost); have := Nat.mul_le_mul_left B (le_max_right c.cost d.cost); have h3 := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; cases hbv : b.eval ρ <;> simp only [hbv, Bool.false_eq_true, ↓reduceIte] at h3 ⊢ <;> omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    exact (genCanon_caseOpt e n s (exprGenOKF_of_genOK (hExpr e hO.1)) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left n.cost s.cost); have := Nat.mul_le_mul_left B (le_max_right n.cost s.cost); have h3 := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; cases he : e.eval ρ <;> simp only [he, Option.elim] at h3 ⊢ <;> omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    exact (genCanon_caseSum e l r (exprGenOKF_of_genOK (hExpr e hO.1)) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left l.cost r.cost); have := Nat.mul_le_mul_left B (le_max_right l.cost r.cost); have h3 := h ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; cases he : e.eval ρ <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h3 ⊢ <;> omega
  | sample s e X h => intro hO _; exact (genCanon_sample s e hsc (hExpr e hO)).mono_X h
  | query g e X h => intro hO hU; exact (genCanon_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb => intro hO hU; exact (hLoop.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO.1) (ihb hO.2 hU) hY).mono_X h
  | findM K l p Xp X _ h ihp => intro hO hU; exact (hLoop.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | anyM K l p Xp X _ h ihp => intro hO hU; exact (hLoop.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hU)).mono_X h
  | mapM K l f Xf X _ h ihf => intro hO hU; exact (hLoop.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp => intro hO hU; exact (hLoop.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hU) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf => intro hO hU; exact (hLoop.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU) hY).mono_X h

/-- **Input-specialized (`costAtS`) canon (`GenCanonCF`) for `asmExtCodeC`.** Mirrors
`Inst1.asmCompileComp_okAtOn_on`. -/
theorem asmCompileComp_canonAtOn_on
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {B w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hE : ExtOKOn Uo w RAMMacros.none enc B E)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B Uq qc)
    (hLoop : LoopCanonOK (O := O) P Q qBufOK w enc A B (asmExtCodeC sc qc mc))
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenCanonCF P Q qBufOK w enc A (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okOn (M := RAMMacros.none) (enc := enc) E hE hB hw e he
  have hStatic := fun {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E (asmExtCodeC sc qc mc) cm' X') (ho : CompOps Uo cm')
      (hu : QueriesIn Uq cm') =>
    asmCompileComp_canonOn_on E sc qc mc hE hsc hqc hLoop hB hw hx ho hu
  revert hO hU
  induction hX with
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    exact (genCanon_bind c k (fun ρ => B * (match c.pureEval? ρ with | some x => costAtS k (.cons x ρ) | none => k.cost) + (X ρ - Xc ρ))
      (ihc hO.1 hU.1) (ihk hO.2 hU.2) fun ρ x hx => by
        have := (h ρ).2 x hx
        rcases hp : c.pureEval? ρ with _ | x0
        · have := Nat.mul_le_mul_left B (costAtS_le_cost k (.cons x ρ)); dsimp only; omega
        · obtain rfl := eq_of_mem_gsupp_of_pureEval? A hp hx; dsimp only; omega).mono fun ρ => by
          have := (h ρ).1; rcases hp : c.pureEval? ρ with _ | x0 <;> simp only [costAtS, hp, Nat.mul_add, Nat.mul_one] <;> omega
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    exact (genCanon_ite b c d (exprGenOKF_of_genOK (hExpr b hO.1)) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => by
      have h1 := h ρ; dsimp only [costAtS]; split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    exact (genCanon_caseOpt e n s (exprGenOKF_of_genOK (hExpr e hO.1)) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => by
      have h1 := h ρ; dsimp only [costAtS]; rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    exact (genCanon_caseSum e l r (exprGenOKF_of_genOK (hExpr e hO.1)) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2) (B := B) (by omega)).mono fun ρ => by
      have h1 := h ρ; dsimp only [costAtS]; rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | ret e X h => exact fun hO hU => hStatic (CompXB.ret e X h) hO hU
  | sample s e X h => exact fun hO hU => hStatic (CompXB.sample s e X h) hO hU
  | query g e X h => exact fun hO hU => hStatic (CompXB.query g e X h) hO hU
  | iter n e body Xb Y X hb hY h _ => exact fun hO hU => hStatic (CompXB.iter n e body Xb Y X hb hY h) hO hU
  | findM K l p Xp X hp h _ => exact fun hO hU => hStatic (CompXB.findM K l p Xp X hp h) hO hU
  | anyM K l p Xp X hp h _ => exact fun hO hU => hStatic (CompXB.anyM K l p Xp X hp h) hO hU
  | mapM K l f Xf X hf h _ => exact fun hO hU => hStatic (CompXB.mapM K l f Xf X hf h) hO hU
  | consumeFirstM K l p mk Xp X hp h _ => exact fun hO hU => hStatic (CompXB.consumeFirstM K l p mk Xp X hp h) hO hU
  | foldM K l z f Xf Y X hf hY h _ => exact fun hO hU => hStatic (CompXB.foldM K l z f Xf Y X hf hY h) hO hU

end Combinators

/-! ## §4. Phase-level entrypoints (`DesSerOK` / `DesSerOKG`, arbitrary `fuel`) -/

section PhaseWrappers

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Generic three-region `RAMPhaseCanonQueriesWhere` (arbitrary `fuel`):**
deterministic `pre` `[0, lP)` ++ body `[lP, lP + lB)` ++ deterministic `suf` `[lP + lB, lP + lB + lS)`
++ `[.halt ptr len]`. Both `pre` and `suf` are discharged directly from their deterministic
`BlockSpec` equations (`runIn = pure (some (g c))`) via `runCanonWhere_det_seq`. -/
theorem ramPhaseCanonQueriesWhere_of_phase3 {r : ℕ} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r) (fuel : ℕ)
    (ansB : spec.Domain → ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    {c0 : RAMCfg r} (hload : ramLoad w snap bs = some c0)
    {lP lB lS tP tB tS : ℕ} {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop}
    {gP gS : RAMCfg r → RAMCfg r} {PreS : RAMCfg r → Prop} {α : Type}
    {F : OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    (hlen : lP + lB + lS < p.length)
    (hP : BlockSpec (spec := spec) w RAMMacros.none p 0 lP (fun c => c = c0) PostP tP
      (fun c => pure (some (gP c))))
    (hB : BlockSpec (spec := spec) w RAMMacros.none p lP lB (fun c => c = gP c0) PostB tB
      (fun _ => Option.map Prod.snd <$> F))
    (hCanB : RunCanonWhere spec (ShortAnsAt spec ansB) w qBufOK p lP (lP + lB) fuel (gP c0))
    (hPreS : ∀ c₂, some c₂ ∈ supportWhere (ShortAnsAt spec ansB) (Option.map Prod.snd <$> F) →
      PreS c₂)
    (hS : BlockSpec (spec := spec) w RAMMacros.none p (lP + lB) lS PreS PostS tS
      (fun c => pure (some (gS c))))
    {ptr len : Fin r} (hhalt : p[lP + lB + lS]? = some (.halt ptr len)) :
    RAMPhaseCanonQueriesWhere spec w qBufOK p fuel ansB snap bs := by
  intro c hc
  rw [hload] at hc; cases hc
  have hc0pc : c0.pc = 0 := ramLoad_pc hload
  refine ramCanonQueriesWhere_of_runCanonWhere spec w qBufOK p fuel ansB fuel c0 ?_
  refine runCanonWhere_det_seq spec (ShortAnsAt spec ansB) w qBufOK p
    ⟨le_rfl, by omega⟩ fuel hP c0 hc0pc rfl fun hpcP _ => ?_
  have hgPpc : (gP c0).pc = lP := by omega
  refine runCanonWhere_sub_spec spec (ShortAnsAt spec ansB) w qBufOK p
    ⟨by omega, by omega⟩ fuel hB (gP c0) hgPpc rfl hCanB fun c₂ hpc₂ hc₂F _ => ?_
  refine runCanonWhere_det_seq spec (ShortAnsAt spec ansB) w qBufOK p
    ⟨by omega, by omega⟩ fuel hS c₂ hpc₂ (hPreS c₂ hc₂F) fun hpcS _ => ?_
  exact runCanonWhere_halt spec (ShortAnsAt spec ansB) w qBufOK p (gS c₂)
    (by simpa [hpcS] using hhalt)

/-- **`RAMPhaseCanonQueriesWhere` from `DesSerOKG` + `CompOKG` + `CompCanonG` (on `wireSpec I`,
arbitrary `fuel` and `qBufOK`).** -/
theorem ramPhaseCanonQueriesWhere_of_desSerOKG
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (ansB : (wireSpec I).Domain → ℕ)
    (pc : PhaseCode) (p : RAMProgram numRegs) (lB tB fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (time : Env Γ → ℕ) (htime : time ρ ≤ tB)
    (hComp : CompOKG w RAMMacros.none enc Ans p pc.pre.length lB cm pc.offs pc.dst pc.room time)
    (hCan : CompCanonG (ShortAnsAt (wireSpec I) ansB) Q qBufOK w enc Ans p pc.pre.length lB cm
      pc.offs pc.dst pc.room time)
    (hfits : compFitsW w enc Ans cm ρ)
    (hQ : WireQDom I Ans Q (wireEval cm ρ))
    (hDS : DesSerOKG I w RAMMacros.none enc Ans pc p lB tB snap bs cm ρ m Rel)
    (hhalt : p[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len)) :
    RAMPhaseCanonQueriesWhere (wireSpec I) w qBufOK p fuel ansB snap bs := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, _, _, hP, hpre, hS, hsuf⟩ := hDS
  have hlen : pc.pre.length + lB + pc.suf.length < p.length := by
    by_contra h
    have hge : p.length ≤ pc.pre.length + lB + pc.suf.length := by omega
    rw [List.getElem?_eq_none hge] at hhalt
    cases hhalt
  have hpreT : FramePre w enc ρ pc.offs hb pc.dst pc.room (time ρ) (gP c0) :=
    FramePre.mono_head hpre htime
  have hc0pc : c0.pc = 0 := ramLoad_pc hload
  have hgPpc : (gP c0).pc = pc.pre.length := by
    have hp := (hP.post c0 ⟨hc0pc, rfl⟩ (gP c0) (by simp)).1.1
    simpa using hp
  obtain ⟨F, -, hJ⟩ := hComp ρ hb
  have hB : BlockSpec (spec := wireSpec I) w RAMMacros.none p pc.pre.length lB
      (fun c => c = gP c0) (fun _ _ => True) (time ρ)
      (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    { run := fun c hc T hT => by
        rcases hc with ⟨hpc, rfl⟩
        exact hJ.run (gP c0) hpc ⟨hpreT, hfits⟩ T hT
      post := fun c hc c' hc' => by
        rcases hc with ⟨hpc, rfl⟩
        rw [support_map] at hc'
        obtain ⟨ov, hov, heo⟩ := hc'
        cases ov with
        | none => cases heo
        | some vc =>
          simp only [Option.map_some, Option.some.injEq] at heo
          subst heo
          obtain ⟨hpc', ht', _⟩ := hJ.post (gP c0) hpc ⟨hpreT, hfits⟩ vc.1 vc.2 hov
          exact ⟨⟨hpc', trivial⟩, ht'⟩ }
  refine ramPhaseCanonQueriesWhere_of_phase3 w qBufOK p fuel ansB snap bs hload hlen hP hB
    (hCan ρ hb fuel (gP c0) hgPpc hpreT hfits hQ) ?_ hS hhalt
  intro c₂ hc₂
  obtain ⟨v, hv⟩ := exists_mem_support_of_jSpec_map hc₂
  obtain ⟨hpc₂, -, hd, hvg⟩ := hJ.post (gP c0) hgPpc ⟨hpreT, hfits⟩ v c₂ hv
  exact (hsuf (time ρ) htime v c₂ hpc₂ hd hvg).1

/-- **`WireIso`-transported `RAMPhaseCanonQueriesWhere` from `DesSerOKG` + `GenCanonCF`.** -/
theorem ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    {g : Gen} {lB req : ℕ} {F : Env Γ → ℕ}
    (hGen : GenCanonCF (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) Q qBufOK w enc Ans g lB req F cm)
    (hroom : req ≤ pc.room) (tB fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : F ρ ≤ tB) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW w enc Ans cm ρ)
    (hQ : WireQDom I Ans Q (wireEval cm ρ))
    (hDS : DesSerOKG I w RAMMacros.none enc Ans pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel) :
    RAMPhaseCanonQueriesWhere W w qBufOK
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel ansW snap bs := by
  obtain ⟨hl, time, htb, hok⟩ := hGen
  let body := g pc.offs pc.dst pc.pre.length
  let p := phaseProg pc body
  have hbl : body.length = lB := hl pc.offs pc.dst pc.pre.length
  have hblk : BlockAt p pc.pre.length body := by
    intro i hi
    have : p = (pc.pre ++ body) ++ (pc.suf ++ [.halt pc.ptr pc.len]) := rfl
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  have hhalt : p[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega)]
    rw [show pc.pre.length + lB + pc.suf.length - pc.pre.length = lB + pc.suf.length by omega]
    rw [List.getElem?_append_right (by rw [hbl]; omega)]
    rw [show lB + pc.suf.length - body.length = pc.suf.length by rw [hbl]; omega]
    rw [List.getElem?_append_right le_rfl]
    simp
  have hp := hok p pc.offs pc.dst pc.room pc.pre.length hroom hblk
  exact ramPhaseCanonQueriesWhere_wireIso e
    (ramPhaseCanonQueriesWhere_of_desSerOKG w enc Ans Q qBufOK (ansW ∘ e.toQ) pc p lB tB fuel
      snap bs cm ρ m Rel time ((htb ρ).trans hFB) hp.1 hp.2 hfits hQ hDS hhalt)

/-- **`WireIso`-transported `RAMPhaseCanonQueriesWhere` from `DesSerOK` + `GenCanonCF`.** -/
theorem ramPhaseCanonQueriesWhere_of_desSerOK_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop)
    (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    {g : Gen} {lB req : ℕ} {F : Env Γ → ℕ}
    (hGen : GenCanonCF (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) Q qBufOK w enc Ans g lB req F cm)
    (hroom : req ≤ pc.room) (tB fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : F ρ ≤ tB) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW w enc Ans cm ρ)
    (hQ : WireQDom I Ans Q (wireEval cm ρ))
    (hDS : DesSerOK I w RAMMacros.none enc pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs t ρ m Rel) :
    RAMPhaseCanonQueriesWhere W w qBufOK
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel ansW snap bs :=
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w enc Ans Q qBufOK pc cm hGen hroom tB fuel
    snap bs ρ hFB m Rel hfits hQ (CompileSim.desSerOKG_of_desSerOK hDS)

end PhaseWrappers

end Computational.Proofs.WordRAM.Compile.CanonQueries
