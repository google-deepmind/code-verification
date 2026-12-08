/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AutoOKRel` in exported master theorems)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (`PipeBundle` in exported master theorems)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe
-- proof-setup: allow-public-import (`phase_haltsStepAt_of_wireIso` in exported master theorems)
public import Computational.Proofs.WordRAM.Compile.Auto.PostTouched
-- proof-setup: allow-public-import (`compilePhase_ramProgramBits_le`, `compileRed_descBits_and_instrBits_le`)
public import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
-- proof-setup: allow-public-import (`GenCanonCF`, `ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso`)
public import Computational.Proofs.WordRAM.Compile.CanonQueries
-- proof-setup: allow-public-import (`compileRed`, `compilePhase`, `RedCode`, `PhaseCode`)
public import Computational.Proofs.WordRAM.Compile.CompileRed
-- proof-setup: allow-public-import (`compileRed2`, `RedCode2`)
public import Computational.Proofs.WordRAM.Compile.CompileRed2
-- proof-setup: allow-public-import (`DesSerOKG`, `PhaseOKG`, `compileRedB`, `AllGameQueries`)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (`compileRed2B`, `RedHoles2NYB`, `ReachOK2QY`)
public import Computational.Proofs.WordRAM.Compile.CompileSim2
-- proof-setup: allow-public-import (`phaseDescCap`, `compileRed2_descBits_le_phases_op`)
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
-- proof-setup: allow-public-import (`TotalGenOKCF`, `desSerOKG_totalGenOKCF_halts_wireIso`)
public import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase
-- proof-setup: allow-public-import (`ShortAnsNonemptyAt`)
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc
-- proof-setup: allow-public-import (`WireIso`, `evalRAMPhase_transport`)
public import Computational.Proofs.WordRAM.Session.WireTransport
-- proof-setup: allow-public-import (`wireEval1`, `wireEval2` in `RAMRed2Bundle`)
public import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal

/-!
# Master Soundness & Phase/Transducer Certificate Engine (`Compile/AutoAbsIntV2/MasterCert`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL `(S, O, I)` and
Word-RAM target spec `W`.

Unites `AutoOKRel` (`RelAbsDomain`), `PipeBundle` (`LoweringPipe`), `AstMetric`/`StaticCaps`,
`TotalPhase`, `CanonQueries`, `PostTouched`, `CompileSim`, and `CompileSim2` into one-shot master
theorems directly exporting all five downstream deliverables:
`(RAMPhaseHaltsStepAt, RAMPhaseCanonQueriesWhere, ramProgramBits_le / descBits_le, eqOnAnsAt,
IsQueryBoundP)`.

1. **§1. Wire-Level `IsQueryBoundP` Bridge**: `wireEval_isQueryBoundP`,
   `wireEval_isQueryBoundP_right`, `wireIso_isQueryBoundP`, and `pipe_wireEval_isQueryBoundP`.
2. **§2. `ShortAnsAt` Answer Guard & `eqOnAnsAt` Phase/WireIso Bridges**:
   `answersIn_restrictAnsAt`, `eqOnAnsAt_wireIso`, `evalRAMPhase_eqOnAnsAt_of_phaseOKG`,
   `evalRAMPhase_eqOnAnsAt_wireIso`, and `evalOracleRAM_eqOnAnsAt_wireIso`.
3. **§3. Single-Phase Master Bundle**: `RAMPhaseBundle`, `ramPhaseBundle_of_autoCert`, and
   `ramPhaseBundle_of_pipeCert` (source-level `AutoOKRel` + `PipeBundle` → full target phase bundle).
4. **§4. 1-Stage Transducer Master Bundle**: `RAMRed1Bundle` and `ramRed1Bundle_of_autoCert`
   (3-phase `AutoOKRel` → `compileRedB` / `compileRed` `descBits`, `instrBits`, `eqOnAnsAt`,
   `Reach`, and `IsQueryBoundP`).
5. **§5. 2-Stage Transducer Master Bundle**: `RAMRed2Bundle` and `ramRed2Bundle_of_autoCert`
   (6-phase `AutoOKRel` → `compileRed2B` / `compileRed2` `descBits`, Stage-1 `Coup` on
   `restrictAnsAt`, Stage-2 `eqOnAnsAt`, `ReachOK2QY`, and `IsQueryBoundP`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.MasterCert

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMCfg RAMMacros RAMProgram RAMSnapshot
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMTransducerMid ShortAnsAt TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec eqOnAnsAt evalOracleRAM evalRAMPhase ramInstrBits
  ramProgramBits ramRunPhase restrictAnsAt specAnsAt)
open _root_.ReductionDsl (Comp CostedReduction Env GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty anyML_queryBound bits consumeFirstML_queryBound findML_queryBound
  foldML_queryBound iterM_queryBound mapML_queryBound take_mul_le)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs)
open Computational.Proofs.WordRAM.Compile.Auto.PostTouched (phase_haltsStepAt_of_wireIso)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (compilePhase_ramProgramBits_le
  compileRed_descBits_and_instrBits_le)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe (PipeBundle)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoOKRel)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonCF WireQDom
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL ExtW)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp compOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (compileRed2_descBits_le_phases_op
  phaseDescCap)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  compileRed phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInOpt DesSerOKG
  PhaseOKG answersInOpt_liftImpl compileRedB kernel_eq_phasesR_qIn phaseOKG_coup
  phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (MidRelQ ReachOK2QY RedGenOK RedHoles2NYB
  Stage1RelQ compileRed2B compileRed2B_eval1Kernel_coup_optNQ compileRed2B_eval2_eq_atQY)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW compSize gsupp numRegs
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  simulateQ_liftImpl wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalGenOKCF
  desSerOKG_totalGenOKCF_halts_wireIso)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport
  ramRunPhase_transport)

/-! ## §1. Wire-Level `IsQueryBoundP` Bridge -/

section WireQueryBounds

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Coin-only sampling through `wireCoins I` makes zero `P`-queries whenever `P` ignores coins. -/
theorem wireCoins_isQueryBoundP (P : (unifSpec + wireSpec I).Domain → Prop) [DecidablePred P]
    (hU : ∀ u, ¬ P (.inl u)) {α : Type} (p : ProbComp α) :
    (simulateQ (wireCoins I) p).IsQueryBoundP P 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, wireCoins]
      have h0 : (query (spec := unifSpec + wireSpec I) (.inl u) :
          OracleComp (unifSpec + wireSpec I) _).IsQueryBoundP P 0 := by
        change (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inl u)) :
          OracleComp (unifSpec + wireSpec I) _).IsQueryBoundP P 0
        rw [isQueryBoundP_query_iff]
        intro h; exact absurd h (hU u)
      exact (isQueryBoundP_bind h0 (fun v _ => ih v)).mono (by omega)

/-- Evaluating `wireEval c ρ` makes at most `c.queries wt (fun _ => 0)` `P`-queries whenever `P`
ignores coin queries and `wt g ≥ 1` on every `P`-counted tag. -/
theorem wireEval_isQueryBoundP (P : (unifSpec + wireSpec I).Domain → Prop) [DecidablePred P]
    (wt : I.Tag → ℕ) (hU : ∀ u, ¬ P (.inl u))
    (hwt : ∀ (g : I.Tag) (x : (I.dom g).denote), P (.inr ⟨g, x⟩) → 1 ≤ wt g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      (wireEval c ρ).IsQueryBoundP P (c.queries wt (fun _ => 0))
  | _, _, .ret _, _ => by simp [wireEval, Comp.queries]
  | _, _, .sample _ _, _ => by
      dsimp only [wireEval, Comp.queries]
      exact (wireCoins_isQueryBoundP P hU _).mono (Nat.zero_le _)
  | _, _, .query g e, ρ => by
      dsimp only [wireEval, Comp.queries]
      change (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩)) :
        OracleComp (unifSpec + wireSpec I) _).IsQueryBoundP P (wt g)
      rw [isQueryBoundP_query_iff]
      intro h; have := hwt g (e.eval ρ) h; omega
  | _, _, .bind c k, ρ =>
      isQueryBoundP_bind (wireEval_isQueryBoundP P wt hU hwt c ρ)
        (fun x _ => wireEval_isQueryBoundP P wt hU hwt k (.cons x ρ))
  | _, _, .ite b c d, ρ => by
      dsimp only [wireEval, Comp.queries]
      split
      · exact (wireEval_isQueryBoundP P wt hU hwt c ρ).mono (le_max_left _ _)
      · exact (wireEval_isQueryBoundP P wt hU hwt d ρ).mono (le_max_right _ _)
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [wireEval, Comp.queries]
      cases e.eval ρ with
      | none => exact (wireEval_isQueryBoundP P wt hU hwt n ρ).mono (le_max_left _ _)
      | some x => exact (wireEval_isQueryBoundP P wt hU hwt s (.cons x ρ)).mono (le_max_right _ _)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [wireEval, Comp.queries]
      cases e.eval ρ with
      | inl x => exact (wireEval_isQueryBoundP P wt hU hwt l (.cons x ρ)).mono (le_max_left _ _)
      | inr x => exact (wireEval_isQueryBoundP P wt hU hwt r (.cons x ρ)).mono (le_max_right _ _)
  | _, _, .iter n e body, ρ => by
      dsimp only [wireEval, Comp.queries]
      exact iterM_queryBound _ _ (fun a => wireEval_isQueryBoundP P wt hU hwt body (.cons a ρ))
        n (e.eval ρ)
  | _, _, .findM K l p, ρ => by
      dsimp only [wireEval, Comp.queries]
      exact (findML_queryBound _ (fun x => wireEval_isQueryBoundP P wt hU hwt p (.cons x ρ))
        _).mono (take_mul_le _ _ _)
  | _, _, .anyM K l p, ρ => by
      dsimp only [wireEval, Comp.queries]
      exact (anyML_queryBound _ (fun x => wireEval_isQueryBoundP P wt hU hwt p (.cons x ρ))
        _).mono (take_mul_le _ _ _)
  | _, _, .mapM K l f, ρ => by
      dsimp only [wireEval, Comp.queries]
      exact (mapML_queryBound _ (fun x => wireEval_isQueryBoundP P wt hU hwt f (.cons x ρ))
        _).mono (take_mul_le _ _ _)
  | _, _, .consumeFirstM K l p mk, ρ => by
      dsimp only [wireEval, Comp.queries]
      exact (consumeFirstML_queryBound _ _
        (fun x => wireEval_isQueryBoundP P wt hU hwt p (.cons x ρ)) _).mono (take_mul_le _ _ _)
  | _, _, .foldM K l z f, ρ => by
      dsimp only [wireEval, Comp.queries]
      exact (foldML_queryBound _
        (fun x b => wireEval_isQueryBoundP P wt hU hwt f (.cons x (.cons b ρ)))
        _ _).mono (take_mul_le _ _ _)

/-- Total non-coin wire-query bound directly from `c.queries (fun _ => 1) (fun _ => 0)`. -/
theorem wireEval_isQueryBoundP_right {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    (wireEval c ρ).IsQueryBoundP (fun q => q.isRight = true) (c.queries (fun _ => 1) (fun _ => 0)) :=
  wireEval_isQueryBoundP (fun q => q.isRight = true) (fun _ => 1)
    (fun _ h => by cases h) (fun _ _ _ => le_rfl) c ρ

/-- Transport a non-coin `IsQueryBoundP` bound across any `WireIso`. -/
theorem wireIso_isQueryBoundP {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) {α : Type} (oa : OracleComp (unifSpec + S₀) α) {k : ℕ}
    (h : oa.IsQueryBoundP (fun q => q.isRight = true) k) :
    (simulateQ e.impl oa).IsQueryBoundP (fun q => q.isRight = true) k := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      rcases q with u | q'
      · simp only [WireIso.impl_inl]
        have h0 : (query (spec := unifSpec + W) (.inl u) :
            OracleComp (unifSpec + W) _).IsQueryBoundP (fun t => t.isRight = true) 0 := by
          change (liftM (OracleSpec.query (spec := unifSpec + W) (.inl u)) :
            OracleComp (unifSpec + W) _).IsQueryBoundP (fun t => t.isRight = true) 0
          rw [isQueryBoundP_query_iff]; intro hc; cases hc
        have hk : ∀ v, (mx v).IsQueryBoundP (fun t => t.isRight = true) k := by
          intro v; simpa using h.2 v
        exact (isQueryBoundP_bind h0 (fun v _ => ih v (hk v))).mono (by omega)
      · simp only [WireIso.impl_inr]
        have h1 : (e.ansBack q' <$> (query (spec := unifSpec + W) (.inr (e.toQ q')) :
            OracleComp (unifSpec + W) _)).IsQueryBoundP (fun t => t.isRight = true) 1 := by
          change (e.ansBack q' <$> (liftM (OracleSpec.query (spec := unifSpec + W) (.inr (e.toQ q'))) :
            OracleComp (unifSpec + W) _)).IsQueryBoundP (fun t => t.isRight = true) 1
          simp [isQueryBoundP_map_iff, isQueryBoundP_query_iff]
        have hpos : 0 < k := by simpa using h.1
        have hk : ∀ v, (mx v).IsQueryBoundP (fun t => t.isRight = true) (k - 1) := by
          intro v; simpa using h.2 v
        exact (isQueryBoundP_bind h1 (fun v _ => ih v (hk v))).mono (by omega)

/-- Transport a source `Comp.queries` bound through any `PipeBundle` and `WireIso` directly to
`IsQueryBoundP` on `simulateQ e.impl (wireEval (P.liftComp c hp) ρ')`. -/
theorem pipe_wireEval_isQueryBoundP {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι₁ ι₂ ιW : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {W : OracleSpec ιW}
    {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₂}
    [BitCodec (Σ g : I₂.Tag, (I₂.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I₂.Tag, (I₂.dom g).denote), (wireSpec I₂).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂) (e : WireIso (wireSpec I₂) W)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c)
    (ρ' : Env (P.mapCtx Γ)) {qMax : ℕ}
    (hq : c.queries (P.pullQWt (fun _ => 1) (fun _ => 0))
      (P.pullSWt (fun _ => 1) (fun _ => 0)) ≤ qMax) :
    (simulateQ e.impl (wireEval (P.liftComp c hp) ρ')).IsQueryBoundP
      (fun q => q.isRight = true) qMax :=
  (wireIso_isQueryBoundP e _ (wireEval_isQueryBoundP_right (P.liftComp c hp) ρ')).mono
    ((P.queries_transport (fun _ => 1) (fun _ => 0) c hp).trans hq)

end WireQueryBounds

/-! ## §2. `ShortAnsAt` Answer Guard & `eqOnAnsAt` Phase / `WireIso` Bridges -/

section EqOnAnsBridges

/-- If `ShortAnsAt` implies `Ans`, then `restrictAnsAt ansB` answers strictly inside `Ans`. -/
theorem answersIn_restrictAnsAt {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (ansB : (wireSpec I).Domain → ℕ) (Ans : AnsPred I)
    (hSA : ∀ (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote),
      ShortAnsAt (wireSpec I) ansB ⟨g, x⟩ y → Ans g x y) :
    AnswersIn (restrictAnsAt (spec := wireSpec I) ansB) Ans := by
  intro g x y hy
  simp only [restrictAnsAt, support_map, Set.mem_image] at hy
  obtain ⟨⟨y', hy'⟩, _, rfl⟩ := hy
  exact hSA g x y' hy'

/-- Answer-restricted query renaming lifting `WireIso S₀ W` into `specAnsAt`. -/
@[expose] def wireIsoAnsImpl {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) (ansW : W.Domain → ℕ) :
    QueryImpl (unifSpec + specAnsAt S₀ (ansW ∘ e.toQ)) (OracleComp (unifSpec + specAnsAt W ansW))
  | .inl u =>
      (query (spec := unifSpec + specAnsAt W ansW) (.inl u) :
        OracleComp (unifSpec + specAnsAt W ansW) (unifSpec.Range u))
  | .inr q =>
      (fun (a : { y : W.Range (e.toQ q) // ShortAnsAt W ansW (e.toQ q) y }) =>
        (⟨e.ansBack q a.1, by
          have h := a.2
          unfold ShortAnsAt at h ⊢
          rwa [e.encQA_eq q a.1, e.encQ_eq q] at h⟩ :
          { y : S₀.Range q // ShortAnsAt S₀ (ansW ∘ e.toQ) q y })) <$>
      (query (spec := unifSpec + specAnsAt W ansW) (.inr (e.toQ q)) :
        OracleComp (unifSpec + specAnsAt W ansW)
          { y : W.Range (e.toQ q) // ShortAnsAt W ansW (e.toQ q) y })

/-- Factorization `restrictAnsAt ansW ∘ₛ e.impl = wireIsoAnsImpl e ansW ∘ₛ restrictAnsAt (ansW ∘ e.toQ)`. -/
theorem restrictAnsAt_comp_wireIso {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) (ansW : W.Domain → ℕ) :
    restrictAnsAt (spec := W) ansW ∘ₛ e.impl =
      wireIsoAnsImpl e ansW ∘ₛ restrictAnsAt (spec := S₀) (ansW ∘ e.toQ) := by
  funext t
  rcases t with u | q
  · simp [QueryImpl.apply_compose, WireIso.impl, restrictAnsAt, wireIsoAnsImpl]
  · simp only [QueryImpl.apply_compose, WireIso.impl, restrictAnsAt, simulateQ_map]
    rfl

/-- Transport `eqOnAnsAt` across any `WireIso`. -/
theorem eqOnAnsAt_wireIso {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) (ansW : W.Domain → ℕ) {α : Type}
    {oa₁ oa₂ : OracleComp (unifSpec + S₀) α}
    (h : eqOnAnsAt (spec := S₀) (ansW ∘ e.toQ) oa₁ oa₂) :
    eqOnAnsAt (spec := W) ansW (simulateQ e.impl oa₁) (simulateQ e.impl oa₂) := by
  unfold eqOnAnsAt at h ⊢
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    restrictAnsAt_comp_wireIso e ansW,
    QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, h]

/-- Extract `eqOnAnsAt` directly from `PhaseOKG` whenever `ShortAnsAt ⇒ Ans` and `Rel` determines
the decoded output `dec out = y`. -/
theorem evalRAMPhase_eqOnAnsAt_of_phaseOKG {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} (dOut : β) (m : t.denote → β) (dec : List Bool → β)
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hPO : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hDec : ∀ out snap' y, Rel (out, snap') y → dec out = y)
    (ansB : (wireSpec I).Domain → ℕ)
    (hSA : ∀ (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote),
      ShortAnsAt (wireSpec I) ansB ⟨g, x⟩ y → Ans g x y) :
    eqOnAnsAt (spec := wireSpec I) ansB
      ((dec ∘ Prod.fst) <$> evalRAMPhase (spec := wireSpec I) w M p fuel snap bs)
      (m <$> wireEval cm ρ) := by
  have hC := phaseOKG_coup w M enc Ans p fuel snap bs cm ρ m Rel hPO
    (restrictAnsAt (spec := wireSpec I) ansB) (answersIn_restrictAnsAt I ansB Ans hSA)
  have hMap : Coup (· = ·)
      ((dec ∘ Prod.fst) <$> simulateQ (liftImpl (restrictAnsAt (spec := wireSpec I) ansB))
        (evalRAMPhase (spec := wireSpec I) w M p fuel snap bs))
      (id <$> simulateQ (liftImpl (restrictAnsAt (spec := wireSpec I) ansB)) (m <$> wireEval cm ρ)) :=
    hC.map (fun pair y hRel => hDec pair.1 pair.2 y hRel)
  rw [id_map] at hMap
  have hEqOpt := hMap.eq
  rw [← simulateQ_map, simulateQ_liftImpl, simulateQ_liftImpl] at hEqOpt
  exact optionT_lift_inj dOut hEqOpt

/-- `WireIso`-transported `evalRAMPhase` `eqOnAnsAt` directly from `PhaseOKG`. -/
theorem evalRAMPhase_eqOnAnsAt_wireIso {S : Sig} {O : Ops S} {ι ιW : Type}
    {T : OracleSpec ι} {I : Iface S T} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} (dOut : β) (m : t.denote → β) (dec : List Bool → β)
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hPO : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hDec : ∀ out snap' y, Rel (out, snap') y → dec out = y)
    (hSA : ∀ (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote),
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y) :
    eqOnAnsAt (spec := W) ansW
      ((dec ∘ Prod.fst) <$> evalRAMPhase (spec := W) w M p fuel snap bs)
      (simulateQ e.impl (m <$> wireEval cm ρ)) := by
  have hEq := evalRAMPhase_eqOnAnsAt_of_phaseOKG dOut m dec hPO hDec (ansW ∘ e.toQ) hSA
  have hT := eqOnAnsAt_wireIso e ansW hEq
  rw [simulateQ_map, ← evalRAMPhase_transport e] at hT
  exact hT

/-- `evalOracleRAM` equals decoding `evalRAMPhase` whenever the phase does not fault along
`restrictAnsAt` paths (directly yielding `evalOracleRAM` `eqOnAnsAt` over any `WireIso`). -/
theorem evalOracleRAM_eqOnAnsAt_wireIso {S : Sig} {O : Ops S} {ι ιW : Type}
    {T : OracleSpec ι} {I : Iface S T} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {In Out : Type} [BitCodec In] [BitCodec Out]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {p : RAMProgram numRegs} {fuel : ℕ} {x : In} {dOut : Out}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {ρ : Env Γ}
    (m : t.denote → Out) {Rel : List Bool × RAMSnapshot numRegs → Out → Prop}
    (hPO : PhaseOKG w M enc Ans p fuel (RAMSnapshot.empty numRegs) (BitCodec.encode x) cm ρ m Rel)
    (hDec : ∀ out snap' y, Rel (out, snap') y →
      (match BitCodec.decode (α := Out) out with | some (v, _) => v | none => dOut) = y)
    (hNoFault : none ∉ support (simulateQ (restrictAnsAt (spec := W) ansW)
      (ramRunPhase (spec := W) w M p fuel (RAMSnapshot.empty numRegs) (BitCodec.encode x))))
    (hSA : ∀ (g : I.Tag) (q : (I.dom g).denote) (y : (I.cod g).denote),
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, q⟩ y → Ans g q y) :
    eqOnAnsAt (spec := W) ansW
      (evalOracleRAM (spec := W) w M p dOut fuel x)
      (simulateQ e.impl (m <$> wireEval cm ρ)) := by
  let dec : List Bool → Out := fun out =>
    match BitCodec.decode (α := Out) out with
    | some (v, _) => v
    | none => dOut
  have hPhase := evalRAMPhase_eqOnAnsAt_wireIso e ansW dOut m dec hPO hDec hSA
  have hSame : eqOnAnsAt (spec := W) ansW
      (evalOracleRAM (spec := W) w M p dOut fuel x)
      ((dec ∘ Prod.fst) <$> evalRAMPhase (spec := W) w M p fuel
        (RAMSnapshot.empty numRegs) (BitCodec.encode x)) := by
    unfold eqOnAnsAt evalOracleRAM evalRAMPhase
    simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr_of_forall_mem_support _ fun o ho => ?_
    cases o with
    | none => exact absurd ho hNoFault
    | some oc =>
        cases hdec : BitCodec.decode (α := Out) oc.1 with
        | none => simp [dec, hdec]
        | some vr => simp [dec, hdec]
  exact hSame.trans hPhase

end EqOnAnsBridges

/-! ## §3. Single-Phase Master Bundle (`RAMPhaseBundle`, `ramPhaseBundle_of_autoCert`) -/

section SinglePhaseMaster

/-- **Unified 5-deliverable Word-RAM phase certificate** for one compiled phase `p` over target
wire spec `W`: simultaneously packages `RAMPhaseHaltsStepAt`, `RAMPhaseCanonQueriesWhere`,
`ramProgramBits p ≤ descCap`, `eqOnAnsAt`, `IsQueryBoundP`, and the relational `gsupp`
postcondition. -/
structure RAMPhaseBundle {S : Sig} {O : Ops S} {ι ιW : Type}
    {T : OracleSpec ι} {I : Iface S T} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (Bd : BaseAbs S enc) (Ans : AnsPred I)
    (p : RAMProgram numRegs) (fuel Q Sp B bankSize descCap qMax : ℕ)
    (qBufOK : ℕ → List Bool → Prop)
    (Post : List Bool → RAMSnapshot numRegs → Prop)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ)
    {β : Type} (m : t.denote → β) (dec : List Bool → β)
    (U : AbsVal Bd t) (PostVal : Env Γ → t.denote → Prop) : Prop where
  haltsStepAt :
    RAMPhaseHaltsStepAt W w p fuel Q Sp ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => ((∀ a ∈ snap'.touched, a < B) ∧ Post out snap') ∧
        ∀ a ∈ snap'.touched, a < B) snap bs
  canonQueries :
    RAMPhaseCanonQueriesWhere W w qBufOK p fuel ansW snap bs
  progBitsLe :
    ramProgramBits p ≤ descCap
  eqOnAns :
    eqOnAnsAt (spec := W) ansW
      ((dec ∘ Prod.fst) <$> evalRAMPhase (spec := W) w RAMMacros.none p fuel snap bs)
      (simulateQ e.impl (m <$> wireEval cm ρ))
  queryBound :
    (simulateQ e.impl (wireEval cm ρ)).IsQueryBoundP (fun q => q.isRight = true) qMax
  postGsupp :
    ∀ y ∈ gsupp I Ans (wireEval cm ρ), AbsVal.Sat Bd w t U y ∧ PostVal ρ y

/-- **Master single-phase soundness theorem (`ramPhaseBundle_of_autoCert`)**: combines ONE
`AutoOKRel` certificate with `TotalGenOKCF`, `GenCanonCF`, `GenOKC`, `DesSerOKG`, `hTch`, and
static `PCCaps` bounds to emit the complete 5-deliverable `RAMPhaseBundle` in one shot. -/
theorem ramPhaseBundle_of_autoCert {S : Sig} {O : Ops S} {ι ιW : Type}
    {T : OracleSpec ι} {I : Iface S T} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    {w N C cP K Bmult Q Sp B bankSize descCap qMax : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {Bd : BaseAbs S enc}
    {Ans : AnsPred I} {QDom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {WSite : SiteD O I} {E : ExtCode O} {EC : ExtCodeC O I}
    {pc : PhaseCode} {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t}
    {Δ : AbsEnv Bd Γ} {RelInv : Env Γ → Prop}
    {U : AbsVal Bd t} {PostVal : Env Γ → t.denote → Prop} {workCap : ℕ}
    {F_tot F_can X_ok : Env Γ → ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {ρ : Env Γ}
    {β : Type} (dOut : β) (m : t.denote → β) (dec : List Bool → β)
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    {Post : List Bool → RAMSnapshot numRegs → Prop}
    (hwPos : 0 < w) (hNE : ShortAnsNonemptyAt W ansW)
    (hBSp : B ≤ Sp) (hBBank : B ≤ bankSize)
    (hAuto : AutoOKRel w enc Bd Ans QDom WSite Δ RelInv cm U PostVal workCap)
    (hEnv : EnvFitsW w enc ρ) (hSat : AbsEnv.Sat Bd w Δ ρ) (hRel : RelInv ρ)
    (hTot : TotalGenOKCF (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w enc Ans
      (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) F_tot cm Q)
    (hCan : GenCanonCF (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) QDom qBufOK w enc Ans
      (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) F_can cm)
    (hGen : GenOKC w RAMMacros.none enc Ans Bmult (compileComp w E EC cm)
      (compLen E EC cm) (compReq E EC cm) X_ok cm)
    (hroom : compReq E EC cm ≤ pc.room)
    (hFtot : F_tot ρ ≤ Bmult * cm.cost + pc.xMax)
    (hFcan : F_can ρ ≤ Bmult * cm.cost + pc.xMax)
    (hXok : X_ok ρ ≤ pc.xMax)
    (hDS : DesSerOKG I w RAMMacros.none enc Ans pc (compilePhase w E EC pc cm)
      (compLen E EC cm) (Bmult * cm.cost + pc.xMax) snap bs cm ρ m Rel)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (compilePhase w E EC pc cm) (phaseFuel Bmult pc cm) snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    (hPost : ∀ out snap' v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, snap') (m v) →
      Post out snap')
    (hDec : ∀ out snap' y, Rel (out, snap') y → dec out = y)
    (hSA : ∀ (g : I.Tag) (q : (I.dom g).denote) (y : (I.cod g).denote),
      ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, q⟩ y → Ans g q y)
    (hN : 15 ≤ N) (hwN : w ≤ N) (hC52 : 52 ≤ C)
    (hEW : ExtW N E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hCap : PCCaps N cP pc) (hK : compSize cm ≤ K)
    (hdN : pc.dst + compReq E EC cm ≤ N) (hlN : pc.pre.length + compLen E EC cm ≤ N)
    (hDesc : 28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (2 * K) ≤ descCap)
    (hQMax : cm.queries (fun _ => 1) (fun _ => 0) ≤ qMax) :
    RAMPhaseBundle e ansW w enc Bd Ans (compilePhase w E EC pc cm) (phaseFuel Bmult pc cm)
      Q Sp B bankSize descCap qMax qBufOK Post snap bs cm ρ m dec U PostVal := by
  have hFits : compFitsW w enc Ans cm ρ := hAuto.toCompFitsW hEnv hSat hRel
  have hWireQ : WireQDom I Ans QDom (wireEval cm ρ) := hAuto.toWireQDom hEnv hSat hRel
  have hHaltsAt := desSerOKG_totalGenOKCF_halts_wireIso e ansW w enc Ans pc cm hTot hroom
    (Bmult * cm.cost + pc.xMax) (phaseFuel Bmult pc cm) snap bs ρ hFtot (le_rfl) hBSp m Rel
    hFits hDS hTch Post hPost
  have hHaltsStep := phase_haltsStepAt_of_wireIso e hwPos hNE hBBank hHaltsAt hTch
  have hCanon := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w enc Ans QDom qBufOK pc cm
    hCan hroom (Bmult * cm.cost + pc.xMax) (phaseFuel Bmult pc cm) snap bs ρ hFcan m Rel
    hFits hWireQ hDS
  have hBits := (compilePhase_ramProgramBits_le E EC hN hwN hC52 hEW hECW hEL hECL pc cm
    hCap hK hdN hlN).trans hDesc
  have hPO := phaseOKG_of_genOKC hGen pc hroom snap bs ρ hXok m Rel hDS hFits
  have hEqAns := evalRAMPhase_eqOnAnsAt_wireIso e ansW dOut m dec hPO hDec hSA
  have hQB := (wireIso_isQueryBoundP e _ (wireEval_isQueryBoundP_right cm ρ)).mono hQMax
  exact
    { haltsStepAt := hHaltsStep
      canonQueries := hCanon
      progBitsLe := hBits
      eqOnAns := hEqAns
      queryBound := hQB
      postGsupp := fun y hy => ⟨hAuto.toGsuppSat hEnv hSat hRel y hy,
        hAuto.toGsuppPost hEnv hSat hRel y hy⟩ }

/-- **Pipeline-lifted master single-phase soundness theorem (`ramPhaseBundle_of_pipeCert`)**:
accepts a **source-level** `AutoOKRel` certificate plus any `PipeBundle` `P`, automatically
transports `compFitsW`, `WireQDom`, `gsupp`, and `Comp.queries` across `P`, and produces the full
target `RAMPhaseBundle` on `P.liftComp c hp`. -/
theorem ramPhaseBundle_of_pipeCert {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι₁ ι₂ ιW : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {W : OracleSpec ιW}
    {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₂}
    [BitCodec (Σ g : I₂.Tag, (I₂.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I₂.Tag, (I₂.dom g).denote), (wireSpec I₂).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂) (e : WireIso (wireSpec I₂) W) (ansW : W.Domain → ℕ)
    {w N C cP K Bmult Q Sp B bankSize descCap qMax : ℕ}
    {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} (hEnc : P.EncRel w enc₁ enc₂)
    {Bd₁ : BaseAbs S₁ enc₁} {Bd₂ : BaseAbs S₂ enc₂}
    {Ans₂ : AnsPred I₂} {QDom₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop}
    {WSite₂ : SiteD O₂ I₂} {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂}
    {pc : PhaseCode} {Γ : List (Ty S₁)} {t : Ty S₁} {c : Comp O₁ I₁ Γ t} (hp : P.Pre c)
    {Δ₁ : AbsEnv Bd₁ Γ} {Rel₁ : Env Γ → Prop}
    {Δ₂ : AbsEnv Bd₂ (P.mapCtx Γ)} {Rel₂ : Env (P.mapCtx Γ) → Prop}
    {U₁ : AbsVal Bd₁ t} {Post₁ : Env Γ → t.denote → Prop}
    {U₂ : AbsVal Bd₂ (P.mapTy t)} {Post₂ : Env (P.mapCtx Γ) → (P.mapTy t).denote → Prop}
    {workCap : ℕ}
    {F_tot F_can X_ok : Env (P.mapCtx Γ) → ℕ}
    {qBufOK : ℕ → List Bool → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {ρ : Env Γ}
    {β : Type} (dOut : β) (m : (P.mapTy t).denote → β) (dec : List Bool → β)
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    {Post : List Bool → RAMSnapshot numRegs → Prop}
    (hwPos : 0 < w) (hNE : ShortAnsNonemptyAt W ansW)
    (hBSp : B ≤ Sp) (hBBank : B ≤ bankSize)
    (hPullEnv : ∀ ρ₂ : Env (P.mapCtx Γ), EnvFitsW w enc₂ ρ₂ → AbsEnv.Sat Bd₂ w Δ₂ ρ₂ → Rel₂ ρ₂ →
      ∃ ρ₁ : Env Γ, ρ₂ = P.mapEnv ρ₁ ∧ EnvFitsW w enc₁ ρ₁ ∧ AbsEnv.Sat Bd₁ w Δ₁ ρ₁ ∧ Rel₁ ρ₁)
    (hVal : ∀ (ρ₁ : Env Γ) (y₁ : t.denote),
      AbsVal.Sat Bd₁ w t U₁ y₁ → Post₁ ρ₁ y₁ →
      AbsVal.Sat Bd₂ w (P.mapTy t) U₂ (P.mapVal t y₁) ∧ Post₂ (P.mapEnv ρ₁) (P.mapVal t y₁))
    (hAuto₁ : AutoOKRel w enc₁ Bd₁ (P.pullAns Ans₂)
      (fun g x => P.pullQDom QDom₂ g x ∧ P.fitQ w enc₁ enc₂ g x) (P.pullSiteD WSite₂)
      Δ₁ Rel₁ c U₁ Post₁ workCap)
    (hEnv₁ : EnvFitsW w enc₁ ρ) (hSat₂ : AbsEnv.Sat Bd₂ w Δ₂ (P.mapEnv ρ)) (hRel₂ : Rel₂ (P.mapEnv ρ))
    (hTot : TotalGenOKCF (ShortAnsAt (wireSpec I₂) (ansW ∘ e.toQ)) w enc₂ Ans₂
      (compileComp w E₂ EC₂ (P.liftComp c hp)) (compLen E₂ EC₂ (P.liftComp c hp))
      (compReq E₂ EC₂ (P.liftComp c hp)) F_tot (P.liftComp c hp) Q)
    (hCan : GenCanonCF (ShortAnsAt (wireSpec I₂) (ansW ∘ e.toQ)) QDom₂ qBufOK w enc₂ Ans₂
      (compileComp w E₂ EC₂ (P.liftComp c hp)) (compLen E₂ EC₂ (P.liftComp c hp))
      (compReq E₂ EC₂ (P.liftComp c hp)) F_can (P.liftComp c hp))
    (hGen : GenOKC w RAMMacros.none enc₂ Ans₂ Bmult (compileComp w E₂ EC₂ (P.liftComp c hp))
      (compLen E₂ EC₂ (P.liftComp c hp)) (compReq E₂ EC₂ (P.liftComp c hp)) X_ok (P.liftComp c hp))
    (hroom : compReq E₂ EC₂ (P.liftComp c hp) ≤ pc.room)
    (hFtot : F_tot (P.mapEnv ρ) ≤ Bmult * (P.liftComp c hp).cost + pc.xMax)
    (hFcan : F_can (P.mapEnv ρ) ≤ Bmult * (P.liftComp c hp).cost + pc.xMax)
    (hXok : X_ok (P.mapEnv ρ) ≤ pc.xMax)
    (hDS : DesSerOKG I₂ w RAMMacros.none enc₂ Ans₂ pc
      (compilePhase w E₂ EC₂ pc (P.liftComp c hp)) (compLen E₂ EC₂ (P.liftComp c hp))
      (Bmult * (P.liftComp c hp).cost + pc.xMax) snap bs (P.liftComp c hp) (P.mapEnv ρ) m Rel)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec I₂) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I₂) w RAMMacros.none
          (compilePhase w E₂ EC₂ pc (P.liftComp c hp))
          (phaseFuel Bmult pc (P.liftComp c hp)) snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    (hPost : ∀ out snap' v, v ∈ gsupp I₂ Ans₂ (wireEval (P.liftComp c hp) (P.mapEnv ρ)) →
      Rel (out, snap') (m v) → Post out snap')
    (hDec : ∀ out snap' y, Rel (out, snap') y → dec out = y)
    (hSA : ∀ (g : I₂.Tag) (q : (I₂.dom g).denote) (y : (I₂.cod g).denote),
      ShortAnsAt (wireSpec I₂) (ansW ∘ e.toQ) ⟨g, q⟩ y → Ans₂ g q y)
    (hN : 15 ≤ N) (hwN : w ≤ N) (hC52 : 52 ≤ C)
    (hEW : ExtW N E₂) (hECW : ExtWC N EC₂) (hEL : ExtL C E₂) (hECL : ExtLC C EC₂)
    (hCap : PCCaps N cP pc) (hK : compSize (P.liftComp c hp) ≤ K)
    (hdN : pc.dst + compReq E₂ EC₂ (P.liftComp c hp) ≤ N)
    (hlN : pc.pre.length + compLen E₂ EC₂ (P.liftComp c hp) ≤ N)
    (hDesc : 28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (2 * K) ≤ descCap)
    (hQMax : c.queries (P.pullQWt (fun _ => 1) (fun _ => 0))
      (P.pullSWt (fun _ => 1) (fun _ => 0)) ≤ qMax) :
    RAMPhaseBundle e ansW w enc₂ Bd₂ Ans₂ (compilePhase w E₂ EC₂ pc (P.liftComp c hp))
      (phaseFuel Bmult pc (P.liftComp c hp)) Q Sp B bankSize descCap qMax qBufOK Post snap bs
      (P.liftComp c hp) (P.mapEnv ρ) m dec U₂ Post₂ :=
  ramPhaseBundle_of_autoCert e ansW dOut m dec hwPos hNE hBSp hBBank
    (P.autoOKRel_of_source hEnc hp hPullEnv hVal hAuto₁)
    (P.envFitsW_transport hEnc ρ hEnv₁) hSat₂ hRel₂
    hTot hCan hGen hroom hFtot hFcan hXok hDS hTch hPost hDec hSA
    hN hwN hC52 hEW hECW hEL hECL hCap hK hdN hlN hDesc
    ((P.queries_transport (fun _ => 1) (fun _ => 0) c hp).trans hQMax)

end SinglePhaseMaster

/-! ## §4. 1-Stage Transducer Master Bundle (`RAMRed1Bundle`, `ramRed1Bundle_of_autoCert`) -/

section Red1Master

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- **Unified 1-stage transducer certificate (`compileRedB` / `compileRed`)**: packages
`descBits ≤ descCap`, `ramInstrBits` sum bound, reachability (`reachInit`, `reachStep`),
`eqOnAnsAt` wire-kernel equivalence against `wireRedR`, and static per-phase `IsQueryBoundP`. -/
structure RAMRed1Bundle [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (Bmult w : ℕ) (M : RAMMacros) (A : AnsPred I) (Q_in : G.Domain → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : ℕ → R.σ.denote → Prop) (x : rIn.denote) (qFuel descCap qI qS qF : ℕ)
    (ansB : (wireSpec I).Domain → ℕ) : Prop where
  descBitsLe :
    (compileRedB Bmult w E EC R rc).descBits ≤ descCap
  instrBitsLe :
    ((compileRedB Bmult w E EC R rc).initP.map ramInstrBits).sum +
      ((compileRedB Bmult w E EC R rc).handleP.map ramInstrBits).sum +
      ((compileRedB Bmult w E EC R rc).finishP.map ramInstrBits).sum ≤ descCap
  reachInit :
    ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep :
    ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2
  eqOnAnsKernel :
    ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
      (∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel) →
      (∀ a, AllGameQueries Q_in (Adv a)) →
      eqOnAnsAt (spec := wireSpec I) ansB
        ((compileRedB Bmult w E EC R rc).evalKernel w M ws Adv x qFuel)
        (wireRedR R Adv x)
  qBoundInit :
    (wireEval R.init (.cons x .nil)).IsQueryBoundP (fun q => q.isRight = true) qI
  qBoundStep :
    ∀ s t, (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))).IsQueryBoundP
      (fun q => q.isRight = true) qS
  qBoundFin :
    ∀ s b, (wireEval R.finish (.cons s (.cons b .nil))).IsQueryBoundP
      (fun q => q.isRight = true) qF

/-- **Master 1-stage transducer soundness theorem (`ramRed1Bundle_of_autoCert`)**: unites
per-phase `AutoOKRel` certificates for `(R.init, R.handle, R.finish)` with `GenOKC`, `DesSerOK`,
`DesSerOKG`, and `PCCaps` into a single `RAMRed1Bundle` covering both `compileRed` (`Bmult = 28`)
and `compileRed35` (`Bmult = 35`). -/
theorem ramRed1Bundle_of_autoCert
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Bmult w N C cP K qFuel descCap qI qS qF : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Bd : BaseAbs S enc}
    {A : AnsPred I} {QDom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Q_in : G.Domain → Prop} {WSite : SiteD O I}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : ℕ → R.σ.denote → Prop) (x : rIn.denote)
    (ansB : (wireSpec I).Domain → ℕ)
    -- Abstract-interpretation inputs & relational certificates for all 3 phases:
    {ΔI : AbsEnv Bd [rIn]} {RelI : Env [rIn] → Prop}
    {UI : AbsVal Bd (.prod aIn R.σ)} {wkI : ℕ}
    (hAutoI : AutoOKRel w enc Bd A QDom WSite ΔI RelI R.init UI (fun _ v => Reach qFuel v.2) wkI)
    (hEnvI : EnvFitsW w enc (.cons x .nil : Env [rIn]))
    (hSatI : AbsEnv.Sat Bd w ΔI (.cons x .nil)) (hRelI : RelI (.cons x .nil))
    {ΔS : ℕ → AbsEnv Bd [R.σ, Cd.Q]} {RelS : ℕ → Env [R.σ, Cd.Q] → Prop}
    {US : ℕ → AbsVal Bd (.prod Cd.R R.σ)} {wkS : ℕ → ℕ}
    (hAutoS : ∀ n, n < qFuel →
      AutoOKRel w enc Bd A QDom WSite (ΔS n) (RelS n) R.handle (US n) (fun _ v => Reach n v.2) (wkS n))
    (hInS : ∀ n s t, n < qFuel → Reach (n + 1) s → Q_in t →
      EnvFitsW w enc (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) ∧
      AbsEnv.Sat Bd w (ΔS n) (.cons s (.cons (Cd.qenc t) .nil)) ∧
      RelS n (.cons s (.cons (Cd.qenc t) .nil)))
    {ΔF : ℕ → AbsEnv Bd [R.σ, aOut]} {RelF : ℕ → Env [R.σ, aOut] → Prop}
    {UF : ℕ → AbsVal Bd out} {PostF : ℕ → Env [R.σ, aOut] → out.denote → Prop} {wkF : ℕ → ℕ}
    (hAutoF : ∀ n, n ≤ qFuel →
      AutoOKRel w enc Bd A QDom WSite (ΔF n) (RelF n) R.finish (UF n) (PostF n) (wkF n))
    (hInF : ∀ n s b, n ≤ qFuel → Reach n s →
      EnvFitsW w enc (.cons s (.cons b .nil) : Env [R.σ, aOut]) ∧
      AbsEnv.Sat Bd w (ΔF n) (.cons s (.cons b .nil)) ∧
      RelF n (.cons s (.cons b .nil)))
    -- Compilation correctness (`GenOKC`), codec (`DesSerOK` / `DesSerOKG`), & extra-work caps:
    {XI : Env [rIn] → ℕ} {XS : Env [R.σ, Cd.Q] → ℕ} {XF : Env [R.σ, aOut] → ℕ}
    (hGenI : GenOKC w M enc A Bmult (compileComp w E EC R.init) (compLen E EC R.init)
      (compReq E EC R.init) XI R.init)
    (hGenS : GenOKC w M enc A Bmult (compileComp w E EC R.handle) (compLen E EC R.handle)
      (compReq E EC R.handle) XS R.handle)
    (hGenF : GenOKC w M enc A Bmult (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) XF R.finish)
    (hReqI : compReq E EC R.init ≤ rc.init.room)
    (hReqS : compReq E EC R.handle ≤ rc.step.room)
    (hReqF : compReq E EC R.finish ≤ rc.fin.room)
    (hXI : XI (.cons x .nil) ≤ rc.init.xMax)
    (hXS : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      XS (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.step.xMax)
    (hXF : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      XF (.cons s (.cons b .nil)) ≤ rc.fin.xMax)
    (hDSI : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
      (Bmult * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hDSS : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      DesSerOKG I w M enc A rc.step (compilePhase w E EC rc.step R.handle) (compLen E EC R.handle)
        (Bmult * R.handle.cost + rc.step.xMax) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (hDSF : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
        (Bmult * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (hSA : ∀ (g : I.Tag) (q : (I.dom g).denote) (y : (I.cod g).denote),
      ShortAnsAt (wireSpec I) ansB ⟨g, q⟩ y → A g q y)
    -- Static `descBits` & `queries` bounds:
    (hN : 15 ≤ N) (hwN : w ≤ N) (hC52 : 52 ≤ C)
    (hEW : ExtW N E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hcI : PCCaps N cP rc.init) (hcS : PCCaps N cP rc.step) (hcF : PCCaps N cP rc.fin)
    (hK : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K)
    (hfr : rc.init.dst + compReq E EC R.init ≤ N ∧ rc.init.pre.length + compLen E EC R.init ≤ N ∧
      rc.step.dst + compReq E EC R.handle ≤ N ∧ rc.step.pre.length + compLen E EC R.handle ≤ N ∧
      rc.fin.dst + compReq E EC R.finish ≤ N ∧ rc.fin.pre.length + compLen E EC R.finish ≤ N)
    (hDesc : 3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (2 * K)) ≤ descCap)
    (hQI : R.init.queries (fun _ => 1) (fun _ => 0) ≤ qI)
    (hQS : R.handle.queries (fun _ => 1) (fun _ => 0) ≤ qS)
    (hQF : R.finish.queries (fun _ => 1) (fun _ => 0) ≤ qF) :
    RAMRed1Bundle Bmult w M A Q_in E EC R rc ws Reach x qFuel descCap qI qS qF ansB := by
  have hFitsI : compFitsW w enc A R.init (.cons x .nil) := hAutoI.toCompFitsW hEnvI hSatI hRelI
  have hRInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2 :=
    hAutoI.toGsuppPost hEnvI hSatI hRelI
  have hRStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2 := by
    intro n s hn hs t ht
    obtain ⟨hE, hS, hR⟩ := hInS n s t hn hs ht
    exact (hAutoS n hn).toGsuppPost hE hS hR
  have hPOI : PhaseOK w M enc A (compilePhase w E EC rc.init R.init) (phaseFuel Bmult rc.init R.init)
      (RAMSnapshot.empty numRegs) (ws.cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2) :=
    CompileRed.phaseOK_of_genOKC hGenI rc.init hReqI _ _ _ hXI _ _ hDSI hFitsI
  have hPOS : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A (compilePhase w E EC rc.step R.handle) (phaseFuel Bmult rc.step R.handle)
        snap (ws.game.encQ t) R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2) := by
    intro n t snap s hn ht hinv hs
    obtain ⟨hE, hS, hR⟩ := hInS n s t hn hs ht
    exact phaseOKG_of_genOKC hGenS rc.step hReqS snap (ws.game.encQ t) _ (hXS n t snap s hn ht hinv hs)
      id _ (hDSS n t snap s hn ht hinv hs) ((hAutoS n hn).toCompFitsW hE hS hR)
  have hPOF : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOKG w M enc A (compilePhase w E EC rc.fin R.finish) (phaseFuel Bmult rc.fin R.finish)
        snap (ws.cAOut.encode b) R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o) := by
    intro n snap s b hn hinv hs
    obtain ⟨hE, hS, hR⟩ := hInF n s b hn hs
    exact phaseOKG_of_genOKC hGenF rc.fin hReqF snap (ws.cAOut.encode b) _ (hXF n snap s b hn hinv hs)
      id _ (hDSF n snap s b hn hinv hs) ((hAutoF n hn).toCompFitsW hE hS hR)
  have hBits := compileRed_descBits_and_instrBits_le E EC R rc hN hwN hC52 hEW hECW hEL hECL
    hcI hcS hcF hK hfr
  have hDescEq : (compileRedB Bmult w E EC R rc).descBits = (compileRed w E EC R rc).descBits := rfl
  have hInstEq :
      ((compileRedB Bmult w E EC R rc).initP.map ramInstrBits).sum +
        ((compileRedB Bmult w E EC R rc).handleP.map ramInstrBits).sum +
        ((compileRedB Bmult w E EC R rc).finishP.map ramInstrBits).sum =
      ((compileRed w E EC R rc).initP.map ramInstrBits).sum +
        ((compileRed w E EC R rc).handleP.map ramInstrBits).sum +
        ((compileRed w E EC R rc).finishP.map ramInstrBits).sum := rfl
  exact
    { descBitsLe := hDescEq ▸ hBits.1.trans hDesc
      instrBitsLe := hInstEq ▸ hBits.2.trans hDesc
      reachInit := hRInit
      reachStep := hRStep
      eqOnAnsKernel := fun Adv hQ hG =>
        kernel_eq_phasesR_qIn R w M enc A Q_in
          (compilePhase w E EC rc.init R.init) (compilePhase w E EC rc.step R.handle)
          (compilePhase w E EC rc.fin R.finish)
          (phaseFuel Bmult rc.init R.init) (phaseFuel Bmult rc.step R.handle)
          (phaseFuel Bmult rc.fin R.finish)
          ws InvN Reach x qFuel hRInit hRStep hPOI hPOS hPOF Adv hQ hG
          (restrictAnsAt (spec := wireSpec I) ansB) (answersIn_restrictAnsAt I ansB A hSA)
      qBoundInit := (wireEval_isQueryBoundP_right R.init (.cons x .nil)).mono hQI
      qBoundStep := fun s t =>
        (wireEval_isQueryBoundP_right R.handle (.cons s (.cons (Cd.qenc t) .nil))).mono hQS
      qBoundFin := fun s b =>
        (wireEval_isQueryBoundP_right R.finish (.cons s (.cons b .nil))).mono hQF }

end Red1Master

/-! ## §5. 2-Stage Transducer Master Bundle (`RAMRed2Bundle`, `ramRed2Bundle_of_autoCert`) -/

section Red2Master

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- **Unified 2-stage transducer certificate (`compileRed2B` / `compileRed2`)**: packages
6-phase `descBits ≤ descCap`, `ReachOK2QY`, Stage-1 `Coup` under `liftImpl (restrictAnsAt ansB)`,
Stage-2 `eqOnAnsAt` wire-kernel equivalence against `wireEval2`, and per-phase `IsQueryBoundP`
across all 6 phases. -/
structure RAMRed2Bundle [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (Bmult w : ℕ) (M : RAMMacros) (A : AnsPred I) (Q_in : G.Domain → Prop)
    (YOK : rIn2.denote → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv2 : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : ℕ) (x : rIn.denote) (descCap qI qP qC qR qO qF : ℕ)
    (ansB : (wireSpec I).Domain → ℕ) : Prop where
  descBitsLe :
    (compileRed2B Bmult w E EC R rc).descBits ≤ descCap
  reachOK :
    ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x
  stage1CoupOnAns :
    ∀ (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote),
      (∀ a, AllGameQueries Q_in (Adv a)) →
      Coup (Stage1RelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
          (fun snap pv s => InvP snap pv s ∧ ReachP pv s))
        (simulateQ (liftImpl (restrictAnsAt (spec := wireSpec I) ansB))
          ((compileRed2B Bmult w E EC R rc).eval1Kernel w M ws Adv x q₁))
        (simulateQ (liftImpl (restrictAnsAt (spec := wireSpec I) ansB))
          (wireEval1 R Adv x q₁ ws.cAOut.defaultVal))
  stage2EqOnAns :
    ∀ (mid : RAMTransducerMid G aOut.denote numRegs)
      (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote),
      MidRelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
        (fun snap pv s => InvP snap pv s ∧ ReachP pv s) mid m →
      ∀ y, YOK y →
        eqOnAnsAt (spec := wireSpec I) ansB
          ((compileRed2B Bmult w E EC R rc).eval2Kernel w M ws mid y q₂)
          (wireEval2 R m y q₂ ws.cAOut.defaultVal)
  qBoundInit :
    (wireEval R.init (.cons x .nil)).IsQueryBoundP (fun q => q.isRight = true) qI
  qBoundPre :
    ∀ s t, (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))).IsQueryBoundP
      (fun q => q.isRight = true) qP
  qBoundCD :
    ∀ s b, (wireEval R.chDone (.cons s (.cons b .nil))).IsQueryBoundP
      (fun q => q.isRight = true) qC
  qBoundRes :
    ∀ s pv y, (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))).IsQueryBoundP
      (fun q => q.isRight = true) qR
  qBoundPost :
    ∀ s t, (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))).IsQueryBoundP
      (fun q => q.isRight = true) qO
  qBoundFin :
    ∀ s b y, (wireEval R.finish (.cons s (.cons b (.cons y .nil)))).IsQueryBoundP
      (fun q => q.isRight = true) qF

/-- **Master 2-stage transducer soundness theorem (`ramRed2Bundle_of_autoCert`)**: unites
6-phase `AutoOKRel` certificates for `(R.init, R.handlePre, R.chDone, R.resume, R.handlePost,
R.finish)` with `RedGenOK`, codec `DesSerOK`/`DesSerOKG`, and `CodeSizeFuel` caps into one
`RAMRed2Bundle` (covering both `compileRed2` and `compileRed235`). -/
theorem ramRed2Bundle_of_autoCert
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Bmult w N C cP Wp q₁ q₂ descCap qI qP qC qR qO qF : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Bd : BaseAbs S enc}
    {A : AnsPred I} {QDom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    {WSite : SiteD O I} {opW : O.Op → ℕ}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (x : rIn.denote) (ansB : (wireSpec I).Domain → ℕ)
    (hB : 28 ≤ Bmult) (hw : 23 * w + 30 ≤ 128 * Bmult)
    (hbr₂ : ws.bridge₂.toQueryImpl = Computational.Proofs.WordRAM.Compile.Interface.wireBridge I)
    -- 6-phase `AutoOKRel` certificates directly discharging `compFitsW` and `ReachOK2QY`:
    {ΔI : AbsEnv Bd [rIn]} {RelI : Env [rIn] → Prop}
    {UI : AbsVal Bd (.prod aIn R.σ)} {wkI : ℕ}
    (hAutoI : AutoOKRel w enc Bd A QDom WSite ΔI RelI R.init UI (fun _ v => Reach1 q₁ v.2) wkI)
    (hEnvI : EnvFitsW w enc (.cons x .nil : Env [rIn]))
    (hSatI : AbsEnv.Sat Bd w ΔI (.cons x .nil)) (hRelI : RelI (.cons x .nil))
    {ΔP : ℕ → AbsEnv Bd [R.σ, Cd.Q]} {RelP : ℕ → Env [R.σ, Cd.Q] → Prop}
    {UP : ℕ → AbsVal Bd (.sum (.prod Cd.R R.σ) (.prod ch (.prod R.π R.σ)))} {wkP : ℕ → ℕ}
    (hAutoP : ∀ n, n < q₁ →
      AutoOKRel w enc Bd A QDom WSite (ΔP n) (RelP n) R.handlePre (UP n)
        (fun _ v => Sum.elim (fun u => Reach1 n u.2) (fun u => ReachP u.2.1 u.2.2) v) (wkP n))
    (hInP : ∀ n s t, n < q₁ → Reach1 (n + 1) s → Q_in t →
      EnvFitsW w enc (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) ∧
      AbsEnv.Sat Bd w (ΔP n) (.cons s (.cons (Cd.qenc t) .nil)) ∧
      RelP n (.cons s (.cons (Cd.qenc t) .nil)))
    {ΔC : ℕ → AbsEnv Bd [R.σ, aOut]} {RelC : ℕ → Env [R.σ, aOut] → Prop}
    {UC : ℕ → AbsVal Bd ch} {PostC : ℕ → Env [R.σ, aOut] → ch.denote → Prop} {wkC : ℕ → ℕ}
    (hAutoC : ∀ n, n ≤ q₁ →
      AutoOKRel w enc Bd A QDom WSite (ΔC n) (RelC n) R.chDone (UC n) (PostC n) (wkC n))
    (hInC : ∀ n s b, n ≤ q₁ → Reach1 n s →
      EnvFitsW w enc (.cons s (.cons b .nil) : Env [R.σ, aOut]) ∧
      AbsEnv.Sat Bd w (ΔC n) (.cons s (.cons b .nil)) ∧
      RelC n (.cons s (.cons b .nil)))
    (hRCD : ∀ n s, n ≤ q₁ → Reach1 n s → Reach2 q₂ s)
    {ΔR : AbsEnv Bd [R.σ, R.π, rIn2]} {RelR : Env [R.σ, R.π, rIn2] → Prop}
    {UR : AbsVal Bd (.prod Cd.R R.σ)} {wkR : ℕ}
    (hAutoR : AutoOKRel w enc Bd A QDom WSite ΔR RelR R.resume UR (fun _ v => Reach2 q₂ v.2) wkR)
    (hInR : ∀ pv s y, ReachP pv s → YOK y →
      EnvFitsW w enc (.cons s (.cons pv (.cons y .nil)) : Env [R.σ, R.π, rIn2]) ∧
      AbsEnv.Sat Bd w ΔR (.cons s (.cons pv (.cons y .nil))) ∧
      RelR (.cons s (.cons pv (.cons y .nil))))
    {ΔO : ℕ → AbsEnv Bd [R.σ, Cd.Q]} {RelO : ℕ → Env [R.σ, Cd.Q] → Prop}
    {UO : ℕ → AbsVal Bd (.prod Cd.R R.σ)} {wkO : ℕ → ℕ}
    (hAutoO : ∀ n, n < q₂ →
      AutoOKRel w enc Bd A QDom WSite (ΔO n) (RelO n) R.handlePost (UO n)
        (fun _ v => Reach2 n v.2) (wkO n))
    (hInO : ∀ n s t, n < q₂ → Reach2 (n + 1) s → Q_in t →
      EnvFitsW w enc (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) ∧
      AbsEnv.Sat Bd w (ΔO n) (.cons s (.cons (Cd.qenc t) .nil)) ∧
      RelO n (.cons s (.cons (Cd.qenc t) .nil)))
    {ΔF : ℕ → AbsEnv Bd [R.σ, aOut, rIn2]} {RelF : ℕ → Env [R.σ, aOut, rIn2] → Prop}
    {UF : ℕ → AbsVal Bd out} {PostF : ℕ → Env [R.σ, aOut, rIn2] → out.denote → Prop} {wkF : ℕ → ℕ}
    (hAutoF : ∀ n, n ≤ q₂ →
      AutoOKRel w enc Bd A QDom WSite (ΔF n) (RelF n) R.finish (UF n) (PostF n) (wkF n))
    (hInF : ∀ n s b y, n ≤ q₂ → Reach2 n s → YOK y →
      EnvFitsW w enc (.cons s (.cons b (.cons y .nil)) : Env [R.σ, aOut, rIn2]) ∧
      AbsEnv.Sat Bd w (ΔF n) (.cons s (.cons b (.cons y .nil))) ∧
      RelF n (.cons s (.cons b (.cons y .nil))))
    -- Remaining compiler / codec holes (minus `fits*` & `reach` which `AutoOKRel` discharges!):
    (hExtOK : ExtOKOn (fun _ => False) w M enc Bmult E)
    (hGen : 28 ≤ Bmult → 23 * w + 30 ≤ 128 * Bmult → RedGenOK Bmult w M enc A E EC R)
    (hXInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ rc.init.xMax)
    (hXPre : ∃ X, CompXB A E EC R.handlePre X ∧ ∀ n t snap s, Q_in t → n < q₁ →
      Inv1 (n + 1) snap s → Reach1 (n + 1) s → X (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.pre.xMax)
    (hXCD : ∃ X, CompXB A E EC R.chDone X ∧ ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
      X (.cons s (.cons b .nil)) ≤ rc.cd.xMax)
    (hXRes : ∃ X, CompXB A E EC R.resume X ∧ ∀ snap pv s y, YOK y → InvP snap pv s → ReachP pv s →
      X (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax)
    (hXPost : ∃ X, CompXB A E EC R.handlePost X ∧ ∀ n t snap s, Q_in t → n < q₂ →
      Inv2 (n + 1) snap s → Reach2 (n + 1) s → X (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.post.xMax)
    (hXFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s →
      Reach2 n s → X (.cons s (.cons b (.cons y .nil))) ≤ rc.fin.xMax)
    (hReqI : compReq E EC R.init ≤ rc.init.room)
    (hReqP : compReq E EC R.handlePre ≤ rc.pre.room)
    (hReqC : compReq E EC R.chDone ≤ rc.cd.room)
    (hReqR : compReq E EC R.resume ≤ rc.res.room)
    (hReqO : compReq E EC R.handlePost ≤ rc.post.room)
    (hReqF : compReq E EC R.finish ≤ rc.fin.room)
    (hDSI : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
      (Bmult * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
      (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 q₁ p.2 q.2))
    (hDSP : ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
      DesSerOKG I w M enc A rc.pre (compilePhase w E EC rc.pre R.handlePre)
        (compLen E EC R.handlePre) (Bmult * R.handlePre.cost + rc.pre.xMax) snap (ws.game.encQ t)
        R.handlePre (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) id
        (Computational.Proofs.WordRAM.Compile.TwoStage.PreRel R t ws.game ws.cCh (Inv1 n) InvP))
    (hDSC : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
      DesSerOKG I w M enc A rc.cd (compilePhase w E EC rc.cd R.chDone) (compLen E EC R.chDone)
        (Bmult * R.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode b) R.chDone
        (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
        (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ Inv2 q₂ p.2 s))
    (hDSR : ∀ snap pv s (t : κ) y, Q_in t → YOK y → InvP snap pv s → ReachP pv s →
      DesSerOKG I w M enc A rc.res (compilePhase w E EC rc.res R.resume) (compLen E EC R.resume)
        (Bmult * R.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) R.resume
        (.cons s (.cons pv (.cons y .nil)) : Env [R.σ, R.π, rIn2]) (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2))
    (hDSO : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
      DesSerOKG I w M enc A rc.post (compilePhase w E EC rc.post R.handlePost)
        (compLen E EC R.handlePost) (Bmult * R.handlePost.cost + rc.post.xMax) snap (ws.game.encQ t)
        R.handlePost (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q])
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2))
    (hDSF : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
      DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
        (Bmult * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b ++ ws.cIn₂.encode y) R.finish
        (.cons s (.cons b (.cons y .nil)) : Env [R.σ, aOut, rIn2]) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (hSA : ∀ (g : I.Tag) (q : (I.dom g).denote) (y : (I.cod g).denote),
      ShortAnsAt (wireSpec I) ansB ⟨g, q⟩ y → A g q y)
    -- Static 6-phase `descBits` & `queries` bounds:
    (hN : 15 ≤ N) (hwN : w ≤ N) (hC52 : 52 ≤ C)
    (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hpre : ∀ pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ Wp ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hfr : (rc.init.dst + compReq E EC R.init ≤ N ∧ rc.init.pre.length + compLen E EC R.init ≤ N) ∧
      (rc.pre.dst + compReq E EC R.handlePre ≤ N ∧ rc.pre.pre.length + compLen E EC R.handlePre ≤ N) ∧
      (rc.cd.dst + compReq E EC R.chDone ≤ N ∧ rc.cd.pre.length + compLen E EC R.chDone ≤ N) ∧
      (rc.res.dst + compReq E EC R.resume ≤ N ∧ rc.res.pre.length + compLen E EC R.resume ≤ N) ∧
      (rc.post.dst + compReq E EC R.handlePost ≤ N ∧ rc.post.pre.length + compLen E EC R.handlePost ≤ N) ∧
      (rc.fin.dst + compReq E EC R.finish ≤ N ∧ rc.fin.pre.length + compLen E EC R.finish ≤ N))
    (hDesc : phaseDescCap N cP C Wp (compSize R.init) (compOpW opW R.init) +
      phaseDescCap N cP C Wp (compSize R.handlePre) (compOpW opW R.handlePre) +
      phaseDescCap N cP C Wp (compSize R.chDone) (compOpW opW R.chDone) +
      phaseDescCap N cP C Wp (compSize R.resume) (compOpW opW R.resume) +
      phaseDescCap N cP C Wp (compSize R.handlePost) (compOpW opW R.handlePost) +
      phaseDescCap N cP C Wp (compSize R.finish) (compOpW opW R.finish) ≤ descCap)
    (hQI : R.init.queries (fun _ => 1) (fun _ => 0) ≤ qI)
    (hQP : R.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ qP)
    (hQC : R.chDone.queries (fun _ => 1) (fun _ => 0) ≤ qC)
    (hQR : R.resume.queries (fun _ => 1) (fun _ => 0) ≤ qR)
    (hQO : R.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ qO)
    (hQF : R.finish.queries (fun _ => 1) (fun _ => 0) ≤ qF) :
    RAMRed2Bundle Bmult w M A Q_in YOK E EC R rc ws Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x
      descCap qI qP qC qR qO qF ansB := by
  have hReach : ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x :=
    { rInit := hAutoI.toGsuppPost hEnvI hSatI hRelI
      rPre := fun n s hn hs t ht =>
        let ⟨hE, hS, hR⟩ := hInP n s t hn hs ht
        (hAutoP n hn).toGsuppPost hE hS hR
      rCD := hRCD
      rRes := fun pv s hs y hy =>
        let ⟨hE, hS, hR⟩ := hInR pv s y hs hy
        hAutoR.toGsuppPost hE hS hR
      rPost := fun n s hn hs t ht =>
        let ⟨hE, hS, hR⟩ := hInO n s t hn hs ht
        (hAutoO n hn).toGsuppPost hE hS hR }
  have hHoles : RedHoles2NYB Bmult w M enc A Q_in YOK E EC R rc ws Inv1 Inv2 InvP
      Reach1 Reach2 ReachP q₁ q₂ x :=
    { extOK := hExtOK
      gen := hGen
      xInit := hXInit
      xPre := hXPre
      xCD := hXCD
      xRes := hXRes
      xPost := hXPost
      xFin := hXFin
      reqInit := hReqI
      reqPre := hReqP
      reqCD := hReqC
      reqRes := hReqR
      reqPost := hReqO
      reqFin := hReqF
      dsInit := hDSI
      dsPre := hDSP
      dsCD := hDSC
      dsRes := hDSR
      dsPost := hDSO
      dsFin := hDSF
      fitsInit := hAutoI.toCompFitsW hEnvI hSatI hRelI
      fitsPre := fun n t _ s ht hn _ hs =>
        let ⟨hE, hS, hR⟩ := hInP n s t hn hs ht
        (hAutoP n hn).toCompFitsW hE hS hR
      fitsCD := fun n _ s b hn _ hs =>
        let ⟨hE, hS, hR⟩ := hInC n s b hn hs
        (hAutoC n hn).toCompFitsW hE hS hR
      fitsRes := fun _ pv s y hy _ hs =>
        let ⟨hE, hS, hR⟩ := hInR pv s y hs hy
        hAutoR.toCompFitsW hE hS hR
      fitsPost := fun n t _ s ht hn _ hs =>
        let ⟨hE, hS, hR⟩ := hInO n s t hn hs ht
        (hAutoO n hn).toCompFitsW hE hS hR
      fitsFin := fun n _ s b y hy hn _ hs =>
        let ⟨hE, hS, hR⟩ := hInF n s b y hn hs hy
        (hAutoF n hn).toCompFitsW hE hS hR
      reach := hReach }
  have hAnsOpt : AnswersInOpt (liftImpl (restrictAnsAt (spec := wireSpec I) ansB)) A :=
    answersInOpt_liftImpl _ A (answersIn_restrictAnsAt I ansB A hSA)
  have hDescEq : (compileRed2B Bmult w E EC R rc).descBits = (compileRed2 w E EC R rc).descBits := rfl
  have hBits := (compileRed2_descBits_le_phases_op E EC R rc hN hwN hC52 hEW hECW hEL hECL
    hpre hfr).trans hDesc
  exact
    { descBitsLe := hDescEq ▸ hBits
      reachOK := hReach
      stage1CoupOnAns := fun Adv hAdv =>
        compileRed2B_eval1Kernel_coup_optNQ R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x
          hHoles hB hw (liftImpl (restrictAnsAt (spec := wireSpec I) ansB)) hAnsOpt Adv hAdv
      stage2EqOnAns := fun mid m hm y hy => by
        have hC := (compileRed2B_eval2_eq_atQY R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x
          hHoles hB hw hbr₂ (liftImpl (restrictAnsAt (spec := wireSpec I) ansB)) hAnsOpt
          mid m hm y hy).eq
        rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
        exact optionT_lift_inj ws.cOut.defaultVal hC
      qBoundInit := (wireEval_isQueryBoundP_right R.init (.cons x .nil)).mono hQI
      qBoundPre := fun s t =>
        (wireEval_isQueryBoundP_right R.handlePre (.cons s (.cons (Cd.qenc t) .nil))).mono hQP
      qBoundCD := fun s b =>
        (wireEval_isQueryBoundP_right R.chDone (.cons s (.cons b .nil))).mono hQC
      qBoundRes := fun s pv y =>
        (wireEval_isQueryBoundP_right R.resume (.cons s (.cons pv (.cons y .nil)))).mono hQR
      qBoundPost := fun s t =>
        (wireEval_isQueryBoundP_right R.handlePost (.cons s (.cons (Cd.qenc t) .nil))).mono hQO
      qBoundFin := fun s b y =>
        (wireEval_isQueryBoundP_right R.finish (.cons s (.cons b (.cons y .nil)))).mono hQF }

end Red2Master

end Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.MasterCert
