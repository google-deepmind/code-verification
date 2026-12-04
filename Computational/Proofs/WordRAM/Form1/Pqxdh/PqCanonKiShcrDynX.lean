/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Query-Conditioned `PhaseOKG` Congruence & `(k, rem)`-Indexed 2-Stage Kernel Coupling (`PqCanonKiShcrDynX`, L5)

Untrusted proof module (`std3` axioms only). Bridges `PqCanonTouchedAt` (`nativeAnsA keyIndAnsCap`
per-kind `PhaseOKG ∧ touched < canonSpace`) simultaneously to:
1. **Leaf `#3` (`PQ-KI-RES-shcr`):** `KiShcrPhaseFacts`, `Arm2RunFactsQ`, `Arm2HonestFactsQ`, and
   `Arm2ChainHonest` at `Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap`; and
2. **Leaf `#13` (`PQ-KI-SIM-shcr`) + SC7p `ki_shcr_queryCaps_of_kernelSim2`:** `KernelSim2` on
   `clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)` at `Ans := keyIndNativePrimAns keyIndAnsCap` and
   `YOK := fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n` under
   `AdvGameBounded`, working identically across **both** Regime A (`w = 64`) and Regime B (`w = 192`)
   without uniform-fuel overflow!
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec GameWireCodec RAMMacros RAMProgram RAMSnapshot RAMTransducerMid
  TwoStageRAMTransducer TwoStageWireSpec WireCodec evalRAMPhase runRAMHandleLoop runRAMStage1Loop
  stepFuel)
open _root_.ReductionDsl (Comp Env GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty foldML
  iterM pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes QueryBudget Setup keyIndSpec primSpec)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (keyIndGame shcrWire)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit phaseOKG_coup run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt answersInOpt_liftImpl
  compileRed2B coup_opt_of_implA)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp guardRun numRegs
  wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel mkTwoStage optionT_lift_inj'
  runRAMHandleLoop_inl' runRAMHandleLoop_inr_succ runRAMHandleLoop_inr_zero runRAMHandleLoop_pure'
  runRAMStage1Loop_inl runRAMStage1Loop_inr_succ runRAMStage1Loop_inr_zero runRAMStage1Loop_pure
  wireChDone wireEval1 wireEval2 wireRun1 wireRun1_inl wireRun1_inr_succ wireRun1_inr_zero
  wireRun1_pure wireRunFuel wireRunFuel_inl wireRunFuel_inr_succ wireRunFuel_inr_zero
  wireRunFuel_pure)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
export Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore (isGameKindB
  kernelSim2_withKindFuels2_coupKR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 pqAuthPrimWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim
  wireEval_queriesWithin_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (guardedQueriesWithin_of_compOK_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (arm2T phaseOKG_map_id
  phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (Arm2PhaseFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndHeadlineReds canonKeyIndHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag
  keyIndNativePrimAns_iff_nativeAnsA kiShcrWS kiShcr_hw0 queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonKiShcrHNatRC2Of keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)

/-! ## 1. `QueriesIn` Answer-Guard Equivalence (`nativeAnsA` ↔ `keyIndNativePrimAns`) -/

section GuardCongr

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T}

private theorem compQFit_of_queriesIn {U : I.Tag → Prop} (A : AnsPred I) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (cm : Comp O I Γ t),
      QueriesIn U cm → ∀ (ρ : Env Γ), compQFit A (fun g _ => U g) cm ρ
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, hU, _ => hU
  | _, _, .bind c k, hU, ρ =>
    ⟨compQFit_of_queriesIn A c hU.1 ρ, fun x _ => compQFit_of_queriesIn A k hU.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, hU, ρ => by
    simp only [compQFit]
    split <;> [exact compQFit_of_queriesIn A c hU.1 ρ; exact compQFit_of_queriesIn A d hU.2 ρ]
  | _, _, .caseOpt e n s, hU, ρ => by
    simp only [compQFit]
    cases e.eval ρ <;> [exact compQFit_of_queriesIn A n hU.1 ρ;
      exact compQFit_of_queriesIn A s hU.2 (.cons _ ρ)]
  | _, _, .caseSum e l r, hU, ρ => by
    simp only [compQFit]
    cases e.eval ρ <;> [exact compQFit_of_queriesIn A l hU.1 (.cons _ ρ);
      exact compQFit_of_queriesIn A r hU.2 (.cons _ ρ)]
  | _, _, .iter _ _ body, hb, ρ =>
    fun _ _ a _ => compQFit_of_queriesIn A body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ =>
    fun x _ => compQFit_of_queriesIn A p hp (.cons x ρ)
  | _, _, .anyM _ _ p, hp, ρ =>
    fun x _ => compQFit_of_queriesIn A p hp (.cons x ρ)
  | _, _, .mapM _ _ f, hf, ρ =>
    fun x _ => compQFit_of_queriesIn A f hf (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, hp, ρ =>
    fun x _ => compQFit_of_queriesIn A p hp (.cons x ρ)
  | _, _, .foldM _ _ _ f, hf, ρ =>
    fun _ _ x _ acc _ => compQFit_of_queriesIn A f hf (.cons x (.cons acc ρ))

open Classical in
private theorem ansGuard_run_congr {U : I.Tag → Prop} {A₁ A₂ : AnsPred I}
    (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y) (wt : I.Tag → ℕ) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ rem, WireQueriesWithin I (fun g _ => U g) wt (simulateQ (ansGuard I A₁) oa).run rem →
      (simulateQ (ansGuard I A₁) oa).run = (simulateQ (ansGuard I A₂) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; rfl
  | query_bind q mx ih =>
    intro rem h
    rcases q with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl] at h ⊢
      rw [run_simulateQ_ansGuard_inl]
      simp only [WireQueriesWithin, construct_query_bind] at h
      exact bind_congr fun v => ih v rem (h v)
    · rw [run_simulateQ_ansGuard_inr] at h ⊢
      rw [run_simulateQ_ansGuard_inr]
      simp only [WireQueriesWithin, construct_query_bind] at h
      obtain ⟨_, hUg, hy⟩ := h
      refine bind_congr fun y => ?_
      have hy' := hy y
      have hiff := hA g hUg x y
      by_cases h1 : A₁ g x y
      · have h2 : A₂ g x y := hiff.mp h1
        rw [ite_eq_left h1] at hy'
        rw [ite_eq_left h1, ite_eq_left h2]
        exact ih y _ hy'
      · have h2 : ¬ A₂ g x y := fun h' => h1 (hiff.mpr h')
        rw [ite_eq_right h1, ite_eq_right h2]

/-- **`ansGuard` simulation equality on `QueriesIn U cm`** whenever `A₁` and `A₂` agree on `U`. -/
theorem sim_ansGuard_wireEval_congr {U : I.Tag → Prop} {A₁ A₂ : AnsPred I}
    (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y) {Γ : List (Ty S_sig)} {t : Ty S_sig}
    (cm : Comp O I Γ t) (hU : QueriesIn U cm) (ρ : Env Γ) :
    (simulateQ (ansGuard I A₁) (wireEval cm ρ)).run =
      (simulateQ (ansGuard I A₂) (wireEval cm ρ)).run :=
  ansGuard_run_congr hA (fun _ => 0) (wireEval cm ρ) 0
    (wireEval_queriesWithin_zero A₁ (fun g _ => U g) cm ρ (compQFit_of_queriesIn A₁ cm hU ρ))

/-- **`gsupp` equality on `QueriesIn U cm`** whenever `A₁` and `A₂` agree on `U`. -/
theorem gsupp_congr_queriesIn {U : I.Tag → Prop} {A₁ A₂ : AnsPred I}
    (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y) {Γ : List (Ty S_sig)} {t : Ty S_sig}
    (cm : Comp O I Γ t) (hU : QueriesIn U cm) (ρ : Env Γ) :
    gsupp I A₁ (wireEval cm ρ) = gsupp I A₂ (wireEval cm ρ) := by
  ext v
  simp only [gsupp, Set.mem_ofPred_eq, sim_ansGuard_wireEval_congr hA cm hU ρ]

private theorem sim_ansGuard_iterM_eq {α : Type} (A₁ A₂ : AnsPred I)
    (f : α → OracleComp (unifSpec + wireSpec I) α)
    (hf : ∀ a, (simulateQ (ansGuard I A₁) (f a)).run = (simulateQ (ansGuard I A₂) (f a)).run) :
    ∀ (n : ℕ) (a : α),
      (simulateQ (ansGuard I A₁) (iterM f n a)).run =
        (simulateQ (ansGuard I A₂) (iterM f n a)).run
  | 0, _ => rfl
  | n + 1, a => by
    simp only [iterM, simulateQ_bind, OptionT.run_bind]
    rw [hf a]
    refine bind_congr fun o => ?_
    rcases o with _ | x <;> [rfl; exact sim_ansGuard_iterM_eq A₁ A₂ f hf n x]

private theorem sim_ansGuard_foldML_eq {α β : Type} (A₁ A₂ : AnsPred I)
    (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ x b, (simulateQ (ansGuard I A₁) (f x b)).run =
      (simulateQ (ansGuard I A₂) (f x b)).run) :
    ∀ (xs : List α) (b : β),
      (simulateQ (ansGuard I A₁) (foldML f b xs)).run =
        (simulateQ (ansGuard I A₂) (foldML f b xs)).run
  | [], _ => rfl
  | x :: xs, b => by
    simp only [foldML, simulateQ_bind, OptionT.run_bind]
    rw [hf x b]
    refine bind_congr fun o => ?_
    rcases o with _ | b' <;> [rfl; exact sim_ansGuard_foldML_eq A₁ A₂ f hf xs b']

/-- **`compFitsW` equivalence on `QueriesIn U cm`** whenever `A₁` and `A₂` agree on `U`. -/
theorem compFitsW_congr_queriesIn {w : ℕ} {enc : (b : S_sig.Base) → S_sig.den b → List Bool}
    {U : I.Tag → Prop} {A₁ A₂ : AnsPred I}
    (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (cm : Comp O I Γ t),
      QueriesIn U cm → ∀ (ρ : Env Γ),
        compFitsW w enc A₁ cm ρ ↔ compFitsW w enc A₂ cm ρ
  | _, _, .ret _, _, _ => Iff.rfl
  | _, _, .sample _ _, _, _ => Iff.rfl
  | _, _, .query g e, hU, ρ => by
    simp only [compFitsW]
    exact and_congr_right fun _ => forall_congr' fun y => imp_congr_left (hA g hU (e.eval ρ) y)
  | _, _, .bind c k, hU, ρ => by
    simp only [compFitsW, gsupp_congr_queriesIn hA c hU.1 ρ]
    exact and_congr (compFitsW_congr_queriesIn hA c hU.1 ρ)
      (forall_congr' fun x => imp_congr_right fun _ =>
        and_congr_right fun _ => compFitsW_congr_queriesIn hA k hU.2 (.cons x ρ))
  | _, _, .ite _ c d, hU, ρ => by
    simp only [compFitsW]
    refine and_congr_right fun _ => ?_
    split <;> [exact compFitsW_congr_queriesIn hA c hU.1 ρ;
      exact compFitsW_congr_queriesIn hA d hU.2 ρ]
  | _, _, .caseOpt e n s, hU, ρ => by
    simp only [compFitsW]
    refine and_congr_right fun _ => ?_
    cases e.eval ρ <;> [exact compFitsW_congr_queriesIn hA n hU.1 ρ;
      exact compFitsW_congr_queriesIn hA s hU.2 (.cons _ ρ)]
  | _, _, .caseSum e l r, hU, ρ => by
    simp only [compFitsW]
    refine and_congr_right fun _ => ?_
    cases e.eval ρ <;> [exact compFitsW_congr_queriesIn hA l hU.1 (.cons _ ρ);
      exact compFitsW_congr_queriesIn hA r hU.2 (.cons _ ρ)]
  | _, _, .iter _ e body, hb, ρ => by
    simp only [compFitsW]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have hiter : ∀ m a,
        (simulateQ (ansGuard I A₁) (iterM (fun z => wireEval body (.cons z ρ)) m a)).run =
        (simulateQ (ansGuard I A₂) (iterM (fun z => wireEval body (.cons z ρ)) m a)).run :=
      sim_ansGuard_iterM_eq A₁ A₂ _ (fun a => sim_ansGuard_wireEval_congr hA body hb (.cons a ρ))
    refine forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun a => ?_
    simp only [gsupp, Set.mem_ofPred_eq, hiter k (e.eval ρ)]
    exact imp_congr_right fun _ => and_congr_right fun _ =>
      compFitsW_congr_queriesIn hA body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ => by
    simp only [compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ => compFitsW_congr_queriesIn hA p hp (.cons x ρ)
  | _, _, .anyM _ _ p, hp, ρ => by
    simp only [compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ => compFitsW_congr_queriesIn hA p hp (.cons x ρ)
  | _, _, .mapM _ _ f, hf, ρ => by
    simp only [compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ => compFitsW_congr_queriesIn hA f hf (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, hp, ρ => by
    simp only [compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ =>
        and_congr (compFitsW_congr_queriesIn hA p hp (.cons x ρ)) Iff.rfl
  | _, _, .foldM _ _ z f, hf, ρ => by
    simp only [compFitsW]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hfold := fun xs => sim_ansGuard_foldML_eq A₁ A₂
      (fun x b => wireEval f (.cons x (.cons b ρ)))
      (fun x b => sim_ansGuard_wireEval_congr hA f hf (.cons x (.cons b ρ))) xs (z.eval ρ)
    refine forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun x =>
      imp_congr_right fun _ => forall_congr' fun acc => ?_
    simp only [gsupp, Set.mem_ofPred_eq, hfold]
    exact imp_congr_right fun _ => and_congr_right fun _ =>
      compFitsW_congr_queriesIn hA f hf (.cons x (.cons acc ρ))

section PhaseCongr

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Full `PhaseOKG` transfer across `A₁ ↔ A₂` on `QueriesIn U cm`!** -/
theorem phaseOKG_congr_queriesIn {w : ℕ} {M : RAMMacros}
    {enc : (b : S_sig.Base) → S_sig.den b → List Bool}
    {U : I.Tag → Prop} {A₁ A₂ : AnsPred I}
    (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y)
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} {cm : Comp O I Γ t} (hU : QueriesIn U cm)
    {ρ : Env Γ} {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc A₁ p fuel snap bs cm ρ m Rel) :
    PhaseOKG w M enc A₂ p fuel snap bs cm ρ m Rel := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  have hfits₂ := (compFitsW_congr_queriesIn hA cm hU ρ).mp hfits
  have hok₂ : CompOKG w M enc A₂ p lP lB cm offs dst room time := by
    intro ρ' hb'
    obtain ⟨F, hEq₁, hJ₁⟩ := hok ρ' hb'
    have hGQ := wireEval_queriesWithin A₁ (fun g _ => U g) (fun _ => 1) (fun _ => 0) cm ρ'
      (compQFit_of_queriesIn A₁ cm hU ρ')
    refine ⟨F, fun c => ?_, ?_⟩
    · have hWF : GuardedQueriesWithin I A₁ (fun g _ => U g) (fun _ => 1)
          (cm.queries (fun _ => 1) (fun _ => 0)) (F c) :=
        guardedQueriesWithin_of_compOK_eq (hEq₁ c) hGQ
      have hF_eq := ansGuard_run_congr hA (fun _ => 1) (F c) _ hWF
      have hW_eq := sim_ansGuard_wireEval_congr hA cm hU ρ'
      dsimp only [guardRun, wireEvalA] at hEq₁ ⊢
      rw [← hF_eq, ← hW_eq]
      exact hEq₁ c
    · exact hJ₁.mono
        (fun _ hc => ⟨hc.1, (compFitsW_congr_queriesIn hA cm hU ρ').mpr hc.2⟩)
        (fun _ _ _ _ hd => ⟨hd.1, (gsupp_congr_queriesIn hA cm hU ρ').subset hd.2⟩)
        le_rfl
  refine ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits₂, hok₂, hS, hhalt, hF, fun v c' hpc hFD hv => ?_⟩
  rw [← gsupp_congr_queriesIn hA cm hU ρ] at hv
  exact hsuf v c' hpc hFD hv

end PhaseCongr

end GuardCongr

/-- Specialization to `kiPrJ w hw0`: on any `cm` with `QueriesIn (KiPrimInlTag tightWidths) cm`,
`PhaseOKG` at `pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap` transfers immediately to
`keyIndNativePrimAns keyIndAnsCap`! -/
theorem phaseOKG_kiShcr_to_keyIndAns {w : ℕ} (hw0 : 0 < w)
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t)
    (hU : QueriesIn (KiPrimInlTag tightWidths) cm)
    {ρ : Env Γ} {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : letI := (kiPrWS w hw0).domCodec
      letI := (kiPrWS w hw0).pairCodec
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) p fuel snap bs cm ρ m Rel) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
      (keyIndNativePrimAns keyIndAnsCap) p fuel snap bs cm ρ m Rel := by
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  exact phaseOKG_congr_queriesIn (I := kiPrJ w hw0)
    (fun g hg x y => (keyIndNativePrimAns_iff_nativeAnsA hg x y).symm) hU h

/-! ## 3. Strengthened Phase Bundle `KiShcrStrongPhases` (Simultaneously Feeding `#3` and `#13`) -/

/-- **Strengthened `(k, rem)`-indexed per-phase `PhaseOKG` bundle for `canonKiShcrHR2`** at
`Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap`, parameterized in `hw0 : 0 < w`, the transducer
wire parameter `n` (so `x₁` and `x₂` have bit-length `≤ keyIndNIO n` and the transducer is compiled
at `n`), and an independent game-query bit-length cap `nQ` (`((keyIndGame S).encQ t).length ≤ nQ`).
Instantiating `nQ := min n ramWireMax` yields zero-`n ≤ ramWireMax` `#13` and `#3` theorems across
**both** Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`), while specializing
`nQ = n` under `n ≤ ramWireMax` recovers `KiShcrPhaseFacts` definitionally! -/
structure KiShcrStrongPhasesQAt (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw0 : 0 < w) (n nQ : ℕ) where
  Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs →
    (canonKiShcrHR2 S b w hw0).σ.denote → Prop
  Reach₁ : ℕ → (Fin 2 → ℕ) → (canonKiShcrHR2 S b w hw0).σ.denote → Prop
  InvD : Bool → RAMSnapshot numRegs →
    (canonKiShcrHR2 S b w hw0).σ.denote → Prop
  ReachD : Bool → (canonKiShcrHR2 S b w hw0).σ.denote → Prop
  InvP : (Fin 2 → ℕ) → (keyIndSpec S).Domain → RAMSnapshot numRegs →
    (canonKiShcrHR2 S b w hw0).π.denote →
    (canonKiShcrHR2 S b w hw0).σ.denote → Prop
  ReachP : (Fin 2 → ℕ) → (keyIndSpec S).Domain →
    (canonKiShcrHR2 S b w hw0).π.denote →
    (canonKiShcrHR2 S b w hw0).σ.denote → Prop
  Inv₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs →
    (canonKiShcrHR2 S b w hw0).σ.denote → Prop
  Reach₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) →
    (canonKiShcrHR2 S b w hw0).σ.denote → Prop
  init :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
    ∀ x, ((shcrWire (keyIndGame S)).cIn₁.encode x).length ≤ keyIndNIO n →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        T.initP T.tInit (RAMSnapshot.empty numRegs) ((shcrWire (keyIndGame S)).cIn₁.encode x)
        (canonKiShcrHR2 S b w hw0).init (.cons x .nil) id
        (fun (p : List Bool × RAMSnapshot numRegs)
            (q : Unit × (canonKiShcrHR2 S b w hw0).σ.denote) =>
          (shcrWire (keyIndGame S)).cAIn.decodeOut p.1 = q.1 ∧
            Inv₁ b.q_total (keyIndKindCounts b) p.2 q.2)
  reachInit :
    ∀ x, ((shcrWire (keyIndGame S)).cIn₁.encode x).length ≤ keyIndNIO n →
      ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).init (.cons x .nil)),
        Reach₁ b.q_total (keyIndKindCounts b) v.2
  cd :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
    ∀ k rem snap s, Inv₁ k rem snap s → Reach₁ k rem s → ∀ c : Bool,
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        T.chDoneP T.tCD snap ((shcrWire (keyIndGame S)).cAOut.encode c)
        (canonKiShcrHR2 S b w hw0).chDone (.cons s (.cons c .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (c' : Bytes) =>
          (shcrWire (keyIndGame S)).cCh.decodeOut p.1 = c' ∧ InvD c p.2 s)
  reachCD :
    ∀ k rem s (c : Bool), Reach₁ k rem s →
      ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).chDone (.cons s (.cons c .nil))),
        ReachD c s
  done :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
    ∀ c snap s, InvD c snap s → ReachD c s → ∀ x₂ : Bytes × Bytes,
      ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        T.finishP T.tFin snap
        ((shcrWire (keyIndGame S)).cAOut.encode c ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)
        (canonKiShcrHR2 S b w hw0).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
          (shcrWire (keyIndGame S)).cOut.decodeOut p.1 = o)
  pre :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
    ∀ k rem snap s (t : (keyIndSpec S).Domain) (kk : Fin 2),
      (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
      Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        T.handlePreP (stepFuel w T.tPre T.tPreK (keyIndGame S) t) snap ((keyIndGame S).encQ t)
        (canonKiShcrHR2 S b w hw0).handlePre
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
        (PreRel (canonKiShcrHR2 S b w hw0) t (keyIndGame S)
          (shcrWire (keyIndGame S)).cCh
          (Inv₁ k (Function.update rem kk (rem kk - 1)))
          (InvP (Function.update rem kk (rem kk - 1)) t))
  reachPre :
    ∀ k rem s (t : (keyIndSpec S).Domain) (kk : Fin 2),
      (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
      Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePre
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        match v with
        | .inl (_, s') => Reach₁ k (Function.update rem kk (rem kk - 1)) s'
        | .inr (_, pv, s') => ReachP (Function.update rem kk (rem kk - 1)) t pv s'
  res :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
    ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        T.resumeP T.tRes snap ((shcrWire (keyIndGame S)).cIn₂.encode x₂)
        (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons x₂ .nil)))
        (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs)
            (q : (keyIndSpec S).Range t × (canonKiShcrHR2 S b w hw0).σ.denote) =>
          (keyIndGame S).decR t p.1 = q.1 ∧ Inv₂ x₂ b.q_total rem p.2 q.2)
  reachRes :
    ∀ rem t pv s, ReachP rem t pv s →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n →
      ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).resume
          (.cons s (.cons pv (.cons x₂ .nil)))),
        Reach₂ x₂ b.q_total rem v.2
  postFin :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
    ∀ x₂ k rem snap s, Inv₂ x₂ k rem snap s → Reach₂ x₂ k rem s → ∀ c : Bool,
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        T.finishP T.tFin snap
        ((shcrWire (keyIndGame S)).cAOut.encode c ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)
        (canonKiShcrHR2 S b w hw0).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
          (shcrWire (keyIndGame S)).cOut.decodeOut p.1 = o)
  post :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0)
      (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
      (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
    ∀ x₂ k rem snap s (t : (keyIndSpec S).Domain) (kk : Fin 2),
      (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
      Inv₂ x₂ (k + 1) rem snap s → Reach₂ x₂ (k + 1) rem s →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        T.handlePostP (stepFuel w T.tPost T.tPostK (keyIndGame S) t) snap ((keyIndGame S).encQ t)
        (canonKiShcrHR2 S b w hw0).handlePost
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
        (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs)
            (q : (keyIndSpec S).Range t × (canonKiShcrHR2 S b w hw0).σ.denote) =>
          (keyIndGame S).decR t p.1 = q.1 ∧
            Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) p.2 q.2)
  reachPost :
    ∀ x₂ k rem s (t : (keyIndSpec S).Domain) (kk : Fin 2),
      (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
      Reach₂ x₂ (k + 1) rem s →
      ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePost
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) v.2

/-- Canonical specialization of `KiShcrStrongPhasesQAt` at `hw0 := kiShcr_hw0 hw`. -/
abbrev KiShcrStrongPhasesQ (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n nQ : ℕ) :=
  KiShcrStrongPhasesQAt S b hw (kiShcr_hw0 hw) n nQ

/-- Every `KeyIndQuery S` has `(keyIndGame S).kind t < 2`. -/
theorem keyIndGame_kind_lt_two (S : Setup) (t : (keyIndSpec S).Domain) :
    (keyIndGame S).kind t < 2 :=
  (SignalPqxdh.Security.keyIndQueryKind t).isLt

private theorem arm2T_kiShcr_proof_irrel (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles.KeyIndNatFuels)
    (h1 h2 : 0 < w) :
    arm2T 35 w (pqEMF w) (pqECNatAuthPrim w h1 keyIndAnsCap) (canonKiShcrHR2 S b w h1)
      (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost =
    arm2T 35 w (pqEMF w) (pqECNatAuthPrim w h2 keyIndAnsCap) (canonKiShcrHR2 S b w h2)
      (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost := by
  cases Subsingleton.elim h1 h2; rfl

private theorem keyIndPqMFRedsOf_shcr_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles.KeyIndNatFuels)
    (hw0 : 0 < w) :
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles.keyIndPqMFRedsOf S b hw n F).shcr =
      arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
        (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b hw n F)
        F.shcrKsPre F.shcrKsPost :=
  arm2T_kiShcr_proof_irrel S b hw n F _ hw0

private theorem canonKiShcrHR2_eq_reSamp (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    canonKiShcrHR2 S b w hw0 =
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
        (canonAuthPrimR2 tightWidths
          (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)))) := rfl

/-- **Abstract `R0`-parametric `KernelSim2` closer for `canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0)`:**
keeps the raw 2-stage reduction `R0`, its canonical/re-sampled wrapper `Rd'`, the compiled
transducer `TR`, and the sampler `f'` **completely abstract** so `subst` and `QueriesIn` run on a
1-node variable `R0` in O(1) heartbeats, and concrete callers instantiate `R0` by direct pointer
matching with zero kernel `whnf` on the 50,000-node AST! -/
theorem kernelSim2_canonKiPrim_abstract {S : Setup} {b : QueryBudget} {w : ℕ}
    (hw0 : 0 < w) {n nQ : ℕ}
    (R0 : TwoStageCostedReduction pqAtomicOps _root_.ReductionDsl.pqPrimIface (keyIndSpec S)
      (pqKeyIndCodec S) (.prod (_root_.SignalPqxdh.Costed.PB 1568)
        (_root_.SignalPqxdh.Costed.PB 3168)) .unit .bool (_root_.SignalPqxdh.Costed.PB 1568)
      (.prod (_root_.SignalPqxdh.Costed.PB 32) (_root_.SignalPqxdh.Costed.PB 1568))
      (_root_.SignalPqxdh.Costed.PB 1568))
    (Rd' : TwoStageCostedReduction pqAtomicOps (kiPrJ w hw0) (keyIndSpec S)
      (pqKeyIndCodec S) (.prod (_root_.SignalPqxdh.Costed.PB 1568)
        (_root_.SignalPqxdh.Costed.PB 3168)) .unit .bool (_root_.SignalPqxdh.Costed.PB 1568)
      (.prod (_root_.SignalPqxdh.Costed.PB 32) (_root_.SignalPqxdh.Costed.PB 1568))
      (_root_.SignalPqxdh.Costed.PB 1568))
    (hRd : Rd' = Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
      (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0)))
    (rc : RedCode2) (ksPre ksPost : List ℕ)
    (TR : TwoStageRAMTransducer)
    (hTR : TR = arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) Rd' rc ksPre ksPost)
    (f' : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn pqAuthPrimIface)
    (hf' : f' = pqBaseSampFn w hw0)
    (Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₁ : ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (InvD : Bool → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (ReachD : Bool → Rd'.σ.denote → Prop)
    (InvP : (Fin 2 → ℕ) → (keyIndSpec S).Domain → RAMSnapshot numRegs →
      Rd'.π.denote → Rd'.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → (keyIndSpec S).Domain → Rd'.π.denote → Rd'.σ.denote → Prop)
    (Inv₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd'.σ.denote → Prop)
    (Reach₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) → Rd'.σ.denote → Prop)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (x₁ : Bytes × Bytes)
    (hInit : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) Rd' rc ksPre ksPost
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
        (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        T.initP T.tInit (RAMSnapshot.empty numRegs) ((shcrWire (keyIndGame S)).cIn₁.encode x₁)
        Rd'.init (.cons x₁ .nil) id
        (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × Rd'.σ.denote) =>
          (shcrWire (keyIndGame S)).cAIn.decodeOut p.1 = q.1 ∧
            Inv₁ b.q_total (keyIndKindCounts b) p.2 q.2))
    (rInit : ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval Rd'.init (.cons x₁ .nil)),
      Reach₁ b.q_total (keyIndKindCounts b) v.2)
    (hPre : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) Rd' rc ksPre ksPost
      ∀ k rem snap s (t : (keyIndSpec S).Domain) (kk : Fin 2),
        (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
        Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
        PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
          (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          T.handlePreP (stepFuel w T.tPre T.tPreK (keyIndGame S) t) snap ((keyIndGame S).encQ t)
          Rd'.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
          (PreRel Rd' t (keyIndGame S) (shcrWire (keyIndGame S)).cCh
            (Inv₁ k (Function.update rem kk (rem kk - 1)))
            (InvP (Function.update rem kk (rem kk - 1)) t)))
    (rPre : ∀ k rem s (t : (keyIndSpec S).Domain) (kk : Fin 2),
      (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
      Reach₁ (k + 1) rem s →
      ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          (wireEval Rd'.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        match v with
        | .inl (_, s') => Reach₁ k (Function.update rem kk (rem kk - 1)) s'
        | .inr (_, pv, s') => ReachP (Function.update rem kk (rem kk - 1)) t pv s')
    (hCD : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) Rd' rc ksPre ksPost
      ∀ k rem snap s, Inv₁ k rem snap s → Reach₁ k rem s → ∀ c : Bool,
        PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
          (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          T.chDoneP T.tCD snap ((shcrWire (keyIndGame S)).cAOut.encode c)
          Rd'.chDone (.cons s (.cons c .nil)) id
          (fun (p : List Bool × RAMSnapshot numRegs) (c' : Bytes) =>
            (shcrWire (keyIndGame S)).cCh.decodeOut p.1 = c' ∧ InvD c p.2 s))
    (rCD : ∀ k rem s (c : Bool), Reach₁ k rem s →
      ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          (wireEval Rd'.chDone (.cons s (.cons c .nil))),
        ReachD c s)
    (hDone : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) Rd' rc ksPre ksPost
      ∀ c snap s, InvD c snap s → ReachD c s → ∀ x₂ : Bytes × Bytes,
        ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n →
        PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
          (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          T.finishP T.tFin snap
          ((shcrWire (keyIndGame S)).cAOut.encode c ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)
          Rd'.finish (.cons s (.cons c (.cons x₂ .nil))) id
          (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
            (shcrWire (keyIndGame S)).cOut.decodeOut p.1 = o))
    (hRes : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) Rd' rc ksPre ksPost
      ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s →
        ∀ x₂ : Bytes × Bytes, ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n →
        PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
          (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          T.resumeP T.tRes snap ((shcrWire (keyIndGame S)).cIn₂.encode x₂)
          Rd'.resume (.cons s (.cons pv (.cons x₂ .nil)))
          (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
          (fun (p : List Bool × RAMSnapshot numRegs) (q : (keyIndSpec S).Range t × Rd'.σ.denote) =>
            (keyIndGame S).decR t p.1 = q.1 ∧ Inv₂ x₂ b.q_total rem p.2 q.2))
    (rRes : ∀ rem t pv s, ReachP rem t pv s →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (keyIndGame S)).cIn₂.encode x₂).length ≤ keyIndNIO n →
      ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          (wireEval Rd'.resume (.cons s (.cons pv (.cons x₂ .nil)))),
        Reach₂ x₂ b.q_total rem v.2)
    (hPost : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) Rd' rc ksPre ksPost
      ∀ x₂ k rem snap s (t : (keyIndSpec S).Domain) (kk : Fin 2),
        (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
        Inv₂ x₂ (k + 1) rem snap s → Reach₂ x₂ (k + 1) rem s →
        PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
          (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          T.handlePostP (stepFuel w T.tPost T.tPostK (keyIndGame S) t) snap ((keyIndGame S).encQ t)
          Rd'.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
          (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
          (fun (p : List Bool × RAMSnapshot numRegs) (q : (keyIndSpec S).Range t × Rd'.σ.denote) =>
            (keyIndGame S).decR t p.1 = q.1 ∧
              Inv₂ x₂ k (Function.update rem kk (rem kk - 1)) p.2 q.2))
    (rPost : ∀ x₂ k rem s (t : (keyIndSpec S).Domain) (kk : Fin 2),
      (keyIndGame S).kind t = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ nQ →
      Reach₂ x₂ (k + 1) rem s →
      ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          (wireEval Rd'.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        Reach₂ x₂ k (Function.update rem kk (rem kk - 1)) v.2)
    (hPostFin : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) Rd' rc ksPre ksPost
      ∀ x₂ k rem snap s, Inv₂ x₂ k rem snap s → Reach₂ x₂ k rem s → ∀ c : Bool,
        PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc
          (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
          T.finishP T.tFin snap
          ((shcrWire (keyIndGame S)).cAOut.encode c ++ (shcrWire (keyIndGame S)).cIn₂.encode x₂)
          Rd'.finish (.cons s (.cons c (.cons x₂ .nil))) id
          (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
            (shcrWire (keyIndGame S)).cOut.decodeOut p.1 = o))
    (hFit : AllGameQueries (fun t => ((keyIndGame S).encQ t).length ≤ nQ) oa)
    (hrem0 : ∀ kk : Fin 2,
      IsQueryBoundP oa (isGameKindB (keyIndGame S) kk) (keyIndKindCounts b kk)) :
    KernelSim2 (pqAuthPrimWireSecW tightWidths) f'
      (keyIndNativePrimAns keyIndAnsCap)
      (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0))
      (fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n)
      (shcrWire (keyIndGame S)) TR w b.q_total oa x₁ := by
  subst hRd; subst hTR; subst hf'
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  have hQ_init : QueriesIn (KiPrimInlTag tightWidths)
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
        (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0))).init :=
    queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.init
  have hQ_pre : QueriesIn (KiPrimInlTag tightWidths)
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
        (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0))).handlePre :=
    queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.handlePre
  have hQ_cd : QueriesIn (KiPrimInlTag tightWidths)
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
        (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0))).chDone :=
    queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.chDone
  have hQ_res : QueriesIn (KiPrimInlTag tightWidths)
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
        (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0))).resume :=
    queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.resume
  have hQ_post : QueriesIn (KiPrimInlTag tightWidths)
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
        (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0))).handlePost :=
    queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.handlePost
  have hQ_fin : QueriesIn (KiPrimInlTag tightWidths)
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampR2 (pqBaseSampFn w hw0)
        (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0))).finish :=
    queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.finish
  have hgs_sub : ∀ {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ u) (hU : QueriesIn (KiPrimInlTag tightWidths) cm)
      (ρ : Env Γ) {v : u.denote},
      v ∈ gsupp (kiPrJ w hw0) (keyIndNativePrimAns keyIndAnsCap) (wireEval cm ρ) →
      v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ) :=
    fun {_} {_} cm hU ρ {_} hv =>
      (gsupp_congr_queriesIn (I := kiPrJ w hw0) (U := KiPrimInlTag tightWidths)
        (A₁ := keyIndNativePrimAns keyIndAnsCap) (A₂ := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (fun _ hg x y => keyIndNativePrimAns_iff_nativeAnsA hg x y) cm hU ρ).subset hv
  exact kernelSim2_withKindFuels2_coupKR
    (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
    (keyIndNativePrimAns keyIndAnsCap)
    (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0))
    _ rfl
    (fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n)
    (shcrWire (keyIndGame S)) (n := nQ) (keyIndKindCounts b)
    (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) rc ksPre ksPost
    (keyIndGame_kind_lt_two S)
    Inv₁ Reach₁ InvD ReachD InvP ReachP Inv₂ Reach₂ oa x₁
    (phaseOKG_kiShcr_to_keyIndAns hw0 _ hQ_init hInit)
    (fun v hv => rInit v (hgs_sub _ hQ_init _ hv))
    (fun k rem snap s t kk hk hr hqn hI hR =>
      phaseOKG_kiShcr_to_keyIndAns hw0 _ hQ_pre (hPre k rem snap s t kk hk hr hqn hI hR))
    (fun k rem s t kk hk hr hqn hR v hv => by
      have hr' := rPre k rem s t kk hk hr hqn hR v (hgs_sub _ hQ_pre _ hv)
      rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hr')
    (fun k rem snap s bb hI hR =>
      phaseOKG_kiShcr_to_keyIndAns hw0 _ hQ_cd (hCD k rem snap s hI hR bb))
    (fun k rem s bb hR v hv => rCD k rem s bb hR v (hgs_sub _ hQ_cd _ hv))
    (fun bb snap s hI hR y hy =>
      phaseOKG_kiShcr_to_keyIndAns hw0 _ hQ_fin (hDone bb snap s hI hR y hy))
    (fun rem t snap pv s hI hR y hy =>
      phaseOKG_kiShcr_to_keyIndAns hw0 _ hQ_res (hRes rem t snap pv s hI hR y hy))
    (fun rem t pv s hR y hy v hv => rRes rem t pv s hR y hy v (hgs_sub _ hQ_res _ hv))
    (fun y k rem snap s t kk hk hr hqn hI hR =>
      phaseOKG_kiShcr_to_keyIndAns hw0 _ hQ_post (hPost y k rem snap s t kk hk hr hqn hI hR))
    (fun y k rem s t kk hk hr hqn hR v hv =>
      rPost y k rem s t kk hk hr hqn hR v (hgs_sub _ hQ_post _ hv))
    (fun y k rem snap s hI hR bb =>
      phaseOKG_kiShcr_to_keyIndAns hw0 _ hQ_fin (hPostFin y k rem snap s hI hR bb))
    hFit hrem0

private theorem pqBaseSampFn_eq (w : ℕ) (h1 h2 : 0 < w) :
    pqBaseSampFn w h1 = pqBaseSampFn w h2 := rfl

private theorem headline_shcr_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (hw0 : 0 < w) :
    (canonKeyIndHeadlineReds S b w n).shcr =
      arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
        (canonKiShcrHR2 S b w hw0)
        (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
        (canonKeyIndHeadlineFuels S b n).shcrKsPre
        (canonKeyIndHeadlineFuels S b n).shcrKsPost := by
  rw [canonKeyIndHeadlineReds_of_ge64 S b hw n]
  exact keyIndPqMFRedsOf_shcr_eq S b hw n (canonKeyIndHeadlineFuels S b n) hw0

/-- **`#13` + SC7p Coupling (`KiShcrStrongPhasesQAt` → `KernelSim2`):** couples
`(canonKeyIndHeadlineReds S b w n).shcr` with `canonKiShcrHR2` at any `hw0 : 0 < w`,
`Ans := keyIndNativePrimAns keyIndAnsCap`,
`YOK := fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n`, and arbitrary
`(n, nQ)` (e.g. `n = 2 ^ 130, nQ = min n ramWireMax` with zero `n ≤ ramWireMax`!) for **every**
`w ≥ 64` in O(1) `whnf` heartbeats! -/
theorem KiShcrStrongPhasesQ.toKernelSim2At {S : Setup} {b : QueryBudget} {w : ℕ}
    {hw : 64 ≤ w} (hw0 : 0 < w) {n nQ : ℕ} (P : KiShcrStrongPhasesQ S b hw n nQ)
    {x₁ : Bytes × Bytes} (hx₁ : ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ keyIndNIO n)
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((keyIndGame S).encQ t).length ≤ nQ) oa)
    (hrem0 : ∀ kk : Fin 2,
      IsQueryBoundP oa (isGameKindB (keyIndGame S) kk) (keyIndKindCounts b kk)) :
    KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
      (keyIndNativePrimAns keyIndAnsCap)
      (canonAuthPrimR2 tightWidths
        (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr w b.q_total oa x₁ :=
  kernelSim2_canonKiPrim_abstract (kiShcr_hw0 hw)
    (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))
    (canonKiShcrHR2 S b w (kiShcr_hw0 hw))
    (canonKiShcrHR2_eq_reSamp S b w (kiShcr_hw0 hw))
    (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndHeadlineFuels S b n).shcrKsPre
    (canonKeyIndHeadlineFuels S b n).shcrKsPost
    (canonKeyIndHeadlineReds S b w n).shcr
    (headline_shcr_eq S b hw n (kiShcr_hw0 hw))
    (pqBaseSampFn w hw0) (pqBaseSampFn_eq w hw0 (kiShcr_hw0 hw))
    P.Inv₁ P.Reach₁ P.InvD P.ReachD P.InvP P.ReachP P.Inv₂ P.Reach₂ oa x₁
    (P.init x₁ hx₁) (P.reachInit x₁ hx₁) P.pre
    (fun k rem s t kk hk hr hqn hR v hv => by
      have h' := P.reachPre k rem s t kk hk hr hqn hR v hv
      rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact h')
    P.cd P.reachCD P.done
    P.res P.reachRes P.post P.reachPost P.postFin hFit hrem0

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX
