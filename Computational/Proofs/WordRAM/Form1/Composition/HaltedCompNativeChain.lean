/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuelSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.TruncKindTransfer  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Native Phase/Chain Certificates & Kernel Couplings for `redsHalted` (`HaltedCompNativeChain`, D1)

Supplies phase/chain, honest-response, and `implA` wire-kernel halves of `CompiledHaltedPrefixForNative`
and `CompiledHaltedKindForNative` on top of `HaltedCompBounds` and `HaltedInst`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer OracleRangeCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec WireCodec ansBudgetSum evalRAMPhase
  ramLoad ramRunHaltsAt ramRunPhase ramRunWithin ramStepWithin ramTime restrictAnsAt runRAMHandleLoop
  runRAMStage1Loop runnerIOK stepFuel supportAnsAt unpackWords)
open _root_.MainSecurity.RAMBound (RAMKindBudget RAMKindBudget2 RAMTwoStageTotalTime ramKindIO)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty atomicPureOps atomicSig bits prefixCtxT)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.SignalPqxdh (KeyIndQuery Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetByKindN bhKindCounts
  bhQueryKind bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessGA modelAdviceBudget
  modelStepCostMin mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame kindWire modelRAMTime
  modelRAMTimeByKind modelWireMin prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted redsHalted_familyBounded
  redsHalted_kindRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecLayoutOK CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (CodecLayoutOK2)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map gsupp_of_simulateQ)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseFuel phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries DesSerOKG PhaseOKG
  compileRedB dsl_phase_cost_le_totalCost phaseOKG_coup phaseOKG_of_genOKC phaseOverhead
  runRAMHandleLoop_zero_tStep)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt answersInOpt_liftImpl
  compileRed2B coup_opt_of_implA)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW SampL SampW
  concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage optionT_lift_inj'
  runRAMHandleLoop_inl' runRAMHandleLoop_inr_succ runRAMHandleLoop_inr_zero runRAMHandleLoop_pure'
  runRAMStage1Loop_inl runRAMStage1Loop_inr_succ runRAMStage1Loop_inr_zero runRAMStage1Loop_pure
  wireChDone wireEval1 wireEval2 wireRun1 wireRun1_inl wireRun1_inr_succ wireRun1_inr_zero
  wireRun1_pure wireRunFuel)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_W
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn compCostAtL
  compCostAtL_le_cost compFullEMF_extBounds_193 concreteCompileComp_okAtL_on
  five12_le_sessionIOBound gen2_of_concreteOn_ops gen_of_concreteOn_ops
  haltedPureKindRedCd_perKind_cost_le haltedPureKindRedCd_size_and_nodes_le
  haltedPureKindRedCd_time_le_modelRAMTime_sessionIO haltedPurePrefixRed2Cd_perKind_cost_le
  haltedPurePrefixRed2Cd_size_and_nodes_le nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active
  haltedPurePrefixRed2Sat haltedPurePrefixRed2Sat_opSize_le_cap
  haltedPurePrefixRed2Sat_queriesIn_active haltedPurePrefixRed2Sat_totalCost_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  compKindSampCode e2eActiveTag hwPos zeroStepAtZero)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK
  prefixLiftIface prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred RAMStage1LoopHaltsOrAbortByKind
  RAMStage1LoopHonestRespPred RAMStage2PausedHaltsOrAbortByKind RAMStage2PausedHonestRespPred
  RAMStage2PostLoopHaltsOrAbortByKind RAMStage2PostLoopHonestRespPred)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compOpSizeCap
  compUncoveredOp)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono stepFuel_cons stepFuel_le'
  withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindFuelSim2 (runRAMHandleLoop_coupNQF)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt
  RAMStage2DoneHaltsByKind restrictHonest supportHonest)
open Computational.Proofs.WordRAM.Form1.TruncKindTransfer (allGameQueries_truncGame
  evalKernel_truncGame isQueryBoundP_truncGame_isRight truncGame
  withKindFuels_compileRedB_kernel_eq_of_phases)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport)

/-! ## §1. Shared Wire & Phase Bridge Helpers -/

section SharedHelpers

theorem ramRunHaltsAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime Q₁ Q₂ S₁ S₂ : ℕ} {ansW : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} (hQ : Q₁ ≤ Q₂) (hS : S₁ ≤ S₂)
    (hMem : ∀ s, memOK₁ s → memOK₂ s) (hPost : ∀ out sn, post₁ out sn → post₂ out sn) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q₁ S₁ ansW memOK₁ post₁ fuel c →
      ramRunHaltsAt spec w p maxTime Q₂ S₂ ansW memOK₂ post₂ fuel c
  | 0, _, h => nomatch h
  | fuel + 1, c, ⟨ht, hq, hs, hm, hpre, hnext⟩ => by
      refine ⟨ht, hq.trans hQ, hs.trans hS, hMem _ hm, ?_, fun st hst => ?_⟩
      · dsimp only [_root_.MainSecurity.ramQueryPreOK] at hpre ⊢
        split at hpre
        · exact ⟨hpre.1.trans hQ, hpre.2.1.trans hS, hMem _ hpre.2.2⟩
        · trivial
      · cases st with
        | fault => exact hnext .fault hst
        | next c' => exact ramRunHaltsAt_mono hQ hS hMem hPost (hnext (.next c') hst)
        | halt out c' =>
            obtain ⟨ht', hq', hs', hm', hp'⟩ := hnext (.halt out c') hst
            exact ⟨ht', hq'.trans hQ, hs'.trans hS, hMem _ hm', hPost out _ hp'⟩

theorem ramPhaseHaltsStepAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q₁ Q₂ S₁ S₂ : ℕ} {ansW : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    (hQ : Q₁ ≤ Q₂) (hS : S₁ ≤ S₂) (hMem : ∀ s, memOK₁ s → memOK₂ s)
    (hPost : ∀ out sn, post₁ out sn → post₂ out sn)
    (h : RAMPhaseHaltsStepAt spec w p T Q₁ S₁ ansW memOK₁ post₁ snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q₂ S₂ ansW memOK₂ post₂ snap bs :=
  let ⟨c₀, hLoad, hRun⟩ := h; ⟨c₀, hLoad, ramRunHaltsAt_mono hQ hS hMem hPost hRun⟩

theorem ramPhaseHaltsAt_of_stepAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S : ℕ} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansW memOK post snap bs) :
    RAMPhaseHaltsAt spec w RAMMacros.none p T Q S ansW
      (fun out snap' => memOK snap'.touched ∧ post out snap') snap bs := by
  have go : ∀ (fuel : ℕ) {c : RAMCfg r},
      ramRunHaltsAt spec w p T Q S ansW memOK post fuel c →
      ∀ o ∈ supportAnsAt (spec := spec) ansW (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c),
        ∃ out c', o = some (out, c') ∧ c'.time ≤ T ∧ c'.queries ≤ Q ∧ c'.touched.card ≤ S ∧
          memOK c'.touched ∧ post out ⟨c'.data, c'.touched⟩ := by
    intro fuel; induction fuel with
    | zero => intro _ hf; nomatch hf
    | succ fuel ih =>
        intro c ⟨_, _, _, _, _, hnext⟩ o ho
        simp only [ramRunWithin, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hst, ho'⟩ := ho
        cases st with
        | fault => exact False.elim (hnext .fault hst)
        | next c' => exact ih (hnext (.next c') hst) o ho'
        | halt out c' =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'
            obtain ⟨ht', hq', hs', hm', hp'⟩ := hnext (.halt out c') hst
            exact ⟨out, c', ho', ht', hq', hs', hm', hp'⟩
  obtain ⟨c₀, hLoad, hRun⟩ := h
  intro o ho; simp only [ramRunPhase, hLoad] at ho; exact go T hRun o ho

theorem ramPhaseHaltsAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {M : RAMMacros} {T Q₁ Q₂ S₁ S₂ : ℕ} {ansW : spec.Domain → ℕ}
    {post₁ post₂ : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    (hQ : Q₁ ≤ Q₂) (hS : S₁ ≤ S₂) (hPost : ∀ out sn, post₁ out sn → post₂ out sn)
    (h : RAMPhaseHaltsAt spec w M p T Q₁ S₁ ansW post₁ snap bs) :
    RAMPhaseHaltsAt spec w M p T Q₂ S₂ ansW post₂ snap bs := fun o ho => by
  obtain ⟨out, c', rfl, ht, hq, hs, hp⟩ := h o ho
  exact ⟨out, c', rfl, ht, hq.trans hQ, hs.trans hS, hPost out _ hp⟩

theorem ramRunHaltsAt_with_memOK {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime Q S : ℕ} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {p : RAMProgram r} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p maxTime Q S ansW memOK post fuel c →
      ramRunHaltsAt spec w p maxTime Q S ansW memOK
        (fun out snap => memOK snap.touched ∧ post out snap) fuel c
  | 0, _, h => nomatch h
  | fuel + 1, c, ⟨ht, hq, hs, hm, hpre, hnext⟩ =>
      ⟨ht, hq, hs, hm, hpre, fun st hst => by
        cases st with
        | fault => exact hnext .fault hst
        | next c' => exact ramRunHaltsAt_with_memOK (hnext (.next c') hst)
        | halt out c' =>
            obtain ⟨ht', hq', hs', hm', hp'⟩ := hnext (.halt out c') hst
            exact ⟨ht', hq', hs', hm', hm', hp'⟩⟩

theorem ramPhaseHaltsStepAt_with_memOK {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S : ℕ} {ansW : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {p : RAMProgram r} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansW memOK post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansW memOK
      (fun out snap' => memOK snap'.touched ∧ post out snap') snap bs :=
  let ⟨c₀, hLoad, hRun⟩ := h; ⟨c₀, hLoad, ramRunHaltsAt_with_memOK hRun⟩

private theorem support_of_coup_liftImpl {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιD : Type} {D : OracleSpec ιD} {A : AnsPred I} {α γ β : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp D)) (hAns : AnswersIn impl A)
    (X : OracleComp (unifSpec + wireSpec I) α) (W : OracleComp (unifSpec + wireSpec I) γ)
    (m : γ → β) (Rel : α → β → Prop)
    (hCoup : Coup Rel (simulateQ (liftImpl impl) X) (simulateQ (liftImpl impl) (m <$> W))) :
    ∀ a ∈ support (simulateQ impl X),
      ∃ v ∈ gsupp I A W, v ∈ support (simulateQ impl W) ∧ Rel a (m v) := by
  intro a ha; obtain ⟨J, h1, h2, h3⟩ := hCoup
  have ha' : some a ∈ support (Prod.fst <$> J).run := by
    rw [h1, simulateQ_liftImpl, OptionT.run_lift]
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq]
    exact ⟨a, ha, rfl⟩
  rw [OptionT.run_map, support_map] at ha'; obtain ⟨o, ho, hoa⟩ := ha'
  cases o with
  | none => cases hoa
  | some pb =>
      simp only [Option.map_some, Option.some.injEq] at hoa; subst hoa
      have hRel := h3 pb ho
      have hb' : some pb.2 ∈ support (Prod.snd <$> J).run := by
        rw [OptionT.run_map, support_map]; exact ⟨some pb, ho, rfl⟩
      rw [h2, simulateQ_liftImpl, OptionT.run_lift] at hb'
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hb'
      obtain ⟨b, hb, hbe⟩ := hb'; rw [← hbe, simulateQ_map, support_map] at hb
      obtain ⟨v, hv, hve⟩ := hb; rw [← hve] at hRel
      exact ⟨v, gsupp_of_simulateQ impl A hAns W hv, hv, hRel⟩

theorem phaseOKG_support_of_answersIn {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιS' ιD : Type} {S' : OracleSpec ιS'} {D : OracleSpec ιD}
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]
    (e : WireIso (wireSpec I) S') (w : Nat) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I) (p : RAMProgram numRegs)
    (fuel : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hOK : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel)
    (impl' : QueryImpl (unifSpec + S') (OracleComp D)) (hAns : AnswersIn (impl' ∘ₛ e.impl) A) :
    ∀ pair ∈ support (simulateQ impl' (evalRAMPhase (spec := S') w M p fuel snap bs)),
      ∃ v ∈ gsupp I A (wireEval cm ρ),
        v ∈ support (simulateQ (impl' ∘ₛ e.impl) (wireEval cm ρ)) ∧ Rel pair (m v) := by
  intro pair hpair; rw [evalRAMPhase_transport e, ← QueryImpl.simulateQ_compose] at hpair
  exact support_of_coup_liftImpl (impl' ∘ₛ e.impl) hAns _ _ m Rel
    (phaseOKG_coup w M enc A p fuel snap bs cm ρ m Rel hOK (impl' ∘ₛ e.impl) hAns) pair hpair

theorem phaseOK_support_of_answersIn {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιS' ιD : Type} {S' : OracleSpec ιS'} {D : OracleSpec ιD}
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]
    (e : WireIso (wireSpec I) S') (w : Nat) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I) (p : RAMProgram numRegs)
    (fuel : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hOK : PhaseOK w M enc A p fuel snap bs cm ρ m Rel)
    (impl' : QueryImpl (unifSpec + S') (OracleComp D)) (hAns : AnswersIn (impl' ∘ₛ e.impl) A) :
    ∀ pair ∈ support (simulateQ impl' (evalRAMPhase (spec := S') w M p fuel snap bs)),
      ∃ v ∈ gsupp I A (wireEval cm ρ),
        v ∈ support (simulateQ (impl' ∘ₛ e.impl) (wireEval cm ρ)) ∧ Rel pair (m v) := by
  intro pair hpair; rw [evalRAMPhase_transport e, ← QueryImpl.simulateQ_compose] at hpair
  exact support_of_coup_liftImpl (impl' ∘ₛ e.impl) hAns _ _ m Rel
    (phaseOK_coup w M enc A p fuel snap bs cm ρ m Rel hOK (impl' ∘ₛ e.impl) hAns) pair hpair

theorem phaseOKG_mono_rel {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {fuel : Nat} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (hRel : ∀ out b, Rel₁ out b → Rel₂ out b)
    (h : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₁) :
    PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, fun v c' hpc hFD hv =>
      let ⟨s1, s2, s3, s4⟩ := hsuf v c' hpc hFD hv; ⟨s1, s2, s3, hRel _ _ s4⟩⟩

theorem answersIn_restrictHonest_comp {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιS' : Type} {S' : OracleSpec ιS'}
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]
    (e : WireIso (wireSpec I) S') (honestW : (q : S'.Domain) → S'.Range q → Prop) (A : AnsPred I)
    (h : ∀ g x a, honestW (e.toQ ⟨g, x⟩) a → A g x (e.ansBack ⟨g, x⟩ a)) :
    AnswersIn (restrictHonest (spec := S') honestW ∘ₛ e.impl) A := by
  intro g x y hy; rw [QueryImpl.apply_compose] at hy; simp [WireIso.impl, restrictHonest] at hy
  obtain ⟨a, ha, rfl⟩ := hy; exact h g x a ha

end SharedHelpers

/-! ### Paused-query-aware 2-stage kernel couplings (`PreRelPaused`, `MidRelQPaused`) -/

section PausedTwoStageKernels

variable {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S₀ T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
  {rIn aIn aOut ch rIn2 out : Ty S₀}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (Iface.dom J g).denote), (wireSpec J).Range q)]

@[expose] def PreRelPaused {r : Nat}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (t : G.Domain) (game : GameWireCodec G) (cCh : WireCodec ch.denote)
    (PausedT : G.Domain → Prop) (Inv1 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop)
    (p : List Bool × RAMSnapshot r)
    (o : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote)) : Prop :=
  match o with
  | .inl (v, s') => ∃ resp, p.1 = false :: resp ∧ game.decR t resp = Cd.rdec t v ∧ Inv1 p.2 s'
  | .inr (c, pv, s') =>
      PausedT t ∧ ∃ chBits, p.1 = true :: chBits ∧ cCh.decodeOut chBits = c ∧ InvP p.2 pv s'

@[expose] def MidRelQPaused {r : Nat}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (Q_in PausedT : G.Domain → Prop) (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop) :
    RAMTransducerMid G aOut.denote r → Mid G aOut.denote R.π.denote R.σ.denote ch.denote → Prop
  | .done b snap, .done b' s => b = b' ∧ Inv2 snap s
  | .paused t snap k, .paused t' _ pv s k' =>
      t = t' ∧ HEq k k' ∧ InvP snap pv s ∧ PausedT t ∧ Q_in t ∧ ∀ ans, AllGameQueries Q_in (k ans)
  | _, _ => False

@[expose] def MidRelQPausedT {r : Nat}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (Q_in PausedT : G.Domain → Prop) (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot r → R.π.denote → R.σ.denote → Prop) :
    RAMTransducerMid G aOut.denote r → Mid G aOut.denote R.π.denote R.σ.denote ch.denote → Prop
  | .done b snap, .done b' s => b = b' ∧ Inv2 snap s
  | .paused t snap k, .paused t' _ pv s k' =>
      t = t' ∧ HEq k k' ∧ InvP t snap pv s ∧ PausedT t ∧ Q_in t ∧ ∀ ans, AllGameQueries Q_in (k ans)
  | _, _ => False

@[expose] def Stage1RelQPausedT {r : Nat}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (Q_in PausedT : G.Domain → Prop) (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot r → R.π.denote → R.σ.denote → Prop)
    (p : ch.denote × RAMTransducerMid G aOut.denote r)
    (q : ch.denote × Mid G aOut.denote R.π.denote R.σ.denote ch.denote) : Prop :=
  p.1 = q.1 ∧ MidRelQPausedT R Q_in PausedT Inv2 InvP p.2 q.2

private theorem phaseOKG_coup_restrict_opt {w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {p : RAMProgram numRegs} {fuel : Nat} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O J Γ t} {ρ : Env Γ} {β : Type}
    {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    {P : β → Prop} {Rel' : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel)
    (hP : ∀ v ∈ gsupp J A (wireEval cm ρ), P (m v))
    (hMono : ∀ x y, Rel x y ∧ P y → Rel' x y)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D))) (hA : AnswersInOpt gd A) :
    Coup Rel' (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M p fuel snap bs))
      (simulateQ gd (m <$> wireEval cm ρ)) :=
  coup_opt_of_implA A gd hA
    ((coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _ P hP
      (phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hOK (implA J A) (answersIn_implA A))).mono hMono)

theorem runRAMStage1Loop_coupNQF_pausedT {r : Nat} (w : Nat) (M : RAMMacros)
    (game : GameWireCodec G) {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (Q_in PausedT : G.Domain → Prop)
    (hPre cdP : RAMProgram r) (tPre : G.Domain → Nat) (tCD : Nat) (cCh : WireCodec ch.denote)
    (cA : WireCodec aOut.denote)
    (Inv1 : Nat → RAMSnapshot r → R.σ.denote → Prop) (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot r → R.π.denote → R.σ.denote → Prop) (N : Nat)
    (hpre : ∀ n t snap s, Q_in t → n < N → Inv1 (n + 1) snap s →
      Coup (PreRelPaused R t game cCh PausedT (Inv1 n) (InvP t))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M hPre (tPre t) snap (game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))))
    (hcd : ∀ n snap s b, n ≤ N → Inv1 n snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (c : ch.denote) => cCh.decodeOut p.1 = c ∧ Inv2 p.2 s)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M cdP tCD snap (cA.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))))
    (oa : OracleComp (unifSpec + G) aOut.denote) (hq : AllGameQueries Q_in oa) :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : R.σ.denote), n ≤ N → Inv1 n snap s →
      Coup (Stage1RelQPausedT R Q_in PausedT Inv2 InvP)
        (simulateQ gd (runRAMStage1Loop (W_chal₁ := wireSpec J) w M hPre tPre cdP tCD game cCh cA oa n snap))
        (simulateQ gd (wireRun1 R cA.defaultVal oa n s) >>= fun m => simulateQ gd (wireChDone R m)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s hn hInv; rw [runRAMStage1Loop_pure, wireRun1_pure]
    simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
    exact (hcd n snap s b hn hInv).bind fun _ _ h => Coup.pure ⟨h.1, rfl, h.2⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hq
    intro n snap s hn hInv; rcases q with u | t
    · rw [runRAMStage1Loop_inl, wireRun1_inl]; simp only [simulateQ_bind, bind_assoc]
      exact (Coup.refl _).bind fun a _ hab => by subst hab; exact ih a (hq a) n snap s hn hInv
    · cases n with
      | zero =>
        rw [runRAMStage1Loop_inr_zero, wireRun1_inr_zero]
        simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
        exact (hcd 0 snap s _ hn hInv).bind fun _ _ h => Coup.pure ⟨h.1, rfl, h.2⟩
      | succ n =>
        rw [runRAMStage1Loop_inr_succ, wireRun1_inr_succ]; simp only [simulateQ_bind, bind_assoc]
        refine (hpre n t snap s hq.1 (by omega) hInv).bind fun p o hpo => ?_
        rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨resp, hp, hdec, hI⟩ := hpo; rw [hp]; dsimp only; rw [hdec]
          exact ih _ (hq.2 _) n p.2 s' (by omega) hI
        · obtain ⟨hPau, chBits, hp, hc, hI⟩ := hpo; rw [hp]; dsimp only
          simp only [simulateQ_pure, pure_bind, wireChDone]
          exact Coup.pure ⟨hc, rfl, HEq.rfl, hI, hPau, hq.1, hq.2⟩

theorem eval1Kernel_coup_phases_kind_pausedT {w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {Q_in PausedT : G.Domain → Prop}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat) (ksPre ksPost : List Nat)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) (fP : G.Domain → Nat)
    (hfP : ∀ t : G.Domain, Q_in t → fP t ≤ stepFuel w tPre ksPre ws.game t)
    (hRinit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x .nil)), Reach1 q₁ v.2)
    (hRpre : ∀ n s, n < q₁ → Reach1 (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach1 n u.2) (fun u => ReachP t u.2.1 u.2.2) v)
    (hRcd : ∀ n s, n ≤ q₁ → Reach1 n s → Reach2 q₂ s)
    (hinit : PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 q₁ p.2 q.2))
    (hpre : ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
      PhaseOKG w M enc A handlePreP (fP t) snap (ws.game.encQ t)
        R.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
        (PreRelPaused R t ws.game ws.cCh PausedT (Inv1 n) (InvP t)))
    (hcd : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
      PhaseOKG w M enc A chDoneP tCD snap (ws.cAOut.encode b)
        R.chDone (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ Inv2 q₂ p.2 s))
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D))) (hA : AnswersInOpt gd A)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a)) :
    Coup (Stage1RelQPausedT R Q_in PausedT (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
        (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s))
      (simulateQ gd
        ((withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
          tInit tPre tCD tRes tPost tFin) ksPre ksPost).eval1Kernel w M ws Adv x q₁))
      (simulateQ gd (wireEval1 R Adv x q₁ ws.cAOut.defaultVal)) := by
  have hcInit : Coup (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ (Inv1 q₁ p.2 q.2 ∧ Reach1 q₁ q.2))
      (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M initP tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)))
      (simulateQ gd (wireEval R.init (.cons x .nil))) := by
    have hC := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _ (fun q : aIn.denote × R.σ.denote => Reach1 q₁ q.2)
      hRinit (phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit (implA J A) (answersIn_implA A))
    rw [show (fun v : aIn.denote × R.σ.denote => v) = id from rfl, id_map] at hC
    exact coup_opt_of_implA A gd hA (hC.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hcPre : ∀ n t snap s, Q_in t → n < q₁ → (Inv1 (n + 1) snap s ∧ Reach1 (n + 1) s) →
      Coup (PreRelPaused R t ws.game ws.cCh PausedT (fun sn s' => Inv1 n sn s' ∧ Reach1 n s')
          (fun sn pv s' => InvP t sn pv s' ∧ ReachP t pv s'))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M handlePreP
          (stepFuel w tPre ksPre ws.game t) snap (ws.game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))) := fun n t snap s ht hn hs => by
    have hC : Coup (PreRelPaused R t ws.game ws.cCh PausedT (fun sn s' => Inv1 n sn s' ∧ Reach1 n s')
          (fun sn pv s' => InvP t sn pv s' ∧ ReachP t pv s'))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M handlePreP
          (stepFuel w tPre ksPre ws.game t) snap (ws.game.encQ t)))
        (simulateQ gd (id <$> wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))) :=
      phaseOKG_coup_restrict_opt
        (phaseOKG_mono w M enc A handlePreP (hfP t ht) snap (ws.game.encQ t) R.handlePre _ id _ (hpre n t snap s ht hn hs.1 hs.2))
        (hRpre n s hn hs.2 t ht)
        (fun _ o ho => by rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
                          · obtain ⟨⟨resp, hp, hdec, hI⟩, hr⟩ := ho; exact ⟨resp, hp, hdec, hI, hr⟩
                          · obtain ⟨⟨hPau, chBits, hp, hc, hI⟩, hr⟩ := ho; exact ⟨hPau, chBits, hp, hc, hI, hr⟩)
        gd hA
    rwa [id_map] at hC
  have hcCD : ∀ n snap s b, n ≤ q₁ → (Inv1 n snap s ∧ Reach1 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ (Inv2 q₂ p.2 s ∧ Reach2 q₂ s))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M chDoneP tCD snap (ws.cAOut.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))) := fun n snap s b hn hs => by
    have hC := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hcd n snap s b hn hs.1 hs.2) (implA J A) (answersIn_implA A)
    rw [id_map] at hC; exact coup_opt_of_implA A gd hA (hC.mono fun _ _ hq => ⟨hq.1, hq.2, hRcd n s hn hs.2⟩)
  simp only [TwoStageRAMTransducer.eval1Kernel, wireEval1, withKindFuels2, mkTwoStage, simulateQ_bind]
  refine hcInit.bind fun p q hpq => ?_; rw [hpq.1]
  exact runRAMStage1Loop_coupNQF_pausedT w M ws.game gd R Q_in PausedT _ _ _ _ ws.cCh ws.cAOut
    (fun n snap s => Inv1 n snap s ∧ Reach1 n s) (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
    (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s) q₁ hcPre hcCD (Adv q.1) (hAdv q.1) q₁
    p.2 q.2 le_rfl hpq.2

theorem eval2Kernel_coup_phases_kind_pausedT {w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {Q_in PausedT : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat) (ksPre ksPost : List Nat)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₂ : Nat) (fO : G.Domain → Nat)
    (hfO : ∀ t : G.Domain, Q_in t → fO t ≤ stepFuel w tPost ksPost ws.game t)
    (hRres : ∀ t pv s, PausedT t → Q_in t → ReachP t pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 q₂ v.2)
    (hRpost : ∀ n s, n < q₂ → Reach2 (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 n v.2)
    (hres : ∀ snap pv s t y, PausedT t → Q_in t → YOK y → InvP t snap pv s → ReachP t pv s →
      PhaseOKG w M enc A resumeP tRes snap (ws.cIn₂.encode y)
        R.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2))
    (hpost : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
      PhaseOKG w M enc A handlePostP (fO t) snap (ws.game.encQ t)
        R.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2))
    (hfin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D))) (hA : AnswersInOpt gd A)
    (mid : RAMTransducerMid G aOut.denote numRegs)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : MidRelQPausedT R Q_in PausedT (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
      (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s) mid m)
    (y : rIn2.denote) (hy : YOK y) :
    Coup (· = ·)
      (simulateQ gd
        ((withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
          tInit tPre tCD tRes tPost tFin) ksPre ksPost).eval2Kernel w M ws mid y q₂))
      (simulateQ gd (wireEval2 R m y q₂ ws.cAOut.defaultVal)) := by
  have hcPost : ∀ n t snap s, Q_in t → n < q₂ → (Inv2 (n + 1) snap s ∧ Reach2 (n + 1) s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ (Inv2 n p.2 q.2 ∧ Reach2 n q.2))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M handlePostP (stepFuel w tPost ksPost ws.game t) snap (ws.game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$> wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil)))) :=
    fun n t snap s ht hn hs =>
      phaseOKG_coup_restrict_opt
        (phaseOKG_mono w M enc A handlePostP (hfO t ht) snap (ws.game.encQ t) R.handlePost _ _ _ (hpost n t snap s ht hn hs.1 hs.2))
        (hRpost n s hn hs.2 t ht) (fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) gd hA
  have hcFin : ∀ n snap s b, n ≤ q₂ → (Inv2 n snap s ∧ Reach2 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)))
        (simulateQ gd (wireEval R.finish (.cons s (.cons b (.cons y .nil))))) := fun n snap s b hn hs => by
    have hC := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hfin n snap s b y hy hn hs.1 hs.2) (implA J A) (answersIn_implA A)
    rw [id_map] at hC; exact coup_opt_of_implA A gd hA hC
  rcases mid with ⟨b, snap⟩ | ⟨t, snap, k⟩ <;> rcases m with ⟨b', s⟩ | ⟨t', c, pv, s, k'⟩ <;>
    simp only [MidRelQPausedT] at hm
  · obtain ⟨rfl, hI⟩ := hm
    simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, withKindFuels2, mkTwoStage,
      simulateQ_bind, simulateQ_pure, pure_bind]
    have := (hcFin q₂ snap s b le_rfl hI).bind fun _ _ ho => Coup.pure (R := (· = ·)) ho
    rwa [bind_pure] at this
  · obtain ⟨rfl, hk, hI, hPau, ht, hkQ⟩ := hm; obtain rfl := eq_of_heq hk
    have hcRes : Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ (Inv2 q₂ p.2 q.2 ∧ Reach2 q₂ q.2))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M resumeP tRes snap (ws.cIn₂.encode y)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$> wireEval R.resume (.cons s (.cons pv (.cons y .nil))))) :=
      phaseOKG_coup_restrict_opt (hres snap pv s t y hPau ht hy hI.1 hI.2)
        (hRres t pv s hPau ht hI.2 y hy) (fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) gd hA
    simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, withKindFuels2, mkTwoStage, simulateQ_bind]
    refine hcRes.bind fun p q hpq => ?_; rw [hpq.1]
    refine (runRAMHandleLoop_coupNQF w M ws.game gd Q_in R.handlePost handlePostP
      (stepFuel w tPost ksPost ws.game) ws.cAOut (fun n snap s => Inv2 n snap s ∧ Reach2 n s) q₂
      hcPost (k q.1) (hkQ q.1) q₂ p.2 q.2 le_rfl hpq.2).bind fun p' q' hpq' => ?_
    rw [hpq'.1]; simp only [simulateQ_pure]; obtain ⟨m', hm', hI'⟩ := hpq'.2
    have := (hcFin m' p'.2 q'.2 q'.1 hm' hI').bind fun _ _ h'' => Coup.pure (R := (· = ·)) h''
    rwa [bind_pure] at this

theorem eval2Kernel_eq_phases_kind_pausedT {w : Nat} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {Q_in PausedT : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat) (ksPre ksPost : List Nat)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₂ : Nat) (fO : G.Domain → Nat)
    (hfO : ∀ t : G.Domain, Q_in t → fO t ≤ stepFuel w tPost ksPost ws.game t)
    (hRres : ∀ t pv s, PausedT t → Q_in t → ReachP t pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 q₂ v.2)
    (hRpost : ∀ n s, n < q₂ → Reach2 (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 n v.2)
    (hres : ∀ snap pv s t y, PausedT t → Q_in t → YOK y → InvP t snap pv s → ReachP t pv s →
      PhaseOKG w M enc A resumeP tRes snap (ws.cIn₂.encode y)
        R.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2))
    (hpost : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
      PhaseOKG w M enc A handlePostP (fO t) snap (ws.game.encQ t)
        R.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2))
    (hfin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (mid : RAMTransducerMid G aOut.denote numRegs)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : MidRelQPausedT R Q_in PausedT (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
      (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s) mid m)
    (y : rIn2.denote) (hy : YOK y) :
    simulateQ (implA J A)
        ((withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
          tInit tPre tCD tRes tPost tFin) ksPre ksPost).eval2Kernel w M ws mid y q₂) =
      simulateQ (implA J A) (wireEval2 R m y q₂ ws.cAOut.defaultVal) := by
  have hK0 := (eval2Kernel_coup_phases_kind_pausedT R initP handlePreP chDoneP resumeP handlePostP
    finishP tInit tPre tCD tRes tPost tFin ksPre ksPost ws Inv2 InvP Reach2 ReachP q₂ fO hfO
    hRres hRpost hres hpost hfin (liftImpl (implA J A))
    (answersInOpt_liftImpl _ A (answersIn_implA A)) mid m hm y hy).eq
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK0; exact optionT_lift_inj' hK0

end PausedTwoStageKernels

/-! ## §2. 2-Stage `R_pref k` Native Chain, Resource Bounds, & Kernel Couplings -/

section PrefixNativeChain

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec t

theorem haltedPureKindRedSat_eq_cd {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst =
      HaltedCompBounds.haltedPureKindRedCd S ℓ Pt MP qep w (hwPos hWin) b qStart qDR qInst
        (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl := rfl

private theorem liftPureRed2_withCodec2Sat_eq_withGameCodec2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (R : TwoStageCostedReduction
      (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) :
    Inst2.liftPureRed2 MP (HaltedInst.withCodec2Sat w R) =
      HaltedCompBounds.withGameCodec2 (Inst2.liftPureRed2 MP R)
        (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl := rfl

theorem haltedPurePrefixRed2Sat_eq_cd {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k =
      HaltedCompBounds.haltedPurePrefixRed2Cd S ℓ Pt MP qep w hw0 b qStart qDR qInst k
        (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl :=
  liftPureRed2_withCodec2Sat_eq_withGameCodec2 S ℓ MP w _

@[expose] def PreRelCanon {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S₀ T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    [∀ t : G.Domain, BitCodec (G.Range t)] {rIn aIn aOut ch rIn2 out : Ty S₀} {r : Nat}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (t : G.Domain) (game : GameWireCodec G) (cCh : WireCodec ch.denote)
    (PausedT : G.Domain → Prop) (respOK : (t : G.Domain) → G.Range t → Prop)
    (Inv1 : RAMSnapshot r → R.σ.denote → Prop) (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop)
    (p : List Bool × RAMSnapshot r)
    (o : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote)) : Prop :=
  match o with
  | .inl (v, s') =>
      ∃ resp, p.1 = false :: resp ∧ resp = BitCodec.encode (game.decR t resp) ∧
        game.decR t resp = Cd.rdec t v ∧ respOK t (Cd.rdec t v) ∧ Inv1 p.2 s'
  | .inr (c, pv, s') =>
      PausedT t ∧ ∃ chBits, p.1 = true :: chBits ∧ cCh.decodeOut chBits = c ∧ InvP p.2 pv s'

theorem PreRelCanon.toPaused {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S₀ T'} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    [∀ t : G.Domain, BitCodec (G.Range t)] {rIn aIn aOut ch rIn2 out : Ty S₀} {r : Nat}
    {R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out}
    {t : G.Domain} {game : GameWireCodec G} {cCh : WireCodec ch.denote}
    {PausedT : G.Domain → Prop} {respOK : (t : G.Domain) → G.Range t → Prop}
    {Inv1 : RAMSnapshot r → R.σ.denote → Prop} {InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop}
    {p : List Bool × RAMSnapshot r}
    {o : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote)}
    (h : PreRelCanon R t game cCh PausedT respOK Inv1 InvP p o) :
    PreRelPaused R t game cCh PausedT Inv1 InvP p o := by
  rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
  · obtain ⟨resp, h1, _, h3, _, h5⟩ := h; exact ⟨resp, h1, h3, h5⟩
  · exact h

abbrev prefRedSat {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :=
  haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k

abbrev PrefOverUnif (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (rc : RedCode2) (cX_unif cW_unif c0_unif : ℕ) : Prop :=
  let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs; let qTot := b.q_total + qStart + qDR
  (2 * 35 * 122 + cX_unif ≤ 65536 ∧ cW_unif ≤ 1024 ∧ c0_unif ≤ 1024) ∧
    phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin +
        qTot * max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤
      cX_unif * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
        cW_unif * ((qTot + 1) * (nIO + 1)) + c0_unif

abbrev PrefQCapsLe {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ) : Prop :=
  let Rp := prefRedSat S ℓ MP qep w hWin b qStart qs k
  qInit ≤ Rp.init.cost ∧ qCD ≤ Rp.chDone.cost ∧ qRes ≤ Rp.resume.cost ∧ qFin ≤ Rp.finish.cost ∧
    qPreK 0 ≤ Rp.handlePre.cost ∧ qPostK 0 ≤ Rp.handlePost.cost ∧
    qPreK 1 ≤ min Rp.handlePre.cost (122 * 1689) ∧ qPostK 1 ≤ min Rp.handlePost.cost (122 * 1689)

abbrev PrefReachSpecT {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO qTot : ℕ) (hw0 : 0 < w)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (PausedT : (BhG S ℓ).Domain → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0; let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
  (∀ v ∈ gsupp J A (wireEval Rp.init (.cons () .nil)), Reach1 qTot v.2) ∧
  (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp J A (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
  (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
  (∀ t pv s, PausedT t → Q_in t → ReachP t pv s → ∀ y : Bool,
    ∀ v ∈ gsupp J A (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
  (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp J A (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2)

abbrev PrefSimSpecT {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO qTot : ℕ) (hw0 : 0 < w)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0)) (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ) (PausedT : (BhG S ℓ).Domain → Prop)
    (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop)
    (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (fP fO : (BhG S ℓ).Domain → ℕ)
    (XS₁ XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (PostRel : (t : (BhG S ℓ).Domain) → ℕ → List Bool × RAMSnapshot numRegs →
      (BhG S ℓ).Range t × Rp.σ.denote → Prop) : Prop :=
  let J := prefixLiftIface ℓ Pt MP w hw0; let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let E := compFullEMF ℓ Pt w extraTbl; let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
  let ws := prefixWire S ℓ Pt; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
  let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
    fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  (∃ XI, CompXB A E EC Rp.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
  (∃ XC, CompXB A E EC Rp.chDone XC ∧ ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s → XC (.cons s (.cons bOut .nil)) ≤ rc.cd.xMax) ∧
  (∃ XR, CompXB A E EC Rp.resume XR ∧ ∀ t snap pv s (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s → XR (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax) ∧
  (∃ XF0, CompXB A E EC Rp.finish XF0 ∧ ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s → XF0 (.cons s (.cons bOut (.cons y .nil))) ≤ rc.fin.xMax) ∧
  (compReq E EC Rp.init ≤ rc.init.room ∧ compReq E EC Rp.handlePre ≤ rc.pre.room ∧ compReq E EC Rp.chDone ≤ rc.cd.room ∧
    compReq E EC Rp.resume ≤ rc.res.room ∧ compReq E EC Rp.handlePost ≤ rc.post.room ∧ compReq E EC Rp.finish ≤ rc.fin.room) ∧
  (compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.init (.cons () .nil) ∧
    (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.chDone (.cons s (.cons bOut .nil))) ∧
    (∀ t snap pv s (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp.finish (.cons s (.cons bOut (.cons y .nil))))) ∧
  (∀ t, Q_in t → fP t ≤ stepFuel w (phaseFuel 35 rc.pre Rp.handlePre) [a₁, b₁] ws.game t) ∧
  (∀ t, Q_in t → fO t ≤ stepFuel w (phaseFuel 35 rc.post Rp.handlePost) [a₂, b₂] ws.game t) ∧
  DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init (compilePhase w E EC rc.init Rp.init) (compLen E EC Rp.init)
    (35 * Rp.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (.prod .unit Rp.σ) (.cons () .nil : Env [.unit]) id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) ∧
  (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
    rc.pre.tPre + (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) + XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.pre (compilePhase w E EC rc.pre Rp.handlePre) (compLen E EC Rp.handlePre)
        (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) + XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
        snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
        (PreRelCanon Rp t ws.game ws.cCh PausedT respOK (Inv1 m) (InvP t))) ∧
  (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
    DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.cd (compilePhase w E EC rc.cd Rp.chDone) (compLen E EC Rp.chDone)
      (35 * Rp.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp.chDone (.cons s (.cons bOut .nil)) id
      (fun p c => ws.cCh.decodeOut p.1 = c ∧ Inv2 qTot p.2 s)) ∧
  (∀ snap pv s t (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s →
    DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.res (compilePhase w E EC rc.res Rp.resume) (compLen E EC Rp.resume)
      (35 * Rp.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) Rp.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
      (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧ respOK t q.1 ∧ Inv2 qTot p.2 q.2)) ∧
  (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
    rc.post.tPre + (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) + XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t ∧
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.post (compilePhase w E EC rc.post Rp.handlePost) (compLen E EC Rp.handlePost)
        (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) + XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
        snap (ws.game.encQ t) Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
        (PostRel t m)) ∧
  (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
    DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.fin (compilePhase w E EC rc.fin Rp.finish) (compLen E EC Rp.finish)
      (35 * Rp.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y) Rp.finish (.cons s (.cons bOut (.cons y .nil))) id
      (fun p o => ws.cOut.decodeOut p.1 = o))

end PrefixNativeChain

/-! ## §3. 1-Stage `R_kind` Native Chain, `c_min` Split, `KindObsChain`, & Kernel Equality -/

section KindNativeChain

@[expose] def mpArgsOfBundle {ℓ : ℕ} {Pt : Type} (MP : ModelPrimBundle ℓ Pt) : ModelPrimArgs ℓ Pt :=
  ⟨MP.P, ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩⟩

@[reducible] instance instCompKindDomCodec (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag, ((compKindIface S ℓ Pt MP w hw).dom g).denote) :=
  (compKindBij S ℓ Pt MP w hw).domCodec

@[reducible] instance instCompKindPairCodec (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw).Tag, ((compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) :=
  (compKindBij S ℓ Pt MP w hw).pairCodec

@[expose] def ramMPrimCountAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) (ansBudget : spec.Domain → ℕ) : ℕ → ℕ → RAMCfg r → Prop
  | 0, _, _ => True
  | fuel + 1, c_rem, c =>
      ∀ st ∈ supportAnsAt (spec := spec) ansBudget (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c),
        match st with
        | .next c' =>
            match p[c.pc]? with
            | some (.query ptr len _ _) =>
                if (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false then
                  1 ≤ c_rem ∧ ramMPrimCountAt spec w p maxTime ansBudget fuel (c_rem - 1) c'
                else ramMPrimCountAt spec w p maxTime ansBudget fuel c_rem c'
            | _ => ramMPrimCountAt spec w p maxTime ansBudget fuel c_rem c'
        | _ => True

@[expose] def RAMPhaseMPrimCountAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T c_mp : ℕ) (ansBudget : spec.Domain → ℕ)
    (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∀ c₀, ramLoad w snap bs = some c₀ → ramMPrimCountAt spec w p T ansBudget T c_mp c₀

@[expose] def KindLoopWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO S_R : ℕ) (R : OracleRAMTransducer) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, T_rem, c_rem, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + keyIndSpec S
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
      ∀ b_out : Bool, ∃ tF cF wF : ℕ, tF ≤ R.tFin ∧ tF ≤ T_rem ∧ cF ≤ c_rem ∧ wF ≤ W_rem ∧
        RAMPhaseHaltsStepAt W_chal w R.finishP tF tF S_R ansChal (fun touched => ∀ a ∈ touched, a < S_R) (fun _ _ => True) snap (BitCodec.encode b_out) ∧
        RAMPhaseCanonQueriesWhere W_chal w (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq) R.finishP tF ansChal snap (BitCodec.encode b_out) ∧
        RAMPhaseMPrimCountAt W_chal w R.finishP tF cF ansChal snap (BitCodec.encode b_out) ∧
        RAMPhaseMPrimWordsAt W_chal w R.finishP tF wF ansChal snap (BitCodec.encode b_out)
  | fuel + 1, c0, c1, T_rem, c_rem, W_rem, snap =>
      let W_chal := MPrimGA ℓ Pt + keyIndSpec S
      let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
      (∀ b_out : Bool, ∃ tF cF wF : ℕ, tF ≤ R.tFin ∧ tF ≤ T_rem ∧ cF ≤ c_rem ∧ wF ≤ W_rem ∧
        RAMPhaseHaltsStepAt W_chal w R.finishP tF tF S_R ansChal (fun touched => ∀ a ∈ touched, a < S_R) (fun _ _ => True) snap (BitCodec.encode b_out) ∧
        RAMPhaseCanonQueriesWhere W_chal w (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq) R.finishP tF ansChal snap (BitCodec.encode b_out) ∧
        RAMPhaseMPrimCountAt W_chal w R.finishP tF cF ansChal snap (BitCodec.encode b_out) ∧
        RAMPhaseMPrimWordsAt W_chal w R.finishP tF wF ansChal snap (BitCodec.encode b_out)) ∧
      (∀ gq : (BhGA S ℓ).Domain, (BitCodec.encode gq).length ≤ nIO → (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        ∃ tH cH wH : ℕ, tH ≤ stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq ∧ tH ≤ T_rem ∧ cH ≤ c_rem ∧ wH ≤ W_rem ∧
          RAMPhaseHaltsStepAt W_chal w R.handleP tH tH S_R ansChal (fun touched => ∀ a ∈ touched, a < S_R)
            (fun outBits snap' => outBits ≠ [] →
              (∃ ans : (BhGA S ℓ).Range gq, BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) = BitCodec.encode gq ++ outBits) ∧
              outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧ BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
              KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel c0' c1' (T_rem - tH) (c_rem - cH) (W_rem - wH) snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere W_chal w (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq) R.handleP tH ansChal snap (BitCodec.encode gq) ∧
          RAMPhaseMPrimCountAt W_chal w R.handleP tH cH ansChal snap (BitCodec.encode gq) ∧
          RAMPhaseMPrimWordsAt W_chal w R.handleP tH wH ansChal snap (BitCodec.encode gq))

@[expose] def KindChainWithin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO qFuel cnt0 cnt1 S_R T_R c_R W_R : ℕ) (R : OracleRAMTransducer) : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
  ∃ tI cI wI : ℕ, tI ≤ R.tInit ∧ tI ≤ T_R ∧ cI ≤ c_R ∧ wI ≤ W_R ∧
    RAMPhaseHaltsStepAt W_chal w R.initP tI tI S_R ansChal (fun touched => ∀ a ∈ touched, a < S_R)
      (fun _ snap₀ => KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R qFuel cnt0 cnt1 (T_R - tI) (c_R - cI) (W_R - wI) snap₀)
      (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W_chal w (fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq) R.initP tI ansChal (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
    RAMPhaseMPrimCountAt W_chal w R.initP tI cI ansChal (RAMSnapshot.empty R.r) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W_chal w R.initP tI wI ansChal (RAMSnapshot.empty R.r) (BitCodec.encode ())

@[expose] def KindObsLoop {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO : ℕ) (R : OracleRAMTransducer) :
    ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop
  | 0, _, _, _ => True
  | fuel + 1, c0, c1, snap =>
      let W_chal := MPrimGA ℓ Pt + keyIndSpec S
      ∀ gq : (BhGA S ℓ).Domain, (BitCodec.encode gq).length ≤ nIO → (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) →
        let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
        let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
        ∀ p ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R.handleP
                (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq)))),
          p.1 ≠ [] ∧
          (∃ ans : (BhGA S ℓ).Range gq, BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) = BitCodec.encode gq ++ p.1 ∧ (bhGame S ℓ).decR gq p.1 = ans) ∧
          p.1.length ≤ bhAnsBudgetTight S ℓ gq ∧ BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq p.1) ∧
          KindObsLoop S ℓ MP w nIO R fuel c0' c1' p.2

@[expose] def KindObsChain {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO qFuel cnt0 cnt1 : ℕ) (R : OracleRAMTransducer) : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  ∀ p ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R.initP R.tInit (RAMSnapshot.empty R.r) (BitCodec.encode ())))),
    KindObsLoop S ℓ MP w nIO R qFuel cnt0 cnt1 p.2

theorem redsHalted_kindRed_unlifted_costs_le {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let cnt := bhKindCounts b qStart qDR
    let b_on := onlineClampedBudget b
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    R_orig.init.cost + qTot * R_orig.handle.cost + R_orig.finish.cost ≤
      bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ∧
    (R_orig.init.cost + R_orig.finish.cost) + cnt 0 * R_orig.handle.cost +
        cnt 1 * (2 * bits b_on.q_total + 1610) ≤
      bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  intro qDR qInst qTot cnt b_on R_orig
  refine ⟨(dsl_phase_cost_le_totalCost R_orig qTot).trans (redsHalted_kindRed_totalCost_le_min (Pt := Pt) S ℓ P C K qep decT encT b qStart qs), ?_⟩
  have hOn : R_orig.totalCost (cnt 0) ≤ bhE2ECostBudget S b_on qStart qDR qInst qep ℓ := by
    have hFam := (redsHalted_familyBounded (Pt := Pt) S ℓ P C K qep decT encT b_on qStart qs).1.1
    have hEq : (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b_on qStart qDR qInst).kindRed = R_orig := by
      dsimp only [R_orig, redsHalted, b_on, onlineClampedBudget]; cases b; simp
    dsimp only [cnt]; rw [Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhKindCounts_zero, ← hEq]; exact hFam.1
  have hdsl := (dsl_phase_cost_le_totalCost R_orig (cnt 0)).trans hOn
  have hRo := Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.roStep_mul_le_roTableTerm
    (min b.q_on b.q_total) (min b.q_ro b.q_total) qStart qDR (2 * bits b_on.q_total + 1610)
    (by dsimp only [b_on, onlineClampedBudget]; omega)
  change (R_orig.init.cost + R_orig.finish.cost) + cnt 0 * R_orig.handle.cost + cnt 1 * (2 * bits b_on.q_total + 1610) ≤
    CryptoVerification.E2E.bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
  rw [Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhE2ECostBudgetByKind_eq_online_add_roTable,
    show cnt 1 = min b.q_ro b.q_total from rfl]
  dsimp only [cnt, qDR, qInst, b_on, onlineClampedBudget] at hdsl hRo ⊢; omega

theorem zeroStepAtZero_evalKernel {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (qTot wd : Nat) (M : RAMMacros) (R : OracleRAMTransducer)
    (wt : TransducerWireSpec G W_chal T In aIn aOut Out)
    (Adv : aIn → OracleComp (unifSpec + G) aOut) (x : In) :
    (zeroStepAtZero qTot R).evalKernel wd M wt Adv x qTot = R.evalKernel wd M wt Adv x qTot := by
  rcases Nat.eq_zero_or_pos qTot with rfl | hq
  · simp only [zeroStepAtZero, ↓reduceIte, OracleRAMTransducer.evalKernel]
    refine bind_congr fun _ => ?_; congr 1
    exact runRAMHandleLoop_zero_tStep _ _ _ _ _ _ _ _ _
  · simp [zeroStepAtZero, Nat.ne_of_gt hq]

theorem zeroStepAtZero_r (qTot : Nat) (R : OracleRAMTransducer) : (zeroStepAtZero qTot R).r = R.r := by
  unfold zeroStepAtZero; split <;> rfl

theorem allGameQueries_of_fit {S : Setup} {ℓ n : ℕ} {α : Type}
    (oa : OracleComp (unifSpec + BhG S ℓ) α) (h : AllGameQueriesFit n oa) :
    AllGameQueries (fun t => (BitCodec.encode t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [AllGameQueriesFit, AllGameQueries, construct_query_bind] at h ⊢
      rcases q with u | t
      · exact fun v => ih v (h v)
      · exact ⟨h.1, fun v => ih v (h.2 v)⟩

theorem stepFuel_bhGame_two_le {S : Setup} {ℓ : ℕ} (w tStep f0 f1 nIO : ℕ)
    (gq : (BhGA S ℓ).Domain) (hlen : (BitCodec.encode gq).length ≤ nIO) :
    stepFuel w tStep [f0, f1] (bhGame S ℓ) gq ≤ (if bhQueryKind gq = 1 then f1 else f0) + ramKindIO w nIO := by
  rw [stepFuel_cons]; refine (min_le_right _ _).trans ?_
  have hio : runnerIOK * (((bhGame S ℓ).encQ gq).length / w + 1) ≤ ramKindIO w nIO :=
    Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right hlen) 1)
  rw [show (bhGame S ℓ).kind gq = (bhQueryKind gq).val from rfl]
  rcases hq : bhQueryKind gq with ⟨_ | ⟨_ | _⟩, hklt⟩
  · simp only [show (⟨0, hklt⟩ : Fin 2) ≠ 1 by simp, ↓reduceIte, List.getD_cons_zero]
    exact Nat.add_le_add_left hio f0
  · simp only [show (⟨1, hklt⟩ : Fin 2) = 1 from rfl, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
    exact Nat.add_le_add_left hio f1
  · omega

@[expose] def KindStepRelCanon {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP_args w hw0) (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (gq : (BhG S ℓ).Domain) (InvN : RAMSnapshot numRegs → Rk.σ.denote → Prop)
    (p : List Bool × RAMSnapshot numRegs) (v : (e2eTargetGameCodecSat S ℓ Pt w).R.denote × Rk.σ.denote) : Prop :=
  let ans : (BhGA S ℓ).Range gq := (e2eTargetGameCodecSat S ℓ Pt w).rdec gq v.1
  p.1 ≠ [] ∧
  BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) = BitCodec.encode gq ++ p.1 ∧
  (bhGame S ℓ).decR gq p.1 = ans ∧ p.1.length ≤ bhAnsBudgetTight S ℓ gq ∧
  BhAnsWordWFSat w S ℓ gq ans ∧ InvN p.2 v.2

abbrev kindRedSat {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :=
  haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)

abbrev KindOverUnif (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (rc : RedCode) (cX_unif cW_unif c0_unif : ℕ) : Prop :=
  let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs; let qTot := b.q_total + qStart + qDR
  (35 * 122 + cX_unif ≤ 65536 ∧ cW_unif ≤ 1024 ∧ c0_unif ≤ 1024) ∧
    phaseOverhead rc.init + qTot * phaseOverhead rc.step + phaseOverhead rc.fin ≤
      cX_unif * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
        cW_unif * ((qTot + 1) * (nIO + 1)) + c0_unif

abbrev KindCwCapsLe {Pt : Type}
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep n : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (cInit wInit cFin wFin : ℕ) (cStepK wStepK : Fin 2 → ℕ) : Prop :=
  let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR (Finset.sup (Finset.range qStart) qs)).kindRed
  cInit ≤ R_orig.init.cost ∧ cFin ≤ R_orig.finish.cost ∧
    cStepK 0 ≤ R_orig.handle.cost ∧ cStepK 1 ≤ min R_orig.handle.cost (2 * bits (onlineClampedBudget b).q_total + 1610) ∧
    wInit ≤ 21800 * R_orig.init.cost ∧ wFin ≤ 21800 * R_orig.finish.cost ∧
    wStepK 0 ≤ 21800 * R_orig.handle.cost + 16 * (nIO + 1) ∧
    wStepK 1 ≤ 21800 * min R_orig.handle.cost (2 * bits (onlineClampedBudget b).q_total + 1610) + 16 * (nIO + 1)

abbrev KindReachSpec {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO qTot : ℕ) (hw0 : 0 < w)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (Reach : ℕ → Rk.σ.denote → Prop) : Prop :=
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0; let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
  (∀ v ∈ gsupp J A (wireEval Rk.init (.cons () .nil)), Reach qTot v.2) ∧
  (∀ m s, m < qTot → Reach (m + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp J A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach m v.2)

abbrev KindSimSpec {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO qTot : ℕ) (hw0 : 0 < w)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (rc : RedCode) (f0 f1 : ℕ)
    (InvN : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop) (Reach : ℕ → Rk.σ.denote → Prop)
    (fS : (BhG S ℓ).Domain → ℕ) (XS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ) : Prop :=
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0; let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let E := compFullEMF ℓ Pt w extraTbl; let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc
  let ws := kindWire S ℓ Pt; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
  (∃ XI, CompXB A E EC Rk.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
  (∃ XF0, CompXB A E EC Rk.finish XF0 ∧ ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s → XF0 (.cons s (.cons bOut .nil)) ≤ rc.fin.xMax) ∧
  (compReq E EC Rk.init ≤ rc.init.room ∧ compReq E EC Rk.handle ≤ rc.step.room ∧ compReq E EC Rk.finish ≤ rc.fin.room) ∧
  (compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.init (.cons () .nil) ∧
    (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.finish (.cons s (.cons bOut .nil)))) ∧
  (∀ t, Q_in t → fS t ≤ stepFuel w (phaseFuel 35 rc.step Rk.handle) [f0, f1] ws.game t) ∧
  DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init (compilePhase w E EC rc.init Rk.init) (compLen E EC Rk.init) (35 * Rk.init.cost + rc.init.xMax)
    (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) ∧
  (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
    rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) + XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ fS t ∧
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.step (compilePhase w E EC rc.step Rk.handle) (compLen E EC Rk.handle)
        (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) + XS (.cons s (.cons (Cd.qenc t) .nil)))
        snap (ws.game.encQ t) Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w hw0 Rk t (InvN m))) ∧
  (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
    DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.fin (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish) (35 * Rk.finish.cost + rc.fin.xMax)
      snap (ws.cAOut.encode bOut) Rk.finish (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o))

abbrev KindHaltSpec {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO qTot : ℕ) (hw0 : 0 < w)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (rc : RedCode) (f0 f1 S_R cInit wInit cFin wFin : ℕ) (cStepK wStepK : Fin 2 → ℕ)
    (InvHalt : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop) (Reach : ℕ → Rk.σ.denote → Prop) : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S; let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
  let E := compFullEMF ℓ Pt w extraTbl; let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc
  let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  let qBufOK : ℕ → List Bool → Prop := fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq
  (RAMPhaseHaltsStepAt W_chal w R_base.initP R_base.tInit R_base.tInit S_R ansChal memOK (fun _ snap₀ => ∃ s₀, InvHalt qTot snap₀ s₀ ∧ Reach qTot s₀) (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.initP R_base.tInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimCountAt W_chal w R_base.initP R_base.tInit cInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W_chal w R_base.initP R_base.tInit wInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ())) ∧
  (∀ m snap s (gq : (BhGA S ℓ).Domain), m < qTot → InvHalt (m + 1) snap s → Reach (m + 1) s → (BitCodec.encode gq).length ≤ nIO →
    let tH := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq; let ki := bhQueryKind gq
    RAMPhaseHaltsStepAt W_chal w R_base.handleP tH tH S_R ansChal memOK
      (fun outBits snap' => outBits ≠ [] →
        (∃ ans : (BhGA S ℓ).Range gq, BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) = BitCodec.encode gq ++ outBits) ∧
        outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧ BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧ ∃ s', InvHalt m snap' s' ∧ Reach m s')
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.handleP tH ansChal snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimCountAt W_chal w R_base.handleP tH (cStepK ki) ansChal snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimWordsAt W_chal w R_base.handleP tH (wStepK ki) ansChal snap (BitCodec.encode gq)) ∧
  (∀ m snap s (b_out : Bool), m ≤ qTot → InvHalt m snap s → Reach m s →
    RAMPhaseHaltsStepAt W_chal w R_base.finishP R_base.tFin R_base.tFin S_R ansChal memOK (fun _ _ => True) snap (BitCodec.encode b_out) ∧
    RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.finishP R_base.tFin ansChal snap (BitCodec.encode b_out) ∧
    RAMPhaseMPrimCountAt W_chal w R_base.finishP R_base.tFin cFin ansChal snap (BitCodec.encode b_out) ∧
    RAMPhaseMPrimWordsAt W_chal w R_base.finishP R_base.tFin wFin ansChal snap (BitCodec.encode b_out))

abbrev KindKernelsOut {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (w nIO qTot : ℕ) (hw0 : 0 < w)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP_args w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (A : AnsPred (compKindIface S ℓ Pt MP_args w hw0))
    (R_base R_kind : OracleRAMTransducer) : Prop :=
  let J := compKindIface S ℓ Pt MP_args w hw0
  ∀ B_A : OracleComp (unifSpec + BhG S ℓ) Bool, AllGameQueriesFit nIO B_A →
    simulateQ (implA J A) (R_base.evalKernel w RAMMacros.none ((kindWire S ℓ Pt).withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
      simulateQ (implA J A) (wireRedR Rk (fun _ => truncGame false B_A qTot) ()) ∧
    simulateQ (implA J A) (R_kind.evalKernel w RAMMacros.none ((kindWire S ℓ Pt).withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
      simulateQ (implA J A) (wireRedR Rk (fun _ => truncGame false B_A qTot) ()) ∧
    (IsQueryBoundP B_A (fun q => q.isRight = true) qTot →
      simulateQ (implA J A) (R_base.evalKernel w RAMMacros.none ((kindWire S ℓ Pt).withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
        simulateQ (implA J A) (wireRedR Rk (fun _ => B_A) ()) ∧
      simulateQ (implA J A) (R_kind.evalKernel w RAMMacros.none ((kindWire S ℓ Pt).withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
        simulateQ (implA J A) (wireRedR Rk (fun _ => B_A) ()))

private theorem pred_mul_add_le {k a x b : ℕ} (hk : 1 ≤ k) (h : k * a + x ≤ b) :
    a + ((k - 1) * a + x) ≤ b := by
  rcases k with _ | k; · omega
  simp only [Nat.add_sub_cancel, Nat.succ_mul] at h ⊢; omega

theorem kindChain_obs_kernel_of_red1_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO qTot cnt0 cnt1 : ℕ)
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (hOps : _root_.Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps
      (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk)
    (hU : RedQueriesIn e2eActiveTag Rk)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (extraTbl_ok : ExtraPureMFTblOK ℓ w extraTbl)
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 e2eActiveTag qc)
    (honest_to_A : let e := compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw0
      let implObs := restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ simMPrimAdv ℓ Pt MP (keyIndSpec S)
      ∀ g z a, a ∈ support (implObs (.inr (e.toQ ⟨g, z⟩))) → A g z (e.ansBack ⟨g, z⟩ a))
    (rc : RedCode) (f0 f1 S_R : ℕ) (cInit wInit cFin wFin : ℕ) (cStepK wStepK : Fin 2 → ℕ)
    (InvN InvHalt : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop)
    (Reach : ℕ → Rk.σ.denote → Prop) (fS : (BhG S ℓ).Domain → ℕ)
    (XS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (xb_step : CompXB A (compFullEMF ℓ Pt w extraTbl) (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc) Rk.handle XS)
    (hReach : KindReachSpec S ℓ MP w nIO qTot hw0 Rk A Reach)
    (hSim : KindSimSpec S ℓ MP w nIO qTot hw0 Rk extraTbl qc A rc f0 f1 InvN Reach fS XS)
    (hHalt : KindHaltSpec S ℓ MP w nIO qTot hw0 Rk extraTbl qc rc f0 f1 S_R cInit wInit cFin wFin cStepK wStepK InvHalt Reach) :
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]; let R_kind := zeroStepAtZero qTot R_base
    (∀ T_R c_R W_R cStepU wStepU : ℕ,
      cStepK 0 ≤ cStepU → cStepK 1 ≤ cStepU → wStepK 0 ≤ wStepU → wStepK 1 ≤ wStepU →
      R_base.tInit + qTot * R_base.tStep + R_base.tFin ≤ T_R →
      cInit + qTot * cStepU + cFin ≤ c_R → wInit + qTot * wStepU + wFin ≤ W_R →
      KindChainWithin (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 S_R T_R c_R W_R R_kind) ∧
    (∀ T_R c_R W_R : ℕ,
      R_base.tInit + cnt0 * (f0 + ramKindIO w nIO) + cnt1 * (f1 + ramKindIO w nIO) + R_base.tFin ≤ T_R →
      cInit + cnt0 * cStepK 0 + cnt1 * cStepK 1 + cFin ≤ c_R →
      wInit + cnt0 * wStepK 0 + cnt1 * wStepK 1 + wFin ≤ W_R →
      KindChainWithin (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 S_R T_R c_R W_R R_kind) ∧
    KindObsChain S ℓ MP w nIO qTot cnt0 cnt1 R_kind ∧
    KindKernelsOut S ℓ (mpArgsOfBundle MP) w nIO qTot hw0 Rk A R_base R_kind := by
  intro E EC R_base R_kind
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  let sc := compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0
  let enc := @sEnc (atomicSig ℓ Pt) _; let ws := kindWire S ℓ Pt
  let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
  obtain ⟨hHInit, hHStep, hHFin⟩ := hHalt
  have hChainOf : ∀ (pT pC pW : ℕ → ℕ → ℕ → ℕ) (T_R c_R W_R : ℕ),
      (∀ m k0 k1, R_base.tFin ≤ pT m k0 k1 ∧ cFin ≤ pC m k0 k1 ∧ wFin ≤ pW m k0 k1) →
      (∀ m k0 k1 (gq : (BhGA S ℓ).Domain), (BitCodec.encode gq).length ≤ nIO → (if bhQueryKind gq = 1 then 1 ≤ k1 else 1 ≤ k0) →
        let k0' := if bhQueryKind gq = 1 then k0 else k0 - 1
        let k1' := if bhQueryKind gq = 1 then k1 - 1 else k1
        stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq + pT m k0' k1' ≤ pT (m + 1) k0 k1 ∧
        cStepK (bhQueryKind gq) + pC m k0' k1' ≤ pC (m + 1) k0 k1 ∧ wStepK (bhQueryKind gq) + pW m k0' k1' ≤ pW (m + 1) k0 k1) →
      R_base.tInit + pT qTot cnt0 cnt1 ≤ T_R → cInit + pC qTot cnt0 cnt1 ≤ c_R → wInit + pW qTot cnt0 cnt1 ≤ W_R →
      KindChainWithin (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 S_R T_R c_R W_R R_kind := by
    intro pT pC pW T_R c_R W_R hFinB hStepB hTR hcR hwR
    have hFin0 := hFinB qTot cnt0 cnt1
    rcases Nat.eq_zero_or_pos qTot with hq0 | hqPos
    · subst hq0; dsimp only [R_kind, zeroStepAtZero, ↓reduceIte, KindChainWithin]
      refine ⟨R_base.tInit, cInit, wInit, le_rfl, by omega, by omega, by omega,
        ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ hHInit.1, hHInit.2.1, hHInit.2.2.1, hHInit.2.2.2⟩
      rintro _ snap₀ ⟨s₀, hI₀, hR₀⟩ b_out
      obtain ⟨hSF, hCF, hCntF, hWF⟩ := hHFin 0 snap₀ s₀ b_out le_rfl hI₀ hR₀
      exact ⟨R_base.tFin, cFin, wFin, le_rfl, by omega, by omega, by omega, hSF, hCF, hCntF, hWF⟩
    · rw [show R_kind = R_base by simp [R_kind, zeroStepAtZero, Nat.ne_of_gt hqPos]]
      have hLoop : ∀ (fuel k0 k1 T_rem c_rem W_rem : ℕ) (snap : RAMSnapshot numRegs) (s : Rk.σ.denote),
          fuel ≤ qTot → pT fuel k0 k1 ≤ T_rem → pC fuel k0 k1 ≤ c_rem → pW fuel k0 k1 ≤ W_rem →
          InvHalt fuel snap s → Reach fuel s → KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R_base fuel k0 k1 T_rem c_rem W_rem snap := by
        intro fuel; induction fuel with
        | zero =>
            intro k0 k1 T_rem c_rem W_rem snap s hle hT hc hw hI hR b_out
            have := hFinB 0 k0 k1; obtain ⟨hSF, hCF, hCntF, hWF⟩ := hHFin 0 snap s b_out hle hI hR
            exact ⟨R_base.tFin, cFin, wFin, le_rfl, by omega, by omega, by omega, hSF, hCF, hCntF, hWF⟩
        | succ m ih =>
            intro k0 k1 T_rem c_rem W_rem snap s hle hT hc hw hI hR
            have hFb := hFinB (m + 1) k0 k1
            refine ⟨fun b_out => let ⟨hSF, hCF, hCntF, hWF⟩ := hHFin (m + 1) snap s b_out hle hI hR
              ⟨R_base.tFin, cFin, wFin, le_rfl, by omega, by omega, by omega, hSF, hCF, hCntF, hWF⟩, fun gq hlen hkpos => ?_⟩
            obtain ⟨hST, hSC, hSW⟩ := hStepB m k0 k1 gq hlen hkpos
            obtain ⟨hSH, hCH, hCntH, hWH⟩ := hHStep m snap s gq (by omega) hI hR hlen
            exact ⟨_, cStepK (bhQueryKind gq), wStepK (bhQueryKind gq), le_rfl, by omega, by omega, by omega,
              ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h)
                (fun _ snap' hp hne => let ⟨hAns, hTight, hWF, s', hI', hR'⟩ := hp hne
                  ⟨hAns, hTight, hWF, ih _ _ _ _ _ snap' s' (by omega) (by omega) (by omega) (by omega) hI' hR'⟩) hSH,
              hCH, hCntH, hWH⟩
      exact ⟨R_base.tInit, cInit, wInit, le_rfl, by omega, by omega, by omega,
        ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h)
          (fun _ snap₀ ⟨s₀, hI₀, hR₀⟩ => hLoop qTot cnt0 cnt1 _ _ _ snap₀ s₀ le_rfl (by omega) (by omega) (by omega) hI₀ hR₀)
          hHInit.1, hHInit.2.1, hHInit.2.2.1, hHInit.2.2.2⟩
  have hChainUnif : ∀ T_R c_R W_R cStepU wStepU : ℕ,
      cStepK 0 ≤ cStepU → cStepK 1 ≤ cStepU → wStepK 0 ≤ wStepU → wStepK 1 ≤ wStepU →
      R_base.tInit + qTot * R_base.tStep + R_base.tFin ≤ T_R →
      cInit + qTot * cStepU + cFin ≤ c_R → wInit + qTot * wStepU + wFin ≤ W_R →
      KindChainWithin (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 S_R T_R c_R W_R R_kind :=
    fun T_R c_R W_R cStepU wStepU hc0 hc1 hw0' hw1' hTR hcR hwR =>
      hChainOf (fun f _ _ => f * R_base.tStep + R_base.tFin) (fun f _ _ => f * cStepU + cFin)
        (fun f _ _ => f * wStepU + wFin) T_R c_R W_R (fun _ _ _ => ⟨by omega, by omega, by omega⟩)
        (fun m _ _ gq _ _ => by
          have := stepFuel_le' w R_base.tStep R_base.tStepK (bhGame S ℓ) gq
          have : cStepK (bhQueryKind gq) ≤ cStepU := by rcases bhQueryKind gq with ⟨_ | ⟨_ | _⟩, _⟩ <;> [exact hc0; exact hc1; omega]
          have : wStepK (bhQueryKind gq) ≤ wStepU := by rcases bhQueryKind gq with ⟨_ | ⟨_ | _⟩, _⟩ <;> [exact hw0'; exact hw1'; omega]
          simp only [Nat.succ_mul]; omega) (by omega) (by omega) (by omega)
  have hChainKind : ∀ T_R c_R W_R : ℕ,
      R_base.tInit + cnt0 * (f0 + ramKindIO w nIO) + cnt1 * (f1 + ramKindIO w nIO) + R_base.tFin ≤ T_R →
      cInit + cnt0 * cStepK 0 + cnt1 * cStepK 1 + cFin ≤ c_R → wInit + cnt0 * wStepK 0 + cnt1 * wStepK 1 + wFin ≤ W_R →
      KindChainWithin (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 S_R T_R c_R W_R R_kind :=
    fun T_R c_R W_R hTR hcR hwR =>
      hChainOf (fun _ k0 k1 => k0 * (f0 + ramKindIO w nIO) + k1 * (f1 + ramKindIO w nIO) + R_base.tFin)
        (fun _ k0 k1 => k0 * cStepK 0 + k1 * cStepK 1 + cFin)
        (fun _ k0 k1 => k0 * wStepK 0 + k1 * wStepK 1 + wFin) T_R c_R W_R (fun _ _ _ => ⟨by omega, by omega, by omega⟩)
        (fun _ k0 k1 gq hlen hkpos => by
          have htH := stepFuel_bhGame_two_le w R_base.tStep f0 f1 nIO gq hlen
          rcases hki : bhQueryKind gq with ⟨_ | ⟨_ | _⟩, hklt⟩
          · have hne : (⟨0, hklt⟩ : Fin 2) ≠ 1 := by simp
            simp only [hki, hne, ↓reduceIte] at hkpos htH ⊢
            change _ ∧ cStepK 0 + _ ≤ _ ∧ wStepK 0 + _ ≤ _
            exact ⟨(Nat.add_le_add_right htH _).trans (by
                have := pred_mul_add_le hkpos (le_refl (k0 * (f0 + ramKindIO w nIO) + (k1 * (f1 + ramKindIO w nIO) + R_base.tFin))); omega),
              by have := pred_mul_add_le hkpos (le_refl (k0 * cStepK 0 + (k1 * cStepK 1 + cFin))); omega,
              by have := pred_mul_add_le hkpos (le_refl (k0 * wStepK 0 + (k1 * wStepK 1 + wFin))); omega⟩
          · have heq : (⟨1, hklt⟩ : Fin 2) = 1 := rfl
            simp only [hki, heq, ↓reduceIte] at hkpos htH ⊢
            change _ ∧ cStepK 1 + _ ≤ _ ∧ wStepK 1 + _ ≤ _
            exact ⟨(Nat.add_le_add_right htH _).trans (by
                have := pred_mul_add_le hkpos (le_refl (k1 * (f1 + ramKindIO w nIO) + (k0 * (f0 + ramKindIO w nIO) + R_base.tFin))); omega),
              by have := pred_mul_add_le hkpos (le_refl (k1 * cStepK 1 + (k0 * cStepK 0 + cFin))); omega,
              by have := pred_mul_add_le hkpos (le_refl (k1 * wStepK 1 + (k0 * wStepK 0 + wFin))); omega⟩
          · omega) (by omega) (by omega) (by omega)
  have hExtOn := PureifyOps.compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := J) (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) A hw64 rfl
  have hGen := gen_of_concreteOn_ops E sc qc e2eActiveTag Rk hExtOn hSampOK qc_ok hOps hU (le_refl 35) hwB
  have genStepL := concreteCompileComp_okAtL_on E sc qc e2eActiveTag hExtOn hSampOK qc_ok (le_refl 35) hwB xb_step hOps.2.1 hU.handle
  obtain ⟨hRinit, hRstep⟩ := hReach
  obtain ⟨⟨XI, hXI, bXI⟩, ⟨XF0, hXF0, bXF0⟩, ⟨reqI, reqS, reqF⟩, ⟨fitsI, fitsS, fitsF⟩, hfS, dsInit, dsStep, dsFin⟩ := hSim
  have hInitOK : PhaseOK w RAMMacros.none enc A R_base.initP R_base.tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode ())
      Rk.init (.cons () .nil) id (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) :=
    phaseOK_of_genOKC (hGen.init hXI) rc.init reqI _ _ _ bXI _ _ dsInit fitsI
  have hStepOK_canon : ∀ m t snap s, m < qTot → Q_in t → InvN (m + 1) snap s → Reach (m + 1) s →
      PhaseOKG w RAMMacros.none enc A R_base.handleP (fS t) snap (ws.game.encQ t) Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w hw0 Rk t (InvN m)) :=
    fun m t snap s hm ht hI hR => let ⟨hfle, hds⟩ := dsStep m t snap s ht hm hI hR
      phaseOKG_mono w RAMMacros.none enc A _ hfle _ _ _ _ _ _
        (phaseOKG_of_genOKCF genStepL rc.step reqS snap (ws.game.encQ t) _ _ le_rfl id _ hds (fitsS m t snap s ht hm hI hR))
  have hStepOK : ∀ m t snap s, m < qTot → Q_in t → InvN (m + 1) snap s → Reach (m + 1) s →
      PhaseOKG w RAMMacros.none enc A R_base.handleP (fS t) snap (ws.game.encQ t) Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (fun p q => ws.game.decR t p.1 = (e2eTargetGameCodecSat S ℓ Pt w).rdec t q.1 ∧ InvN m p.2 q.2) :=
    fun m t snap s hm ht hI hR =>
      phaseOKG_mono_rel (fun _ _ h => ⟨h.2.2.1, h.2.2.2.2.2⟩) (hStepOK_canon m t snap s hm ht hI hR)
  have hFinOK := fun m snap s bOut hm hI hR =>
    phaseOKG_of_genOKC (hGen.finish hXF0) rc.fin reqF _ _ _ (bXF0 m snap s bOut hm hI hR) _ _
      (dsFin m snap s bOut hm hI hR) (fitsF m snap s bOut hm hI hR)
  have hObs : KindObsChain S ℓ MP w nIO qTot cnt0 cnt1 R_kind := by
    rcases Nat.eq_zero_or_pos qTot with hq0 | hqPos
    · subst hq0; intro _ _; trivial
    · rw [show R_kind = R_base by simp [R_kind, zeroStepAtZero, Nat.ne_of_gt hqPos]]
      let eW := compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw0
      let implObs := restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ simMPrimAdv ℓ Pt MP (keyIndSpec S)
      have hAnsObs : AnswersIn (implObs ∘ₛ eW.impl) A := by
        intro g z y hy; rw [QueryImpl.apply_compose] at hy; simp [WireIso.impl] at hy
        obtain ⟨a, ha, rfl⟩ := hy; exact honest_to_A g z a ha
      have hObsLoop : ∀ (fuel k0 k1 : ℕ) (snap : RAMSnapshot numRegs) (s : Rk.σ.denote),
          fuel ≤ qTot → InvN fuel snap s → Reach fuel s → KindObsLoop S ℓ MP w nIO R_base fuel k0 k1 snap := by
        intro fuel; induction fuel with
        | zero => intros; trivial
        | succ m ih =>
            intro k0 k1 snap s hle hI hR; dsimp only [KindObsLoop]; intro gq hlen _ pair hpair
            rw [← QueryImpl.simulateQ_compose] at hpair
            obtain ⟨v, hvG, _, hne, hEnc, hDec, hTight, hWF, hIm⟩ := phaseOKG_support_of_answersIn eW w RAMMacros.none enc A
              R_base.handleP _ snap (BitCodec.encode gq) Rk.handle _ id _
              (phaseOKG_mono w RAMMacros.none enc A R_base.handleP (hfS gq hlen) snap (ws.game.encQ gq) Rk.handle _ id _
                (hStepOK_canon m gq snap s (by omega) hlen hI hR)) implObs hAnsObs pair hpair
            exact ⟨hne, ⟨_, hEnc, hDec⟩, hTight, hDec.symm ▸ hWF,
              ih _ _ pair.2 v.2 (by omega) hIm (hRstep m s (by omega) hR gq hlen v hvG)⟩
      intro p₀ hp₀; rw [← QueryImpl.simulateQ_compose] at hp₀
      obtain ⟨v₀, hv₀G, _, _, hI₀⟩ := phaseOK_support_of_answersIn eW w RAMMacros.none enc A R_base.initP R_base.tInit
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) Rk.init (.cons () .nil) id _ hInitOK implObs hAnsObs p₀ hp₀
      exact hObsLoop qTot cnt0 cnt1 p₀.2 v₀.2 le_rfl hI₀ (hRinit v₀ hv₀G)
  have hKernels : ∀ B_A : OracleComp (unifSpec + BhG S ℓ) Bool, AllGameQueriesFit nIO B_A →
      simulateQ (implA J A) (R_base.evalKernel w RAMMacros.none (ws.withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
        simulateQ (implA J A) (wireRedR Rk (fun _ => truncGame false B_A qTot) ()) ∧
      simulateQ (implA J A) (R_kind.evalKernel w RAMMacros.none (ws.withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
        simulateQ (implA J A) (wireRedR Rk (fun _ => truncGame false B_A qTot) ()) ∧
      (IsQueryBoundP B_A (fun q => q.isRight = true) qTot →
        simulateQ (implA J A) (R_base.evalKernel w RAMMacros.none (ws.withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
          simulateQ (implA J A) (wireRedR Rk (fun _ => B_A) ()) ∧
        simulateQ (implA J A) (R_kind.evalKernel w RAMMacros.none (ws.withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
          simulateQ (implA J A) (wireRedR Rk (fun _ => B_A) ())) := fun B_A hFit => by
    have hG_A := allGameQueries_of_fit B_A hFit
    have hK_trunc : simulateQ (implA J A) (R_base.evalKernel w RAMMacros.none (ws.withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
        simulateQ (implA J A) (wireRedR Rk (fun _ => truncGame false B_A qTot) ()) := by
      rw [← evalKernel_truncGame R_base w RAMMacros.none (ws.withBridge (wireBridgeT J)) (fun _ => B_A) () qTot]
      exact withKindFuels_compileRedB_kernel_eq_of_phases Rk rc [f0, f1] (ws.withBridge (wireBridgeT J)) InvN Reach () qTot
        fS hfS hRinit hRstep hInitOK hStepOK hFinOK (fun _ => truncGame false B_A qTot)
        (fun _ => isQueryBoundP_truncGame_isRight false B_A qTot) (fun _ => allGameQueries_truncGame false hG_A qTot)
    have hZ := zeroStepAtZero_evalKernel qTot w RAMMacros.none R_base (ws.withBridge (wireBridgeT J)) (fun _ => B_A) ()
    refine ⟨hK_trunc, (congrArg (simulateQ (implA J A)) hZ).trans hK_trunc, fun hQB => ?_⟩
    have hK_qb := withKindFuels_compileRedB_kernel_eq_of_phases Rk rc [f0, f1] (ws.withBridge (wireBridgeT J)) InvN Reach () qTot
      fS hfS hRinit hRstep hInitOK hStepOK hFinOK (fun _ => B_A) (fun _ => hQB) (fun _ => hG_A)
    exact ⟨hK_qb, (congrArg (simulateQ (implA J A)) hZ).trans hK_qb⟩
  exact ⟨hChainUnif, hChainKind, hObs, hKernels⟩

theorem kindChain_exec_witness_of_dual {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (R_base : OracleRAMTransducer) (f0 f1 S_R cInit wInit cFin wFin : ℕ) (cStepK wStepK : Fin 2 → ℕ)
    (hTotTime :
      let nIO := sessionIOBound ℓ qep n; let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
      (zeroStepAtZero qTot R_base).tInit + qTot * (zeroStepAtZero qTot R_base).tStep +
        (zeroStepAtZero qTot R_base).tFin ≤ modelRAMTime S ℓ qep b qStart qs nIO)
    (hKB_base :
      let nIO := sessionIOBound ℓ qep n; let cnt := bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i)
      R_base.tInit + cnt 0 * (f0 + ramKindIO w nIO) + cnt 1 * (f1 + ramKindIO w nIO) +
        R_base.tFin ≤ modelRAMTimeByKind S ℓ qep b qStart qs nIO)
    (hcw : KindCwCapsLe S ℓ MP qep n b qStart qs cInit wInit cFin wFin cStepK wStepK)
    (hChainUnif :
      let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR; let cnt := bhKindCounts b qStart qDR
      ∀ T_R c_R W_R cStepU wStepU : ℕ,
        cStepK 0 ≤ cStepU → cStepK 1 ≤ cStepU → wStepK 0 ≤ wStepU → wStepK 1 ≤ wStepU →
        R_base.tInit + qTot * R_base.tStep + R_base.tFin ≤ T_R →
        cInit + qTot * cStepU + cFin ≤ c_R → wInit + qTot * wStepU + wFin ≤ W_R →
        KindChainWithin (Pt := Pt) S ℓ w nIO qTot (cnt 0) (cnt 1) S_R T_R c_R W_R (zeroStepAtZero qTot R_base))
    (hChainKind :
      let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR; let cnt := bhKindCounts b qStart qDR
      ∀ T_R c_R W_R : ℕ,
        R_base.tInit + cnt 0 * (f0 + ramKindIO w nIO) + cnt 1 * (f1 + ramKindIO w nIO) + R_base.tFin ≤ T_R →
        cInit + cnt 0 * cStepK 0 + cnt 1 * cStepK 1 + cFin ≤ c_R →
        wInit + cnt 0 * wStepK 0 + cnt 1 * wStepK 1 + wFin ≤ W_R →
        KindChainWithin (Pt := Pt) S ℓ w nIO qTot (cnt 0) (cnt 1) S_R T_R c_R W_R (zeroStepAtZero qTot R_base)) :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR; let cnt := bhKindCounts b qStart qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    ∃ T_R_exec c_R_exec W_R_exec : ℕ,
      c_R_exec ≤ c_min ∧
      2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
      KindChainWithin (Pt := Pt) S ℓ w nIO qTot (cnt 0) (cnt 1) S_R T_R_exec c_R_exec W_R_exec
        (zeroStepAtZero qTot R_base) := by
  intro nIO qDR qTot cnt c_min; let qInst := Finset.sup (Finset.range qStart) qs
  obtain ⟨hUnCostU, hUnCostK⟩ := redsHalted_kindRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qs
  obtain ⟨hcI, hcF, hcS0, hcS1, hwI, hwF, hwS0, hwS1⟩ := hcw
  set R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed
  refine ⟨ramTime c_min qTot nIO, c_min, 21800 * c_min + 32 * (qTot * (nIO + 1)), le_rfl, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (nIO + 1) (by omega : qTot ≤ qTot + 1)
    have : 65536 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) ≤ ramTime c_min qTot nIO := by
      dsimp only [ramTime, _root_.MainSecurity.RAMBound.ramTimeK, _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]; omega
    omega
  · rcases Nat.le_total (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) with hle | hle
    · rw [show c_min = bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ by dsimp only [c_min, modelStepCostMin, qDR, qInst]; exact min_eq_left hle]
      exact hChainUnif _ _ _ R_orig.handle.cost (21800 * R_orig.handle.cost + 16 * (nIO + 1))
        hcS0 (hcS1.trans (Nat.min_le_left _ _)) hwS0 (hwS1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 21800 (Nat.min_le_left _ _)) _))
        (by rw [← Inst1.zeroStepAtZero_total qTot R_base]; exact hTotTime)
        (by dsimp only [prefRedSat, qDR, qInst, qTot] at hcI hcF hUnCostU ⊢; omega)
        (by have hmul : qTot * (21800 * R_orig.handle.cost + 16 * (nIO + 1)) = 21800 * (qTot * R_orig.handle.cost) + 16 * (qTot * (nIO + 1)) := by ring
            dsimp only [qDR, qInst, qTot, nIO] at hwI hwF hmul hUnCostU ⊢; omega)
    · rw [show c_min = bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ by dsimp only [c_min, modelStepCostMin, qDR, qInst]; exact min_eq_right hle]
      exact hChainKind _ _ _ hKB_base
        (by have h0 := Nat.mul_le_mul_left (cnt 0) hcS0; have h1 := Nat.mul_le_mul_left (cnt 1) (hcS1.trans (Nat.min_le_right _ _))
            dsimp only [cnt, qDR, qInst] at hcI hcF h0 h1 hUnCostK ⊢; omega)
        (by have h0 := Nat.mul_le_mul_left (cnt 0) hwS0
            have h1 := Nat.mul_le_mul_left (cnt 1) (hwS1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 21800 (Nat.min_le_right _ _)) _))
            have hio0 := Nat.mul_le_mul_right (nIO + 1) (show cnt 0 ≤ qTot by dsimp only [cnt, bhKindCounts, qTot, qDR]; omega)
            have hio1 := Nat.mul_le_mul_right (nIO + 1) (show cnt 1 ≤ qTot by dsimp only [cnt, bhKindCounts, qTot, qDR]; omega)
            have hmul0 : cnt 0 * (21800 * R_orig.handle.cost + 16 * (nIO + 1)) = 21800 * (cnt 0 * R_orig.handle.cost) + 16 * (cnt 0 * (nIO + 1)) := by ring
            have hmul1 : cnt 1 * (21800 * (2 * bits (onlineClampedBudget b).q_total + 1610) + 16 * (nIO + 1)) =
                21800 * (cnt 1 * (2 * bits (onlineClampedBudget b).q_total + 1610)) + 16 * (cnt 1 * (nIO + 1)) := by ring
            dsimp only [cnt, qDR, qInst, qTot, nIO] at hwI hwF h0 h1 hio0 hio1 hmul0 hmul1 hUnCostK ⊢; omega)

end KindNativeChain

end Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
