/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import AllBhKiQueriesFit, deqOnAnsAt, deqOnAnsPred, restrictAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import MPrimSessHonest, SessHonestAns, modelSessChalPreds appear in public signatures
import Computational.Proofs.E2E.BinaryHarnessCostedRedsV1
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Semantic Kernel, `IsQueryBoundP`, & Joint-Coupling Bridges for `redsHalted` (`HaltedCompiledInst`, SC5)

Untrusted, proofs only (`Computational/Proofs/`). Supplies the semantic half of both
`ModelAdvKLink.CompiledHaltedKindForNative` and `ModelSessLeafLink.CompiledHaltedPrefixForNative`
over `HaltedInst.haltedPureKindRedSat` and `HaltedInst.haltedPurePrefixRed2Sat`.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRAMTransducer RAMMacros RAMSnapshot
  RAMTransducerMid RAMWordWindow TargetWireBridge TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec capQ eqOnAnsAt restrictAnsAt specAnsAt unifBridge)
open _root_.SignalPqxdh (KeyIndAdversary KeyIndQuery Primitives QueryBounded QueryBudget Setup
  keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 keyIndAnsBudget)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhClassifyTarget bhClassifyTargetOnly bhE2ECostBudget
  bhE2ECostBudgetMin bhIdKeyOf
  bhKindCounts bhModelSmDefault bhTargetGameSpec e2eTargetGameCodec isSmTargetQuery
  keyIndReductionBudget runFuel_queryBound_of_step_le stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG kindWire modelCls
  modelDflt modelWireMin prefixStage1 prefixStage2 prefixWire)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty atomicE2EOps atomicPureOps atomicSig e2eKeyIndTargetIface
  e2eSessionTargetIface keyIndQT keyIndQenc prefixCtxT runFuel sidT sidV smQT smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (makesAtMostQueries prefixSubprogramsHalted
  redsHalted redsHalted_familyBounded redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy emptyDrvStateHaltedE
  promoteSlotKHaltedC)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (HaltedPrefixSubprograms drvHaltedTy
  prefixHandlePostHalted prefixHandlePostHalted_queries_le prefixHandlePreHalted
  prefixKiStepHaltedC prefixKiStepHaltedC_queries prefixRedHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval (mem_support_of_mem_support_stageOneAsProbComp)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval Iface.addRest OpQTbl
  SampQTbl TEmbed guardQ inlRed2 liftC liftE liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (simOpt)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv simulateQ_ansGuard_run_inv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard wireBridge wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampI reSampR reSampR2
  totalCost_reSampR2 totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA run_eq_of_implA
  transducer_eval_eq_stateful_of_kernel' unguard unguard_compose)
open Computational.Proofs.WordRAM.Compile.TwoStage (simulateQ_wireEval1 simulateQ_wireEval2
  wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit deqOnAnsAt
  deqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps
  (redsHalted_reSampR_kindRed_allKeyIndQueriesFit_of_kiFit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr haltedPureKindRedSat
  haltedPurePrefixRed2Sat simulateQ_haltedPureKindRedSat_eval
  simulateQ_haltedPurePrefixRed2Sat_eval1_and_eval2 withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindBridgeCompat
  compKindIface compKindIso hwPos modelTblOK_modelRawTbl zeroStepAtZero zeroStepAtZero_eval)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (bridgeCompatJ_prefixLift₁
  bridgeCompatJ_prefixLift₂ e2eSessionReSampFn e2eSessionTargetIfaceR
  fwdU_e2eSessionTargetIfaceR_wQ liftPureRed2 prefixLiftIface prefixWireBij
  red2Ops_isPure_liftRestRed2 stageOneModelImpl)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  SessHonestAns modelSessChalPreds)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (pureifyRed2_eval1
  pureifyRed2_eval2)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOrig liftRestRed2_eval1_modelCls_bounds liftRestRed2_eval2_modelCls_bounds wOrig)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (answersInSInv_capChal capChal
  capQ_eq_self simulateQ_capQ simulateQ_capQ_eq_of_stateful)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (mem_support_simOpt' simOpt_lift'
  simOpt_map')
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq
  reSampR_keyInd_queryBounded_iff)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (eval1_transport eval2_transport
  eval_transport)

local instance instCompKindDomCodec (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) :=
  (compKindBij S ℓ Pt MP w hw).domCodec

local instance instCompKindPairCodec (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) :=
  (compKindBij S ℓ Pt MP w hw).pairCodec

/-! ## §1. `unifBridge` & `simMPrimAdv` Identities -/

section WireIdentities

theorem unifBridge_toQueryImpl_eq_ofLift {ι : Type} (W : OracleSpec ι) :
    (unifBridge W).toQueryImpl = QueryImpl.ofLift (unifSpec + W) (OracleComp (unifSpec + W)) := by
  funext q; rcases q with u | w <;> rfl

theorem eval_kindWire_eq_evalKernel {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (x : Unit) (qFuel : ℕ) :
    R.eval wd M (kindWire S ℓ Pt) Adv x qFuel =
      R.evalKernel wd M (kindWire S ℓ Pt) Adv x qFuel := by
  unfold OracleRAMTransducer.eval
  change simulateQ (unifBridge (MPrimG ℓ Pt + keyIndSpec S)).toQueryImpl _ = _
  rw [unifBridge_toQueryImpl_eq_ofLift]; exact simulateQ_id' _

theorem eval1_prefixWire_eq_eval1Kernel {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool) (x : Unit) (qFuel : ℕ) :
    R.eval1 wd M (prefixWire S ℓ Pt) Adv x qFuel =
      R.eval1Kernel wd M (prefixWire S ℓ Pt) Adv x qFuel := by
  unfold MainSecurity.TwoStageRAMTransducer.eval1
  change simulateQ (unifBridge (MPrimG ℓ Pt + SessG ℓ)).toQueryImpl _ = _
  rw [unifBridge_toQueryImpl_eq_ofLift]; exact simulateQ_id' _

theorem eval2_prefixWire_eq_eval2Kernel {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (mid : RAMTransducerMid (BhG S ℓ) Bool R.r) (y : Bool) (qFuel : ℕ) :
    R.eval2 wd M (prefixWire S ℓ Pt) mid y qFuel =
      R.eval2Kernel wd M (prefixWire S ℓ Pt) mid y qFuel := by
  unfold MainSecurity.TwoStageRAMTransducer.eval2
  change simulateQ (unifBridge (MPrimG ℓ Pt + SessG ℓ)).toQueryImpl _ = _
  rw [unifBridge_toQueryImpl_eq_ofLift]; exact simulateQ_id' _

theorem simMPrimAdv_eq_sim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [Inhabited Pt] {ιW : Type} (MP : ModelPrimBundle ℓ Pt) (W : OracleSpec ιW) :
    simMPrimAdv ℓ Pt MP W =
      (⟨MP.P, ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩⟩ :
        ModelPrimArgs ℓ Pt).sim W := by
  funext q; rcases q with u | ((p | p) | t) <;> rfl

end WireIdentities

/-! ## §2. 1-Stage `oa_resamp` Specification & Uncapped `eqOnAnsAt` Kernel Bridge -/

section KindSemanticBridge

private theorem run'_lift_stateless {ι ιx : Type} {spec₀ : OracleSpec ι} {specX : OracleSpec ιx}
    (implX : QueryImpl spec₀ (OracleComp specX)) {α : Type} (X : OracleComp spec₀ α) :
    (simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run' () = simulateQ implX X := by
  have hrun : (simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run () =
      (fun a => (a, ())) <$> simulateQ implX X := by
    induction X using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q kX ih =>
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, StateT.run_lift,
        bind_assoc, pure_bind, ih, map_bind]
  rw [StateT.run'_eq, hrun, Functor.map_map]; exact id_map _

private theorem answersInSInv_stateless {S₀ : Sig} {ι ιx : Type} {T : OracleSpec ι} {J : Iface S₀ T}
    {A : AnsPred J} {specX : OracleSpec ιx} (implX : QueryImpl T (OracleComp specX))
    (himplX : ∀ g z u, u ∈ support (implX (J.enc g z)) → A g z (J.dec g z u)) :
    AnswersInSInv ((fun q => StateT.lift (implX q) :
        QueryImpl T (StateT Unit (OracleComp specX))) ∘ₛ wireBridge J)
      A (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => trivial, fun g z _ _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl T (StateT Unit (OracleComp specX)))
    (J.dec g z <$> (liftM (T.query (J.enc g z)) : OracleComp T _))).run ()) at hp
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at hp
  obtain ⟨⟨u, ⟨⟩⟩, hu, rfl⟩ := hp
  change (u, ()) ∈ support ((StateT.lift (implX (J.enc g z)) : StateT Unit (OracleComp specX) _).run ()) at hu
  rw [StateT.run_lift, mem_support_bind_iff] at hu
  obtain ⟨u', hu', hPure⟩ := hu
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hPure
  exact hPure.1 ▸ himplX g z u' hu'

/-- Unconditional `QueryBounded`, `AllGameQueriesFit n`, and `deqOnAnsAt (keyIndAnsBudget S)` on
`oa_resamp := (reSampR (atomicSampFn ℓ Pt w hw0) Re.kindRed).eval (fun _ => B_A) ()`. -/
theorem haltedKindResamp_spec {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hw0 : 0 < w) (hnMin : modelWireMin ≤ n)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hfitKi : AllBhKiQueriesFit S ℓ n B_A) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let oa_resamp :=
      (reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw0) Re.kindRed).eval
        (fun _ => B_A) ()
    QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) (keyIndReductionBudget S qStart b) ∧
    AllGameQueriesFit n oa_resamp ∧
    deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (Re.kindRed.eval (fun _ => B_A) ()) oa_resamp :=
  ⟨(reSampR_keyInd_queryBounded_iff (atomicSampFn ℓ Pt w hw0) (atomicSampFn_deq ℓ Pt w hw0)
      (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart
        (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs)).kindRed
      (fun _ => B_A) () (keyIndReductionBudget S qStart b)).2
      (makesAtMostQueries (Pt := Pt) S ℓ P C K qep decT encT b qStart qs B_A
        (targetAdvPerInstanceBounded_of_bh hBh)).1,
   redsHalted_reSampR_kindRed_allKeyIndQueriesFit_of_kiFit (Pt := Pt) S ℓ P C K qep decT encT
      b qStart (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs) n
      (atomicSampFn ℓ Pt w hw0) (atomicSampFn_deq ℓ Pt w hw0) hS hnMin B_A hfitKi,
   deqOnAnsAt.of_advEq (keyIndAnsBudget S)
      (show DEqS (advCoin (keyIndSpec S)) _ _ from
        (eval_reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw0)
          (atomicSampFn_deq ℓ Pt w hw0)
          (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart
            (∑ k ∈ Finset.range qStart, qs k) (Finset.sup (Finset.range qStart) qs)).kindRed
          (fun _ => B_A) ()).symm)⟩

/-- Uncapped `eqOnAnsAt (keyIndAnsBudget S)` between `oa_resamp` and
`simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (R_kind.evalKernel …)` from the 1-stage `implA`
kernel equality on `haltedPureKindRedSat` (usable both directly and under `zeroStepAtZero qTot`). -/
theorem haltedKindKernel_eqOnAnsAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w : ℕ) (hw : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (R_base : OracleRAMTransducer)
    (A : AnsPred (compKindIface S ℓ Pt
      ⟨MP.P, ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩⟩
      w (hwPos hw)))
    (himpl :
      let MP_args : ModelPrimArgs ℓ Pt :=
        ⟨MP.P, ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩⟩
      let J := compKindIface S ℓ Pt MP_args w (hwPos hw)
      ∀ g z u,
        u ∈ support ((restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ
            MP_args.sim (keyIndSpec S)) (J.enc g z)) →
          A g z (J.dec g z u))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hK :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let MP_args : ModelPrimArgs ℓ Pt :=
        ⟨MP.P, ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩⟩
      let J := compKindIface S ℓ Pt MP_args w (hwPos hw)
      let Rk_pure := haltedPureKindRedSat S ℓ MP_args qep w hw b qStart qDR qInst
      simulateQ (implA J A)
          (R_base.evalKernel w RAMMacros.none
            ((kindWire S ℓ Pt).withBridge (wireBridgeT J)) (fun _ => B_A) () qTot) =
        simulateQ (implA J A) (wireRedR Rk_pure (fun _ => B_A) ())) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Re := redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst
    let oa_resamp :=
      (reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w (hwPos hw))
        Re.kindRed).eval (fun _ => B_A) ()
    let R_kind := zeroStepAtZero qTot R_base
    eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (R_kind.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot)) := by
  intro qDR qInst qTot Re oa_resamp R_kind
  let MP_args : ModelPrimArgs ℓ Pt :=
    ⟨MP.P, ⟨MP.sP.C, MP.sP.K, MP.sP.Dh, MP.sP.encPt, MP.sP.encT, MP.sP.decT, MP.sP.lam⟩⟩
  let hw0 := hwPos hw; let J := compKindIface S ℓ Pt MP_args w hw0
  let Rk_pure := haltedPureKindRedSat S ℓ MP_args qep w hw b qStart qDR qInst
  let impl0 : QueryImpl (unifSpec + (MPrimG ℓ Pt + keyIndSpec S))
      (OracleComp (unifSpec + specAnsAt (keyIndSpec S) (keyIndAnsBudget S))) :=
    restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ MP_args.sim (keyIndSpec S)
  have hRun := transducer_eval_eq_stateful_of_kernel' Rk_pure R_base w RAMMacros.none
    ((kindWire S ℓ Pt).withBridge (wireBridgeT J)) (wireBridgeT_toQueryImpl J) A
    (fun _ => B_A) () qTot hK (fun q => StateT.lift (impl0 q)) (fun _ => True)
    (answersInSInv_stateless impl0 himpl) () trivial
  rw [run'_lift_stateless, run'_lift_stateless] at hRun
  have hTr : R_base.eval w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot =
      R_base.eval w RAMMacros.none ((kindWire S ℓ Pt).withBridge (wireBridgeT J)) (fun _ => B_A) () qTot :=
    eval_transport (compKindIso S ℓ Pt MP_args w hw0) R_base w RAMMacros.none (kindWire S ℓ Pt) _
      (fun _ => B_A) () qTot fun q => by rw [compKindBridgeCompat S ℓ Pt MP_args w hw0 q, wireBridgeT_toQueryImpl]
  unfold eqOnAnsAt
  rw [← eval_kindWire_eq_evalKernel S ℓ R_kind, show R_kind = zeroStepAtZero qTot R_base from rfl,
    zeroStepAtZero_eval, hTr, simMPrimAdv_eq_sim, ← QueryImpl.simulateQ_compose]
  change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)) oa_resamp = simulateQ impl0 _
  rw [hRun]; dsimp only [impl0, Rk_pure]
  rw [QueryImpl.simulateQ_compose,
    simulateQ_haltedPureKindRedSat_eval S ℓ MP_args qep w hw b qStart qDR qInst hwInst (fun _ => B_A)]

end KindSemanticBridge

/-! ## §3. All-Branch `![0, c]`, `![qTot, c]`, and `![qs k, c]` Bounds on `haltedPurePrefixRed2Sat` -/

section PrefixQueryBounds

private theorem fwdU_liftSess_zero {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) (n : ℕ) :
    ((withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))).fwdU n).IsQueryBoundP
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) 0 :=
  fwdU_withOpQ_isQueryBoundP_zero _ (fun m => IsQueryBoundP.of_imp
    (fun i hi => by rcases i with _ | _ <;> simp [modelE, TEmbed.mid, modelCls, wQ] at hi ⊢)
    (fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0 m)) n

private theorem liftPureC_isQueryBoundP_of_queries {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (ρ : Env Γ) {qW : ℕ} (hq : c.queries (fun _ => 1) (fun _ => 0) ≤ qW) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    let cR := reSampC (e2eSessionReSampFn ℓ Pt w hw0) c
    let cL := Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) cR)
    IsQueryBoundP (cL.eval ρ) (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) qW := by
  intro I cR cL; have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  rw [Comp.inlR_eval]
  refine (Comp.queryBound_eval (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true)
    (wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1))
    (fun _ => 0) ?_ (fwdU_liftSess_zero MP hw0) _ ρ).mono ?_
  · rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
      simp only [withOpQ, hio, Option.get_some] at hp; rw [(htbl o io hio).2 z] at hp; cases hp
    · cases hs
    · simp [wOrig]
  · exact ((liftC_queries_wOrig (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
      (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I) (fun _ => 1) cR).trans
      (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c)).le.trans hq

private theorem withCodec2Sat_liftPureRed2_modelCls_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    {qTot c : ℕ} (hc : R_orig.totalCost qTot ≤ c)
    (hq1 : R_orig.init.queries (fun _ => 1) (fun _ => 0) +
      R_orig.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R_orig.chDone.queries (fun _ => 1) (fun _ => 0) = 0)
    (hq2 : R_orig.totalQueries (fun _ => 1) (fun _ => 0) qTot ≤ qTot) :
    (∀ Adv x dflt (j : Fin 2), IsQueryBoundP ((liftPureRed2 MP (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig))).eval1 Adv x qTot dflt)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j)) ∧
    (∀ m y dflt (j : Fin 2), IsQueryBoundP ((liftPureRed2 MP (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig))).eval2 m y qTot dflt)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j)) := by
  let R₀ : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (e2eSessionTargetIfaceR ℓ Pt w hw0) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
    .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
    reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig
  let R_sat := withCodec2Sat w R₀; let Rp := liftPureRed2 MP R_sat; have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have hqi : R_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) R_orig.init).trans (by omega)
  have hqp : R_sat.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) R_orig.handlePre).trans (by omega)
  have hqd : R_sat.chDone.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) R_orig.chDone).trans (by omega)
  have hq1' : R_sat.init.queries (fun _ => 1) (fun _ => 0) + qTot * R_sat.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R_sat.chDone.queries (fun _ => 1) (fun _ => 0) ≤ 0 := by rw [hqi, hqp, hqd]; simp
  have hq2' : R_sat.totalQueries (fun _ => 1) (fun _ => 0) qTot ≤ qTot :=
    (totalQueries_reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig (fun _ => 1) (fun _ => 0) qTot).trans_le hq2
  have hc' : R_sat.totalCost qTot ≤ c := (totalCost_reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig qTot).trans_le hc
  refine ⟨fun Adv x dflt j => ?_, fun m y dflt j => ?_⟩
  · change IsQueryBoundP (Rp.eval1 Adv x qTot dflt) _ _
    rw [show Rp.eval1 Adv x qTot dflt = _ from pureifyRed2_eval1 _ (red2Ops_isPure_liftRestRed2 MP R_sat) Adv x qTot dflt]
    exact liftRestRed2_eval1_modelCls_bounds htbl (fun _ => rfl) (fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0) R_sat Adv x dflt hq1' hc' j
  · change IsQueryBoundP (Rp.eval2 m y qTot dflt) _ _
    rw [show Rp.eval2 m y qTot dflt = _ from pureifyRed2_eval2 _ (red2Ops_isPure_liftRestRed2 MP R_sat) m y qTot dflt]
    exact liftRestRed2_eval2_modelCls_bounds htbl (fun _ => rfl) (fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0) R_sat m y dflt hq2' hc' j

/-- Stage-1 (`![0, c]`) and Stage-2 (`![qTot, c]`) syntactic `modelCls` bounds on
`haltedPurePrefixRed2Sat`. -/
theorem haltedPurePrefixRed2Sat_modelCls_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    (∀ Adv x dflt (j : Fin 2),
      IsQueryBoundP (Rp.eval1 Adv x qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j)) ∧
    (∀ m y dflt (j : Fin 2),
      IsQueryBoundP (Rp.eval2 m y qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j)) := by
  intro qDR qInst qTot c Rp; dsimp only [Rp]; rw [haltedPurePrefixRed2Sat]
  have hFam := (redsHalted_familyBounded (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qs).1.2 k hk
  have hCost := redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qs k
  exact withCodec2Sat_liftPureRed2_modelCls_bounds S ℓ MP w hw0 _ hCost hFam.2.2.1 hFam.2.2.2.1

private theorem paused_qb_of_mem_support_run1 {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src] {α : Type} (dflt : α) :
    ∀ {oa : OracleComp (unifSpec + G) α} {q : ℕ}, oa.IsQueryBoundP P_src q →
      ∀ (fuel : ℕ) (s : R.σ.denote) (t : κ) (c : ch.denote) (p : R.π.denote)
        (s' : R.σ.denote) (cont : G t → OracleComp (unifSpec + G) α),
        Mid.paused t c p s' cont ∈ support (R.run1 dflt oa fuel s) →
        ∀ v, (cont v).IsQueryBoundP P_src q := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ _ hm; simp [TwoStageCostedReduction.run1] at hm
  | query_bind q_oa mx ih =>
    intro q hq fuel s t c p s' cont hm
    rw [isQueryBoundP_query_bind_iff] at hq
    have hmx : ∀ u, (mx u).IsQueryBoundP P_src q := fun u => by
      by_cases hp : P_src q_oa <;> simp only [hp, ↓reduceIte] at hq
      · exact (hq.2 u).mono (by omega)
      · exact hq.2 u
    rcases q_oa with _ | g
    · simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm
      obtain ⟨u, -, hm⟩ := hm; exact ih u (hmx u) fuel s t c p s' cont hm
    · cases fuel with
      | zero => simp [TwoStageCostedReduction.run1] at hm
      | succ f =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm
        obtain ⟨⟨v, s₁⟩ | ⟨c₁, p₁, s₁⟩, -, hm⟩ := hm
        · exact ih (Cd.rdec g v) (hmx _) f s₁ t c p s' cont hm
        · simp only [support_pure, Set.mem_singleton_iff, Mid.paused.injEq] at hm
          obtain ⟨rfl, -, -, -, hcont⟩ := hm; cases hcont; exact hmx

private theorem paused_qb_of_mem_support_eval1 {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {P_src : (unifSpec + G).Domain → Prop} [DecidablePred P_src]
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) (q : ℕ) (hAdv : ∀ a, (Adv a).IsQueryBoundP P_src q)
    (c0 : ch.denote) (t : κ) (c : ch.denote) (p : R.π.denote) (s' : R.σ.denote)
    (cont : G t → OracleComp (unifSpec + G) aOut.denote)
    (hmem : (c0, Mid.paused t c p s' cont) ∈ support (R.eval1 Adv x fuel dflt)) :
    ∀ v, (cont v).IsQueryBoundP P_src q := by
  dsimp only [TwoStageCostedReduction.eval1] at hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨⟨a0, s0⟩, -, hmem⟩ := hmem
  rw [mem_support_bind_iff] at hmem; obtain ⟨m0, hm0, hmem⟩ := hmem
  cases m0 with
  | done _ _ =>
    rw [mem_support_bind_iff] at hmem; obtain ⟨_, -, hmem⟩ := hmem
    rw [support_pure, Set.mem_singleton_iff] at hmem; cases (Prod.mk.inj hmem).2
  | paused _ _ _ _ _ =>
    rw [support_pure, Set.mem_singleton_iff] at hmem
    rw [← (Prod.mk.inj hmem).2] at hm0
    exact paused_qb_of_mem_support_run1 R dflt (hAdv a0) fuel s0 t c p s' cont hm0

private theorem not_paused_of_handlePre_inl_any {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hInl : ∀ s q res, res ∈ support (R.handlePre.eval (.cons s (.cons q .nil))) → ∃ v, res = .inl v)
    (dflt : aOut.denote) (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (s : R.σ.denote)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : m ∈ support (R.run1 dflt oa fuel s)) : ∃ b_out s_out, m = .done b_out s_out := by
  induction oa using OracleComp.inductionOn generalizing fuel s m with
  | pure b => simp only [TwoStageCostedReduction.run1, construct_pure, support_pure, Set.mem_singleton_iff] at hm; exact ⟨b, s, hm⟩
  | query_bind q k ih =>
    rcases q with u | t
    · simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm
      obtain ⟨v, -, hm'⟩ := hm; exact ih v fuel s m hm'
    · cases fuel with
      | zero => simp only [TwoStageCostedReduction.run1, construct_query_bind, support_pure, Set.mem_singleton_iff] at hm; exact ⟨dflt, s, hm⟩
      | succ fuel' =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind, mem_support_bind_iff] at hm
        obtain ⟨res, hres, hm'⟩ := hm; obtain ⟨⟨v, s'⟩, rfl⟩ := hInl s (Cd.qenc t) res hres
        exact ih (Cd.rdec t v) fuel' s' m hm'

private theorem support_simulateQ_mem {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type}
    (mx : OracleComp spec₁ α) {a : α} (ha : a ∈ support (simulateQ impl mx)) : a ∈ support mx := by
  revert a; induction mx using OracleComp.inductionOn with
  | pure _ => intro a ha; rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ha; subst ha; simp
  | query_bind q k ih =>
    intro a ha; rw [simulateQ_query_bind, mem_support_bind_iff] at ha
    obtain ⟨u, -, hau⟩ := ha; rw [mem_support_bind_iff]; exact ⟨u, by simp; trivial, ih u hau⟩

private theorem isQueryBoundP_simulateQ_of_imp {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (P₁ : ι₁ → Prop) [DecidablePred P₁] (P₂ : ι₂ → Prop) [DecidablePred P₂]
    (hImpl0 : ∀ q, ¬ P₁ q → IsQueryBoundP (impl q) P₂ 0)
    (hImpl1 : ∀ q, P₁ q → IsQueryBoundP (impl q) P₂ 1)
    {α : Type} (X : OracleComp spec₁ α) {m : ℕ} (hX : IsQueryBoundP X P₁ m) :
    IsQueryBoundP (simulateQ impl X) P₂ m := by
  induction X using OracleComp.inductionOn generalizing m with
  | pure a => rw [simulateQ_pure]; exact (isQueryBoundP_pure P₂ a 0).mono (Nat.zero_le m)
  | query_bind q kX ih =>
    rw [isQueryBoundP_query_bind_iff] at hX
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
    by_cases hq : P₁ q
    · have := hX.1.resolve_left (not_not.mpr hq)
      exact (isQueryBoundP_bind (hImpl1 q hq) fun u _ => ih u (by simpa [hq] using hX.2 u)).mono (by omega)
    · exact (isQueryBoundP_bind (hImpl0 q hq) fun u _ => ih u (by simpa [hq] using hX.2 u)).mono (by omega)

private theorem liftC_ret_qFree_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {Γ : List (Ty S₀)} {a : Ty S₀}
    (e : Expr O Γ a) (hq : qFree tbl e = true) (ρ : Env Γ) :
    (liftC I Emb tbl stbl (.ret e)).eval ρ = pure (e.eval ρ) := by
  cases e with
  | op o a =>
    dsimp only [liftC, liftE]; rw [dite_eq_right_iff.mpr fun h => by simp [qFree, h] at hq]
    dsimp only [guardQ]; rw [ite_eq_left_iff.mpr fun h => absurd hq h]; rfl
  | _ => dsimp only [liftC, liftE, guardQ]; (try rw [ite_eq_left_iff.mpr fun h => absurd hq h]); rfl

private theorem liftC_caseSum_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {Γ : List (Ty S₀)} {a b r : Ty S₀}
    (e : Expr O Γ (.sum a b)) (hq : qFree tbl e = true)
    (c1 : Comp O I (a :: Γ) r) (c2 : Comp O I (b :: Γ) r) (ρ : Env Γ) :
    (liftC I Emb tbl stbl (.caseSum e c1 c2)).eval ρ =
      match e.eval ρ with
      | .inl va => (liftC I Emb tbl stbl c1).eval (.cons va ρ)
      | .inr vb => (liftC I Emb tbl stbl c2).eval (.cons vb ρ) := by
  dsimp only [liftC]; rw [ite_eq_left_iff.mpr fun h => absurd hq h]; rfl

private theorem liftC_ite_eval {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {Γ : List (Ty S₀)} {r : Ty S₀}
    (e : Expr O Γ .bool) (hq : qFree tbl e = true) (c1 c2 : Comp O I Γ r) (ρ : Env Γ) :
    (liftC I Emb tbl stbl (.ite e c1 c2)).eval ρ =
      if e.eval ρ then (liftC I Emb tbl stbl c1).eval ρ else (liftC I Emb tbl stbl c2).eval ρ := by
  dsimp only [liftC]; rw [ite_eq_left_iff.mpr fun h => absurd hq h]; rfl

private theorem prefixRedHalted_liftRest_eval2_sess_isQueryBoundP {Pt SessH : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b_on : QueryBudget) (qStart qInst qTot k nInst q_k : ℕ)
    (hnInst : nInst + 1 ≤ 2 ^ (w - 2))
    (subs : HaltedPrefixSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT SessH)
    (hPromFalse : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (idxOptE : Expr _ Γ (.opt .nat)) (σE : Expr _ Γ subs.drvTy)
      (_hqi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
      (_hqσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true) (ρ : Env Γ) vProm,
      vProm ∈ support
        ((Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
          (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
            (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))
            (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
              (subs.promoteSlotKC qStart (.nat nInst) idxOptE σE)))).eval ρ) →
      ∃ p0, vProm = .inl p0)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hInst0 : oa.IsQueryBoundP
      (fun x => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) x = true) q_k)
    (p : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote ×
      Mid (bhTargetGameSpec S ℓ (BitVec 512)) Ty.bool.denote (Ty.opt .nat).denote
        (drvHaltedTy subs).denote (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp_raw : p ∈ support
      ((liftRestRed2 (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))
        (e2eRest ℓ Pt (SessG ℓ))
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixRedHalted subs b_on qStart qInst qep (min k nInst))))).eval1
          (fun _ => oa) () qTot false))
    (flip : Bool) :
    IsQueryBoundP
      ((liftRestRed2 (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))
        (e2eRest ℓ Pt (SessG ℓ))
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixRedHalted subs b_on qStart qInst qep (min k nInst))))).eval2
          p.2 flip qTot false)
      (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) q_k := by
  let I := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  dsimp only [e2eSessionTargetIfaceR] at hp_raw ⊢
  let emb := modelE ℓ Pt (SessG ℓ); let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  let stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) := noStbl I
  let R_orig := prefixRedHalted subs b_on qStart qInst qep (min k nInst)
  let R_lift := liftRestRed2 I emb tbl stbl (e2eRest ℓ Pt (SessG ℓ))
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig))
  have hfin : ∀ s_out b_out,
      IsQueryBoundP (R_lift.finish.eval (.cons s_out (.cons b_out (.cons flip .nil))))
        (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 0 := fun s_out b_out =>
    liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.finish _
      (subs.finishPrefixC_queries b_on qStart (Γ := [drvHaltedTy subs, .bool, .bool]) (.fst .v0) .v1 .v2 (fun _ => 1)).le
  by_cases hkInst : k < nInst
  · have hkMin : min k nInst = k := Nat.min_eq_left (Nat.le_of_lt hkInst)
    rcases p with ⟨c0, m⟩
    cases m with
    | done b_out s_out =>
      dsimp only [TwoStageCostedReduction.eval2]; rw [pure_bind]; exact (hfin s_out b_out).mono (Nat.zero_le _)
    | paused t c p_idx s_p cont =>
      have hcont := paused_qb_of_mem_support_eval1 R_lift (fun _ => oa) () qTot false q_k (fun _ => hInst0) c0 t c p_idx s_p cont hp_raw
      have hres0 : IsQueryBoundP (R_lift.resume.eval (.cons s_p (.cons p_idx (.cons flip .nil))))
          (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 0 :=
        liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.resume _ (by simp [R_orig, Comp.queries])
      have hStep : ∀ (t' : (BhG S ℓ).Domain) (s' : R_lift.σ.denote),
          IsQueryBoundP (R_lift.handlePost.eval (.cons s' (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t') .nil)))
            (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true)
            (if bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) (.inr t') = true then 1 else 0) := by
        intro t' s'; let s0 : (drvHaltedTy subs).denote := s'
        have hPostUnf : ∀ (qVal : (e2eTargetGameCodec S ℓ Pt).Q.denote),
            R_lift.handlePost.eval (.cons s' (.cons (t := (e2eTargetGameCodecSat S ℓ Pt w).Q) qVal .nil)) =
            (liftC I emb tbl stbl (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
              (prefixHandlePostHalted subs b_on qStart qInst qep (min k nInst)))).eval
              (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) qVal .nil)) := fun qVal => by
          dsimp only [R_lift, liftRestRed2, inlRed2]; rw [Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ))]; rfl
        have hQbLift : ∀ {Γ t} (cB : Comp _ (e2eSessionTargetIface ℓ Pt) Γ t) (ρ : Env Γ),
            cB.queries (fun _ => 1) (fun _ => 0) ≤ 0 →
            IsQueryBoundP ((liftC I emb tbl stbl (reSampC (e2eSessionReSampFn ℓ Pt w hw0) cB)).eval ρ)
              (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 0 := fun cB ρ hq => by
          rw [← Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ))]
          exact liftPureC_isQueryBoundP_of_queries MP hw0 cB ρ hq
        rcases t' with (kq | ctl) | ⟨i, sq⟩
        · rw [e2eTargetGameCodecSat_qenc_inl, hPostUnf]
          simp only [bhClassifyTarget, bhClassifyTargetOnly, Bool.false_eq_true, ↓reduceIte]
          dsimp only [prefixHandlePostHalted, reSampC]
          rw [liftC_caseSum_eval I emb tbl stbl .v1 rfl]
          change IsQueryBoundP ((liftC I emb tbl stbl (.caseSum .v0 _ _)).eval
            (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)) (Sum.inl (keyIndQenc kq))
              (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) _ .nil)))) _ 0
          rw [liftC_caseSum_eval I emb tbl stbl .v0 rfl]
          change IsQueryBoundP ((liftC I emb tbl stbl (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
            (prefixKiStepHaltedC subs b_on .v2 .v0))).eval _) _ 0
          exact hQbLift (prefixKiStepHaltedC subs b_on .v2 .v0) _ (prefixKiStepHaltedC_queries subs b_on .v2 .v0 (fun _ => 1)).le
        · rcases ctl with ⟨sid⟩
          rw [e2eTargetGameCodecSat_qenc_inl, hPostUnf]
          simp only [bhClassifyTarget, bhClassifyTargetOnly, Bool.false_eq_true, ↓reduceIte]
          dsimp only [prefixHandlePostHalted, reSampC]
          rw [liftC_caseSum_eval I emb tbl stbl .v1 rfl]
          change IsQueryBoundP ((liftC I emb tbl stbl (.caseSum .v0 _ _)).eval
            (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)) (Sum.inr (sidV sid))
              (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) _ .nil)))) _ 0
          rw [liftC_caseSum_eval I emb tbl stbl .v0 rfl]
          dsimp only [Expr.eval]
          change IsQueryBoundP (((liftC I emb tbl stbl
            (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (subs.localStartHaltedC b_on qStart false .v2 .v0))).eval _) >>=
              fun v => (liftC I emb tbl stbl (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))).eval (.cons v _))
            (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) (0 + 0)
          refine isQueryBoundP_bind (hQbLift (subs.localStartHaltedC b_on qStart false .v2 .v0) _
            (by simp [subs.localStartHaltedC_queries])) fun _ _ => ?_
          rw [liftC_ret_qFree_eval I emb tbl stbl _ rfl]
          exact isQueryBoundP_pure (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) _ _
        · rw [e2eTargetGameCodecSat_qenc_inr]
          by_cases hik : (i == k) = true
          · simp only [bhClassifyTarget, bhClassifyTargetOnly, hik, ↓reduceIte]
            exact liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.handlePost _
              (prefixHandlePostHalted_queries_le subs b_on qStart qInst qep (min k nInst))
          · have hikf : (i == k) = false := Bool.eq_false_iff.mpr hik
            simp only [bhClassifyTarget, bhClassifyTargetOnly, hikf, Bool.false_eq_true, ↓reduceIte]
            have hne : min i (2 ^ (w - 2)) ≠ min k nInst := by
              rw [hkMin]; have hne0 : i ≠ k := fun h => hik (beq_iff_eq.mpr h)
              by_cases hi : i ≤ 2 ^ (w - 2) <;> [rw [Nat.min_eq_left hi]; rw [Nat.min_eq_right (by omega)]] <;> omega
            rw [hPostUnf]; dsimp only [prefixHandlePostHalted, reSampC]
            rw [liftC_caseSum_eval I emb tbl stbl .v1 rfl]
            change IsQueryBoundP ((liftC I emb tbl stbl (.ite (.eqN (.fst .v0) (.nat (min k nInst))) _ _)).eval
              (.cons (min i (2 ^ (w - 2)), smQenc sq) _)) _ 0
            rw [liftC_ite_eval I emb tbl stbl (.eqN (.fst .v0) (.nat (min k nInst))) rfl]
            change IsQueryBoundP (if decide (min i (2 ^ (w - 2)) = min k nInst) = true then _ else _) _ _
            rw [decide_eq_false hne, ite_eq_right_iff.mpr fun h => absurd h Bool.false_ne_true]
            change IsQueryBoundP (((liftC I emb tbl stbl
              (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (subs.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)))).eval _) >>=
                fun v => (liftC I emb tbl stbl (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))).eval (.cons v _))
              (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) (0 + 0)
            refine isQueryBoundP_bind (hQbLift (subs.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0)) _
              (by simp [subs.haltedStepLocalSmC_queries])) fun _ _ => ?_
            rw [liftC_ret_qFree_eval I emb tbl stbl _ rfl]
            exact isQueryBoundP_pure (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) _ _
      dsimp only [TwoStageCostedReduction.eval2]
      have hBody : ∀ rs ∈ support (R_lift.resume.eval (.cons s_p (.cons p_idx (.cons flip .nil)))),
          IsQueryBoundP (do
            let pOut ← runFuel (C := e2eTargetGameCodecSat S ℓ Pt w) R_lift.handlePost false
              (cont ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1)) qTot rs.2
            R_lift.finish.eval (.cons pOut.2 (.cons pOut.1 (.cons flip .nil))))
            (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) (q_k + 0) := fun rs _ => by
        have hFuel := runFuel_queryBound_of_step_le (C_codec := e2eTargetGameCodecSat S ℓ Pt w)
          R_lift.handlePost (fwdU_liftSess_zero MP hw0) hStep false
          (by have hc0 := hcont ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1); unfold IsQueryBoundP at hc0 ⊢
              convert hc0 using 1 <;> (funext x qb; rcases x with _ | _ <;> simp [bhClassifyTarget])) qTot rs.2
        exact isQueryBoundP_bind hFuel fun pOut _ => hfin pOut.2 pOut.1
      exact (isQueryBoundP_bind hres0 hBody).mono (by omega)
  · have hkMin : min k nInst = nInst := Nat.min_eq_right (Nat.not_lt.mp hkInst)
    have hInl : ∀ (s : R_lift.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) res,
        res ∈ support (R_lift.handlePre.eval (.cons s (.cons q .nil))) → ∃ v, res = .inl v := by
      intro s q res hres
      let s0 : (drvHaltedTy subs).denote := s; let q0 : (e2eTargetGameCodec S ℓ Pt).Q.denote := q
      let res0 : (Ty.sum (.prod (e2eTargetGameCodec S ℓ Pt).R (drvHaltedTy subs))
          (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (Ty.opt .nat) (drvHaltedTy subs)))).denote := res
      have hres' : res0 ∈ support ((liftC I emb tbl stbl (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
          (prefixHandlePreHalted subs b_on qStart qInst qep (min k nInst)))).eval
          (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) q0 .nil))) := by
        dsimp only [R_lift, liftRestRed2, inlRed2] at hres; rwa [Comp.inlR_eval] at hres
      dsimp only [prefixHandlePreHalted, reSampC] at hres'
      rw [liftC_caseSum_eval I emb tbl stbl .v1 rfl] at hres'
      rcases q0 with (kq | sid) | ⟨i, sq⟩
      · change res0 ∈ support ((liftC I emb tbl stbl (.caseSum .v0 _ _)).eval
          (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)) (Sum.inl kq)
            (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) _ .nil)))) at hres'
        rw [liftC_caseSum_eval I emb tbl stbl .v0 rfl] at hres'
        change res0 ∈ support (((liftC I emb tbl stbl _).eval (.cons kq _)) >>= fun v =>
          (liftC I emb tbl stbl (.ret (.inl .v0))).eval (.cons v _)) at hres'
        rw [mem_support_bind_iff] at hres'; obtain ⟨v, -, hres'⟩ := hres'
        rw [liftC_ret_qFree_eval I emb tbl stbl (.inl .v0) rfl, support_pure, Set.mem_singleton_iff] at hres'
        exact ⟨v, hres'⟩
      · change res0 ∈ support ((liftC I emb tbl stbl (.caseSum .v0 _ _)).eval
          (.cons (t := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)) (Sum.inr sid)
            (.cons (t := drvHaltedTy subs) s0 (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) _ .nil)))) at hres'
        rw [liftC_caseSum_eval I emb tbl stbl .v0 rfl] at hres'
        change res0 ∈ support (((liftC I emb tbl stbl _).eval (.cons sid _)) >>= fun x =>
          ((liftC I emb tbl stbl (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
            (subs.promoteSlotKC qStart (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0))))).eval (.cons x _)) >>=
            fun vProm => (liftC I emb tbl stbl (.caseSum .v0 _ _)).eval (.cons vProm (.cons x _))) at hres'
        rw [mem_support_bind_iff] at hres'; obtain ⟨x, -, hres'⟩ := hres'
        rw [mem_support_bind_iff] at hres'; obtain ⟨vProm, hvProm, hres'⟩ := hres'
        rw [← Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ)), hkMin] at hvProm
        obtain ⟨p0, rfl⟩ := hPromFalse (.fst .v0) (.fst (.snd .v0)) rfl rfl _ vProm hvProm
        rw [liftC_caseSum_eval I emb tbl stbl .v0 rfl] at hres'
        change res0 ∈ support ((liftC I emb tbl stbl (.ret (.inl _))).eval (.cons p0 _)) at hres'
        rw [liftC_ret_qFree_eval I emb tbl stbl _ rfl, support_pure, Set.mem_singleton_iff] at hres'
        exact ⟨_, hres'⟩
      · change res0 ∈ support (((liftC I emb tbl stbl _).eval (.cons (t := Ty.nat.prod smQT) (i, sq) _)) >>= fun v =>
          (liftC I emb tbl stbl (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))).eval (.cons v _)) at hres'
        rw [mem_support_bind_iff] at hres'; obtain ⟨v, -, hres'⟩ := hres'
        rw [liftC_ret_qFree_eval I emb tbl stbl _ rfl, support_pure, Set.mem_singleton_iff] at hres'
        exact ⟨(Sum.inr v.1, v.2), hres'⟩
    let p' : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote ×
        Mid (bhTargetGameSpec S ℓ (BitVec 512)) Ty.bool.denote R_lift.π.denote R_lift.σ.denote
          (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote := p
    have hp_raw' : p' ∈ support (R_lift.eval1 (fun _ => oa) () qTot false) := hp_raw
    dsimp only [TwoStageCostedReduction.eval1] at hp_raw'
    rw [mem_support_bind_iff] at hp_raw'; obtain ⟨⟨_, s0⟩, -, hp_raw'⟩ := hp_raw'
    rw [mem_support_bind_iff] at hp_raw'; obtain ⟨m0, hm0, hp_raw'⟩ := hp_raw'
    obtain ⟨b_out, s_out, rfl⟩ := not_paused_of_handlePre_inl_any R_lift hInl false oa qTot s0 m0 hm0
    rw [mem_support_bind_iff] at hp_raw'; obtain ⟨_, -, hp_raw'⟩ := hp_raw'
    rw [support_pure, Set.mem_singleton_iff] at hp_raw'
    rw [congrArg Prod.snd hp_raw']; dsimp only [TwoStageCostedReduction.eval2]; rw [pure_bind]
    exact (hfin s_out b_out).mono (Nat.zero_le _)

private def haltedClampedSubs {Pt SessH : Type} {S : Setup} {ℓ : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (nInst : ℕ) (subs0 : HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH) :
    HaltedPrefixSubprograms S (Pt := Pt) ℓ P C K decT encT SessH :=
  { subs0 with
    promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
    promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
    promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
    promoteSlotKC_queries := fun _ {_} kE idxOptE σE w' => subs0.promoteSlotKC_queries nInst kE idxOptE σE w' }

private theorem promoteSlotK_nInst_support_inl {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (nInst : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (σE0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (hqi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
    (hqσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE0 = true) (ρ : Env Γ) vProm0
    (hvProm0 : vProm0 ∈ support
      ((liftC (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0))
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)))
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
          (.bind (.ret (.pair (.nat nInst) (.pair idxOptE σE0)))
            (.ite (.lt (.fst .v0) (.nat nInst))
              (promoteSlotKHaltedC nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
              (.ret (.inl (.pair (.fst (.snd .v0)) (.snd (.snd .v0))))))))).eval ρ)) :
    ∃ p0, vProm0 = .inl p0 := by
  let I_rs := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
  dsimp only [reSampC] at hvProm0
  have hqPair : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (Expr.pair (.nat nInst) (.pair idxOptE σE0)) = true := by
    dsimp only [qFree]; rw [hqi, hqσ]; rfl
  change vProm0 ∈ support (((liftC I_rs _ _ _ (.ret _)).eval ρ) >>= _) at hvProm0
  rw [liftC_ret_qFree_eval I_rs _ _ _ _ hqPair, pure_bind, liftC_ite_eval I_rs _ _ _ (.lt (.fst .v0) (.nat nInst)) rfl] at hvProm0
  change vProm0 ∈ support (if decide (nInst < nInst) = true then _ else _) at hvProm0
  rw [decide_eq_false (Nat.lt_irrefl nInst), ite_eq_right_iff.mpr fun h => absurd h Bool.false_ne_true,
    liftC_ret_qFree_eval I_rs _ _ _ _ rfl, support_pure, Set.mem_singleton_iff] at hvProm0
  exact ⟨(idxOptE.eval ρ, σE0.eval ρ), hvProm0⟩

private theorem liftPureRed2_to_liftRest_bound {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R₁ R₂ : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hR12 : R₁ = R₂)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp : Rp = liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₁)))
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (qTot q_k : ℕ)
    (hRest : ∀ p ∈ support ((liftRestRed2 (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)) (e2eRest ℓ Pt (SessG ℓ))
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₂))).eval1 (fun _ => oa) () qTot false),
      ∀ flip : Bool, IsQueryBoundP ((liftRestRed2 (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)) (e2eRest ℓ Pt (SessG ℓ))
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₂))).eval2 p.2 flip qTot false)
        (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) q_k) :
    ∀ p ∈ support (Rp.eval1 (fun _ => oa) () qTot false), ∀ flip : Bool,
      IsQueryBoundP (Rp.eval2 p.2 flip qTot false) (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) q_k := by
  subst hR12; subst hRp; intro p hp flip
  let R_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₁)
  let R_lift := liftRestRed2 (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)) (e2eRest ℓ Pt (SessG ℓ)) R_sat
  have h1 := pureifyRed2_eval1 R_lift (red2Ops_isPure_liftRestRed2 MP R_sat) (fun _ => oa) () qTot false
  have h2 := pureifyRed2_eval2 R_lift (red2Ops_isPure_liftRestRed2 MP R_sat) p.2 flip qTot false
  exact Eq.mpr (congrArg (fun X => IsQueryBoundP X (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) q_k) h2)
    (hRest p (congrArg support h1 ▸ hp) flip)

/-- All-branch per-instance `SessG ℓ` bound `![qs k, c] 0 = qs k` on `haltedPurePrefixRed2Sat.eval2`
for **any** Stage-1 element `p` in support (stated with `Rp` as an explicit parameter + `hRp : Rp =
haltedPurePrefixRed2Sat …` so `constructorNameAsVariable` never unfolds `drvHaltedTy` in `p`'s type). -/
theorem haltedPurePrefixRed2Sat_eval2_sess_isQueryBoundP {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S oa b qStart qs)
    {ιo : Type} {spec' : OracleSpec ιo}
    (impl : QueryImpl (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (OracleComp spec'))
    (P_sess : ιo → Prop) [DecidablePred P_sess]
    (hImpl0 : ∀ q, modelCls ℓ Pt (SessG ℓ).Domain 0 q = false →
      IsQueryBoundP (impl q) P_sess 0)
    (hImpl1 : ∀ q, modelCls ℓ Pt (SessG ℓ).Domain 0 q = true →
      IsQueryBoundP (impl q) P_sess 1)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (hRp : Rp = haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    ∀ p ∈ support (simulateQ impl
        (Rp.eval1 (fun _ => oa) () (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) false)),
      ∀ flip : Bool,
        IsQueryBoundP
          (simulateQ impl
            (Rp.eval2 p.2 flip (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) false))
          P_sess (qs k) := by
  intro p hp flip
  apply isQueryBoundP_simulateQ_of_imp impl (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) P_sess
    (fun q hqf => hImpl0 q (Bool.eq_false_iff.mpr hqf)) hImpl1
  have hp_raw0 := support_simulateQ_mem impl _ hp
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR; let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs := haltedClampedSubs nInst
    (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)
  exact liftPureRed2_to_liftRest_bound S ℓ MP w hw0
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    (prefixRedHalted subs b_on qStart qInst qep (min k nInst)) rfl Rp hRp oa qTot (qs k)
    (fun p_rest hp_rest flip' =>
      prefixRedHalted_liftRest_eval2_sess_isQueryBoundP S ℓ MP qep w hw0 b_on qStart qInst qTot k nInst (qs k)
        hwInst subs (fun idxOptE σE hqi hqσ ρ vProm hvProm =>
          promoteSlotK_nInst_support_inl S ℓ MP w hw0 nInst idxOptE σE hqi hqσ ρ vProm
            (by rw [Comp.inlR_eval] at hvProm; exact hvProm))
        oa (hBh.inst k hk) p_rest hp_rest flip')
    p hp_raw0 flip

end PrefixQueryBounds

/-! ## §4. 2-Stage Uncapped `IsQueryBoundP` & Explicit Joint `ProbComp` Coupling `J` -/

section PrefixKernelAndJoint

/-- Generic stateful `Coup` extraction from `simulateQ (liftImpl (implA I A))`: produces an explicit
coupled distribution `Jp : OracleComp spec' (α × β)` whose marginals equal `(simulateQ impl X).run' s`
and `(simulateQ impl Y).run' s` (`=`) and whose support satisfies `Rel` (valid for arbitrary `spec'`,
including `specAnsPred` with possibly-empty ranges). -/
theorem exists_joint_run'_of_coup_implA {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hA : AnswersInSInv impl A Inv) {α β : Type} (a₀ : α) (b₀ : β) {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (s : σ) (hs : Inv s) :
    ∃ Jp : OracleComp spec' (α × β),
      Prod.fst <$> Jp = (simulateQ impl X).run' s ∧
      Prod.snd <$> Jp = (simulateQ impl Y).run' s ∧
      ∀ p ∈ support Jp, Rel p.1 p.2 := by
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  let K : OracleComp (unifSpec + wireSpec I) (Option (α × β)) := (simOpt (unguard I A) J).run
  let Z : OracleComp spec' (Option (α × β)) := (simulateQ impl K).run' s
  have hZ : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      Option.map pr <$> Z = some <$> (simulateQ impl Z0).run' s := fun pr Z0 hpr => by
    have h1 : Option.map pr <$> K = (simulateQ (ansGuard I A) Z0).run := by
      have := congrArg OptionT.run (show pr <$> simOpt (unguard I A) J = simulateQ (ansGuard I A) Z0 by
        rw [simOpt_map', hpr, simOpt_lift', ← QueryImpl.simulateQ_compose, unguard_compose])
      rwa [OptionT.run_map] at this
    have h := congrArg (fun z => Prod.fst <$> (simulateQ impl z).run s) h1
    simp only [simulateQ_map, StateT.run_map, simulateQ_ansGuard_run_inv impl A Inv hA _ s hs,
      Z, StateT.run'_eq, Functor.map_map] at h ⊢
    exact h
  have hZX := hZ Prod.fst X hJ1; have hZY := hZ Prod.snd Y hJ2
  have hMarg : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      Option.map pr <$> Z = some <$> (simulateQ impl Z0).run' s →
      pr <$> ((fun o : Option (α × β) => o.getD (a₀, b₀)) <$> Z) = (simulateQ impl Z0).run' s := fun {δ} pr Z0 hEq => by
    have h1 : (fun o : Option (α × β) => pr (o.getD (a₀, b₀))) <$> Z =
        (fun o : Option δ => o.getD (pr (a₀, b₀))) <$> (Option.map pr <$> Z) := by
      rw [Functor.map_map]; congr 1; funext o; cases o <;> rfl
    rw [Functor.map_map]; change (fun o : Option (α × β) => pr (o.getD (a₀, b₀))) <$> Z = _
    rw [h1, hEq, Functor.map_map]; exact id_map _
  refine ⟨(fun o : Option (α × β) => o.getD (a₀, b₀)) <$> Z, hMarg Prod.fst X hZX, hMarg Prod.snd Y hZY, ?_⟩
  intro p hp; rw [support_map, Set.mem_image] at hp; obtain ⟨o, ho, rfl⟩ := hp
  cases o with
  | none =>
    have hm : (none : Option α) ∈ support (Option.map Prod.fst <$> Z) := by rw [support_map]; exact ⟨none, ho, rfl⟩
    rw [hZX, support_map] at hm; obtain ⟨_, -, hEq⟩ := hm; cases hEq
  | some pair => exact hJR pair (mem_support_simOpt' (unguard I A) J (support_simulateQ_run'_subset (n := OracleComp spec') impl K s ho))

/-- Closed pure default state of `haltedPurePrefixRed2Sat`'s `σ.denote` (`drvHaltedTy`). -/
def haltedPurePrefixRed2Sat_stateDflt {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Sat S ℓ MP_args qep w hw0 b qStart qDR qInst k).σ.denote :=
  ((emptyDrvStateHaltedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP_args.P) (C := MP_args.sp.C)
      (K := MP_args.sp.K) (decT := MP_args.sp.decT) (encT := MP_args.sp.encT)
      (.bool false)).eval Env.nil, [])

private theorem reSampR2_eval1_isSmTargetQuery_zero {Pt : Type} [BitCodec Pt] {ℓ qTot : ℕ}
    {O : Ops (atomicSig ℓ Pt)} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction O (e2eSessionTargetIface ℓ Pt) G Cd .unit .unit .bool ch rIn2 out)
    (hq1 : R_orig.init.queries (fun _ => 1) (fun _ => 0) + R_orig.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R_orig.chDone.queries (fun _ => 1) (fun _ => 0) = 0) (B_A : OracleComp (unifSpec + G) Bool) :
    IsQueryBoundP ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig).eval1 (fun _ => B_A) () qTot false)
      (isSmTargetQuery ℓ) 0 := by
  have hqi : (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig).init.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) R_orig.init).trans (by omega)
  have hqp : (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig).handlePre.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) R_orig.handlePre).trans (by omega)
  have hqd : (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig).chDone.queries (fun _ => 1) (fun _ => 0) = 0 :=
    (queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) R_orig.chDone).trans (by omega)
  exact (TwoStageCostedReduction.eval1_queryBound _ (isSmTargetQuery ℓ) (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl)
    (fun m' => (isQueryBoundP_query_iff (spec := unifSpec + SessG ℓ) (isSmTargetQuery ℓ) (.inl m') 0).2 (by simp [isSmTargetQuery]))
    (fun _ => B_A) () qTot false).mono (by rw [hqi, hqp, hqd])

private def chalPredB (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (j : Fin 2) :
    (unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)).Domain → Bool :=
  Sum.elim (fun _ => false) (modelSessChalPreds ℓ Pt j)

/-- **Complete 2-stage semantic closer for `CompiledHaltedPrefixForNative`** (factored over opaque
`Rp` with `hRp : Rp = haltedPurePrefixRed2Sat …` so `RelM` never triggers `whnf` on `drvHaltedTy`):
from `(hK1, hK2)` and `A`-validity under `modelDflt`, `stageOneModelImpl`, and `MPrimSessHonest ℓ`,
discharges **both**:
1. uncapped `IsQueryBoundP` `![0, c]` on Stage 1 and `![qs k, c]` on Stage 2 under
   `restrictAnsPred (MPrimSessHonest ℓ)`, and
2. the explicit `ProbComp` joint coupling `J` between `oa_rs` and `oa_raw` with `p.1.1 = p.2.1` and
   `deqOnAnsPred (SessHonestAns ℓ)` on Stage 2! -/
theorem haltedPrefixKernel_qb_and_joint {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hw : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (R : TwoStageRAMTransducer)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hw))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (hRp : Rp = haltedPurePrefixRed2Sat S ℓ MP_args qep w (hwPos hw) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (s_dflt : Rp.σ.denote)
    (A : AnsPred (prefixLiftIface ℓ Pt MP_args w (hwPos hw)))
    (RelM : RAMTransducerMid (BhG S ℓ) Bool R.r →
      Mid (BhG S ℓ) Bool Rp.π.denote Rp.σ.denote PrefixCtx → Prop)
    (hd : ∀ g z, A g z ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).dec g z
      (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault
        ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).enc g z))))
    (himpl₁ : ∀ g z u,
      u ∈ support (stageOneModelImpl MP_args
        ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).enc g z)) →
        A g z ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).dec g z u))
    (hHonest : ∀ g z u,
      u ∈ support (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)
        ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).enc g z)) →
        A g z ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).dec g z u))
    (hSimHonest : ∀ g z u,
      u ∈ support ((restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ))
        ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).enc g z)) →
        A g z ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).dec g z u))
    (hK1 :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let J := prefixLiftIface ℓ Pt MP_args w (hwPos hw)
      ∀ oa : OracleComp (unifSpec + BhG S ℓ) Bool,
        BhTargetAdvPerInstanceBounded S oa b qStart qs →
        AllGameQueriesFit (sessionIOBound ℓ qep n) oa →
        Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
          (simulateQ (liftImpl (implA J A))
            (R.eval1Kernel w RAMMacros.none
              ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J))
              (fun _ => oa) () qTot))
          (simulateQ (liftImpl (implA J A)) (wireEval1 Rp (fun _ => oa) () qTot false)))
    (hK2 :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let J := prefixLiftIface ℓ Pt MP_args w (hwPos hw)
      ∀ mid m, RelM mid m → ∀ flip : Bool,
        simulateQ (implA J A)
            (R.eval2Kernel w RAMMacros.none
              ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid flip qTot) =
          simulateQ (implA J A) (wireEval2 Rp m flip qTot false)) :
    let hw0 := hwPos hw
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let Re := redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
      MP_args.sp.decT MP_args.sp.encT b qStart qDR qInst
    (∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S oa b qStart qs →
      AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
      (∀ j : Fin 2,
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (![0, c] j)) ∧
      (∀ p ∈ support
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
        ∀ (flip : Bool) (j : Fin 2),
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![qs k, c] j))) ∧
    (∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs →
      AllGameQueriesFit nIO B_A →
      ∀ flip : Bool,
        let MidT := Mid (BhG S ℓ) Bool (Re.prefixRed k).π.denote (Re.prefixRed k).σ.denote PrefixCtx
        let oa_raw : ProbComp (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) :=
          stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
        let oa_rs : ProbComp (PrefixCtx × MidT) := stageOneAsProbComp
          ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1
            (fun _ => B_A) () qTot false)
        ∃ J_prob : ProbComp ((PrefixCtx × MidT) × (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r)),
          Prod.fst <$> J_prob =ᵈ oa_rs ∧
          Prod.snd <$> J_prob =ᵈ oa_raw ∧
          ∀ p ∈ support J_prob,
            p.1.1 = p.2.1 ∧
            deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
              ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2
                p.1.2 flip qTot false)
              (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip)) := by
  intro hw0 nIO qDR qInst qTot counts c Re
  let J := prefixLiftIface ℓ Pt MP_args w hw0
  let ws' := (prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)
  have hMC0 := haltedPurePrefixRed2Sat_modelCls_bounds S ℓ MP_args qep w hw0 b qStart qs hk
  have hMC1 : ∀ Adv x dflt (j : Fin 2), IsQueryBoundP (Rp.eval1 Adv x qTot dflt)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j) := by rw [hRp]; exact hMC0.1
  have hMC2 : ∀ m y dflt (j : Fin 2), IsQueryBoundP (Rp.eval2 m y qTot dflt)
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j) := by rw [hRp]; exact hMC0.2
  have hTr1 : ∀ oa, R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot =
      simulateQ (wireBridge J) (R.eval1Kernel w RAMMacros.none ws' (fun _ => oa) () qTot) := fun oa => by
    rw [← eval1_prefixWire_eq_eval1Kernel S ℓ R,
      eval1_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0)) (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
        (R := R) (wd := w) (M := RAMMacros.none) (w := prefixWire S ℓ Pt)
        (fun q => by rw [bridgeCompatJ_prefixLift₁ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl]) (fun _ => oa) () qTot]
    change simulateQ ws'.bridge₁.toQueryImpl _ = _; rw [show ws'.bridge₁ = wireBridgeT J from rfl, wireBridgeT_toQueryImpl]
  have hTr2 : ∀ mid flip, R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) mid flip qTot =
      simulateQ (wireBridge J) (R.eval2Kernel w RAMMacros.none ws' mid flip qTot) := fun mid flip => by
    rw [← eval2_prefixWire_eq_eval2Kernel S ℓ R,
      eval2_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0)) (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
        (R := R) (wd := w) (M := RAMMacros.none) (w := prefixWire S ℓ Pt)
        (fun q => by rw [bridgeCompatJ_prefixLift₂ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl]) mid flip qTot]
    change simulateQ ws'.bridge₂.toQueryImpl _ = _; rw [show ws'.bridge₂ = wireBridgeT J from rfl, wireBridgeT_toQueryImpl]
  let dfltCtx : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
  let dfltA : PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r := (dfltCtx, .done false (RAMSnapshot.empty R.r))
  let dfltB : PrefixCtx × Mid (BhG S ℓ) Bool Rp.π.denote Rp.σ.denote PrefixCtx := (dfltCtx, .done false s_dflt)
  refine ⟨fun oa hBh hAGB => ?_, fun B_A hBh hFit flip => ?_⟩
  · have hFitOa : AllGameQueriesFit nIO oa := by
      have hfit0 := hAGB.2.2; clear hBh hAGB
      induction oa using OracleComp.inductionOn with
      | pure _ => trivial
      | query_bind q kX ih => rcases q with _ | _ <;> [exact fun v => ih v (hfit0 v); exact ⟨hfit0.1, fun v => ih v (hfit0.2 v)⟩]
    let implH := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)
    let chalH : QueryImpl _ (StateT Unit _) := fun q => StateT.lift (implH q)
    obtain ⟨Jp, hJp1, hJp2, hJpRel⟩ := exists_joint_run'_of_coup_implA A
      (chalH ∘ₛ wireBridge J) (fun _ => True) (answersInSInv_stateless implH hHonest) dfltA dfltB (hK1 oa hBh hFitOa) () trivial
    rw [QueryImpl.simulateQ_compose, run'_lift_stateless, ← hTr1 oa] at hJp1
    rw [QueryImpl.simulateQ_compose, run'_lift_stateless, simulateQ_wireEval1] at hJp2
    have hImplH_step : ∀ (j : Fin 2) q,
        (¬ modelCls ℓ Pt (SessG ℓ).Domain j q = true → IsQueryBoundP (implH q) (fun q => chalPredB ℓ Pt j q = true) 0) ∧
        (modelCls ℓ Pt (SessG ℓ).Domain j q = true → IsQueryBoundP (implH q) (fun q => chalPredB ℓ Pt j q = true) 1) := fun j q => by
      let specH := unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)
      refine ⟨fun hqf => ?_, fun hqt => ?_⟩
      · rcases q with u | (pq | sq)
        · exact (isQueryBoundP_query_iff (spec := specH) _ (.inl u) 0).2 (by simp [chalPredB])
        · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
          exact (isQueryBoundP_query_iff (spec := specH) _ (.inr (.inl pq)) 0).2 (by simp [modelCls] at hqf; simp [chalPredB, modelSessChalPreds, hqf])
        · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
          exact (isQueryBoundP_query_iff (spec := specH) _ (.inr (.inr sq)) 0).2 (by simp [modelCls] at hqf; simp [chalPredB, modelSessChalPreds, hqf])
      · rcases q with _ | (pq | sq)
        · simp [modelCls] at hqt
        · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]; exact (isQueryBoundP_query_iff (spec := specH) _ (.inr (.inl pq)) 1).2 (fun _ => Nat.zero_lt_one)
        · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]; exact (isQueryBoundP_query_iff (spec := specH) _ (.inr (.inr sq)) 1).2 (fun _ => Nat.zero_lt_one)
    have hImplH_pres : ∀ (j : Fin 2) {α : Type} (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) {m : ℕ},
        IsQueryBoundP X (fun q => modelCls ℓ Pt (SessG ℓ).Domain j q = true) m →
        IsQueryBoundP (simulateQ implH X) (fun q => chalPredB ℓ Pt j q = true) m := fun j _ X _ hX =>
      isQueryBoundP_simulateQ_of_imp implH _ _ (fun q => (hImplH_step j q).1) (fun q => (hImplH_step j q).2) X hX
    refine ⟨fun j => (?_ : IsQueryBoundP _ (fun q => chalPredB ℓ Pt j q = true) _).of_imp fun q hq => by cases q <;> exact hq,
            fun p hp flip j => (?_ : IsQueryBoundP _ (fun q => chalPredB ℓ Pt j q = true) _).of_imp fun q hq => by cases q <;> exact hq⟩
    · have hMapEq := congrArg (Prod.fst <$> ·) hJp1
      have hMapEq2 := congrArg (Prod.fst <$> ·) hJp2
      simp only [Functor.map_map] at hMapEq hMapEq2
      have hUnitEq : Prod.fst <$> simulateQ implH (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot) =
          Prod.fst <$> simulateQ implH (Rp.eval1 (fun _ => oa) () qTot false) := by
        rw [← hMapEq, ← hMapEq2, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
        exact bind_congr_of_forall_mem_support Jp fun pair hpair => congrArg pure (hJpRel pair hpair).1
      have hBnd := hImplH_pres j _ (hMC1 (fun _ => oa) () false j)
      rwa [← isQueryBoundP_map_iff (f := Prod.fst), ← hUnitEq, isQueryBoundP_map_iff] at hBnd
    · rw [← hJp1, support_map, Set.mem_image] at hp; obtain ⟨pair, hpair, rfl⟩ := hp
      have hRel := hJpRel pair hpair
      have hPair2Mem : pair.2 ∈ support (simulateQ implH (Rp.eval1 (fun _ => oa) () qTot false)) := by
        rw [← hJp2, support_map, Set.mem_image]; exact ⟨pair, hpair, rfl⟩
      have hRun2' := congrArg (Prod.fst <$> ·) (run_eq_of_implA A (chalH ∘ₛ wireBridge J) (fun _ => True)
        (answersInSInv_stateless implH hHonest) false (hK2 pair.1.2 pair.2.2 hRel.2 flip) () trivial)
      change (simulateQ (chalH ∘ₛ wireBridge J) _).run' () = (simulateQ (chalH ∘ₛ wireBridge J) _).run' () at hRun2'
      rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, run'_lift_stateless, run'_lift_stateless,
        simulateQ_wireEval2, ← hTr2 pair.1.2 flip] at hRun2'
      rw [hRun2']; fin_cases j
      · exact haltedPurePrefixRed2Sat_eval2_sess_isQueryBoundP S ℓ MP_args qep w hw0 b qStart qs hk hwInst oa hBh implH
          (fun q => chalPredB ℓ Pt 0 q = true) (fun q hqf => (hImplH_step 0 q).1 (by simp [hqf]))
          (fun q => (hImplH_step 0 q).2) Rp hRp pair.2 hPair2Mem flip
      · exact hImplH_pres 1 _ (hMC2 pair.2.2 flip false 1)
  · intro MidT oa_raw oa_rs
    let ps := modelCls ℓ Pt (SessG ℓ).Domain; let dflt := modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault
    obtain ⟨Jp, hJp1, hJp2, hJpRel⟩ := exists_joint_run'_of_coup_implA A
      (capChal ps dflt (stageOneModelImpl MP_args) ∘ₛ wireBridge J) (fun _ => True)
      (answersInSInv_capChal ps dflt (stageOneModelImpl MP_args) A hd himpl₁) dfltA dfltB (hK1 B_A hBh hFit) ![0, c] trivial
    have hRawEq : oa_raw = Prod.fst <$> Jp := by
      rw [hJp1]; unfold oa_raw stageOneAsProbComp prefixStage1 ModelPrimArgs.run
      rw [← QueryImpl.simulateQ_compose]; change simulateQ (stageOneModelImpl MP_args) _ = _
      rw [eval1_prefixWire_eq_eval1Kernel S ℓ R, hTr1 B_A, simulateQ_capQ, ← QueryImpl.simulateQ_compose]
    have hJp2' : Prod.snd <$> Jp = simulateQ (stageOneModelImpl MP_args) (Rp.eval1 (fun _ => B_A) () qTot false) := by
      rw [hJp2, QueryImpl.simulateQ_compose, simulateQ_wireEval1, ← simulateQ_capQ,
        capQ_eq_self ps ![0, c] dflt _ (hMC1 (fun _ => B_A) () false)]
    let impl2 := restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ)
    have hEval2_raw : ∀ mRaw mDsl, RelM mRaw mDsl →
        simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)) (prefixStage2 (S := S) MP_args w qTot c R mRaw flip) =
        simulateQ impl2 (Rp.eval2 mDsl flip qTot false) := fun mRaw mDsl hmRel => by
      have hRun2 := run_eq_of_implA A (capChal ps dflt impl2 ∘ₛ wireBridge J) (fun _ => True)
        (answersInSInv_capChal ps dflt impl2 A hd hSimHonest) false (hK2 mRaw mDsl hmRel flip) ![qTot, c] trivial
      rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireEval2] at hRun2
      have hCapEq := simulateQ_capQ_eq_of_stateful ps ![qTot, c] dflt impl2
        (simulateQ (wireBridge J) (R.eval2Kernel w RAMMacros.none ws' mRaw flip qTot)) (Rp.eval2 mDsl flip qTot false)
        hRun2 (hMC2 mDsl flip false)
      unfold prefixStage2 ModelPrimArgs.run
      rw [← QueryImpl.simulateQ_compose]; change simulateQ impl2 _ = _
      rw [eval2_prefixWire_eq_eval2Kernel S ℓ R, hTr2 mRaw flip, hCapEq]
    subst hRp
    have hRsEq0 := simulateQ_haltedPurePrefixRed2Sat_eval1_and_eval2 S ℓ MP_args qep w hw0
      b qStart qDR qInst k qTot hwInst (fun _ => B_A) false
    let Jp0 : ProbComp ((PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) × (PrefixCtx × MidT)) := Jp
    have hRawEq0 : oa_raw = Prod.fst <$> Jp0 := hRawEq
    have hRsEq : oa_rs = Prod.snd <$> Jp0 := by
      change oa_rs = Prod.snd <$> Jp; rw [hJp2']; unfold oa_rs stageOneAsProbComp stageOneModelImpl
      rw [QueryImpl.simulateQ_compose, hRsEq0.1]; rfl
    refine ⟨Prod.swap <$> Jp0, ?_, ?_, ?_⟩
    · have hEq : Prod.fst <$> (Prod.swap <$> Jp0) = oa_rs := by
        rw [Functor.map_map, show (fun a : (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) × (PrefixCtx × MidT) => a.swap.1) = Prod.snd by funext ⟨_, _⟩; rfl, ← hRsEq]
      rw [hEq]
    · have hEq : Prod.snd <$> (Prod.swap <$> Jp0) = oa_raw := by
        rw [Functor.map_map, show (fun a : (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) × (PrefixCtx × MidT) => a.swap.2) = Prod.fst by funext ⟨_, _⟩; rfl, ← hRawEq0]
      rw [hEq]
    · intro p hp; rw [support_map, Set.mem_image] at hp; obtain ⟨⟨pRaw, pDsl⟩, hpJ0, rfl⟩ := hp
      dsimp only [Prod.swap]
      have hRel := hJpRel (pRaw, pDsl) hpJ0
      refine ⟨hRel.1.symm, ?_⟩
      have hpDslMem : pDsl ∈ support oa_rs := by rw [hRsEq, support_map, Set.mem_image]; exact ⟨(pRaw, pDsl), hpJ0, rfl⟩
      have hFam := (redsHalted_familyBounded (Pt := Pt) S ℓ MP_args.P MP_args.sp.C
        MP_args.sp.K qep MP_args.sp.decT MP_args.sp.encT b qStart qs).1.2 k hk
      have hq0 := reSampR2_eval1_isSmTargetQuery_zero (qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) w hw0 _ hFam.2.2.1 B_A
      unfold deqOnAnsPred
      rw [hEval2_raw pRaw.2 pDsl.2 hRel.2]; unfold impl2; rw [QueryImpl.simulateQ_compose,
        hRsEq0.2 pDsl (mem_support_of_mem_support_stageOneAsProbComp _ hpDslMem hq0) flip]
      exact DEqS.refl _

end PrefixKernelAndJoint

end Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
