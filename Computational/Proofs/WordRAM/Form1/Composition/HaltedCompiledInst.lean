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
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Semantic Kernel & Joint-Coupling Bridges for `redsHalted` (`HaltedCompiledInst`, SC5)

Untrusted, proofs only (`Computational/Proofs/`). Provides `eval1/2_prefixWire_eq_eval1/2Kernel`,
`simMPrimAdv_eq_sim`, `haltedKindResamp_spec`, `haltedKindKernel_eqOnAnsAt`,
`exists_joint_run'_of_coup_implA`, and `haltedPurePrefixRed2Sat_stateDflt`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRAMTransducer RAMMacros
  RAMTransducerMid RAMWordWindow TwoStageRAMTransducer eqOnAnsAt restrictAnsAt specAnsAt unifBridge)
open _root_.SignalPqxdh (KeyIndAdversary Primitives QueryBounded QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 keyIndAnsBudget)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (keyIndReductionBudget)
open CryptoVerification.E2E.Abstract (ModelPrimBundle simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG kindWire modelWireMin prefixWire)
open _root_.ReductionDsl (Env Iface Sig e2eKeyIndTargetIface)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (makesAtMostQueries redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (emptyDrvStateHaltedE)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (simOpt)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv simulateQ_ansGuard_run_inv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard wireBridge wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA transducer_eval_eq_stateful_of_kernel'
  unguard unguard_compose)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit deqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps
  (redsHalted_reSampR_kindRed_allKeyIndQueriesFit_of_kiFit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat
  haltedPurePrefixRed2Sat simulateQ_haltedPureKindRedSat_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindBridgeCompat
  compKindIface compKindIso hwPos zeroStepAtZero zeroStepAtZero_eval)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (mem_support_simOpt' simOpt_lift'
  simOpt_map')
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq
  reSampR_keyInd_queryBounded_iff)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Session.WireTransport (eval_transport)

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

private theorem unifBridge_toQueryImpl_eq_ofLift {ι : Type} (W : OracleSpec ι) :
    (unifBridge W).toQueryImpl = QueryImpl.ofLift (unifSpec + W) (OracleComp (unifSpec + W)) := by
  apply QueryImpl.ext; intro q; rcases q with _ | _ <;> rfl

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
  apply QueryImpl.ext; intro q; rcases q with _ | ((_ | _) | _) <;> rfl

end WireIdentities

/-! ## §2. 1-Stage `oa_resamp` Specification & Uncapped `eqOnAnsAt` Kernel Bridge -/

section KindSemanticBridge

private theorem run'_lift_stateless {ι ιx : Type} {spec₀ : OracleSpec ι} {specX : OracleSpec ιx}
    (implX : QueryImpl spec₀ (OracleComp specX)) {α : Type} (X : OracleComp spec₀ α) :
    (simulateQ (QueryImpl.mk fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run' () = simulateQ implX X := by
  have hrun : (simulateQ (QueryImpl.mk fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run () =
      (fun a => (a, ())) <$> simulateQ implX X := by
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
          StateT.run_lift, bind_assoc, pure_bind, ih, map_bind]
  rw [StateT.run'_eq, hrun, Functor.map_map]; exact id_map _

private theorem answersInSInv_stateless {S₀ : Sig} {ι ιx : Type} {T : OracleSpec ι} {J : Iface S₀ T}
    {A : AnsPred J} {specX : OracleSpec ιx} (implX : QueryImpl T (OracleComp specX))
    (himplX : ∀ g z u, u ∈ support (implX (J.enc g z)) → A g z (J.dec g z u)) :
    AnswersInSInv ((QueryImpl.mk fun q => StateT.lift (implX q) :
        QueryImpl T (StateT Unit (OracleComp specX))) ∘ₛ wireBridge J)
      A (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => trivial, fun g z _ _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (QueryImpl.mk fun q => StateT.lift (implX q) :
      QueryImpl T (StateT Unit (OracleComp specX)))
    (J.dec g z <$> (liftM (T.query (J.enc g z)) : OracleComp T _))).run ()) at hp
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at hp
  obtain ⟨⟨u, ⟨⟩⟩, hu, rfl⟩ := hp
  change (u, ()) ∈ support ((StateT.lift (implX (J.enc g z)) : StateT Unit (OracleComp specX) _).run ()) at hu
  rw [StateT.run_lift, mem_support_bind_iff] at hu; obtain ⟨u', hu', hPure⟩ := hu
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hPure
  exact hPure.1 ▸ himplX g z u' hu'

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
    (fun _ => B_A) () qTot hK (QueryImpl.mk fun q => StateT.lift (impl0 q)) (fun _ => True)
    (answersInSInv_stateless impl0 himpl) () trivial
  rw [run'_lift_stateless, run'_lift_stateless] at hRun
  have hTr : R_base.eval w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot =
      R_base.eval w RAMMacros.none ((kindWire S ℓ Pt).withBridge (wireBridgeT J)) (fun _ => B_A) () qTot :=
    eval_transport (compKindIso S ℓ Pt MP_args w hw0) R_base w RAMMacros.none (kindWire S ℓ Pt) _
      (fun _ => B_A) () qTot fun q => by rw [compKindBridgeCompat S ℓ Pt MP_args w hw0 q, wireBridgeT_toQueryImpl]
  have hEK : R_kind.eval w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot =
      R_kind.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot := by
    unfold OracleRAMTransducer.eval
    change simulateQ (unifBridge (MPrimG ℓ Pt + keyIndSpec S)).toQueryImpl _ = _
    rw [unifBridge_toQueryImpl_eq_ofLift]; exact simulateQ_id' _
  unfold eqOnAnsAt
  rw [← hEK, show R_kind = zeroStepAtZero qTot R_base from rfl, zeroStepAtZero_eval, hTr,
    simMPrimAdv_eq_sim, ← QueryImpl.simulateQ_compose]
  change simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)) oa_resamp = simulateQ impl0 _
  rw [hRun]; dsimp only [impl0, Rk_pure]
  rw [QueryImpl.simulateQ_compose,
    simulateQ_haltedPureKindRedSat_eval S ℓ MP_args qep w hw b qStart qDR qInst hwInst (fun _ => B_A)]

end KindSemanticBridge

/-! ## §3. Joint Coupling Lift & Default Prefix State -/

section PrefixJointHelpers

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
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC; obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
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

def haltedPurePrefixRed2Sat_stateDflt {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Sat S ℓ MP_args qep w hw0 b qStart qDR qInst k).σ.denote :=
  ((emptyDrvStateHaltedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP_args.P) (C := MP_args.sp.C)
      (K := MP_args.sp.K) (decT := MP_args.sp.decT) (encT := MP_args.sp.encT)
      (.bool false)).eval Env.nil, [])

end PrefixJointHelpers

end Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
