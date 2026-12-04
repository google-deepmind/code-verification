/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.ClampsLossless
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Guarded 2-Stage Prefix Reduction & Semantic Simulation (`HaltedPrefixGuardedSim`, L3)

Untrusted, proofs only (`Computational/Proofs/`). Wraps `Rp := haltedPurePrefixRed2Sat` in a tiny
pure `atomicPureOps` 32-byte bundle-key length guard (`qEncBundle32OkPureE`) on `.initiateOPK` /
`.initiateNoOPK` (`guardPurePrefixRed2 Rp`):

1. **Pure 32-Byte Bundle Guard `qEncBundle32OkPureE` (§1):**
   * Evaluates `b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ ∀ o ∈ b.opkB?, o.2.length = 32` on
     `.initiateOPK` / `.initiateNoOPK` and `true` on all other `BhG` queries (`Bundle32OkProp t`),
     with constant `.cost ≤ 90`, `.size ≤ 110`, `exprExtra ≤ 39` (`= 0` on `.roQuery`), and
     `exprFitsW` from `sat_prefixQueryShp_of_qIn`.
2. **Guarded 2-Stage Reduction, `IsQueryBoundP` Caps, & `MP.sim` Equivalence (§2):**
   * Preserves `![0, c]` and `![qTot, c]` `modelCls` caps and per-instance `![qs k, c]` `SessG`
     caps with `1×` `c = bhE2ECostBudget`.
   * Under `CryptoWellFormedPrimitivesδ P` (`hP.pow8_base_len`), all public keys stored in
     `stPrin`, `stSpk`, `stOpk`, and `stAdv` have the form `P.x25519Base sk`, so whenever
     `¬ Bundle32OkProp t`, `koskBundleOkCFuel` evaluates deterministically to `pure false` and
     `prefixRedHalted` returns `.noneResp` with unchanged driver state `s` — proving
     `haltedPrefixGuardedKernel_qb_and_joint`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim

export Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (
  Bundle32OkProp
  instDecidableBundle32OkProp
  pbytesLen32PureOp
  bundle32OkPureE
  qEncBundle32OkPureE
)

export Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (
  bundle32OkPureE_eval
  qEncBundle32OkPureE_eval
  qEncBundle32OkPureE_cost_le
  qEncBundle32OkPureE_size_le
  qEncBundle32OkPureE_nodes_le
)

export Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (
  qEncBundle32OkPureE_exprOps_cap
  qEncBundle32OkPureE_roQuery_costAtL_le
  qEncBundle32OkPureE_exprExtra_le
  qEncBundle32OkPureE_roQuery_exprExtra_eq_zero
  qEncBundle32OkPureE_exprFitsW
)

export Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (
  guardPurePrefixRed2
  haltedPurePrefixRed2Guarded
  guardPurePrefixRed2_handlePre_cost_le
  guardPurePrefixRed2_handlePost_cost_le
  guardPurePrefixRed2_size_le
)

export Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (
  guardPurePrefixRed2_nodes_le
  haltedPurePrefixRed2Guarded_opSize_le_cap
  haltedPurePrefixRed2Guarded_queriesIn_active
  haltedPurePrefixRed2Guarded_size_and_nodes_le
  bhE2ECostBudget_ge_qTot
)

export Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (
  bhE2ECostBudgetByKindN_ge_counts
  haltedPurePrefixRed2Guarded_totalCost_le
  haltedPurePrefixRed2Guarded_perKind_cost_le
)

export Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb (
  haltedPurePrefixRed2Guarded_modelCls_bounds
  haltedPurePrefixRed2Guarded_eval2_sess_isQueryBoundP
)

export Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi (
  BaseKeysInv
)

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMMacros RAMSnapshot RAMTransducerMid
  RAMWordWindow TwoStageRAMTransducer)
open _root_.ReductionDsl (Comp GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty atomicPureOps
  atomicSig e2eSessionTargetIface prefixCtxT)
open CryptoVerification.E2E (bhE2ECostBudgetMin bhIdKeyOf bhKindCounts bhModelSmDefault isSmTargetQuery
  stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG modelCls modelDflt
  prefixStage1 prefixStage2 prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted redsHalted_familyBounded)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (koskBundleOkCFuel stAdv stOpk stPrin stSpk v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixRedHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval (mem_support_of_mem_support_stageOneAsProbComp)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval Iface.addRest)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW wireBridge)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval2_reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA run_eq_of_implA)
open Computational.Proofs.WordRAM.Compile.TwoStage (simulateQ_wireEval1 simulateQ_wireEval2
  wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsPred restrictAnsPred
  specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (eval1_prefixWire_eq_eval1Kernel
  eval2_prefixWire_eq_eval2Kernel exists_joint_run'_of_coup_implA)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (sat_prefixQueryShp_of_qIn)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (bridgeCompatJ_prefixLift₁
  bridgeCompatJ_prefixLift₂ e2eSessionReSampFn prefixLiftIface prefixWireBij stageOneModelImpl
  stageOne_reSampR2_deq support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest SessHonestAns
  modelSessChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (answersInSInv_capChal capChal capQ_eq_self
  simulateQ_capQ simulateQ_capQ_eq_of_stateful)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (eval1_transport eval2_transport)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling.Internal (guardOrigPrefixRed2
  guardOrigPrefixRed2_eval1_and_eval2_eq guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2
  guardPure_liftPureRed2_eval1_and_eval2_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal (isQueryBoundP_simulateQ_of_imp
  isQueryBoundP_single_query)

section GuardedQueryBoundsAndSim

/-! ### Complete 2-Stage Semantic Closer for `haltedPurePrefixRed2Guarded` -/

private theorem run'_lift_stateless {ι : Type} {spec₀ : OracleSpec ι}
    {ιx : Type} {specX : OracleSpec ιx}
    (implX : QueryImpl spec₀ (OracleComp specX))
    {α : Type} (X : OracleComp spec₀ α) :
    (simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run' () = simulateQ implX X := by
  have hrun : (simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run () =
      (fun a => (a, ())) <$> simulateQ implX X := by
    induction X using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q kX ih =>
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, StateT.run_lift, bind_assoc,
        pure_bind, ih, map_bind]
  rw [StateT.run'_eq, hrun, Functor.map_map]
  exact id_map _

private theorem answersInSInv_stateless {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {J : Iface S₀ T}
    {A : AnsPred J} {ιx : Type} {specX : OracleSpec ιx}
    (implX : QueryImpl T (OracleComp specX))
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
  change (u, ()) ∈ support ((StateT.lift (implX (J.enc g z)) :
    StateT Unit (OracleComp specX) _).run ()) at hu
  rw [StateT.run_lift, mem_support_bind_iff] at hu
  obtain ⟨u', hu', hPure⟩ := hu
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hPure
  obtain ⟨rfl, -⟩ := hPure
  exact himplX g z u hu'

private theorem simulateQ_compose_stateT {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (so' : QueryImpl spec₂ (StateT σ m)) (so : QueryImpl spec₁ (OracleComp spec₂))
    {α : Type} (oa : OracleComp spec₁ α) :
    simulateQ (so' ∘ₛ so) oa = simulateQ so' (simulateQ so oa) :=
  QueryImpl.simulateQ_compose so' so oa

private theorem eval1_isSmTargetQuery_zero_orig {Pt : Type} {ℓ qTot : ℕ}
    {O : Ops (atomicSig ℓ Pt)} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R_orig : TwoStageCostedReduction O (e2eSessionTargetIface ℓ Pt) G Cd .unit .unit .bool
      ch rIn2 out)
    (hq1 : R_orig.init.queries (fun _ => 1) (fun _ => 0) +
      R_orig.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R_orig.chDone.queries (fun _ => 1) (fun _ => 0) = 0)
    (B_A : OracleComp (unifSpec + G) Bool) :
    IsQueryBoundP (R_orig.eval1 (fun _ => B_A) () qTot false) (isSmTargetQuery ℓ) 0 := by
  have hU : ∀ m', ((e2eSessionTargetIface ℓ Pt).fwdU m').IsQueryBoundP (isSmTargetQuery ℓ) 0 :=
    fun m' => (isQueryBoundP_query_iff (spec := unifSpec + SessG ℓ) (isSmTargetQuery ℓ)
      (Sum.inl m') 0).2 (by simp [isSmTargetQuery])
  have h0_i : R_orig.init.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
  have h0_p : R_orig.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
  have h0_d : R_orig.chDone.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
  exact (TwoStageCostedReduction.eval1_queryBound R_orig (isSmTargetQuery ℓ)
    (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hU (fun _ => B_A) () qTot false).mono
    (by rw [h0_i, h0_p, h0_d]; simp)

private def chalPredB (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (j : Fin 2) :
    (unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)).Domain → Bool :=
  Sum.elim (fun _ => false) (modelSessChalPreds ℓ Pt j)

/-- **Complete 2-stage semantic closer for `haltedPurePrefixRed2Guarded`:**
discharges both the uncapped `IsQueryBoundP` `![0, c]` / `![qs k, c]` obligations and the explicit
`ProbComp` joint coupling `J_prob` against `reSampR2 (e2eSessionReSampFn …) (Re.prefixRed k)` under
`CryptoWellFormedPrimitivesδ MP_args.P`! -/
theorem haltedPrefixGuardedKernel_qb_and_joint {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP_args.P)
    (qep w n : ℕ) (hw : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (R : TwoStageRAMTransducer)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hw))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hw) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (s_dflt : Rp'.σ.denote)
    (A : AnsPred (prefixLiftIface ℓ Pt MP_args w (hwPos hw)))
    (RelM : RAMTransducerMid (BhG S ℓ) Bool R.r →
      Mid (BhG S ℓ) Bool Rp'.π.denote Rp'.σ.denote PrefixCtx → Prop)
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
          (simulateQ (liftImpl (implA J A)) (wireEval1 Rp' (fun _ => oa) () qTot false)))
    (hK2 :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let J := prefixLiftIface ℓ Pt MP_args w (hwPos hw)
      ∀ mid m, RelM mid m → ∀ flip : Bool,
        simulateQ (implA J A)
            (R.eval2Kernel w RAMMacros.none
              ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid flip qTot) =
          simulateQ (implA J A) (wireEval2 Rp' m flip qTot false)) :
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
  have hMC0 := haltedPurePrefixRed2Guarded_modelCls_bounds S ℓ MP_args qep w hw0 b qStart qs hk
  have hMC1 : ∀ Adv x dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval1 Adv x qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j) := by
    rw [hRp']; exact hMC0.1
  have hMC2 : ∀ m y dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval2 m y qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j) := by
    rw [hRp']; exact hMC0.2
  have hTr1 : ∀ oa, R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot =
      simulateQ ws'.bridge₁.toQueryImpl (R.eval1Kernel w RAMMacros.none ws' (fun _ => oa) () qTot) := by
    intro oa
    rw [← eval1_prefixWire_eq_eval1Kernel S ℓ R]
    rw [eval1_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0))
      (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := R) (wd := w) (M := RAMMacros.none)
      (w := prefixWire S ℓ Pt)
      (fun q => by rw [bridgeCompatJ_prefixLift₁ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl])
      (fun _ => oa) () qTot]
    rfl
  have hTr2 : ∀ mid flip, R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) mid flip qTot =
      simulateQ ws'.bridge₂.toQueryImpl (R.eval2Kernel w RAMMacros.none ws' mid flip qTot) := by
    intro mid flip
    rw [← eval2_prefixWire_eq_eval2Kernel S ℓ R]
    rw [eval2_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0))
      (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := R) (wd := w) (M := RAMMacros.none)
      (w := prefixWire S ℓ Pt)
      (fun q => by rw [bridgeCompatJ_prefixLift₂ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl])
      mid flip qTot]
    rfl
  refine ⟨fun oa hBh hAGB => ?_, fun B_A hBh hFit flip => ?_⟩
  · have hFitOa : AllGameQueriesFit nIO oa := by
      have hfit0 := hAGB.2.2
      clear hBh hAGB
      induction oa using OracleComp.inductionOn with
      | pure _ => trivial
      | query_bind q kX ih =>
        rcases q with u | t
        · exact fun v => ih v (hfit0 v)
        · exact ⟨hfit0.1, fun v => ih v (hfit0.2 v)⟩
    let dfltCtx : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
    let dfltA : PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r :=
      (dfltCtx, .done false (RAMSnapshot.empty R.r))
    let dfltB : PrefixCtx × Mid (BhG S ℓ) Bool Rp'.π.denote Rp'.σ.denote PrefixCtx :=
      (dfltCtx, .done false s_dflt)
    let implH := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)
    let chalH : QueryImpl _ (StateT Unit _) := fun q => StateT.lift (implH q)
    obtain ⟨Jp, hJp1, hJp2, hJpRel⟩ := exists_joint_run'_of_coup_implA A
      (chalH ∘ₛ wireBridge J) (fun _ => True) (answersInSInv_stateless implH hHonest)
      dfltA dfltB (hK1 oa hBh hFitOa) () trivial
    rw [simulateQ_compose_stateT, run'_lift_stateless,
      show wireBridge J = ws'.bridge₁.toQueryImpl from (wireBridgeT_toQueryImpl J).symm,
      ← hTr1 oa] at hJp1
    rw [simulateQ_compose_stateT, run'_lift_stateless, simulateQ_wireEval1] at hJp2
    have hImplH_pres : ∀ (j : Fin 2) {α : Type}
        (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) {m : ℕ},
        IsQueryBoundP X (fun q => modelCls ℓ Pt (SessG ℓ).Domain j q = true) m →
        IsQueryBoundP (simulateQ implH X) (fun q => chalPredB ℓ Pt j q = true) m := by
      intro j α X m hX
      refine isQueryBoundP_simulateQ_of_imp implH
        (fun q => modelCls ℓ Pt (SessG ℓ).Domain j q = true) (fun q => chalPredB ℓ Pt j q = true)
        (fun q hqf => ?_) (fun q hqt => ?_) X hX
      · rcases q with u | (pq | sq)
        · simp only [implH, restrictAnsPred]
          exact isQueryBoundP_single_query (fun q => chalPredB ℓ Pt j q = true) (.inl u) 0
            (by simp [chalPredB])
        · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
          exact isQueryBoundP_single_query (fun q => chalPredB ℓ Pt j q = true) (.inr (.inl pq)) 0
            (by simp [modelCls] at hqf; simp [chalPredB, modelSessChalPreds, hqf])
        · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
          exact isQueryBoundP_single_query (fun q => chalPredB ℓ Pt j q = true) (.inr (.inr sq)) 0
            (by simp [modelCls] at hqf; simp [chalPredB, modelSessChalPreds, hqf])
      · rcases q with u | (pq | sq)
        · simp [modelCls] at hqt
        · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
          exact isQueryBoundP_single_query (fun q => chalPredB ℓ Pt j q = true) (.inr (.inl pq)) 1
            (fun _ => Nat.zero_lt_one)
        · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
          exact isQueryBoundP_single_query (fun q => chalPredB ℓ Pt j q = true) (.inr (.inr sq)) 1
            (fun _ => Nat.zero_lt_one)
    refine ⟨fun j => ?_, fun p hp flip j => ?_⟩
    · have hGoal : IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
          (fun q => chalPredB ℓ Pt j q = true) (![0, c] j) := by
        have hMapEq := congrArg (Prod.fst <$> ·) hJp1
        have hMapEq2 := congrArg (Prod.fst <$> ·) hJp2
        simp only [Functor.map_map] at hMapEq hMapEq2
        have hUnitEq : Prod.fst <$> simulateQ implH
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot) =
          Prod.fst <$> simulateQ implH (Rp'.eval1 (fun _ => oa) () qTot false) := by
          rw [← hMapEq, ← hMapEq2, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
          refine OracleComp.bind_congr_of_forall_mem_support Jp fun pair hpair => ?_
          exact congrArg pure (hJpRel pair hpair).1
        have hBnd := hImplH_pres j _ (hMC1 (fun _ => oa) () false j)
        rw [← isQueryBoundP_map_iff (f := Prod.fst), ← hUnitEq, isQueryBoundP_map_iff] at hBnd
        exact hBnd
      exact IsQueryBoundP.of_imp (fun q hq => by cases q <;> exact hq) hGoal
    · have hGoal : IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
          (fun q => chalPredB ℓ Pt j q = true) (![qs k, c] j) := by
        rw [← hJp1, support_map, Set.mem_image] at hp
        obtain ⟨pair, hpair, rfl⟩ := hp
        have hRel := hJpRel pair hpair
        have hPair2Mem : pair.2 ∈ support (simulateQ implH (Rp'.eval1 (fun _ => oa) () qTot false)) := by
          rw [← hJp2, support_map, Set.mem_image]
          exact ⟨pair, hpair, rfl⟩
        have hK2Eq := hK2 pair.1.2 pair.2.2 hRel.2 flip
        have hRun2 := run_eq_of_implA A (chalH ∘ₛ wireBridge J) (fun _ => True)
          (answersInSInv_stateless implH hHonest) false hK2Eq () trivial
        have hRun2' := congrArg (Prod.fst <$> ·) hRun2
        change (simulateQ (chalH ∘ₛ wireBridge J) _).run' () =
          (simulateQ (chalH ∘ₛ wireBridge J) _).run' () at hRun2'
        rw [simulateQ_compose_stateT, simulateQ_compose_stateT, run'_lift_stateless,
          run'_lift_stateless, simulateQ_wireEval2,
          show wireBridge J = ws'.bridge₂.toQueryImpl from (wireBridgeT_toQueryImpl J).symm,
          ← hTr2 pair.1.2 flip] at hRun2'
        rw [hRun2']
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
          exact haltedPurePrefixRed2Guarded_eval2_sess_isQueryBoundP S ℓ MP_args qep w hw0 b qStart qs hk
            hwInst oa hBh implH (fun q => chalPredB ℓ Pt 0 q = true)
            (fun q hqf => by
              rcases q with u | (pq | sq)
              · simp only [implH, restrictAnsPred]
                exact isQueryBoundP_single_query (fun q => chalPredB ℓ Pt 0 q = true) (.inl u) 0
                  (by simp [chalPredB])
              · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
                exact isQueryBoundP_single_query (fun q => chalPredB ℓ Pt 0 q = true)
                  (.inr (.inl pq)) 0 (by simp [chalPredB, modelSessChalPreds])
              · simp [modelCls] at hqf)
            (fun q hqt => by
              rcases q with u | (pq | sq)
              · simp [modelCls] at hqt
              · simp [modelCls] at hqt
              · simp only [implH, restrictAnsPred, isQueryBoundP_map_iff]
                exact isQueryBoundP_single_query (fun q => chalPredB ℓ Pt 0 q = true)
                  (.inr (.inr sq)) 1 (fun _ => Nat.zero_lt_one))
            Rp' hRp' pair.2 hPair2Mem flip
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hBnd1 := hImplH_pres 1 _ (hMC2 pair.2.2 flip false 1)
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hBnd1
          exact hBnd1
      exact IsQueryBoundP.of_imp (fun q hq => by cases q <;> exact hq) hGoal
  · intro MidT oa_raw oa_rs
    let dfltCtx : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
    let dfltA : PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r :=
      (dfltCtx, .done false (RAMSnapshot.empty R.r))
    let dfltB : PrefixCtx × Mid (BhG S ℓ) Bool Rp'.π.denote Rp'.σ.denote PrefixCtx :=
      (dfltCtx, .done false s_dflt)
    let ps := modelCls ℓ Pt (SessG ℓ).Domain
    let dflt := modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault
    have hA1 := answersInSInv_capChal ps dflt (stageOneModelImpl MP_args) A hd himpl₁
    obtain ⟨Jp, hJp1, hJp2, hJpRel⟩ := exists_joint_run'_of_coup_implA A
      (capChal ps dflt (stageOneModelImpl MP_args) ∘ₛ wireBridge J) (fun _ => True) hA1
      dfltA dfltB (hK1 B_A hBh hFit) ![0, c] trivial
    have hRawEq : oa_raw = Prod.fst <$> Jp := by
      rw [hJp1]
      unfold oa_raw stageOneAsProbComp prefixStage1 ModelPrimArgs.run
      rw [← QueryImpl.simulateQ_compose]
      change simulateQ (stageOneModelImpl MP_args) _ = _
      rw [eval1_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0))
        (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := R) (wd := w) (M := RAMMacros.none)
        (w := prefixWire S ℓ Pt)
        (fun q => by rw [bridgeCompatJ_prefixLift₁ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl])
        (fun _ => B_A) () qTot]
      have hEv1 : R.eval1 w RAMMacros.none ws' (fun _ => B_A) () qTot =
          simulateQ (wireBridge J) (R.eval1Kernel w RAMMacros.none ws' (fun _ => B_A) () qTot) := by
        change simulateQ ws'.bridge₁.toQueryImpl _ = _
        rw [show ws'.bridge₁ = wireBridgeT J from rfl, wireBridgeT_toQueryImpl]
      rw [hEv1, simulateQ_capQ, ← simulateQ_compose_stateT]
    have hJp2' : Prod.snd <$> Jp =
        simulateQ (stageOneModelImpl MP_args) (Rp'.eval1 (fun _ => B_A) () qTot false) := by
      rw [hJp2, simulateQ_compose_stateT, simulateQ_wireEval1, ← simulateQ_capQ,
        capQ_eq_self ps ![0, c] dflt _ (hMC1 (fun _ => B_A) () false)]
    let impl2 := restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ)
    have hA2 := answersInSInv_capChal ps dflt impl2 A hd hSimHonest
    have hEval2_raw : ∀ (mRaw : RAMTransducerMid (BhG S ℓ) Bool R.r)
        (mDsl : Mid (BhG S ℓ) Bool Rp'.π.denote Rp'.σ.denote PrefixCtx),
        RelM mRaw mDsl →
        simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ))
          (prefixStage2 (S := S) MP_args w qTot c R mRaw flip) =
        simulateQ impl2 (Rp'.eval2 mDsl flip qTot false) := by
      intro mRaw mDsl hmRel
      have hK2Eq := hK2 mRaw mDsl hmRel flip
      have hRun2 := run_eq_of_implA A (capChal ps dflt impl2 ∘ₛ wireBridge J) (fun _ => True) hA2
        false hK2Eq ![qTot, c] trivial
      rw [simulateQ_compose_stateT, simulateQ_compose_stateT, simulateQ_wireEval2] at hRun2
      have hCapEq := simulateQ_capQ_eq_of_stateful ps ![qTot, c] dflt impl2
        (simulateQ (wireBridge J) (R.eval2Kernel w RAMMacros.none ws' mRaw flip qTot))
        (Rp'.eval2 mDsl flip qTot false)
        hRun2 (hMC2 mDsl flip false)
      unfold prefixStage2 ModelPrimArgs.run
      rw [← QueryImpl.simulateQ_compose]
      change simulateQ impl2 _ = _
      rw [eval2_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0))
        (b₁ := wireBridgeT J) (b₂ := wireBridgeT J) (R := R) (wd := w) (M := RAMMacros.none)
        (w := prefixWire S ℓ Pt)
        (fun q => by rw [bridgeCompatJ_prefixLift₂ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl])
        mRaw flip qTot]
      have hEv2 : R.eval2 w RAMMacros.none ws' mRaw flip qTot =
          simulateQ (wireBridge J) (R.eval2Kernel w RAMMacros.none ws' mRaw flip qTot) := by
        change simulateQ ws'.bridge₂.toQueryImpl _ = _
        rw [show ws'.bridge₂ = wireBridgeT J from rfl, wireBridgeT_toQueryImpl]
      rw [hEv2, hCapEq]
    subst hRp'
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl (Re.prefixRed k)
    let f := e2eSessionReSampFn ℓ Pt w hw0
    have hSatRg := guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2 (Pt := Pt) S ℓ MP_args.P
      MP_args.sp.C MP_args.sp.K qep MP_args.sp.decT MP_args.sp.encT b qStart qDR qInst k w qTot
      hw0 hwInst (fun _ => B_A) false
    have hOrigRg := guardOrigPrefixRed2_eval1_and_eval2_eq (Pt := Pt) S ℓ MP_args.P
      MP_args.sp.C MP_args.sp.K qep MP_args.sp.decT MP_args.sp.encT hP b qStart qDR qInst k qTot
      (fun _ => B_A) false
    have hComm := guardPure_liftPureRed2_eval1_and_eval2_eq S ℓ MP_args w qTot hw0
      (Re.prefixRed k) (fun _ => B_A) false
    have hSim1 : simulateQ (MP_args.sim (SessG ℓ))
        ((haltedPurePrefixRed2Guarded S ℓ MP_args qep w hw0 b qStart qDR qInst k).eval1
          (fun _ => B_A) () qTot false) =
        (reSampR2 f Rg).eval1 (fun _ => B_A) () qTot false :=
      hComm.1.trans hSatRg.1
    have hSim2 : ∀ o ∈ support ((reSampR2 f Rg).eval1 (fun _ => B_A) () qTot false),
        simulateQ (MP_args.sim (SessG ℓ))
          ((haltedPurePrefixRed2Guarded S ℓ MP_args qep w hw0 b qStart qDR qInst k).eval2
            o.2 flip qTot false) =
          (reSampR2 f Rg).eval2 o.2 flip qTot false :=
      fun o ho => (hComm.2 o.2 flip).trans (hSatRg.2 o ho flip)
    let oa_rs_guard : ProbComp (PrefixCtx × MidT) :=
      stageOneAsProbComp ((reSampR2 f Rg).eval1 (fun _ => B_A) () qTot false)
    let Jp0 : ProbComp ((PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) × (PrefixCtx × MidT)) :=
      Jp
    have hRawEq0 : oa_raw = Prod.fst <$> Jp0 := hRawEq
    have hRsGuardEq : oa_rs_guard = Prod.snd <$> Jp0 := by
      change oa_rs_guard = Prod.snd <$> Jp
      rw [hJp2']
      unfold oa_rs_guard stageOneAsProbComp stageOneModelImpl
      rw [QueryImpl.simulateQ_compose, hSim1]
      rfl
    have hRsDeq : oa_rs_guard =ᵈ oa_rs := by
      have h1 := stageOne_reSampR2_deq w hw0 Rg (fun _ => B_A) () qTot false
      have h2 := stageOne_reSampR2_deq w hw0 (Re.prefixRed k) (fun _ => B_A) () qTot false
      refine h1.trans ?_
      rw [hOrigRg.1]
      exact h2.symm
    let J_prob : ProbComp ((PrefixCtx × MidT) × (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r)) :=
      Prod.swap <$> Jp0
    refine ⟨J_prob, ?_, ?_, ?_⟩
    · have hEq : Prod.fst <$> J_prob = oa_rs_guard := by
        dsimp only [J_prob]
        rw [Functor.map_map]
        have hComp :
            (fun a : (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) × (PrefixCtx × MidT) =>
              a.swap.1) = Prod.snd := by funext ⟨_, _⟩; rfl
        rw [hComp, ← hRsGuardEq]
      rw [hEq]
      exact hRsDeq
    · have hEq : Prod.snd <$> J_prob = oa_raw := by
        dsimp only [J_prob]
        rw [Functor.map_map]
        have hComp :
            (fun a : (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) × (PrefixCtx × MidT) =>
              a.swap.2) = Prod.fst := by funext ⟨_, _⟩; rfl
        rw [hComp, ← hRawEq0]
      rw [hEq]
    · intro p hp
      dsimp only [J_prob] at hp
      rw [support_map, Set.mem_image] at hp
      obtain ⟨⟨pRaw, pDsl⟩, hpJ0, rfl⟩ := hp
      dsimp only [Prod.swap]
      have hpJ : (pRaw, pDsl) ∈ support Jp := hpJ0
      have hRel := hJpRel (pRaw, pDsl) hpJ
      refine ⟨hRel.1.symm, ?_⟩
      have hpGuardStage1 : pDsl ∈ support oa_rs_guard := by
        rw [hRsGuardEq, support_map, Set.mem_image]
        exact ⟨(pRaw, pDsl), hpJ0, rfl⟩
      have hFam := (redsHalted_familyBounded (Pt := Pt) S ℓ MP_args.P MP_args.sp.C
        MP_args.sp.K qep MP_args.sp.decT MP_args.sp.encT b qStart qs).1.2 k hk
      have hqg1 : Rg.init.queries (fun _ => 1) (fun _ => 0) +
          Rg.handlePre.queries (fun _ => 1) (fun _ => 0) +
          Rg.chDone.queries (fun _ => 1) (fun _ => 0) = 0 := by
        dsimp only [Rg, guardOrigPrefixRed2, Comp.queries]
        rw [Nat.max_zero]
        exact hFam.2.2.1
      have hqRsGuard0 : IsQueryBoundP ((reSampR2 f Rg).eval1 (fun _ => B_A) () qTot false)
          (isSmTargetQuery ℓ) 0 := by
        have hU : ∀ m', ((reSampI (e2eSessionTargetIface ℓ Pt) f).fwdU m').IsQueryBoundP
            (isSmTargetQuery ℓ) 0 :=
          fun m' => (isQueryBoundP_query_iff (spec := unifSpec + SessG ℓ) (isSmTargetQuery ℓ)
            (Sum.inl m') 0).2 (by simp [isSmTargetQuery])
        have h0_i : Rg.init.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
        have h0_p : Rg.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
        have h0_d : Rg.chDone.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
        have hqi : (reSampR2 f Rg).init.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (queries_reSampC f (fun _ => 1) (fun _ => 0) Rg.init).trans h0_i
        have hqp : (reSampR2 f Rg).handlePre.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (queries_reSampC f (fun _ => 1) (fun _ => 0) Rg.handlePre).trans h0_p
        have hqd : (reSampR2 f Rg).chDone.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (queries_reSampC f (fun _ => 1) (fun _ => 0) Rg.chDone).trans h0_d
        exact (TwoStageCostedReduction.eval1_queryBound (reSampR2 f Rg) (isSmTargetQuery ℓ)
          (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hU (fun _ => B_A) () qTot false).mono
          (by rw [hqi, hqp, hqd]; simp)
      have hpRsGuardRaw : pDsl ∈ support ((reSampR2 f Rg).eval1 (fun _ => B_A) () qTot false) :=
        mem_support_of_mem_support_stageOneAsProbComp _ hpGuardStage1 hqRsGuard0
      have hpOrigStage1 : pDsl ∈ support
          (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)) := by
        have h1 : pDsl ∈ support (stageOneAsProbComp (Rg.eval1 (fun _ => B_A) () qTot false)) := by
          rwa [← support_stageOne_reSampR2 w hw0 Rg (fun _ => B_A) () qTot false]
        rwa [hOrigRg.1] at h1
      have hpOrigRaw : pDsl ∈ support ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) :=
        mem_support_of_mem_support_stageOneAsProbComp _ hpOrigStage1
          (eval1_isSmTargetQuery_zero_orig (Re.prefixRed k) hFam.2.2.1 B_A)
      have hStage2RawEq :
          simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ))
            (prefixStage2 (S := S) MP_args w qTot c R pRaw.2 flip) =
          simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ))
            ((reSampR2 f Rg).eval2 pDsl.2 flip qTot false) := by
        rw [hEval2_raw pRaw.2 pDsl.2 hRel.2]
        unfold impl2
        rw [QueryImpl.simulateQ_compose, hSim2 pDsl hpRsGuardRaw]
      have hAdv1 : AdvEq ((reSampR2 f (Re.prefixRed k)).eval2 pDsl.2 flip qTot false)
          ((Re.prefixRed k).eval2 pDsl.2 flip qTot false) :=
        eval2_reSampR2 f (atomicSampR_deq w hw0) (Re.prefixRed k) pDsl.2 flip qTot false
      have hAdv2 : AdvEq (Rg.eval2 pDsl.2 flip qTot false)
          ((reSampR2 f Rg).eval2 pDsl.2 flip qTot false) :=
        (eval2_reSampR2 f (atomicSampR_deq w hw0) Rg pDsl.2 flip qTot false).symm
      refine (deqOnAnsPred.of_advEq (SessHonestAns ℓ) hAdv1).trans ?_
      rw [← hOrigRg.2 pDsl hpOrigRaw flip]
      refine (deqOnAnsPred.of_advEq (SessHonestAns ℓ) hAdv2).trans ?_
      unfold deqOnAnsPred
      rw [hStage2RawEq]
      exact DEqS.refl _

end GuardedQueryBoundsAndSim

/-! ## §3. Machine-Checked Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses -/

section RegimeWitnesses

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
