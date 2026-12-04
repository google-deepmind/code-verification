/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.TruncKindTransfer  -- proof-setup: allow-public-import withKindFuels, BridgeCompatJ, RedHoles2NYB and modelE appear in exported signatures
public import Computational.Proofs.WordRAM.Form1.KindFuel2  -- proof-setup: allow-public-import withKindFuels2 and mkTwoStage appear in exported signatures

/-!
# Per-Kind Handler Fuel Simulation & `MP.run` / `capQ` Bridges (`withKindFuels` & `withKindFuels2`, SC1)

Untrusted, proofs only. `LiftCompileJ.compileJ_capQ_eq` and `compileJ2_capQ_game_eq` (and
`TwoStageN.eval1Kernel_coupN` / `eval2Kernel_coupN`) assume empty per-kind handler fuel lists
(`tStepK = []`, `tPreK = []`, `tPostK = []`). When a compiled transducer is wrapped in
`KindFuel.withKindFuels` or `KindFuel.withKindFuels2` (required by `RAMKindBudget` /
`RAMKindBudget2` in `ModelRAMRedsOK` and `CliAdapterRAMOK`), the handler loop runs at the narrowed
per-query fuel `stepFuel`.

This module provides the missing simulation, `capQ`, `MP.run`, `Φ`-trick, and `RAMTransducerBounded` /
`RAMTwoStageBounded` bridges over an **arbitrary** compile interface `J : Iface S T'` (so
`pureifyRed` / `pureifyRed2` projections onto `atomicPureOps` compose with zero friction):

1. **One-stage (`OracleRAMTransducer` / `withKindFuels`)**:
   * `capQ_eq_of_kernel_eq`: generic `capQ` game equality over `J` for **any** `Rram` from `implA`
     wire-kernel equality.
   * `withKindFuels_compileJ_capQ_eq_of_phases`, `withKindFuels_compileJ_capQ_eq_of_holes_kind`:
     instantiations for `withKindFuels (compileRedB B w E EC R rc) ks` (either from 3 phase
     obligations or from `RedHolesRB` + per-query `PhaseOKG` on `handle`).
   * `modelRun_of_kernel_eq`, `modelRun_liftRest_of_kernel_eq`,
     `modelRun_withKindFuels_eq_of_holes_kind`: specializations to `ModelPrimArgs.run` (with
     optional `heval` equation so `pureifyRed` applies directly).
   * `withKindFuels_compileJ_bounded`: `RAMTransducerBounded` on trusted wires for `withKindFuels`.
2. **Two-stage (`TwoStageRAMTransducer` / `withKindFuels2`)**:
   * `runRAMHandleLoop_coupNQF`, `runRAMStage1Loop_coupNQF`: `Q_in`-guarded loop couplings at
     per-query fuel functions `tPost`, `tPre : G.Domain → Nat`.
   * `eval1Kernel_coup_phases_kind`, `eval2Kernel_coup_phases_kind`, `eval2Kernel_eq_phases_kind`:
     two-stage wire-kernel couplings for `withKindFuels2 (mkTwoStage …) ksPre ksPost` from
     per-query `fP t ≤ stepFuel …`, `fO t ≤ stepFuel …`.
   * `capQ2_game_eq_of_kernels`: generic two-stage `capQ` game equality over `J` for **any**
     `Rram2` from `(hK1, hK2)`.
   * `withKindFuels2_compileJ2_capQ_game_eq_of_phases`,
     `withKindFuels2_compileJ2_capQ_game_eq_of_holes_kind`: instantiations for
     `withKindFuels2 (compileRed2B B w E EC R rc) ksPre ksPost` (from 6 phase obligations or from
     `RedHoles2NYB` + per-query `PhaseOKG` on `handlePre` and `handlePost`).
   * `modelRun2_pair_eq_of_kernels`, `modelRun2_liftRest_pair_eq_of_kernels`,
     `modelRun2_withKindFuels2_pair_eq_of_holes_kind`: specializations to `ModelPrimArgs.run`
     paired with Stage-2 continuations (with optional `heval1`, `heval2` for `pureifyRed2`).
   * `capQ2_stage2_isQueryBoundP_of_kernels`: the `T + T` `Φ`-trick Stage-2 query-bound transfer for
     **any** `Rram2` (including `withKindFuels2`).
   * `withKindFuels2_compileJ2_bounded`, `ramTwoStageTotalTime_withKindFuels2`: trusted
     `RAMTwoStageBounded` and `RAMTwoStageTotalTime` for `withKindFuels2`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindFuelSim2

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec CanonBitCodec RAMMacros RAMProgram RAMSnapshot
  GameWireCodec WireCodec OracleRAMTransducer TwoStageRAMTransducer RAMTransducerMid
  TransducerWireSpec TwoStageWireSpec TwoStageRAMBudget RAMTransducerBounded RAMTwoStageBounded
  RAMHandleChainHaltsWithin RAMStage1ChainHaltsWithin evalRAMPhase runRAMHandleLoop
  runRAMStage1Loop stepFuel capQ)
open _root_.MainSecurity.RAMBound (ramBudget ramTime adviceBudget RAMTwoStageTotalTime)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs modelCls modelDflt)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl RestQ withOpQ AnsOK
  simulateQ_liftRed_eval simulateQ_liftRed2_eval1 simulateQ_liftRed2_eval2 Iface.addRest
  inlRed_eval inlRed2_eval1 inlRed2_eval2)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge wireEval AnsPred
  gsupp)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA answersIn_implA run_eq_of_implA
  transducer_eval_eq_stateful_of_kernel)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG phaseOKG_of_genOKC phaseOKG_coup
  compileRedB RedHolesRB AllGameQueries phaseOverhead compileRedB_time_le_ramTime)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel wireRunFuel wireRunFuel_pure
  wireRunFuel_inl wireRunFuel_inr_zero wireRunFuel_inr_succ wireRun1 wireRun1_pure wireRun1_inl
  wireRun1_inr_zero wireRun1_inr_succ wireChDone wireEval1 wireEval2 simulateQ_wireEval1
  simulateQ_wireEval2 runRAMHandleLoop_pure' runRAMHandleLoop_inl' runRAMHandleLoop_inr_zero
  runRAMHandleLoop_inr_succ runRAMStage1Loop_pure runRAMStage1Loop_inl runRAMStage1Loop_inr_zero
  runRAMStage1Loop_inr_succ optionT_lift_inj' mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt answersInOpt_liftImpl
  coup_opt_of_implA MidRelQ Stage1RelQ compileRed2B RedHoles2NYB)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso eval_transport eval1_transport
  eval2_transport ramTransducerBounded_transport ramTwoStageBounded_transport)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl
  compileSim_ramTime_le)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels_descBits
  withKindFuels2 phaseOKG_mono)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ capQ_eq_self
  simulateQ_capQ_eq_of_stateful answersInSInv_capChal)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (bind_run'_eq_of_coup_implA)
open Computational.Proofs.WordRAM.Form1.LiftCapTransfer2 (onR isQueryBoundP_bind_of_zero
  isQueryBoundP_of_bind_of_zero)
open Computational.Proofs.WordRAM.Form1.TruncKindTransfer
  (withKindFuels_compileRedB_kernel_eq_of_phases)

/-! ## 1. One-stage `capQ`, `MP.run`, and `RAMTransducerBounded` for `withKindFuels` -/

section OneStage

variable {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {ιS' : Type} {S' : OracleSpec ιS'} [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

/-- **Generic 1-stage `capQ` game equality from wire-kernel equality** (applies to any `Rram`,
including `compileRedB` and `withKindFuels (compileRedB …) ks`). -/
theorem capQ_eq_of_kernel_eq {w : Nat} {M : RAMMacros} {A : AnsPred J}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (Rram : OracleRAMTransducer)
    (e : WireIso (wireSpec J) S')
    (wt : TransducerWireSpec G S' T' rIn.denote aIn.denote aOut.denote out.denote)
    (hcompat : BridgeCompatJ e wt.bridge)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (qFuel : Nat)
    (hK : simulateQ (implA J A) (Rram.evalKernel w M (wt.withBridge (wireBridgeT J)) Adv x qFuel) =
      simulateQ (implA J A) (wireRedR R Adv x))
    {ιo : Type} {spec' : OracleSpec ιo} (impl : QueryImpl T' (OracleComp spec'))
    {k : ℕ} (ps : Fin k → ι' → Bool) (b : Fin k → ℕ) (d : (i : ι') → T' i)
    (hd : ∀ g z, A g z (J.dec g z (d (J.enc g z))))
    (himpl : ∀ g z u, u ∈ support (impl (J.enc g z)) → A g z (J.dec g z u))
    (hY : ∀ j, IsQueryBoundP (R.eval Adv x) (fun i => ps j i = true) (b j)) :
    simulateQ impl (capQ ps b d (Rram.eval w M wt Adv x qFuel)) = simulateQ impl (R.eval Adv x) := by
  have htr : Rram.eval w M wt Adv x qFuel =
      Rram.eval w M (wt.withBridge (wireBridgeT J)) Adv x qFuel :=
    eval_transport e Rram w M wt _ Adv x qFuel fun q => by
      rw [hcompat q, wireBridgeT_toQueryImpl]
  rw [htr]
  have hrun := transducer_eval_eq_stateful_of_kernel R Rram w M (wt.withBridge (wireBridgeT J))
    (wireBridgeT_toQueryImpl J) A Adv x qFuel hK (capChal ps d impl) (fun _ => True)
    (answersInSInv_capChal ps d impl A hd himpl) b trivial
  exact simulateQ_capQ_eq_of_stateful ps b d impl _ _ hrun hY

/-- **1-stage `capQ` game equality for `withKindFuels (compileRedB B w E EC R rc) ks`** from
per-query `fS t ≤ stepFuel …` and the three phase obligations. -/
theorem withKindFuels_compileJ_capQ_eq_of_phases {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O J}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode) (ks : List Nat)
    (e : WireIso (wireSpec J) S')
    (wt : TransducerWireSpec G S' T' rIn.denote aIn.denote aOut.denote out.denote)
    (hcompat : BridgeCompatJ e wt.bridge)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t →
      fS t ≤ stepFuel w (phaseFuel B rc.step R.handle) ks wt.game t)
    (hRinit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x .nil)), Reach qFuel v.2)
    (hRstep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2)
    (hinit : PhaseOK w M enc A (compilePhase w E EC rc.init R.init) (phaseFuel B rc.init R.init)
      (RAMSnapshot.empty numRegs) (wt.cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        wt.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2))
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A (compilePhase w E EC rc.step R.handle) (fS t) snap (wt.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          wt.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (hfin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      PhaseOKG w M enc A (compilePhase w E EC rc.fin R.finish) (phaseFuel B rc.fin R.finish) snap
        (wt.cAOut.encode b) R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => wt.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ιo : Type} {spec' : OracleSpec ιo} (impl : QueryImpl T' (OracleComp spec'))
    {k : ℕ} (ps : Fin k → ι' → Bool) (b : Fin k → ℕ) (d : (i : ι') → T' i)
    (hd : ∀ g z, A g z (J.dec g z (d (J.enc g z))))
    (himpl : ∀ g z u, u ∈ support (impl (J.enc g z)) → A g z (J.dec g z u))
    (hY : ∀ j, IsQueryBoundP (R.eval Adv x) (fun i => ps j i = true) (b j)) :
    simulateQ impl
        (capQ ps b d ((withKindFuels (compileRedB B w E EC R rc) ks).eval w M wt Adv x qFuel)) =
      simulateQ impl (R.eval Adv x) :=
  capQ_eq_of_kernel_eq R (withKindFuels (compileRedB B w E EC R rc) ks) e wt hcompat Adv x qFuel
    (withKindFuels_compileRedB_kernel_eq_of_phases R rc ks (wt.withBridge (wireBridgeT J)) InvN
      Reach x qFuel fS hfS hRinit hRstep hinit hstep hfin Adv hQ hG)
    impl ps b d hd himpl hY

/-- **1-stage `capQ` game equality for `withKindFuels (compileRedB B w E EC R rc) ks` from
`RedHolesRB`** plus the narrowed per-query `PhaseOKG` on `handle` (init, finish, and reachability
are extracted automatically from `RedHolesRB`). -/
theorem withKindFuels_compileJ_capQ_eq_of_holes_kind {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O J}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (rc : RedCode) (ks : List Nat)
    (e : WireIso (wireSpec J) S')
    (wt : TransducerWireSpec G S' T' rIn.denote aIn.denote aOut.denote out.denote)
    (hcompat : BridgeCompatJ e wt.bridge)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc (wt.withBridge (wireBridgeT J)) InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t →
      fS t ≤ stepFuel w (phaseFuel B rc.step R.handle) ks wt.game t)
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A (compilePhase w E EC rc.step R.handle) (fS t) snap (wt.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          wt.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ιo : Type} {spec' : OracleSpec ιo} (impl : QueryImpl T' (OracleComp spec'))
    {k : ℕ} (ps : Fin k → ι' → Bool) (b : Fin k → ℕ) (d : (i : ι') → T' i)
    (hd : ∀ g z, A g z (J.dec g z (d (J.enc g z))))
    (himpl : ∀ g z u, u ∈ support (impl (J.enc g z)) → A g z (J.dec g z u))
    (hY : ∀ j, IsQueryBoundP (R.eval Adv x) (fun i => ps j i = true) (b j)) :
    simulateQ impl
        (capQ ps b d ((withKindFuels (compileRedB B w E EC R rc) ks).eval w M wt Adv x qFuel)) =
      simulateQ impl (R.eval Adv x) := by
  obtain ⟨XI, hXI, bXI⟩ := h.xInit
  obtain ⟨XF, hXF, bXF⟩ := h.xFin
  exact withKindFuels_compileJ_capQ_eq_of_phases R rc ks e wt hcompat InvN Reach x qFuel fS hfS
    h.reachInit h.reachStep
    (phaseOK_of_genOKC ((h.gen hB hw).init hXI) rc.init h.reqInit _ _ _ bXI _ _ h.dsInit h.fitsInit)
    hstep
    (fun n snap s b hn hs hr => phaseOKG_of_genOKC ((h.gen hB hw).finish hXF) rc.fin h.reqFin
      _ _ _ (bXF n snap s b hn hs hr) _ _ (h.dsFin n snap s b hn hs hr)
      (h.fitsFin n snap s b hn hs hr))
    Adv hQ hG impl ps b d hd himpl hY


end OneStage

section OneStageModelRun

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {S : Sig} {O : Ops S}
  {J : Iface S (unifSpec + (MPrimG ℓ Pt + W))}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {ιS' : Type} {S' : OracleSpec ιS'} [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

/-- **Generic 1-stage `MP.run` simulation equality from wire-kernel equality** (applies to any
`Rram`, including `withKindFuels`, and any `R` over `J`, including `pureifyRed`). -/
theorem modelRun_of_kernel_eq {w : Nat} {M : RAMMacros} {A : AnsPred J}
    (MP : ModelPrimArgs ℓ Pt) (dW : (t : ιW) → W t) (qW c : ℕ)
    (R : CostedReduction O J G Cd rIn aIn aOut out) (Rram : OracleRAMTransducer)
    (e : WireIso (wireSpec J) S')
    (wt : TransducerWireSpec G S' (unifSpec + (MPrimG ℓ Pt + W)) rIn.denote aIn.denote
      aOut.denote out.denote)
    (hcompat : BridgeCompatJ e wt.bridge)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (qFuel : Nat)
    (hK : simulateQ (implA J A) (Rram.evalKernel w M (wt.withBridge (wireBridgeT J)) Adv x qFuel) =
      simulateQ (implA J A) (wireRedR R Adv x))
    (hd : ∀ g z, A g z (J.dec g z (modelDflt ℓ Pt W dW (J.enc g z))))
    (himpl : ∀ g z u, u ∈ support (MP.sim W (J.enc g z)) → A g z (J.dec g z u))
    (hY : ∀ j, IsQueryBoundP (R.eval Adv x) (fun i => modelCls ℓ Pt ιW j i = true) (![qW, c] j)) :
    MP.run W dW qW c (Rram.eval w M wt Adv x qFuel) = simulateQ (MP.sim W) (R.eval Adv x) :=
  capQ_eq_of_kernel_eq R Rram e wt hcompat Adv x qFuel hK (MP.sim W) (modelCls ℓ Pt ιW) ![qW, c]
    (modelDflt ℓ Pt W dW) hd himpl hY

/-- **`liftRestRed` / `pureifyRed` specialization of `modelRun_of_kernel_eq`**: pass `heval := rfl`
directly on `liftRestRed`, or `heval := pureifyRed_eval …` on `pureifyRed (liftRestRed … R₀) _`. -/
theorem modelRun_liftRest_of_kernel_eq {O₀ : Ops S} {I : Iface S (unifSpec + W)}
    {tbl : OpQTbl O₀ (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
    {Rt : RestQ S (unifSpec + (MPrimG ℓ Pt + W))}
    [BitCodec (Σ g : (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).Tag,
      ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).Tag,
      ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).dom g).denote),
      (wireSpec (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)).Range q)]
    {w : Nat} {M : RAMMacros}
    {A : AnsPred (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)}
    (MP : ModelPrimArgs ℓ Pt) (dW : (t : ιW) → W t) (qW c : ℕ)
    (R₀ : CostedReduction O₀ I G Cd rIn aIn aOut out)
    (R : CostedReduction O (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)
      G Cd rIn aIn aOut out)
    (Rram : OracleRAMTransducer)
    (e : WireIso (wireSpec (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)) S')
    (wt : TransducerWireSpec G S' (unifSpec + (MPrimG ℓ Pt + W)) rIn.denote aIn.denote
      aOut.denote out.denote)
    (hcompat : BridgeCompatJ e wt.bridge)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (qFuel : Nat)
    (hK : simulateQ (implA (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt) A)
        (Rram.evalKernel w M
          (wt.withBridge (wireBridgeT (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)))
          Adv x qFuel) =
      simulateQ (implA (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt) A)
        (wireRedR R Adv x))
    (hA : AnsOK I (modelE ℓ Pt W) tbl stbl (MP.sim W))
    (hd : ∀ g z, A g z ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).dec g z
      (modelDflt ℓ Pt W dW ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).enc g z))))
    (himpl : ∀ g z u,
      u ∈ support (MP.sim W ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).enc g z)) →
        A g z ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).dec g z u))
    (heval : R.eval Adv x = (liftRestRed I (modelE ℓ Pt W) tbl stbl Rt R₀).eval Adv x)
    (hY : ∀ j, IsQueryBoundP
      ((liftRestRed I (modelE ℓ Pt W) tbl stbl Rt R₀).eval Adv x)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW, c] j)) :
    MP.run W dW qW c (Rram.eval w M wt Adv x qFuel) = R₀.eval Adv x := by
  rw [modelRun_of_kernel_eq MP dW qW c R Rram e wt hcompat Adv x qFuel hK hd himpl
      (by rwa [heval]),
    heval, liftRestRed, inlRed_eval, simulateQ_liftRed_eval hA]

/-- **One-stop 1-stage `MP.run` equality for `withKindFuels (compileRedB B w E EC R rc) ks`** from
`RedHolesRB` + narrowed `PhaseOKG` on `handle` (works directly on `pureifyRed` via `heval`). -/
theorem modelRun_withKindFuels_eq_of_holes_kind {O₀ : Ops S} {I : Iface S (unifSpec + W)}
    {tbl : OpQTbl O₀ (unifSpec + (MPrimG ℓ Pt + W))}
    {stbl : SampQTbl I (unifSpec + (MPrimG ℓ Pt + W))}
    {Rt : RestQ S (unifSpec + (MPrimG ℓ Pt + W))}
    [BitCodec (Σ g : (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).Tag,
      ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).Tag,
      ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).dom g).denote),
      (wireSpec (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)}
    {Q_in : G.Domain → Prop} {E : ExtCode O}
    {EC : ExtCodeC O (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)}
    (MP : ModelPrimArgs ℓ Pt) (dW : (t : ιW) → W t) (qW c : ℕ)
    (R₀ : CostedReduction O₀ I G Cd rIn aIn aOut out)
    (R : CostedReduction O (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)
      G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (e : WireIso (wireSpec (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)) S')
    (wt : TransducerWireSpec G S' (unifSpec + (MPrimG ℓ Pt + W)) rIn.denote aIn.denote
      aOut.denote out.denote)
    (hcompat : BridgeCompatJ e wt.bridge)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc
      (wt.withBridge (wireBridgeT (Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt)))
      InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t →
      fS t ≤ stepFuel w (phaseFuel B rc.step R.handle) ks wt.game t)
    (hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A (compilePhase w E EC rc.step R.handle) (fS t) snap (wt.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          wt.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    (hA : AnsOK I (modelE ℓ Pt W) tbl stbl (MP.sim W))
    (hd : ∀ g z, A g z ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).dec g z
      (modelDflt ℓ Pt W dW ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).enc g z))))
    (himpl : ∀ g z u,
      u ∈ support (MP.sim W ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).enc g z)) →
        A g z ((Iface.addRest (withOpQ I (modelE ℓ Pt W) tbl stbl) Rt).dec g z u))
    (heval : R.eval Adv x = (liftRestRed I (modelE ℓ Pt W) tbl stbl Rt R₀).eval Adv x)
    (hY : ∀ j, IsQueryBoundP
      ((liftRestRed I (modelE ℓ Pt W) tbl stbl Rt R₀).eval Adv x)
      (fun i => modelCls ℓ Pt ιW j i = true) (![qW, c] j)) :
    MP.run W dW qW c
        ((withKindFuels (compileRedB B w E EC R rc) ks).eval w M wt Adv x qFuel) =
      R₀.eval Adv x := by
  have hcap := withKindFuels_compileJ_capQ_eq_of_holes_kind R rc ks e wt hcompat InvN Reach x qFuel
    h hB hw fS hfS hstep Adv hQ hG (MP.sim W) (modelCls ℓ Pt ιW) ![qW, c] (modelDflt ℓ Pt W dW)
    hd himpl (by rwa [heval])
  exact hcap.trans (by rw [heval, liftRestRed, inlRed_eval, simulateQ_liftRed_eval hA])

end OneStageModelRun

/-! ## 2. Two-stage per-kind loop couplings & kernel simulation (`withKindFuels2`) -/

section TwoStageKernels

variable {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]

/-- **Fuelled handle loop coupling at a per-query fuel function `tStep : G.Domain → Nat`** under
`AllGameQueries Q_in oa`. -/
theorem runRAMHandleLoop_coupNQF {r : Nat} (w : Nat) (M : RAMMacros) (game : GameWireCodec G)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (Q_in : G.Domain → Prop) {σ : Ty S} (h : Comp O J [σ, Cd.Q] (.prod Cd.R σ))
    (hP : RAMProgram r) (tStep : G.Domain → Nat) {α : Type} (cA : WireCodec α)
    (Inv : Nat → RAMSnapshot r → σ.denote → Prop) (N : Nat)
    (hstep : ∀ n t snap s, Q_in t → n < N → Inv (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G.Range t × σ.denote) =>
          game.decR t p.1 = q.1 ∧ Inv n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M hP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
          wireEval h (.cons s (.cons (Cd.qenc t) .nil)))))
    (oa : OracleComp (unifSpec + G) α) (hq : AllGameQueries Q_in oa) :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : σ.denote), n ≤ N → Inv n snap s →
      Coup (fun (p : α × RAMSnapshot r) (q : α × σ.denote) => p.1 = q.1 ∧ ∃ m ≤ N, Inv m p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := wireSpec J) w M hP tStep game cA oa n snap))
        (simulateQ gd (wireRunFuel h cA.defaultVal oa n s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s hn hInv
    rw [runRAMHandleLoop_pure', wireRunFuel_pure]
    simp only [simulateQ_pure]
    exact Coup.pure ⟨rfl, n, hn, hInv⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hq
    intro n snap s hn hInv
    rcases q with u | t
    · rw [runRAMHandleLoop_inl', wireRunFuel_inl]
      simp only [simulateQ_bind]
      exact (Coup.refl _).bind fun a b hab => by subst hab; exact ih a (hq a) n snap s hn hInv
    · cases n with
      | zero =>
        rw [runRAMHandleLoop_inr_zero, wireRunFuel_inr_zero]
        simp only [simulateQ_pure]
        exact Coup.pure ⟨rfl, 0, hn, hInv⟩
      | succ n =>
        rw [runRAMHandleLoop_inr_succ, wireRunFuel_inr_succ]
        simp only [simulateQ_bind]
        refine (hstep n t snap s hq.1 (by omega) hInv).bind fun p q hpq => ?_
        rw [hpq.1]
        exact ih q.1 (hq.2 q.1) n p.2 q.2 (by omega) hpq.2

/-- **Stage-1 loop coupling at a per-query fuel function `tPre : G.Domain → Nat`** under
`AllGameQueries Q_in oa`, preserving `Q_in t` and `∀ ans, AllGameQueries Q_in (k ans)` into
`Stage1RelQ` on pause. -/
theorem runRAMStage1Loop_coupNQF {r : Nat} (w : Nat) (M : RAMMacros) (game : GameWireCodec G)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (Q_in : G.Domain → Prop)
    (hPre cdP : RAMProgram r) (tPre : G.Domain → Nat) (tCD : Nat) (cCh : WireCodec ch.denote)
    (cA : WireCodec aOut.denote)
    (Inv1 : Nat → RAMSnapshot r → R.σ.denote → Prop) (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop) (N : Nat)
    (hpre : ∀ n t snap s, Q_in t → n < N → Inv1 (n + 1) snap s →
      Coup (PreRel R t game cCh (Inv1 n) InvP)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M hPre (tPre t) snap (game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))))
    (hcd : ∀ n snap s b, n ≤ N → Inv1 n snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (c : ch.denote) =>
          cCh.decodeOut p.1 = c ∧ Inv2 p.2 s)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M cdP tCD snap (cA.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))))
    (oa : OracleComp (unifSpec + G) aOut.denote) (hq : AllGameQueries Q_in oa) :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : R.σ.denote), n ≤ N → Inv1 n snap s →
      Coup (Stage1RelQ R Q_in Inv2 InvP)
        (simulateQ gd (runRAMStage1Loop (W_chal₁ := wireSpec J) w M hPre tPre cdP tCD game cCh cA
          oa n snap))
        (simulateQ gd (wireRun1 R cA.defaultVal oa n s) >>= fun m =>
          simulateQ gd (wireChDone R m)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s hn hInv
    rw [runRAMStage1Loop_pure, wireRun1_pure]
    simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
    exact (hcd n snap s b hn hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hq
    intro n snap s hn hInv
    rcases q with u | t
    · rw [runRAMStage1Loop_inl, wireRun1_inl]
      simp only [simulateQ_bind, bind_assoc]
      exact (Coup.refl _).bind fun a b hab => by subst hab; exact ih a (hq a) n snap s hn hInv
    · cases n with
      | zero =>
        rw [runRAMStage1Loop_inr_zero, wireRun1_inr_zero]
        simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
        exact (hcd 0 snap s _ hn hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
      | succ n =>
        rw [runRAMStage1Loop_inr_succ, wireRun1_inr_succ]
        simp only [simulateQ_bind, bind_assoc]
        refine (hpre n t snap s hq.1 (by omega) hInv).bind fun p o hpo => ?_
        rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨resp, hp, hdec, hI⟩ := hpo
          rw [hp]
          dsimp only
          rw [hdec]
          exact ih _ (hq.2 _) n p.2 s' (by omega) hI
        · obtain ⟨chBits, hp, hc, hI⟩ := hpo
          rw [hp]
          dsimp only
          simp only [simulateQ_pure, pure_bind, wireChDone]
          exact Coup.pure ⟨hc, rfl, HEq.rfl, hI, hq.1, hq.2⟩

/-- **Stage-1 wire-kernel coupling for `withKindFuels2 (mkTwoStage …) ksPre ksPost`** from
`PhaseOK` (`init`), per-query `PhaseOKG` at `fP t ≤ stepFuel …` (`handlePre`), and `PhaseOKG`
(`chDone`). -/
theorem eval1Kernel_coup_phases_kind {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat) (ksPre ksPost : List Nat)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (fP : G.Domain → Nat)
    (hfP : ∀ t : G.Domain, Q_in t → fP t ≤ stepFuel w tPre ksPre ws.game t)
    (hRinit : ∀ v ∈ gsupp J A (wireEval R.init (.cons x .nil)), Reach1 q₁ v.2)
    (hRpre : ∀ n s, n < q₁ → Reach1 (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach1 n u.2) (fun u => ReachP u.2.1 u.2.2) v)
    (hRcd : ∀ n s, n ≤ q₁ → Reach1 n s → Reach2 q₂ s)
    (hinit : PhaseOK w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 q₁ p.2 q.2))
    (hpre : ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
      PhaseOKG w M enc A handlePreP (fP t) snap (ws.game.encQ t)
        R.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
        (PreRel R t ws.game ws.cCh (Inv1 n) InvP))
    (hcd : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
      PhaseOKG w M enc A chDoneP tCD snap (ws.cAOut.encode b)
        R.chDone (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ Inv2 q₂ p.2 s))
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (hA : AnswersInOpt gd A)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a)) :
    Coup (Stage1RelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
        (fun snap pv s => InvP snap pv s ∧ ReachP pv s))
      (simulateQ gd
        ((withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
          tInit tPre tCD tRes tPost tFin) ksPre ksPost).eval1Kernel w M ws Adv x q₁))
      (simulateQ gd (wireEval1 R Adv x q₁ ws.cAOut.defaultVal)) := by
  have hcInit : Coup
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ (Inv1 q₁ p.2 q.2 ∧ Reach1 q₁ q.2))
      (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M initP tInit
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)))
      (simulateQ gd (wireEval R.init (.cons x .nil))) := by
    have hC0 := phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit (implA J A) (answersIn_implA A)
    have hC1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
      (fun q : aIn.denote × R.σ.denote => Reach1 q₁ q.2) (fun v hv => hRinit v hv) hC0
    have hm : (fun v : aIn.denote × R.σ.denote => v) = id := rfl
    rw [hm, id_map] at hC1
    exact coup_opt_of_implA A gd hA (hC1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hcPre : ∀ n t snap s, Q_in t → n < q₁ → (Inv1 (n + 1) snap s ∧ Reach1 (n + 1) s) →
      Coup (PreRel R t ws.game ws.cCh (fun sn s' => Inv1 n sn s' ∧ Reach1 n s')
          (fun sn pv s' => InvP sn pv s' ∧ ReachP pv s'))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M handlePreP
          (stepFuel w tPre ksPre ws.game t) snap (ws.game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))) := by
    intro n t snap s ht hn hs
    have hPM := phaseOKG_mono w M enc A handlePreP (hfP t ht) snap (ws.game.encQ t) R.handlePre
      (.cons s (.cons (Cd.qenc t) .nil)) id _ (hpre n t snap s ht hn hs.1 hs.2)
    have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPM (implA J A) (answersIn_implA A)
    have hC1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
      (Sum.elim (fun u : Cd.R.denote × R.σ.denote => Reach1 n u.2)
        (fun u : ch.denote × R.π.denote × R.σ.denote => ReachP u.2.1 u.2.2))
      (fun v hv => hRpre n s hn hs.2 t ht v hv) hC0
    have hm : (fun v : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote) => v) =
      id := rfl
    rw [hm, id_map] at hC1
    refine coup_opt_of_implA A gd hA (hC1.mono fun p o ho => ?_)
    rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
    · obtain ⟨⟨resp, hp, hdec, hI⟩, hr⟩ := ho; exact ⟨resp, hp, hdec, hI, hr⟩
    · obtain ⟨⟨chBits, hp, hc, hI⟩, hr⟩ := ho; exact ⟨chBits, hp, hc, hI, hr⟩
  have hcCD : ∀ n snap s b, n ≤ q₁ → (Inv1 n snap s ∧ Reach1 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ (Inv2 q₂ p.2 s ∧ Reach2 q₂ s))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M chDoneP tCD snap (ws.cAOut.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))) := by
    intro n snap s b hn hs
    have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hcd n snap s b hn hs.1 hs.2)
      (implA J A) (answersIn_implA A)
    rw [id_map] at hC0
    exact coup_opt_of_implA A gd hA (hC0.mono fun _ _ hq => ⟨hq.1, hq.2, hRcd n s hn hs.2⟩)
  simp only [TwoStageRAMTransducer.eval1Kernel, wireEval1, withKindFuels2, mkTwoStage,
    simulateQ_bind]
  refine hcInit.bind fun p q hpq => ?_
  rw [hpq.1]
  exact runRAMStage1Loop_coupNQF w M ws.game gd R Q_in _ _ _ _ ws.cCh ws.cAOut
    (fun n snap s => Inv1 n snap s ∧ Reach1 n s)
    (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
    (fun snap pv s => InvP snap pv s ∧ ReachP pv s) q₁ hcPre hcCD (Adv q.1) (hAdv q.1) q₁ p.2 q.2
    le_rfl hpq.2

/-- **Stage-2 wire-kernel coupling for `withKindFuels2 (mkTwoStage …) ksPre ksPost`** from
`PhaseOKG` (`resume`), per-query `PhaseOKG` at `fO t ≤ stepFuel …` (`handlePost`), and `PhaseOKG`
(`finish`). -/
theorem eval2Kernel_coup_phases_kind {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat) (ksPre ksPost : List Nat)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₂ : Nat)
    (fO : G.Domain → Nat)
    (hfO : ∀ t : G.Domain, Q_in t → fO t ≤ stepFuel w tPost ksPost ws.game t)
    (hRres : ∀ pv s, ReachP pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 q₂ v.2)
    (hRpost : ∀ n s, n < q₂ → Reach2 (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 n v.2)
    (hres : ∀ snap pv s t y, Q_in t → YOK y → InvP snap pv s → ReachP pv s →
      PhaseOKG w M enc A resumeP tRes snap (ws.cIn₂.encode y)
        R.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2))
    (hpost : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
      PhaseOKG w M enc A handlePostP (fO t) snap (ws.game.encQ t)
        R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2))
    (hfin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec J) (OptionT (OracleComp D)))
    (hA : AnswersInOpt gd A)
    (mid : RAMTransducerMid G aOut.denote numRegs)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : MidRelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
      (fun snap pv s => InvP snap pv s ∧ ReachP pv s) mid m)
    (y : rIn2.denote) (hy : YOK y) :
    Coup (· = ·)
      (simulateQ gd
        ((withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
          tInit tPre tCD tRes tPost tFin) ksPre ksPost).eval2Kernel w M ws mid y q₂))
      (simulateQ gd (wireEval2 R m y q₂ ws.cAOut.defaultVal)) := by
  have hcPost : ∀ n t snap s, Q_in t → n < q₂ → (Inv2 (n + 1) snap s ∧ Reach2 (n + 1) s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ (Inv2 n p.2 q.2 ∧ Reach2 n q.2))
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M handlePostP
          (stepFuel w tPost ksPost ws.game t) snap (ws.game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
          wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil)))) := by
    intro n t snap s ht hn hs
    have hPM := phaseOKG_mono w M enc A handlePostP (hfO t ht) snap (ws.game.encQ t) R.handlePost
      (.cons s (.cons (Cd.qenc t) .nil)) _ _ (hpost n t snap s ht hn hs.1 hs.2)
    have hC := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPM (implA J A) (answersIn_implA A)
    have hC' := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
      (fun q : G.Range t × R.σ.denote => Reach2 n q.2)
      (fun v hv => hRpost n s hn hs.2 t ht v hv) hC
    exact coup_opt_of_implA A gd hA (hC'.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hcFin : ∀ n snap s b, n ≤ q₂ → (Inv2 n snap s ∧ Reach2 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
        (simulateQ gd (evalRAMPhase (spec := wireSpec J) w M finishP tFin snap
          (ws.cAOut.encode b ++ ws.cIn₂.encode y)))
        (simulateQ gd (wireEval R.finish (.cons s (.cons b (.cons y .nil))))) := by
    intro n snap s b hn hs
    have hC := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hfin n snap s b y hy hn hs.1 hs.2)
      (implA J A) (answersIn_implA A)
    rw [id_map] at hC
    exact coup_opt_of_implA A gd hA hC
  rcases mid with ⟨b, snap⟩ | ⟨t, snap, k⟩ <;> rcases m with ⟨b', s⟩ | ⟨t', c, pv, s, k'⟩ <;>
    simp only [MidRelQ] at hm
  · obtain ⟨rfl, hI⟩ := hm
    simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, withKindFuels2, mkTwoStage,
      simulateQ_bind, simulateQ_pure, pure_bind]
    have := (hcFin q₂ snap s b le_rfl hI).bind fun p o ho => Coup.pure (R := (· = ·)) ho
    rwa [bind_pure] at this
  · obtain ⟨rfl, hk, hI, ht, hkQ⟩ := hm
    obtain rfl := eq_of_heq hk
    have hCR0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _
      (hres snap pv s t y ht hy hI.1 hI.2) (implA J A) (answersIn_implA A)
    have hCR1 := coup_restrict_map (implA J A) A (answersIn_implA A) _ _ _
      (fun q : G.Range t × R.σ.denote => Reach2 q₂ q.2)
      (fun v hv => hRres pv s hI.2 y hy v hv) hCR0
    have hCR2 : Coup
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2 ∧ Reach2 q₂ q.2) _ _ :=
      hCR1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩
    have hcRes := coup_opt_of_implA A gd hA hCR2
    simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, withKindFuels2, mkTwoStage,
      simulateQ_bind]
    refine hcRes.bind fun p q hpq => ?_
    rw [hpq.1]
    refine (runRAMHandleLoop_coupNQF w M ws.game gd Q_in R.handlePost handlePostP
      (stepFuel w tPost ksPost ws.game) ws.cAOut (fun n snap s => Inv2 n snap s ∧ Reach2 n s) q₂
      hcPost (k q.1) (hkQ q.1) q₂ p.2 q.2 le_rfl hpq.2).bind fun p' q' hpq' => ?_
    rw [hpq'.1]
    simp only [simulateQ_pure]
    obtain ⟨m', hm', hI'⟩ := hpq'.2
    have := (hcFin m' p'.2 q'.2 q'.1 hm' hI').bind fun p'' o h'' => Coup.pure (R := (· = ·)) h''
    rwa [bind_pure] at this

/-- **`implA` Stage-2 kernel equality corollary of `eval2Kernel_coup_phases_kind`.** -/
theorem eval2Kernel_eq_phases_kind {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (initP handlePreP chDoneP resumeP handlePostP finishP : RAMProgram numRegs)
    (tInit tPre tCD tRes tPost tFin : Nat) (ksPre ksPost : List Nat)
    (ws : TwoStageWireSpec G (wireSpec J) (wireSpec J) T' rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₂ : Nat)
    (fO : G.Domain → Nat)
    (hfO : ∀ t : G.Domain, Q_in t → fO t ≤ stepFuel w tPost ksPost ws.game t)
    (hRres : ∀ pv s, ReachP pv s → ∀ y, YOK y →
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 q₂ v.2)
    (hRpost : ∀ n s, n < q₂ → Reach2 (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 n v.2)
    (hres : ∀ snap pv s t y, Q_in t → YOK y → InvP snap pv s → ReachP pv s →
      PhaseOKG w M enc A resumeP tRes snap (ws.cIn₂.encode y)
        R.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2))
    (hpost : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
      PhaseOKG w M enc A handlePostP (fO t) snap (ws.game.encQ t)
        R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2))
    (hfin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b ++ ws.cIn₂.encode y)
        R.finish (.cons s (.cons b (.cons y .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (mid : RAMTransducerMid G aOut.denote numRegs)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : MidRelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
      (fun snap pv s => InvP snap pv s ∧ ReachP pv s) mid m)
    (y : rIn2.denote) (hy : YOK y) :
    simulateQ (implA J A)
        ((withKindFuels2 (mkTwoStage initP handlePreP chDoneP resumeP handlePostP finishP
          tInit tPre tCD tRes tPost tFin) ksPre ksPost).eval2Kernel w M ws mid y q₂) =
      simulateQ (implA J A) (wireEval2 R m y q₂ ws.cAOut.defaultVal) := by
  have hK0 := (eval2Kernel_coup_phases_kind R initP handlePreP chDoneP resumeP handlePostP finishP
    tInit tPre tCD tRes tPost tFin ksPre ksPost ws Inv2 InvP Reach2 ReachP q₂ fO hfO hRres hRpost
    hres hpost hfin (liftImpl (implA J A)) (answersInOpt_liftImpl _ A (answersIn_implA A)) mid m hm
    y hy).eq
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK0
  exact optionT_lift_inj' hK0

end TwoStageKernels

/-! ## 3. Generic 2-stage `capQ`, `MP.run`, `Φ`-trick, and `RAMTwoStageBounded` (`withKindFuels2`) -/

section TwoStageCapQ

variable {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S T'}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {ιS₁ ιS₂ : Type} {S₁ : OracleSpec ιS₁} {S₂ : OracleSpec ιS₂}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]


/-- **Trusted `RAMTwoStageBounded` for `withKindFuels2 (compileRed2B B w E EC R rc) ksPre ksPost`**
(whose description bits and uniform fuels match `compileRed2B B w E EC R rc` definitionally). -/
theorem withKindFuels2_compileJ2_bounded {B w : Nat} {M : RAMMacros} {E : ExtCode O}
    {EC : ExtCodeC O J}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (e₁ : WireIso (wireSpec J) S₁) (e₂ : WireIso (wireSpec J) S₂)
    (ws : TwoStageWireSpec G S₁ S₂ T' rIn.denote ch.denote rIn2.denote aIn.denote aOut.denote
      out.denote)
    (q₁ q₂ : Nat) (Bd : TwoStageRAMBudget)
    (hL₁ : LawfulBitCodec S₁.Domain) (hL₂ : LawfulBitCodec S₂.Domain)
    (hC₁ : CanonBitCodec (Σ q : S₁.Domain, S₁.Range q))
    (hC₂ : CanonBitCodec (Σ q : S₂.Domain, S₂.Range q))
    (hD : (compileRed2B B w E EC R rc).descBits ≤ Bd.desc)
    (hPre : (compileRed2B B w E EC R rc).tPre ≤ Bd.steps₁)
    (hT₁ : (compileRed2B B w E EC R rc).tInit + q₁ * (compileRed2B B w E EC R rc).tPre +
      (compileRed2B B w E EC R rc).tCD ≤ Bd.steps₁)
    (hPost : (compileRed2B B w E EC R rc).tPost ≤ Bd.steps₂)
    (hT₂ : (compileRed2B B w E EC R rc).tRes + q₂ * (compileRed2B B w E EC R rc).tPost +
      (compileRed2B B w E EC R rc).tFin ≤ Bd.steps₂)
    (hCh : RAMStage1ChainHaltsWithin (ws.withBridges (wireBridgeT J) (wireBridgeT J))
      (withKindFuels2 (compileRed2B B w E EC R rc) ksPre ksPost) Bd.w M q₁ q₂ Bd.n_in Bd.space) :
    RAMTwoStageBounded ws (withKindFuels2 (compileRed2B B w E EC R rc) ksPre ksPost) M q₁ q₂ Bd :=
  ramTwoStageBounded_transport e₁ e₂ ws _ _
    (withKindFuels2 (compileRed2B B w E EC R rc) ksPre ksPost) M q₁ q₂ Bd hL₁ hC₁ hL₂ hC₂
    (by simpa [withKindFuels2, TwoStageRAMTransducer.descBits] using hD) hPre hT₁ hPost hT₂ hCh

/-- `RAMTwoStageTotalTime` is unchanged by `withKindFuels2` (`rfl`). -/
@[simp] theorem ramTwoStageTotalTime_withKindFuels2 (P : TwoStageRAMTransducer)
    (ksPre ksPost : List Nat) (q T : Nat) :
    RAMTwoStageTotalTime (withKindFuels2 P ksPre ksPost) q T ↔ RAMTwoStageTotalTime P q T :=
  Iff.rfl

end TwoStageCapQ

end Computational.Proofs.WordRAM.Form1.KindFuelSim2
