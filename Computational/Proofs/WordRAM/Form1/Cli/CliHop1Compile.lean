/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`CliHop1AdapterMPrimLink` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
-- proof-setup: allow-public-import (`CliHop1PhaseResidual`, `CompiledCliHop1ForNative` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
-- proof-setup: allow-public-import (`Hop1WidthCore` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
-- proof-setup: allow-public-import (`cliHop1QueryCodecSpecTotal` in statements)
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
-- proof-setup: allow-public-import (`wideSum` in `cliHop1PhaseResidual_of_ramWidthOK_rc_caps27`)
public import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.Auto.PostTouched
import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Unconditional Stage-B Native Compilation of the Hop-1 CLI Adapter (`CliHop1Compile`, C12 `#24` + `#68`)

**Not trusted.** Untrusted proof-side module (`Computational/Proofs/`).

Closes **Leaf `#68 CLI-HOP1B-1`** (`CompiledCliHop1ForNative S ℓ` and
`CliHop1AdapterMPrimLink (2 ^ 51) S ℓ`) and **Leaf `#24 TCH-4`** (jointly with
`CliHop1Touched` / `CliHop1TouchedAt`) with **zero residual hypotheses** and `std3` axioms only:

1. **§1. Structural `SimpleComp` & `.queries` Transfer (`cliAdapterHop1PureSat_simple_and_queries`)**:
   Proves `SimpleComp` on `(P_sat.init, P_sat.handle, P_sat.finish)` together with
   `P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0`,
   `P_sat.handle.queries (fun _ => 1) (fun _ => 0) ≤ 1`, and
   `P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0`.
2. **§2. Concrete `cliHop1RC`, `PCCaps (2 ^ 193) 16384`, `LayoutOK`, & Kind-Weighted Heap Ceiling**:
   Constructs `cliHop1RC` (`room := 3 + compReq`, `FB := compNatFB nIO`, `HB := compNatHB nIO`) and
   proves `Hm + cliNatTSS ℓ ≤ ramTime c_exec qTot nIO` unconditionally via
   `hop1_split_cost_le_two_stepCostMin`.
3. **§3. `CliHop1PhaseResidual` Instantiation (`cliHop1PhaseResidualInst`)**:
   Discharges all 24 conjuncts of `CliHop1PhaseResidualOK` via `CliHop1TouchedAt`,
   `CliHop1QueryTotal`, `CliHop1Touched`, `CanonQueries`, and `CliHop1PureBounds`.
4. **§4. Zero-Residual Headline Closers**:
   `compiledCliHop1ForNative` (`CompiledCliHop1ForNative S ℓ`) and `cliHop1AdapterMPrimLink`
   (`CliHop1AdapterMPrimLink (2 ^ 51) S ℓ`).
5. **§5. Concrete Real `Nonempty (CliHop1PhaseResidual ...)` Witnesses**:
   Instantiates the real `CliHop1PhaseResidual` package (`cliHop1PhaseWitness` +
   `cliHop1PhaseResidualOK`) at Regime A `w = 64, n = 2 ^ 20, q_total = 2 ^ 24, q_on = 2 ^ 12`
   (`cliHop1PhaseResidual_regimeA_w64_n20_q24`), Regime A `RAMWidthOK 64`
   (`cliHop1PhaseResidual_regimeA_w64_n20_ramWidthOK`), and Regime B `w = 192, n = 2 ^ 130,
   q_total = 2 ^ 30` (`cliHop1PhaseResidual_regimeB_w192_n130`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum
  nativeWire ramQueryIOK ramRunPhase ramTime ramTime0 ramTimeK runnerIOK stepFuel)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (BHDRCtlQuery bhAdapterCostBudget bhAdapterCostBudgetByKind bhCtlUnStart
  bhKindCounts bhQueryKind cliGameSmSpec e2eBhAdapterCodec e2eBhAdapterIface)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA cliAdapterStepCostMin cliGameAnsBudget
  cliWireMin mprimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG ModelPrimArgs adapterWire cliBhGame)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty atomicAdapterOps
  atomicPureOps atomicSig)
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (IfaceHom OpsHom adapterIfaceHom adapterOpsHom
  castComp castCompCtx castExpr mapComp mapCostedReduction)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (cliAdapterChArm cliAdapterDlArm
  cliAdapterIjArm cliAdapterTrArm finish_cost_cliToModelAdapterProg init_cost_cliToModelAdapterProg)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (cliQuery)
open Computational.Proofs.E2E.Dsl.TablesHonest (adapterCrArm)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl RestQ TEmbed guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.Auto.PostTouched (compFitsW_congr_enc compXB_congr_EC
  desSerOKG_congr_pc_prog desSerOKG_mono_rel desSerOK_congr_pc_prog genCanonCF_congr_EC
  touched_where_congr_pc_prog)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (inlR_simple_queries liftC_simple_queries
  reSampC_simple_queries)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (castCompCtx_eq_self
  compOps_mono compUnInl_simple_queries mapComp_simple_queries)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalGenOKCF compFinishPC_desSerOKG_at
  compFinishPC_touched_where_at compInitPC_desSerOK_at compInitPC_touched_where_at
  desSerOKG_totalGenOKCF_halts_wireIso simpleComp_totalGenOKCF)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteCompileComp_canonOn_on
  concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonCF WireQDom asmCompileComp_canonAtOn_on
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampL SampR asmExtCodeC
  compReq_concreteExtCodeC_le_nodes concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  ramRunHaltsAt_mono_post)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (CliHop1AdapterMPrimLink)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidual CliHop1PhaseResidualOK
  CliHop1PhaseResidualOKOf CliHop1PhaseWitness Hop1StepRelCanon adapterCompileIfaceR
  adapterSampCodeR adapterWireIsoR cliAdapterHop1PureSat cliAdapterHop1PureSat_exact_metrics
  cliAdapterHop1PureSat_queriesIn_active cliAdapterHop1PureSat_static_bounds
  cliHop1Transducer e2eBhAdapterCodecSat e2eBhAdapterIfaceR hop1ActiveTag
  hop1EMF hop1EMF_extBounds_193 hop1EMF_extOKOn hop1KFuel0 hop1KFuel1 hop1OnlyBhQBufOK hop1PureOpOK
  hop1_split_cost_le_two_stepCostMin pureAdapterRedOf redOps_isInl_cliAdapterHop1Atomic
  withAdapterCodecSat)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (Hop1AnsPredSpec Hop1QueryXQSpec
  Hop1Reach Hop1WidthCore cliNatTSS hop1DomPred hop1KindMatchDomPred hop1Reach_init hop1Reach_step
  hop1WidthCore_of_ramWidthOK hop1_compFitsW_finish hop1_compFitsW_handle hop1_compFitsW_init
  hop1_compXB_finish hop1_compXB_handle hop1_compXB_init hop1_exactX_finish_le hop1_exactX_init_le
  hop1_resp_bits_le hop1_resp_bits_le_ansBound hop1_resp_bits_le_cliBudget hop1_step_budget_kind0
  hop1_step_budget_kind1
  hop1_wireQDom_finish hop1_wireQDom_handle hop1_wireQDom_handle_kindMatch hop1_wireQDom_init)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (SimpleComp
  cliHop1AnsPred_bounds cliHop1QueryCodeTotal_canonOn_inst cliHop1QueryCodeTotal_okOnHT_inst
  cliHop1QueryCodeTotal_totalOn_inst cliHop1QueryCodeTotal_xq_bounds cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliHandlePC cliHandlePC_touched_where_at
  cliHandle_dsStep_strong_at cliRespPairSer cliRespPairSer_tS_le compileComp_hop1_okAt_onOHT
  compileComp_hop1_okOnHT compilePhase_compOKGHT_of_genOKCFHT compilePhase_compOKGHT_of_genOKCHT
  hop1WireShortAns shortAnsNonemptyAt_hop1_uncond touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliAdapterHop1Atomic
  cliAdapterHop1Handle cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesLen bhQueryTD
  bhQueryTD_mono bhRespPairSer_len_le boolLayA boolLayA_layEnc boolLayA_layMaxK boolLayA_layOK
  boolLayA_noList boolLayA_phaseDesLen boolSerA boolSerA_bits boolSerA_time compFinishPC
  compHandlePC compHandlePC_size_wide compInitPC pcCaps_of_bhPhase_wide sp_boolSerA sp_unitSerA
  unitLayA unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compLen_concreteExtCodeC_le_nodes_size_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK compNat_layoutOK_of_req_le two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natFinishPC_size_wide natInitPC_size_wide
  pcCaps_of_init_wide pcCaps_of_step_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt NatWidthAt hp2Kind
  hp2Kind_mono hp2Kind_step_nonzero hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)

/-! ## §1. Structural `SimpleComp` & `.queries` Transfer to `cliAdapterHop1PureSat` -/

section SimpleAndQueries

private theorem pureAdapterRedOf_simple_queries (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ)
      (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hSimp : SimpleComp R_orig.init ∧ SimpleComp R_orig.handle ∧ SimpleComp R_orig.finish)
    (hOp : RedOps IsInlOp R_orig) :
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    SimpleComp P_sat.init ∧ SimpleComp P_sat.handle ∧ SimpleComp P_sat.finish ∧
    P_sat.init.queries (fun _ => 1) (fun _ => 0) =
      R_orig.init.queries (fun _ => 1) (fun _ => 0) ∧
    P_sat.handle.queries (fun _ => 1) (fun _ => 0) =
      R_orig.handle.queries (fun _ => 1) (fun _ => 0) ∧
    P_sat.finish.queries (fun _ => 1) (fun _ => 0) =
      R_orig.finish.queries (fun _ => 1) (fun _ => 0) := by
  intro P_sat
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ)
  let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  have hTbl : ∀ o, IsInlOp o → Tbl o = none := by
    rintro (_ | _) h <;> [rfl; exact nomatch h]
  let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  have hReI : CompOps (fun o => Tbl o = none) R₀.init :=
    compOps_mono hTbl _ ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ R_orig.init).2 hOp.1)
  have hReH : CompOps (fun o => Tbl o = none) R₀.handle :=
    compOps_mono hTbl _ ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ R_orig.handle).2 hOp.2.1)
  have hReF : CompOps (fun o => Tbl o = none) R₀.finish :=
    compOps_mono hTbl _ ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC _ _ R_orig.finish).2 hOp.2.2)
  obtain ⟨sRI, qRI⟩ := reSampC_simple_queries R_orig.init hSimp.1
  obtain ⟨sRH, qRH⟩ := reSampC_simple_queries R_orig.handle hSimp.2.1
  obtain ⟨sRF, qRF⟩ := reSampC_simple_queries R_orig.finish hSimp.2.2
  obtain ⟨sLI, qLI⟩ := liftC_simple_queries (I := I_r) Emb Tbl (noStbl I_r) R₀.init sRI hReI
  obtain ⟨sLH, qLH⟩ := liftC_simple_queries (I := I_r) Emb Tbl (noStbl I_r) R₀.handle sRH hReH
  obtain ⟨sLF, qLF⟩ := liftC_simple_queries (I := I_r) Emb Tbl (noStbl I_r) R₀.finish sRF hReF
  obtain ⟨sII, qII⟩ := inlR_simple_queries (withOpQ I_r Emb Tbl (noStbl I_r))
    (adapterRest ℓ X25519Pt (BhG S ℓ)) _ sLI
  obtain ⟨sIH, qIH⟩ := inlR_simple_queries (withOpQ I_r Emb Tbl (noStbl I_r))
    (adapterRest ℓ X25519Pt (BhG S ℓ)) _ sLH
  obtain ⟨sIF, qIF⟩ := inlR_simple_queries (withOpQ I_r Emb Tbl (noStbl I_r))
    (adapterRest ℓ X25519Pt (BhG S ℓ)) _ sLF
  obtain ⟨sUI, qUI⟩ := compUnInl_simple_queries _ _ sII
  obtain ⟨sUH, qUH⟩ := compUnInl_simple_queries _ _ sIH
  obtain ⟨sUF, qUF⟩ := compUnInl_simple_queries _ _ sIF
  exact ⟨sUI, sUH, sUF,
    qUI.trans (qII.trans (qLI.trans qRI)),
    qUH.trans (qIH.trans (qLH.trans qRH)),
    qUF.trans (qIF.trans (qLF.trans qRF))⟩

theorem cliAdapterHop1PureSat_simple_and_queries (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    SimpleComp P_sat.init ∧
    SimpleComp P_sat.handle ∧
    SimpleComp P_sat.finish ∧
    P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1 ∧
    P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro P_sat
  let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
  have hProgSimp : SimpleComp R_prog.init ∧ SimpleComp R_prog.handle ∧ SimpleComp R_prog.finish := by
    refine ⟨trivial, ?_, trivial⟩
    simp only [R_prog, cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
      cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm, cliAdapterIjArm,
      adapterCrArm, cliQuery, SimpleComp, Computational.Proofs.WordRAM.Compile.Auto.StaticCaps.SimpleComp,
      and_self]
  have hProgQI : R_prog.init.queries (fun _ => 1) (fun _ => 0) = 0 := rfl
  have hProgQF : R_prog.finish.queries (fun _ => 1) (fun _ => 0) = 0 := rfl
  have hProgQH : R_prog.handle.queries (fun _ => 1) (fun _ => 0) = 1 := by
    dsimp only [R_prog, cliAdapterHop1Prog, cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1,
      cliAdapterSmDispatch, cliAdapterTrArm, cliAdapterChArm, cliAdapterDlArm, cliAdapterIjArm,
      adapterCrArm, cliQuery, Comp.queries]
    decide
  have hAtI : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).init =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) R_prog.init := rfl
  have hAtH : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) R_prog.handle := by
    dsimp only [cliAdapterHop1Atomic, mapCostedReduction]
    exact castCompCtx_eq_self _ _ _
  have hAtF : (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT).finish =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt) R_prog.finish := rfl
  obtain ⟨smI, qmI⟩ := mapComp_simple_queries (adapterOpsHom ℓ x25519DecT x25519EncT)
    (adapterIfaceHom S ℓ X25519Pt) R_prog.init hProgSimp.1
  obtain ⟨smH, qmH⟩ := mapComp_simple_queries (adapterOpsHom ℓ x25519DecT x25519EncT)
    (adapterIfaceHom S ℓ X25519Pt) R_prog.handle hProgSimp.2.1
  obtain ⟨smF, qmF⟩ := mapComp_simple_queries (adapterOpsHom ℓ x25519DecT x25519EncT)
    (adapterIfaceHom S ℓ X25519Pt) R_prog.finish hProgSimp.2.2
  obtain ⟨sI, sH, sF, qI, qH, qF⟩ := pureAdapterRedOf_simple_queries S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1Atomic S ℓ b qStart x25519DecT x25519EncT)
    ⟨by rw [hAtI]; exact smI, by rw [hAtH]; exact smH, by rw [hAtF]; exact smF⟩
    (redOps_isInl_cliAdapterHop1Atomic S ℓ b qStart)
  exact ⟨sI, sH, sF,
    qI.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hAtI).trans (qmI.trans hProgQI)),
    qH.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hAtH).trans (qmH.trans hProgQH)),
    qF.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hAtF).trans (qmF.trans hProgQF))⟩

end SimpleAndQueries

/-! ## §2. Concrete `cliHop1RC`, `PCCaps (2 ^ 193) 16384`, `LayoutOK`, & Heap Ceiling Bounds -/

section ConcreteRCAndHeap

/-- Abstract Hop-1 `RedCode` framing parameterized over an abstract `P_sat` (`room := 3 + compReq`
so `dst + compReq ≤ room` holds identically at `dst = 3`). -/
noncomputable def cliHop1RC_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) : RedCode where
  init :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    compInitPC ℓ w X25519Pt hw0 (compNatFB nIO) (compNatHB nIO) (3 + compReq E EC P_sat.init) 50000
      (compLen E EC P_sat.init) (w + 25) 10 3
  step :=
    let hw0 := hwPos hwWin
    let hw4 := hwFour hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    let xS := hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO
    cliHandlePC S ℓ w X25519Pt hw4 (compNatFB nIO) (3 + compReq E EC P_sat.handle) xS
      (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3
  fin :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    compFinishPC ℓ w X25519Pt hw0 (compNatFB nIO) (3 + compReq E EC P_sat.finish) 5000
      (compLen E EC P_sat.finish) (w + 50) 23 3

/-- Concrete Hop-1 `RedCode` framing on `cliAdapterHop1PureSat`. -/
noncomputable def cliHop1RC (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) : RedCode :=
  cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))

/-- Because `BinStT = .base .binSt` and `GhostStT = .base .ghostSt` share the base-independent
`nserBase` instruction template, `cliHandlePC` and `compHandlePC` are definitionally equal. -/
private theorem cliHandlePC_eq_compHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD tS dst : ℕ) :
    cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst =
      compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst :=
  rfl

private theorem pccaps_mono_cP {N₀ c₁ c₂ : ℕ} {pc : PhaseCode} (h : PCCaps N₀ c₁ pc)
    (hc : c₁ ≤ c₂) : PCCaps N₀ c₂ pc :=
  ⟨h.1.trans hc, h.2⟩

private theorem boolSerA_len_eq (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl

private theorem unitSerA_len_eq (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []).len = 0 := rfl

private theorem compInitPC_pccaps_16384 {ℓ w FB HB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 100000 + 50000) :
    PCCaps (2 ^ 193) 16384 (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natInitPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB HB room xMax lB tD tS (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, unitSerA_len_eq]; omega)
  rw [unitLayA_phaseDesLen, unitSerA_len_eq] at hsz
  have hlen := hsz.1
  exact pcCaps_of_init_wide hHB hFB (by dsimp only [compInitPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compFinishPC_pccaps_16384 {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 100000 + 50000) :
    PCCaps (2 ^ 193) 16384 (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natFinishPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, boolSerA_len_eq]; omega)
  rw [boolLayA_phaseDesLen, boolSerA_len_eq] at hsz
  have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compFinishPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem cliHandlePC_pccaps_16384 (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 100000 + 50000) :
    PCCaps (2 ^ 193) 16384 (cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) := by
  rw [cliHandlePC_eq_compHandlePC]
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compHandlePC_size_wide S ℓ w (2 ^ 193) Pt hw4 h512 hwN FB room xMax lB tD tS hdst
    (by rw [hbhLen]; omega)
  exact pccaps_mono_cP (pcCaps_of_bhPhase_wide h15 hFB h8ℓ hsz.1 hsz.2.1 hsz.2.2.1) (by decide)

private theorem len_req_bounds_arith {lI lS lF rI rS rF nI nS nF sI sS sF sz : ℕ}
    (hn : nI + nS + nF ≤ 100000) (hsz : sz ≤ 50000) (heq : sI + sS + sF = sz)
    (hlI : lI ≤ 16384 * nI + sI) (hlS : lS ≤ 16384 * nS + sS) (hlF : lF ≤ 16384 * nF + sF)
    (hrI : rI ≤ 7 * nI) (hrS : rS ≤ 7 * nS) (hrF : rF ≤ 7 * nF) :
    lI ≤ 16384 * 100000 + 50000 ∧
    lS ≤ 16384 * 100000 + 50000 ∧
    lF ≤ 16384 * 100000 + 50000 ∧
    3 + rI ≤ 2 ^ 193 ∧ 3 + rI ≤ 7 * 108000000 ∧
    3 + rS ≤ 2 ^ 193 ∧ 3 + rS ≤ 7 * 108000000 ∧
    3 + rF ≤ 2 ^ 193 ∧ 3 + rF ≤ 7 * 108000000 := by
  have : 3 + 7 * 100000 ≤ (2 : ℕ) ^ 193 := by norm_num
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem cliHop1RC_of_pccaps_and_layout (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hSz : P_sat.size ≤ 50000)
    (hU : RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    let rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    PCCaps (2 ^ 193) 16384 rc.init ∧
    PCCaps (2 ^ 193) 16384 rc.step ∧
    PCCaps (2 ^ 193) 16384 rc.fin ∧
    (rc.init.dst + compReq E EC P_sat.init ≤ rc.init.room ∧
      rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 193) ∧
    (rc.step.dst + compReq E EC P_sat.handle ≤ rc.step.room ∧
      rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 193) ∧
    (rc.fin.dst + compReq E EC P_sat.finish ≤ rc.fin.room ∧
      rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 193) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.init.room ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.step.room ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 rc.fin.room := by
  intro hw0 qcSpec E EC nIO rc
  have hw64 : 64 ≤ w := hwWin.1
  have hw192 : w ≤ 192 := hwWin.2
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := by
    have : 9 * 10 ^ 6 + 2 ≤ (2 : ℕ) ^ 193 := by norm_num
    omega
  have h8ell : 8 * ℓ ≤ 2 ^ 193 := by omega
  have hnIO_lt : nIO < 2 ^ 192 :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (by omega))
  have hFB193 : compNatFB nIO ≤ 2 ^ 193 := by
    dsimp only [compNatFB]
    have : (8 : ℕ) < 2 ^ 192 := by norm_num
    have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  have hHB193 : compNatHB nIO ≤ 2 ^ 193 := by
    dsimp only [compNatHB]
    have : (756000016 : ℕ) < 2 ^ 192 := by norm_num
    have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  obtain ⟨hER, hEL, _⟩ := hop1EMF_extBounds_193 ℓ w hw64 hw192 h9ell
  have hscL : SampL 16384 (adapterSampCodeR S ℓ w hw0) :=
    atomicSampCodeR_L (by omega) (by norm_num) rfl
  have hscR : SampR 7 (adapterSampCodeR S ℓ w hw0) := atomicSampCodeR_R hw0 (by decide) rfl
  have lI := compLen_concreteExtCodeC_le_nodes_size_on E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (by norm_num : 104 ≤ 16384) hEL hscL qcSpec.qc_l P_sat.init hU.init
  have lS := compLen_concreteExtCodeC_le_nodes_size_on E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (by norm_num : 104 ≤ 16384) hEL hscL qcSpec.qc_l P_sat.handle hU.handle
  have lF := compLen_concreteExtCodeC_le_nodes_size_on E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (by norm_num : 104 ≤ 16384) hEL hscL qcSpec.qc_l P_sat.finish hU.finish
  have rI := compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (le_refl 7) hER hscR qcSpec.qc_r P_sat.init
  have rS := compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (le_refl 7) hER hscR qcSpec.qc_r P_sat.handle
  have rF := compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    (le_refl 7) hER hscR qcSpec.qc_r P_sat.finish
  obtain ⟨hlBI, hlBS, hlBF, hrI193, hrILay, hrS193, hrSLay, hrF193, hrFLay⟩ :=
    len_req_bounds_arith hNodes hSz rfl lI lS lF rI rS rF
  have hdst3 : (3 : ℕ) ≤ 2 ^ 193 := by norm_num
  exact ⟨compInitPC_pccaps_16384 X25519Pt hw0 hw192 hFB193 hHB193 hdst3 hlBI,
    cliHandlePC_pccaps_16384 S X25519Pt (hwFour hwWin) hw192 hFB193 h8ell hdst3 hlBS,
    compFinishPC_pccaps_16384 X25519Pt hw0 hw192 hFB193 hdst3 hlBF,
    ⟨le_rfl, hrI193⟩, ⟨le_rfl, hrS193⟩, ⟨le_rfl, hrF193⟩,
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) hrILay,
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) hrSLay,
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) hrFLay⟩

private theorem cliNatTSS_lt_6e9 {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) : cliNatTSS ℓ < 6000000000 :=
  calc 64 * (18 * ℓ + 2 ^ 26 + 2 ^ 23) + 50000
      ≤ 64 * (18 * 10 ^ 6 + 2 ^ 26 + 2 ^ 23) + 50000 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.mul_le_mul_left 18 (le_of_lt hℓ)) _) _)) _
    _ < 6000000000 := by norm_num

private theorem bhKindCounts_zero_le (b : QueryBudget) (qStart qDR : ℕ) :
    bhKindCounts b qStart qDR 0 ≤ b.q_total + qStart + qDR := by
  dsimp [bhKindCounts]; omega

private theorem bhKindCounts_one_le (b : QueryBudget) (qStart qDR : ℕ) :
    bhKindCounts b qStart qDR 1 ≤ b.q_total + qStart + qDR := by
  dsimp [bhKindCounts]; omega

private theorem hm_ramTime_arith {w ci cf ci0 cf0 hc c0 c1 qTot c_exec nIO tss : ℕ}
    (hw : w ≤ 192) (hci : ci ≤ 24) (hcf : cf ≤ 4) (htss : tss < 6000000000)
    (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) (hc0 : c0 ≤ qTot) (hc1 : c1 ≤ qTot)
    (hSplit : (ci0 + cf0) + c0 * hc + c1 * 200 ≤ 2 * c_exec) :
    ((nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
      c0 * (16384 * hc + 600 * (nIO + 1)) +
      c1 * (16384 * 200 + 380 * (nIO + 1)) +
      ((w + 50) + (35 * cf + 5000))) + tss ≤
      65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [h28] at hnIO
  have hBase : (nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
      ((w + 50) + (35 * cf + 5000)) + tss ≤ 1024 * (nIO + 1) := by omega
  have hCost : 16384 * (c0 * hc + c1 * 200) ≤ 65536 * c_exec := by omega
  have hIO : (c0 * 600 + c1 * 380) * (nIO + 1) ≤ 1024 * (qTot * (nIO + 1)) := by
    have hq : c0 * 600 + c1 * 380 ≤ 1024 * qTot := by omega
    calc (c0 * 600 + c1 * 380) * (nIO + 1)
        ≤ (1024 * qTot) * (nIO + 1) := Nat.mul_le_mul_right (nIO + 1) hq
      _ = 1024 * (qTot * (nIO + 1)) := by ring
  have hLHS : ((nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
      c0 * (16384 * hc + 600 * (nIO + 1)) +
      c1 * (16384 * 200 + 380 * (nIO + 1)) +
      ((w + 50) + (35 * cf + 5000))) + tss =
      16384 * (c0 * hc + c1 * 200) +
      ((nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
        ((w + 50) + (35 * cf + 5000)) + tss) +
      (c0 * 600 + c1 * 380) * (nIO + 1) := by ring
  have hRHS : 65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 =
      65536 * c_exec + 1024 * (nIO + 1) + 1024 * (qTot * (nIO + 1)) + 1024 := by ring
  rw [hLHS, hRHS]
  omega

/-- Unconditional kind-weighted heap ceiling bound for an abstract `P_sat`:
`Hm + cliNatTSS ℓ ≤ ramTime c_exec qTot nIO` for all `w ≤ 192` and `ℓ < 10 ^ 6`. -/
private theorem cliHop1Hm_of_add_tSS_le_ramTime (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (cIEq : P_sat.init.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init.cost)
    (cFEq : P_sat.finish.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish.cost) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let HB := compNatHB nIO
    let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
    let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
    let Δ₁ := hop1KFuel1 nIO
    let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
    let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
    Hm + cliNatTSS ℓ ≤ ramTime c_exec qTot nIO := by
  intro nIO qTot counts c_exec HB Δ_init Δ₀ Δ₁ Δ_fin Hm
  have hcI24 : P_sat.init.cost ≤ 24 :=
    cIEq.trans_le (init_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)
  have hcF4 : P_sat.finish.cost ≤ 4 :=
    cFEq.trans_le (finish_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)
  dsimp only [Hm, hp2Kind, HB, compNatHB, Δ_init, Δ₀, hop1KFuel0, Δ₁, hop1KFuel1, Δ_fin,
    ramTime, ramTimeK, ramQueryIOK, ramTime0]
  exact hm_ramTime_arith hwWin.2 hcI24 hcF4 (cliNatTSS_lt_6e9 hℓ)
    (two_pow_28_le_sessionIOBound ℓ qep n) (bhKindCounts_zero_le b qStart qDR)
    (bhKindCounts_one_le b qStart qDR) (hop1_split_cost_le_two_stepCostMin S ℓ b qStart qDR)

private theorem compInitPC_tPre_tSuf_le {ℓ w FB HB room xMax lB : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192) :
    (compInitPC ℓ w Pt hw FB HB room xMax lB (w + 25) 10 3).tPre ≤ 300 ∧
    (compInitPC ℓ w Pt hw FB HB room xMax lB (w + 25) 10 3).tSuf ≤ 50 := by
  dsimp only [compInitPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC]
  exact ⟨by omega, by omega⟩

private theorem compFinishPC_tPre_tSuf_le {ℓ w FB room xMax lB : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192) :
    (compFinishPC ℓ w Pt hw FB room xMax lB (w + 50) 23 3).tPre ≤ 300 ∧
    (compFinishPC ℓ w Pt hw FB room xMax lB (w + 50) 23 3).tSuf ≤ 60 := by
  dsimp only [compFinishPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC]
  exact ⟨by omega, by omega⟩

private theorem tInit_tFin_arith {tPreI ci tSufI tPreF cf tSufF qTot nIO : ℕ}
    (htPI : tPreI ≤ 300) (htSI : tSufI ≤ 50) (htPF : tPreF ≤ 300) (htSF : tSufF ≤ 60)
    (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) :
    (tPreI + (35 * ci + 50000) + tSufI + 1) + (tPreF + (35 * cf + 5000) + tSufF + 1) ≤
      16384 * (ci + cf) + ((qTot + 1) * (nIO + 1) + 1024) := by
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [h28] at hnIO
  have hqn : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left (nIO + 1) (Nat.succ_pos qTot)
  omega

private theorem cliHop1_of_tInit_add_tFin_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (cIEq : P_sat.init.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init.cost)
    (cFEq : P_sat.finish.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish.cost) :
    let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
    let rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    phaseFuel 35 rc.init P_sat.init + phaseFuel 35 rc.fin P_sat.finish ≤
      16384 * (R_prog.init.cost + R_prog.finish.cost) + ((qTot + 1) * (nIO + 1) + 1024) := by
  intro R_prog rc nIO qTot
  let hw0 := hwPos hwWin
  obtain ⟨htPI, htSI⟩ := compInitPC_tPre_tSuf_le (ℓ := ℓ) X25519Pt hw0 hwWin.2
    (FB := compNatFB nIO) (HB := compNatHB nIO)
    (room := 3 + compReq (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.init)
    (xMax := 50000)
    (lB := compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.init)
  obtain ⟨htPF, htSF⟩ := compFinishPC_tPre_tSuf_le (ℓ := ℓ) X25519Pt hw0 hwWin.2
    (FB := compNatFB nIO)
    (room := 3 + compReq (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.finish)
    (xMax := 5000)
    (lB := compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0)
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.finish)
  have hxI : rc.init.xMax = 50000 := rfl
  have hxF : rc.fin.xMax = 5000 := rfl
  unfold phaseFuel
  rw [hxI, hxF, cIEq, cFEq]
  exact tInit_tFin_arith htPI htSI htPF htSF (two_pow_28_le_sessionIOBound ℓ qep n)

/-- Concrete per-query `fS` witness matching `ks = [hop1KFuel0, hop1KFuel1]`. -/
def cliHop1FS (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ)
    (gq : (BhCliGA S ℓ).Domain) : ℕ :=
  if (bhQueryKind gq).val = 0 then hop1KFuel0 S ℓ b qStart nIO else hop1KFuel1 nIO

private theorem xMax_le_phaseFuel_arith (tPre c xMax tSuf : ℕ) :
    xMax ≤ tPre + (35 * c + xMax) + tSuf + 1 := by omega

private theorem cliHop1FS_le_getD_io {S : Setup} {ℓ w : ℕ} {b : QueryBudget} {qStart nIO tStep : ℕ}
    (gq : (BhCliGA S ℓ).Domain) :
    cliHop1FS S ℓ b qStart nIO gq ≤
      [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO].getD ((adapterWire S ℓ).game.kind gq) tStep +
        runnerIOK * (((adapterWire S ℓ).game.encQ gq).length / w + 1) := by
  have hKindEq : (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl
  rw [hKindEq]
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hkV : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
    unfold cliHop1FS; rw [hkV]
    exact Nat.le_add_right (hop1KFuel0 S ℓ b qStart nIO) _
  · have hkV : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
    unfold cliHop1FS; rw [hkV]
    exact Nat.le_add_right (hop1KFuel1 nIO) _

private theorem cliHop1FS_le_tStep {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart nIO tStep : ℕ}
    (gq : (BhCliGA S ℓ).Domain)
    (ht : hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO ≤ tStep) :
    cliHop1FS S ℓ b qStart nIO gq ≤ tStep := by
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hkV : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
    unfold cliHop1FS; rw [hkV]
    exact le_trans (Nat.le_add_right _ _) ht
  · have hkV : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
    unfold cliHop1FS; rw [hkV]
    exact le_trans (Nat.le_add_left _ _) ht

private theorem cliHop1FS_le_stepFuel_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (gq : (BhCliGA S ℓ).Domain) :
    let rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    cliHop1FS S ℓ b qStart nIO gq ≤
      stepFuel w (phaseFuel 35 rc.step P_sat.handle) ks (adapterWire S ℓ).game gq := by
  intro rc nIO ks
  exact le_stepFuel
    (cliHop1FS_le_tStep gq (xMax_le_phaseFuel_arith rc.step.tPre P_sat.handle.cost
      (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO) rc.step.tSuf))
    (cliHop1FS_le_getD_io gq)

end ConcreteRCAndHeap

/-! ## §3. Concrete `CliHop1PhaseWitness` & `CliHop1PhaseResidual` Instantiation -/

section PhaseResidualInst

private theorem totalGenOKCF_congr_EC_Q {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O}
    {EC₁ EC₂ : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {F_time : Env Γ → ℕ}
    (cm : Comp O I Γ t) {Q₁ Q₂ : ℕ}
    (hEC : EC₁ = EC₂) (hQ : Q₁ = Q₂)
    (h : TotalGenOKCF P w enc A (compileComp w E EC₁ cm) (compLen E EC₁ cm) (compReq E EC₁ cm)
      F_time cm Q₁) :
    TotalGenOKCF P w enc A (compileComp w E EC₂ cm) (compLen E EC₂ cm) (compReq E EC₂ cm)
      F_time cm Q₂ := by
  subst hEC; subst hQ; exact h

private theorem compileComp_hop1_inst_okOnHT {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (hqcHT : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.QueryCodeOKOnHT
      (O := atomicPureOps ℓ X25519Pt)
      (ShortAnsAt (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin)))
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) ∘ (adapterWireIsoR S ℓ w (hwPos hWin)).toQ))
      w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) A 35
      (@hop1ActiveTag S ℓ w (hwPos hWin)) qc)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    {cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hWin)) Γ t}
    {X : Env Γ → ℕ}
    (hX : Computational.Proofs.WordRAM.Compile.CompCompile.CompXB A (hop1EMF ℓ w)
      (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc) cm X)
    (hO : CompOps (hop1PureOpOK ℓ) cm)
    (hQ : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hWin)) cm) :
    let EC := concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc
    Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCHT
      (ShortAnsAt (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin)))
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) ∘ (adapterWireIsoR S ℓ w (hwPos hWin)).toQ))
      w RAMMacros.none (aEnc ℓ X25519Pt) A 35
      (compileComp w (hop1EMF ℓ w) EC cm) (compLen (hop1EMF ℓ w) EC cm)
      (compReq (hop1EMF ℓ w) EC cm) X cm :=
  compileComp_hop1_okOnHT hWin RAMMacros.none (hop1WireShortAns S ℓ w (hwPos hWin)) A qc hqcHT
    hX hO hQ

private theorem compileComp_hop1_inst_okAt_onOHT {S : Setup} {ℓ w : ℕ} (hWin : RAMWordWindow w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (qc : QueryCode (adapterCompileIfaceR S ℓ w (hwPos hWin)))
    (hqcHT : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.QueryCodeOKOnHT
      (O := atomicPureOps ℓ X25519Pt)
      (ShortAnsAt (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin)))
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) ∘ (adapterWireIsoR S ℓ w (hwPos hWin)).toQ))
      w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) A 35
      (@hop1ActiveTag S ℓ w (hwPos hWin)) qc)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    {cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w (hwPos hWin)) Γ t}
    {X : Env Γ → ℕ}
    (hX : Computational.Proofs.WordRAM.Compile.CompCompile.CompXB A (hop1EMF ℓ w)
      (concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc) cm X)
    (hO : CompOps (hop1PureOpOK ℓ) cm)
    (hQ : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (@hop1ActiveTag S ℓ w (hwPos hWin)) cm) :
    let EC := concreteExtCodeC (adapterSampCodeR S ℓ w (hwPos hWin)) qc
    Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT
      (ShortAnsAt (wireSpec (adapterCompileIfaceR S ℓ w (hwPos hWin)))
        (ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
          (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ) ∘ (adapterWireIsoR S ℓ w (hwPos hWin)).toQ))
      w RAMMacros.none (aEnc ℓ X25519Pt) A
      (compileComp w (hop1EMF ℓ w) EC cm) (compLen (hop1EMF ℓ w) EC cm)
      (compReq (hop1EMF ℓ w) EC cm) (fun ρ => 35 * costAtS cm ρ + X ρ) cm :=
  compileComp_hop1_okAt_onOHT hWin RAMMacros.none (hop1WireShortAns S ℓ w (hwPos hWin)) A qc hqcHT
    hX hO hQ

private theorem compFinishPC_desSerOKG_bits_at {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room hp_cur Hm xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool)
    {s : σ.denote} {b : Bool} {snap : RAMSnapshot numRegs}
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : NatInvAt w (aEnc ℓ Pt) HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((nativeWire false).encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap ((nativeWire false).encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => p.1 = BitCodec.encode o) := by
  have hbs1 : ((nativeWire false).encode b).length = 1 := by cases b <;> rfl
  exact desSerOKG_of_V (natDesSerOK_finishVR_at hw M (aEnc ℓ Pt) FB HB dst room hp_cur Hm xMax
    lB tB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (boolSerA (ℓ := ℓ) (Pt := Pt) w [])
    body hlB (fun bs' o => bs' = BitCodec.encode o) (fun _ => True) _ (fun _ _ => trivial) hW hL hΔ
    (fun o _ => by rw [boolSerA_time]; omega)
    (fun o _ => boolSerA_bits w [] o)
    snap s hinv _ hin (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial
    (by rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega))

private theorem sub2_lt_192 {w : ℕ} (hw : w ≤ 192) : w - 2 < 192 := by omega

private theorem cliNatTSS_ge_23 (ℓ : ℕ) : 23 ≤ cliNatTSS ℓ :=
  Nat.le_trans (by decide : 23 ≤ 50000) (Nat.le_add_left 50000 _)

private theorem natWidthAt_of_le {w Hm t₁ t₂ B : ℕ} (hw0 : 0 < w) (hFits : Fits w B)
    (ht : t₁ ≤ t₂) (hB : Hm + t₂ ≤ B) : NatWidthAt w Hm t₁ :=
  ⟨hw0, fits_mono hFits ((Nat.add_le_add_left ht Hm).trans hB)⟩

private theorem hp2Kind_init_bounds (HB dI d0 d1 dF m0 m1 c0 c1 : ℕ) :
    HB + dI ≤ hp2Kind HB dI d0 d1 (c0 - c0) (c1 - c1) ∧
    hp2Kind HB dI d0 d1 (c0 - c0) (c1 - c1) ≤ hp2Kind HB dI d0 d1 m0 m1 + dF := by
  rw [Nat.sub_self, Nat.sub_self, hp2Kind_zero]
  exact ⟨le_rfl, (hp2Kind_zero HB dI d0 d1).symm.trans_le
    ((hp2Kind_mono (Nat.zero_le m0) (Nat.zero_le m1)).trans (Nat.le_add_right _ dF))⟩

private theorem hp2Kind_zero_bounds (HB dI d0 d1 dF m0 m1 : ℕ) :
    HB + dI ≤ hp2Kind HB dI d0 d1 0 0 ∧
    hp2Kind HB dI d0 d1 0 0 ≤ hp2Kind HB dI d0 d1 m0 m1 + dF := by
  rw [hp2Kind_zero]
  exact ⟨le_rfl, (hp2Kind_zero HB dI d0 d1).symm.trans_le
    ((hp2Kind_mono (Nat.zero_le m0) (Nat.zero_le m1)).trans (Nat.le_add_right _ dF))⟩

private theorem step_bud_congr {tPre tPre' mid mid' tSuf tSuf' fS fS' : ℕ}
    (h1 : tPre = tPre') (h2 : mid = mid') (h3 : tSuf = tSuf') (h4 : fS = fS')
    (h : tPre' + mid' + tSuf' + 1 ≤ fS') :
    tPre + mid + tSuf + 1 ≤ fS := by
  subst h1; subst h2; subst h3; subst h4; exact h

private theorem hwB_35_arith {w : ℕ} (hw : w ≤ 192) : 23 * w + 30 ≤ 128 * 35 := by omega

private theorem le_cliHop1FS_of_kind0 {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart nIO lhs : ℕ}
    {gq : (BhCliGA S ℓ).Domain} (hk : bhQueryKind gq = 0)
    (h : lhs ≤ hop1KFuel0 S ℓ b qStart nIO) :
    lhs ≤ cliHop1FS S ℓ b qStart nIO gq := by
  have hkV : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
  unfold cliHop1FS; rw [hkV]; exact h

private theorem le_cliHop1FS_of_kind1 {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart nIO lhs : ℕ}
    {gq : (BhCliGA S ℓ).Domain} (hk : bhQueryKind gq = 1)
    (h : lhs ≤ hop1KFuel1 nIO) :
    lhs ≤ cliHop1FS S ℓ b qStart nIO gq := by
  have hkV : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
  unfold cliHop1FS; rw [hkV]; exact h

private theorem tB_le_of_phase_bud {tD x tSuf f : ℕ} (h : (tD + 5) + x + tSuf + 1 ≤ f) :
    tD + x ≤ f := by omega

private theorem resp_tS_le_cliNatTSS {t L ℓ : ℕ}
    (ht : t ≤ 64 * L + 5000) (hL : L ≤ 18 * ℓ + 2 ^ 26 + 2 ^ 23) :
    t ≤ cliNatTSS ℓ :=
  ht.trans (Nat.add_le_add (Nat.mul_le_mul_left 64 hL) (by decide : 5000 ≤ 50000))

private theorem n_le_sessionIOBound (ℓ qep n : ℕ) : n ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound; omega

private theorem encode_bool_le_sessionIOBound (ℓ qep n : ℕ) (bOut : Bool) :
    (BitCodec.encode bOut).length ≤ sessionIOBound ℓ qep n := by
  have h1 : (BitCodec.encode bOut).length = 1 := by cases bOut <;> rfl
  have h2 := two_pow_28_le_sessionIOBound ℓ qep n
  have h3 : 1 ≤ 2 ^ 28 + 2 ^ 23 := by norm_num
  exact (le_of_eq h1).trans (h3.trans h2)

private theorem encode_sm_sigma_eq {St Msg PQC C : Type}
    [BitCodec St] [BitCodec Msg] [BitCodec PQC] [BitCodec C]
    (sq : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain)
    (r : (_root_.CryptoGames.SM.spec St Msg PQC C).Range sq) :
    BitCodec.encode sq ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec sq) r =
      BitCodec.encode (⟨sq, r⟩ :
        Σ q' : (_root_.CryptoGames.SM.spec St Msg PQC C).Domain,
          (_root_.CryptoGames.SM.spec St Msg PQC C).Range q') := by
  rcases sq with (((q1 | q2) | q3) | q4) | q5
  · change (false :: false :: false :: false :: BitCodec.encode q1) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false :: false :: false ::
        (BitCodec.encode q1 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (false :: false :: false :: true :: BitCodec.encode q2) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false :: false :: true ::
        (BitCodec.encode q2 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (false :: false :: true :: BitCodec.encode q3) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false :: true ::
        (BitCodec.encode q3 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (false :: true :: BitCodec.encode q4) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: true ::
        (BitCodec.encode q4 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (true :: BitCodec.encode q5) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      true ::
        (BitCodec.encode q5 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp

theorem encode_bhCli_sigma_eq {S : Setup} {ℓ : ℕ}
    (gq : (BhCliGA S ℓ).Domain) (r : (BhCliGA S ℓ).Range gq) :
    BitCodec.encode gq ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec gq) r =
      BitCodec.encode (⟨gq, r⟩ : Σ q' : (BhCliGA S ℓ).Domain, (BhCliGA S ℓ).Range q') := by
  rcases gq with (kq | cq) | ⟨idx, sq⟩
  · change (false :: false :: BitCodec.encode kq) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false ::
        (BitCodec.encode kq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (false :: true :: BitCodec.encode cq) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: true ::
        (BitCodec.encode cq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r)
    simp
  · change (true :: (BitCodec.encode idx ++ BitCodec.encode sq)) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec (G := cliGameSmSpec ℓ (BitVec 512)) sq) r =
      true :: (BitCodec.encode idx ++
        BitCodec.encode (⟨sq, r⟩ :
          Σ q' : (cliGameSmSpec ℓ (BitVec 512)).Domain, (cliGameSmSpec ℓ (BitVec 512)).Range q'))
    rw [← encode_sm_sigma_eq sq r]
    simp [List.append_assoc]

private theorem ramPhaseCanonQueriesWhere_congr_prog {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w T : ℕ} {qBufOK : ℕ → List Bool → Prop} {ansW : spec.Domain → ℕ}
    {p p' : RAMProgram numRegs} {snap : RAMSnapshot numRegs} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere spec w qBufOK p T ansW snap bs)
    (hp : p = p') :
    RAMPhaseCanonQueriesWhere spec w qBufOK p' T ansW snap bs := by
  subst hp; exact h

private theorem ramCanonQueriesWhere_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w maxTime : ℕ} {qBuf₁ qBuf₂ : ℕ → List Bool → Prop} {ansW : spec.Domain → ℕ}
    {p : RAMProgram numRegs} (hImp : ∀ l bs, qBuf₁ l bs → qBuf₂ l bs) :
    ∀ fuel c, _root_.MainSecurity.ramCanonQueriesWhere spec w qBuf₁ p maxTime ansW fuel c →
      _root_.MainSecurity.ramCanonQueriesWhere spec w qBuf₂ p maxTime ansW fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hHere, hNext⟩ =>
      ⟨by cases hp : p[c.pc]? with
          | none => trivial
          | some ins =>
              cases ins <;> simp only [hp] at hHere ⊢
              exact fun ht => hImp _ _ (hHere ht),
       fun st hst => by
         have h := hNext st hst
         cases st <;> first | trivial | exact ramCanonQueriesWhere_mono hImp fuel _ h⟩

private theorem ramPhaseCanonQueriesWhere_mono {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w T : ℕ} {qBuf₁ : ℕ → List Bool → Prop} (qBuf₂ : ℕ → List Bool → Prop) {ansW : spec.Domain → ℕ}
    {p : RAMProgram numRegs} {snap : RAMSnapshot numRegs} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere spec w qBuf₁ p T ansW snap bs)
    (hImp : ∀ l bs, qBuf₁ l bs → qBuf₂ l bs) :
    RAMPhaseCanonQueriesWhere spec w qBuf₂ p T ansW snap bs :=
  fun c₀ hc₀ => ramCanonQueriesWhere_mono hImp T c₀ (h c₀ hc₀)

private theorem ramPhaseHaltsStepAt_mono_post {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w T Q Sp : ℕ} {ansW : spec.Domain → ℕ} {p : RAMProgram numRegs}
    {memOK : Finset ℕ → Prop} {post₁ post₂ : List Bool → RAMSnapshot numRegs → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hImp : ∀ out snap', post₁ out snap' → post₂ out snap')
    (h : RAMPhaseHaltsStepAt spec w p T Q Sp ansW memOK post₁ snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q Sp ansW memOK post₂ snap bs :=
  let ⟨c₀, hload, hrun⟩ := h
  ⟨c₀, hload, ramRunHaltsAt_mono_post spec hImp hrun⟩

private theorem fits_ramTime_of_ramWidthOK {w R nIO : ℕ}
    (hW : RAMWidthOK w (16 * R) nIO) : Fits w R := by
  have hlog : Nat.log 2 ((16 * R + nIO + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
  have hne : (16 * R + nIO + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  have hle : R ≤ (16 * R + nIO + 1) * (w + 1) :=
    le_trans (by omega : R ≤ 16 * R + nIO + 1) (Nat.le_mul_of_pos_right _ (by omega))
  exact lt_of_le_of_lt hle hlt

private theorem ramPhaseHaltsStepAt_of_haltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w T Q B Sp : ℕ} {ansW : spec.Domain → ℕ}
    {p p' : RAMProgram numRegs} {post : List Bool → RAMSnapshot numRegs → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hw : 0 < w)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt spec ansW)
    (hp : p = p') (hB : B = Sp)
    (hHalts : Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.RAMPhaseHaltsAt
      spec w RAMMacros.none p T Q B ansW
      (fun out snap' => (∀ a ∈ snap'.touched, a < B) ∧ post out snap') snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p' T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt spec w p' T Q Sp ansW
      (fun s => ∀ a ∈ s, a < B) post snap bs := by
  subst hp; subst hB
  obtain ⟨c₀, hload₀, hrun₀⟩ :=
    ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw hNE le_rfl hHalts hTch
  exact ⟨c₀, hload₀, ramRunHaltsAt_mono_post spec (fun _ _ ⟨⟨_, hpost⟩, _⟩ => hpost) hrun₀⟩

private theorem step_hp2Kind_bounds {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart nIO tB : ℕ} {counts rem : Fin 2 → ℕ}
    {gq : (BhCliGA S ℓ).Domain}
    (HB Δ_init Δ_fin : ℕ)
    (hremPos : 0 < rem (bhQueryKind gq))
    (hremLe : ∀ k, rem k ≤ counts k)
    (htB : tB ≤ cliHop1FS S ℓ b qStart nIO gq) :
    let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
    let Δ₁ := hop1KFuel1 nIO
    let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
    let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
    hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + tB ≤
      hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ∧
    hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1) ≤ Hm := by
  intro Δ₀ Δ₁ Hm rem'
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
  · have hpos0 : 0 < rem 0 := hk ▸ hremPos
    have hle0 : rem 0 ≤ counts 0 := hremLe 0
    have hc0' : counts 0 - rem' 0 = (counts 0 - rem 0) + 1 := by
      dsimp only [rem']; rw [hk, Function.update_self]; omega
    have hc1' : counts 1 - rem' 1 = counts 1 - rem 1 := by
      dsimp only [rem']; rw [hk, Function.update_of_ne (by decide)]
    have hkV : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
    have hfs0 : cliHop1FS S ℓ b qStart nIO gq = Δ₀ := by unfold cliHop1FS; rw [hkV]; rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_zero]; omega,
      le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _)⟩
  · have hpos1 : 0 < rem 1 := hk ▸ hremPos
    have hle1 : rem 1 ≤ counts 1 := hremLe 1
    have hc0' : counts 0 - rem' 0 = counts 0 - rem 0 := by
      dsimp only [rem']; rw [hk, Function.update_of_ne (by decide)]
    have hc1' : counts 1 - rem' 1 = (counts 1 - rem 1) + 1 := by
      dsimp only [rem']; rw [hk, Function.update_self]; omega
    have hkV : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
    have hfs1 : cliHop1FS S ℓ b qStart nIO gq = Δ₁ := by unfold cliHop1FS; rw [hkV]; rfl
    exact ⟨by rw [hc0', hc1', ← hp2Kind_step_nonzero]; omega,
      le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _)⟩

/-- Abstract `CliHop1PhaseWitness` parameterized over `(P_sat, Reach)` (defined with `where` so
every field projection reduces in 1 step with zero outer `let` unfoldings). -/
noncomputable def cliHop1PhaseWitnessOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) :
    CliHop1PhaseWitness S ℓ P_sat.σ (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q where
  rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
  InvN :=
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let counts := bhKindCounts b qStart qDR
    let HB := compNatHB nIO
    let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
    let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
    let Δ₁ := hop1KFuel1 nIO
    let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
    let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
    fun _m rem snap s =>
      NatInv2Kind w (aEnc ℓ X25519Pt) HB Δ_init Δ₀ Δ₁
        (counts 0 - rem 0) (counts 1 - rem 1) Hm P_sat.σ snap s
  Reach := Reach
  XI :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    exactX qcSpec.A E EC P_sat.init
  XS :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    exactX qcSpec.A E EC P_sat.handle
  XF :=
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    exactX qcSpec.A E EC P_sat.finish
  fS := cliHop1FS S ℓ b qStart (sessionIOBound ℓ qep n)
  S_mem :=
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    ramTime c_exec qTot nIO

/-- Concrete `CliHop1PhaseWitness` on `(cliAdapterHop1PureSat, Hop1Reach)`. -/
noncomputable def cliHop1PhaseWitness (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    CliHop1PhaseWitness S ℓ
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).σ
      (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q :=
  cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (Hop1Reach S ℓ b qStart w (hwPos hwWin))

private def Hop1Sub1 (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) : Prop :=
  RedOps (hop1PureOpOK ℓ) P_sat ∧
  compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
  P_sat.size ≤ 50000 ∧
  RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat

private def Hop1Sub2 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) : Prop :=
  let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
  SimpleComp P_sat.init ∧
  SimpleComp P_sat.handle ∧
  SimpleComp P_sat.finish ∧
  P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
  P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1 ∧
  P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0 ∧
  P_sat.init.cost = R_prog.init.cost ∧
  P_sat.finish.cost = R_prog.finish.cost

private def Hop1Sub3 (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) : Prop :=
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  CompXB qcSpec.A E EC P_sat.init (exactX qcSpec.A E EC P_sat.init) ∧
  exactX qcSpec.A E EC P_sat.init (.cons () .nil) ≤ 50000 ∧
  CompXB qcSpec.A E EC P_sat.handle (exactX qcSpec.A E EC P_sat.handle) ∧
  CompXB qcSpec.A E EC P_sat.finish (exactX qcSpec.A E EC P_sat.finish) ∧
  (∀ s bOut, exactX qcSpec.A E EC P_sat.finish (.cons s (.cons bOut .nil)) ≤ 5000)

private def Hop1Sub4 (S : Setup) (ℓ qTot w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) : Prop :=
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  (∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.init (.cons () .nil)), Reach qTot v.2) ∧
  (∀ m s, m < qTot → Reach (m + 1) s →
    ∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp J qcSpec.A
          (wireEval P_sat.handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        Reach m v.2)

private def Hop1Sub5 (S : Setup) (ℓ qTot w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) : Prop :=
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.init (.cons () .nil) ∧
  (∀ m s (gq : (BhCliGA S ℓ).Domain), m < qTot → Reach (m + 1) s →
    (BitCodec.encode gq).length ≤ n →
    compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.handle
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))) ∧
  (∀ m s bOut, m ≤ qTot → Reach m s →
    compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.finish
      (.cons s (.cons bOut .nil)))

private def Hop1Sub6 (S : Setup) (ℓ qep w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) : Prop :=
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  let nIO := sessionIOBound ℓ qep n
  WireQDom J qcSpec.A (hop1DomPred S ℓ w nIO hw0) (wireEval P_sat.init (.cons () .nil)) ∧
  (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
    WireQDom J qcSpec.A (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
      (wireEval P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))) ∧
  (∀ s bOut, WireQDom J qcSpec.A (hop1DomPred S ℓ w nIO hw0)
    (wireEval P_sat.finish (.cons s (.cons bOut .nil))))

private def Hop1Sub7 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) : Prop :=
  let hw0 := hwPos hwWin
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let J := adapterCompileIfaceR S ℓ w hw0
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
  let nAns := sessionGameAnsBound ℓ qep n
  let nIO := sessionIOBound ℓ qep n
  (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
    ∀ v ∈ gsupp J qcSpec.A
        (wireEval P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
      (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
        (_root_.MainSecurity.OracleRangeCodec.codec gq)
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
        18 * ℓ + 2 ^ 26 + 2 ^ 23) ∧
  (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
    ∀ v ∈ gsupp J qcSpec.A
        (wireEval P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
      (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
        (_root_.MainSecurity.OracleRangeCodec.codec gq)
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤ nAns) ∧
  (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
    ∀ v ∈ gsupp J qcSpec.A
        (wireEval P_sat.handle
          (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
      (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
        (_root_.MainSecurity.OracleRangeCodec.codec gq)
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
        cliGameAnsBudget S ℓ qep gq) ∧
  (∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → bhQueryKind gq = 0 →
    (BitCodec.encode gq).length ≤ n →
    let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
    (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
      (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ hop1KFuel0 S ℓ b qStart nIO) ∧
  (∀ s (gq : (BhCliGA S ℓ).Domain), bhQueryKind gq = 1 →
    (BitCodec.encode gq).length ≤ n →
    let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
    (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
      (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ hop1KFuel1 nIO)

private def Hop1AbstractSpec (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) : Prop :=
  let qTot := b.q_total + qStart + qDR
  Hop1Sub1 S ℓ w hwWin P_sat ∧
  Hop1Sub2 S ℓ b qStart w hwWin P_sat ∧
  Hop1Sub3 S ℓ w hwWin hℓ P_sat ∧
  Hop1Sub4 S ℓ qTot w n hwWin hℓ P_sat Reach ∧
  Hop1Sub5 S ℓ qTot w n hwWin hℓ P_sat Reach ∧
  Hop1Sub6 S ℓ qep w n hwWin hℓ P_sat Reach ∧
  Hop1Sub7 S ℓ qep b qStart w n hwWin hℓ P_sat Reach

private theorem abstract_cliHop1_tot_and_canon (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w nIO : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (h1 : Hop1Sub1 S ℓ w hwWin P_sat)
    (h2 : Hop1Sub2 S ℓ b qStart w hwWin P_sat)
    (h3 : Hop1Sub3 S ℓ w hwWin hℓ P_sat) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let eW := adapterWireIsoR S ℓ w hw0
    let sc := adapterSampCodeR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.init) (compLen E EC P_sat.init)
      (compReq E EC P_sat.init) (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ)
      P_sat.init 0 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle)
      (compReq E EC P_sat.handle)
      (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ)
      P_sat.handle 1 ∧
    TotalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish)
      (compReq E EC P_sat.finish)
      (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ)
      P_sat.finish 0 ∧
    GenCanonCF
      (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (hop1DomPred S ℓ w nIO hw0)
      (hop1OnlyBhQBufOK S ℓ nIO) w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      (compileComp w E EC P_sat.init) (compLen E EC P_sat.init) (compReq E EC P_sat.init)
      (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ) P_sat.init ∧
    GenCanonCF
      (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (hop1DomPred S ℓ w nIO hw0)
      (hop1OnlyBhQBufOK S ℓ nIO) w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle) (compReq E EC P_sat.handle)
      (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) P_sat.handle ∧
    GenCanonCF
      (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (hop1DomPred S ℓ w nIO hw0)
      (hop1OnlyBhQBufOK S ℓ nIO) w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish) (compReq E EC P_sat.finish)
      (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ) P_sat.finish := by
  intro hw0 qcSpec J eW sc E EC ansW
  have hEC : asmExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc concreteCompMapCfmCode = EC :=
    rfl
  obtain ⟨hOps, _, _, hU⟩ := h1
  obtain ⟨hSimpI, hSimpH, hSimpF, hQI0, hQH1, hQF0, _, _⟩ := h2
  obtain ⟨hXbI, _, hXbS, hXbF, _⟩ := h3
  have hqcTot := cliHop1QueryCodeTotal_totalOn_inst S ℓ w hwWin hℓ (B_cost := 35)
  have hqcCan := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) (fun _ _ _ h => h)
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hwB : 23 * w + 30 ≤ 128 * 35 := hwB_35_arith hwWin.2
  exact ⟨totalGenOKCF_congr_EC_Q P_sat.init hEC hQI0
      (simpleComp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (@hop1ActiveTag S ℓ w hw0) E sc qcSpec.qc hExtOn (by decide) hwB hqcTot hSimpI
        (compXB_congr_EC P_sat.init hEC.symm hXbI) hOps.1 hU.init).1,
    totalGenOKCF_congr_EC_Q P_sat.handle hEC hQH1
      (simpleComp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (@hop1ActiveTag S ℓ w hw0) E sc qcSpec.qc hExtOn (by decide) hwB hqcTot hSimpH
        (compXB_congr_EC P_sat.handle hEC.symm hXbS) hOps.2.1 hU.handle).2,
    totalGenOKCF_congr_EC_Q P_sat.finish hEC hQF0
      (simpleComp_totalGenOKCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (@hop1ActiveTag S ℓ w hw0) E sc qcSpec.qc hExtOn (by decide) hwB hqcTot hSimpF
        (compXB_congr_EC P_sat.finish hEC.symm hXbF) hOps.2.2 hU.finish).1,
    concreteCompileComp_canonOn_on E sc qcSpec.qc hExtOn hSampOK hqcCan
      (le_refl 35) hwB hXbI hOps.1 hU.init,
    genCanonCF_congr_EC P_sat.handle hEC
      (asmCompileComp_canonAtOn_on E sc qcSpec.qc concreteCompMapCfmCode
        hExtOn hSampOK hqcCan (concreteLoopCanonOK sc qcSpec.qc (le_refl 35))
        (by decide) hwB (compXB_congr_EC P_sat.handle hEC.symm hXbS) hOps.2.1 hU.handle),
    concreteCompileComp_canonOn_on E sc qcSpec.qc hExtOn hSampOK hqcCan
      (le_refl 35) hwB hXbF hOps.2.2 hU.finish⟩

private theorem abstract_cliHop1_dsInit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1AbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) W0.rc.init
      (compilePhase w E EC W0.rc.init P_sat.init)
      (compLen E EC P_sat.init) (35 * P_sat.init.cost + W0.rc.init.xMax)
      (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) (.prod .unit P_sat.σ)
      (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2) := by
  intro hw0 qcSpec J E EC W0 qDR qTot counts ws
  have ⟨h1, h2, h3, _⟩ := H
  have ⟨_, hNodes, hSz, hU⟩ := h1
  have ⟨_, _, _, _, _, _, cIEq, cFEq⟩ := h2
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, _, _, _, hLayI, _, _⟩ :=
    cliHop1RC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmB := cliHop1Hm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hW_SI : NatWidthAt w Hm 10 :=
    natWidthAt_of_le hw0 hFitsRam (le_trans (by decide : 10 ≤ 23) (cliNatTSS_ge_23 ℓ)) hHmB
  obtain ⟨hTotI, _, _, _, _, _⟩ := abstract_cliHop1_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  let roomI := 3 + compReq E EC P_sat.init
  let pcI := compInitPC ℓ w X25519Pt hw0 FB HB roomI 50000 (compLen E EC P_sat.init) (w + 25) 10 3
  have hpcI : pcI = W0.rc.init := rfl
  have hLayI' : LayoutOK FB HB 3 roomI := hLayI
  have hHpI := hp2Kind_init_bounds HB Δ_init Δ₀ Δ₁ Δ_fin (counts 0) (counts 1) (counts 0) (counts 1)
  exact desSerOK_congr_pc_prog P_sat.init (sEnc_eq_aEnc ℓ X25519Pt).symm hpcI
    (compInitPC_desSerOK_at hw0 RAMMacros.none FB HB 3 roomI
      (hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - counts 0) (counts 1 - counts 1)) Hm 50000
      (compLen E EC P_sat.init) (35 * P_sat.init.cost + 50000) (w + 25) 10 _
      (hTotI.1 pcI.offs pcI.dst pcI.pre.length) ws.cIn ws.cAIn
      rfl rfl hW_SI hLayI' hHpI.1 hHpI.2 le_rfl le_rfl)

private theorem abstract_cliHop1_stepCore (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1AbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let nAns := sessionGameAnsBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    ∀ m rem gq snap s, m < qTot → 0 < rem (bhQueryKind gq) →
      (∀ k, rem k ≤ counts k) → (BitCodec.encode gq).length ≤ n →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) + W0.rc.step.tSuf + 1 ≤
        W0.fS gq ∧
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step
        (compilePhase w E EC W0.rc.step P_sat.handle) (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap (ws.game.encQ gq) P_sat.handle ρ id
        (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq
          (W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)))) := by
  intro hw0 qcSpec J E EC W0 nAns qDR qTot counts ws m rem gq snap s _ hremPos hremLe hlen hInv
    hReach ρ
  have ⟨h1, h2, h3, _, _, _, h7⟩ := H
  have ⟨_, hNodes, hSz, hU⟩ := h1
  have ⟨_, _, _, _, _, _, cIEq, cFEq⟩ := h2
  have ⟨hRespBits, hRespAns, _, hKind0, hKind1⟩ := h7
  let hw4 := hwFour hwWin
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
  have htPre : W0.rc.step.tPre = bhQueryTD w n + 5 := rfl
  have hXSeq : W0.XS = exactX qcSpec.A E EC P_sat.handle := rfl
  have hMid : 35 * costAtS P_sat.handle ρ + W0.XS ρ =
      35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ :=
    congrArg (fun f => 35 * costAtS P_sat.handle ρ + f ρ) hXSeq
  have htSuf : W0.rc.step.tSuf = 14 + (3 + 2 * cliNatTSS ℓ) := rfl
  have hfS : W0.fS gq = cliHop1FS S ℓ b qStart nIO gq := rfl
  have hBud0 : (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
      (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ cliHop1FS S ℓ b qStart nIO gq := by
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
    · exact le_cliHop1FS_of_kind0 hk (hKind0 (m + 1) s gq hReach hk hlen)
    · exact le_cliHop1FS_of_kind1 hk (hKind1 s gq hk hlen)
  have hBud : W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) +
      W0.rc.step.tSuf + 1 ≤ W0.fS gq :=
    step_bud_congr htPre hMid htSuf hfS hBud0
  refine ⟨hBud, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hLayS, _⟩ :=
    cliHop1RC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmB := cliHop1Hm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hW_SS : NatWidthAt w Hm (cliNatTSS ℓ) := ⟨hw0, fits_mono hFitsRam hHmB⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  obtain ⟨_, hTotS, _, _, _, _⟩ := abstract_cliHop1_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  let roomS := 3 + compReq E EC P_sat.handle
  let xS := Δ₀ + Δ₁
  let pcS := cliHandlePC S ℓ w X25519Pt hw4 FB roomS xS (compLen E EC P_sat.handle)
    (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hpcS : pcS = W0.rc.step := rfl
  have hLayS' : LayoutOK FB HB 3 roomS := hLayS
  let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
  let hp_cur := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)
  let hp_next := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1)
  have hStepHp := step_hp2Kind_bounds HB Δ_init Δ_fin hremPos hremLe
    (tB_le_of_phase_bud (tD := bhQueryTD w n) (step_bud_congr rfl hMid rfl rfl hBud0))
  have hRespTS : ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer S ℓ w X25519Pt []).time
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq, v.1) + 5) ≤ cliNatTSS ℓ :=
    fun v hv => resp_tS_le_cliNatTSS (cliRespPairSer_tS_le S ℓ w X25519Pt gq v.1)
      (hRespBits (m + 1) s gq hReach hlen v hv)
  have hinGq : InOK w HB ((cliBhGame S ℓ).encQ gq) :=
    compNat_inOK hw0 hFitsNIO (hlen.trans (n_le_sessionIOBound ℓ qep n))
  have hDs0 : DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step
      (compilePhase w E EC W0.rc.step P_sat.handle) (compLen E EC P_sat.handle)
      (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap (ws.game.encQ gq) P_sat.handle ρ id
      (fun p v =>
        (p.1 = @BitCodec.encode ((BhCliG S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) ∧
          (cliBhGame S ℓ).decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) ∧
        NatInvAt w (aEnc ℓ X25519Pt) HB hp_next Hm P_sat.σ p.2 v.2) :=
    desSerOKG_congr_pc_prog P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt).symm hpcS
      (cliHandle_dsStep_strong_at hw4 RAMMacros.none qcSpec.A FB HB 3 roomS
        hp_cur hp_next Hm xS (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD w n) (cliNatTSS ℓ) _
        (hTotS.1 pcS.offs pcS.dst pcS.pre.length)
        P_sat.handle hRespTS hW_SS hLayS' hStepHp.1 hStepHp.2 hInv hinGq (bhQueryTD_mono hlen))
  refine desSerOKG_mono_rel hDs0 (fun p v hv hRel => ?_)
  obtain ⟨⟨hBitsEq, hDecEq⟩, hInv'⟩ := hRel
  have hAnsLe := hRespAns (m + 1) s gq hReach hlen v hv
  have hBitsEq' : p.1 = @BitCodec.encode ((BhCliGA S ℓ).Range gq)
      (_root_.MainSecurity.OracleRangeCodec.codec gq)
      ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) := hBitsEq
  have hGameDecEq : ws.game.decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1 :=
    hDecEq
  refine ⟨?_, hGameDecEq, by rw [hBitsEq']; exact hAnsLe, hInv'⟩
  rw [hGameDecEq, hBitsEq']
  exact encode_bhCli_sigma_eq gq ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)

private theorem abstract_cliHop1_dsFin (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1AbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    ∀ m rem snap s bOut, m ≤ qTot → (∀ k, rem k ≤ counts k) →
      W0.InvN m rem snap s → W0.Reach m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.fin
        (compilePhase w E EC W0.rc.fin P_sat.finish) (compLen E EC P_sat.finish)
        (35 * P_sat.finish.cost + W0.rc.fin.xMax) snap (ws.cAOut.encode bOut)
        P_sat.finish (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o) := by
  intro hw0 qcSpec J E EC W0 qDR qTot counts ws m rem snap s bOut _ _ hInv _
  have ⟨h1, h2, h3, _⟩ := H
  have ⟨_, hNodes, hSz, hU⟩ := h1
  have ⟨_, _, _, _, _, _, cIEq, cFEq⟩ := h2
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, _, _, _, _, _, hLayF⟩ :=
    cliHop1RC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmB := cliHop1Hm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hW_SF : NatWidthAt w Hm 23 := natWidthAt_of_le hw0 hFitsRam (cliNatTSS_ge_23 ℓ) hHmB
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  obtain ⟨_, _, hTotF, _, _, _⟩ := abstract_cliHop1_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  let roomF := 3 + compReq E EC P_sat.finish
  let pcF := compFinishPC ℓ w X25519Pt hw0 FB roomF 5000 (compLen E EC P_sat.finish) (w + 50) 23 3
  have hpcF : pcF = W0.rc.fin := rfl
  have hLayF' : LayoutOK FB HB 3 roomF := hLayF
  have hHpFin : hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + Δ_fin ≤ Hm :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin
  have hinB : InOK w HB (ws.cAOut.encode bOut) :=
    compNat_inOK hw0 hFitsNIO (encode_bool_le_sessionIOBound ℓ qep n bOut)
  exact desSerOKG_congr_pc_prog P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm hpcF
    (compFinishPC_desSerOKG_at hw0 RAMMacros.none qcSpec.A FB HB 3 roomF
      (hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm 5000
      (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23 _
      (hTotF.1 pcF.offs pcF.dst pcF.pre.length)
      P_sat.finish ws.cAOut ws.cOut rfl rfl hW_SF hLayF' hHpFin le_rfl le_rfl hInv hinB)

private theorem abstract_cliHop1_init_halts_canon (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1AbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let pI := compilePhase w E EC W0.rc.init P_sat.init
    let tI := phaseFuel 35 W0.rc.init P_sat.init
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    RAMPhaseHaltsStepAt W w pI tI 0 W0.S_mem ansW
      (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
      (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pI tI ansW
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
  intro hw0 qcSpec E EC W0 nIO qDR qTot counts c_exec pI tI W ansW
  have ⟨h1, h2, h3, h4, h5, h6, _⟩ := H
  have ⟨hOps, hNodes, hSz, hU⟩ := h1
  have ⟨_, _, _, _, _, _, cIEq, cFEq⟩ := h2
  have ⟨hXbI, hXbILe, _, _, _⟩ := h3
  have ⟨hReachI, _⟩ := h4
  have ⟨hFitsI, _, _⟩ := h5
  have ⟨hQDomI, _, _⟩ := h6
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let ws := adapterWire S ℓ
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, hReqI, _, _, hLayI, _, _⟩ :=
    cliHop1RC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmB := cliHop1Hm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hTSS_ge23 : 23 ≤ cliNatTSS ℓ := cliNatTSS_ge_23 ℓ
  have hW_SI : NatWidthAt w Hm 10 :=
    natWidthAt_of_le hw0 hFitsRam (le_trans (by decide : 10 ≤ 23) hTSS_ge23) hHmB
  have hFitsI_aEnc : compFitsW w (aEnc ℓ X25519Pt) qcSpec.A P_sat.init (.cons () .nil) :=
    compFitsW_congr_enc P_sat.init (sEnc_eq_aEnc ℓ X25519Pt) hFitsI
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  obtain ⟨hTotI, _, _, hCanI, _, _⟩ := abstract_cliHop1_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  have hDsI := abstract_cliHop1_dsInit S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H
  let roomI := 3 + compReq E EC P_sat.init
  let pcI := compInitPC ℓ w X25519Pt hw0 FB HB roomI 50000 (compLen E EC P_sat.init) (w + 25) 10 3
  have hpcI : pcI = W0.rc.init := rfl
  have hLayI' : LayoutOK FB HB 3 roomI := hLayI
  have hroomI : compReq E EC P_sat.init ≤ W0.rc.init.room :=
    (Nat.le_add_left _ W0.rc.init.dst).trans hReqI.1
  have hGenI_HT := compileComp_hop1_inst_okOnHT hwWin qcSpec.A qcSpec.qc hqcHT hXbI hOps.1 hU.init
  obtain ⟨hlBI, _, htimeI, hokI⟩ := compilePhase_compOKGHT_of_genOKCHT pcI hGenI_HT
    (Nat.le_add_left _ 3)
  have hHp0 := hp2Kind_zero_bounds HB Δ_init Δ₀ Δ₁ Δ_fin (counts 0) (counts 1)
  have hTchI_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pI tI (RAMSnapshot.empty numRegs)
          (BitCodec.encode ())) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO :=
    touched_where_congr_pc_prog P_sat.init hpcI
      (compInitPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
        qcSpec.A FB HB 3 roomI (hp2Kind HB Δ_init Δ₀ Δ₁ 0 0) Hm 50000
        (compLen E EC P_sat.init) (35 * P_sat.init.cost + 50000) (w + 25) 10
        (le_trans (Nat.add_le_add_left (by decide : 10 ≤ 23) Hm)
          (le_trans (Nat.add_le_add_left hTSS_ge23 Hm) hHmB))
        _ hlBI P_sat.init hW_SI hLayI' hHp0.1 hHp0.2 le_rfl le_rfl (BitCodec.encode ()) rfl
        (le_trans (htimeI (.cons () .nil)) (Nat.add_le_add_left hXbILe _))
        hFitsI_aEnc hokI tI)
  have hHaltI := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.init P_sat.init hTotI
    hroomI (35 * P_sat.init.cost + W0.rc.init.xMax) tI (RAMSnapshot.empty numRegs)
    (BitCodec.encode ()) (.cons () .nil) (Nat.add_le_add_left hXbILe _) le_rfl le_rfl id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2)
    hFitsI (desSerOKG_of_desSerOK hDsI) hTchI_wire
    (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
    (fun _ snap₀ v hv hRel => ⟨v.2, hRel.2, hReachI v hv⟩)
  refine ⟨ramPhaseHaltsStepAt_of_haltsAt W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ)
      rfl rfl hHaltI (fun h => touched_wireIso eW ansW (fun hW0 => hTchI_wire hW0) h),
    ?_⟩
  have hCanPhaseI := ramPhaseCanonQueriesWhere_of_desSerOK_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A (hop1DomPred S ℓ w nIO hw0)
    (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.init P_sat.init hCanI hroomI
    (35 * P_sat.init.cost + W0.rc.init.xMax) tI (RAMSnapshot.empty numRegs) (BitCodec.encode ())
    (.cons () .nil) (Nat.add_le_add_left hXbILe _) id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2)
    hFitsI hQDomI hDsI
  exact ramPhaseCanonQueriesWhere_congr_prog hCanPhaseI rfl

/-- Kind-preserving canonical query-buffer predicate for `cliHop1Transducer.handleP`: every query
is `true :: encode bq` for a `BhGA` query `bq` of kind `k` with `(encode bq).length ≤ nIO` and
exact `rawLen = (encode bq).length + 1`. -/
@[expose] def hop1KindMatchQBufOK (S : Setup) (ℓ nIO : ℕ) (k : Fin 2)
    (rawLen : ℕ) (bs : List Bool) : Prop :=
  ∃ bq : (BhGA S ℓ).Domain,
    bhQueryKind bq = k ∧
    (BitCodec.encode bq).length ≤ nIO ∧
    rawLen = (BitCodec.encode bq).length + 1 ∧
    bs = true :: BitCodec.encode bq

private theorem hop1_step_canon_kindMatch (S : Setup) (ℓ qep : ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin)) (BhCliG S ℓ)
      (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (pc : PhaseCode) (XS : Env [P_sat.σ, (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q] → ℕ)
    (Inv : RAMSnapshot numRegs → P_sat.σ.denote → Prop)
    (tH : ℕ) (snap : RAMSnapshot numRegs) (s : P_sat.σ.denote) (gq : (BhCliGA S ℓ).Domain)
    (hCanS :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let J := adapterCompileIfaceR S ℓ w hw0
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      let eW := adapterWireIsoR S ℓ w hw0
      let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
        (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
      let nIO := sessionIOBound ℓ qep n
      GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
        (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) w (@sEnc (atomicSig ℓ X25519Pt) _)
        qcSpec.A (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle)
        (compReq E EC P_sat.handle)
        (fun ρ' => 35 * costAtS P_sat.handle ρ' + exactX qcSpec.A E EC P_sat.handle ρ')
        P_sat.handle)
    (hroomS :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      compReq E EC P_sat.handle ≤ pc.room)
    (hFB :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ ≤
      35 * costAtS P_sat.handle ρ + XS ρ)
    (hFitsS_s :
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A P_sat.handle ρ)
    (hQDom :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let J := adapterCompileIfaceR S ℓ w hw0
      let nIO := sessionIOBound ℓ qep n
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      WireQDom J qcSpec.A (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
        (wireEval P_sat.handle ρ))
    (hDsS :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let J := adapterCompileIfaceR S ℓ w hw0
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
      let nAns := sessionGameAnsBound ℓ qep n
      let ws := adapterWire S ℓ
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A pc
        (compilePhase w E EC pc P_sat.handle) (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + XS ρ) snap (ws.game.encQ gq) P_sat.handle ρ id
        (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq Inv)) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let nIO := sessionIOBound ℓ qep n
    RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
      (compilePhase w E EC pc P_sat.handle)
      tH ansW snap (BitCodec.encode gq) := by
  intro hw0 qcSpec E EC W ansW nIO
  let eW := adapterWireIsoR S ℓ w hw0
  let nAns := sessionGameAnsBound ℓ qep n
  let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
  have hCan := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
    (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
    (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pc P_sat.handle hCanS hroomS
    (35 * costAtS P_sat.handle ρ + XS ρ) tH snap (BitCodec.encode gq) ρ hFB id
    (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq Inv)
    hFitsS_s hQDom hDsS
  exact ramPhaseCanonQueriesWhere_congr_prog hCan rfl

private theorem abstract_cliHop1_handle_halts_canon_flat (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1AbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    let pH := compilePhase w E EC W0.rc.step P_sat.handle
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w (phaseFuel 35 W0.rc.step P_sat.handle) ks ws.game gq
      RAMPhaseHaltsStepAt W w pH tH 1 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out snap' =>
          out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            W0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pH tH ansW
        snap (BitCodec.encode gq) := by
  intro hw0 qcSpec E EC W0 nIO qDR qTot counts c_exec ks pH W ansW ws m rem snap s gq hm
    hremPos hremLe hsnapTch hInv hReach hlen tH
  let nAns := sessionGameAnsBound ℓ qep n
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H
  have ⟨hOps, hNodes, hSz, hU⟩ := h1
  have ⟨_, _, _, _, _, _, cIEq, cFEq⟩ := h2
  have ⟨_, _, hXbS, _, _⟩ := h3
  have ⟨_, hReachS⟩ := h4
  have ⟨_, hFitsS, _⟩ := h5
  have ⟨_, hQDomK, _⟩ := h6
  have ⟨hRespBits, _, hRespCli, _, _⟩ := h7
  let hw4 := hwFour hwWin
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let sc := adapterSampCodeR S ℓ w hw0
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
  let ρ := Env.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)
  obtain ⟨_, _, _, _, hReqS, _, _, hLayS, _⟩ :=
    cliHop1RC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmB := cliHop1Hm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hW_SS : NatWidthAt w Hm (cliNatTSS ℓ) := ⟨hw0, fits_mono hFitsRam hHmB⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hFitsS_s := hFitsS m s gq hm hReach hlen
  have hFitsS_aEnc : compFitsW w (aEnc ℓ X25519Pt) qcSpec.A P_sat.handle ρ :=
    compFitsW_congr_enc P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt) hFitsS_s
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  obtain ⟨_, hTotS, _, _, _, _⟩ := abstract_cliHop1_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  obtain ⟨hBud, hDsS⟩ := abstract_cliHop1_stepCore S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam
    P_sat Reach H m rem gq snap s hm hremPos hremLe hlen hInv hReach
  have hFuelS : W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) +
      W0.rc.step.tSuf + 1 ≤ tH :=
    hBud.trans (cliHop1FS_le_stepFuel_of S ℓ qep b qStart w n hwWin hℓ P_sat gq)
  let roomS := 3 + compReq E EC P_sat.handle
  let xS := Δ₀ + Δ₁
  let pcS := cliHandlePC S ℓ w X25519Pt hw4 FB roomS xS (compLen E EC P_sat.handle)
    (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hpcS : pcS = W0.rc.step := rfl
  have hLayS' : LayoutOK FB HB 3 roomS := hLayS
  have hroomS : compReq E EC P_sat.handle ≤ W0.rc.step.room :=
    (Nat.le_add_left _ W0.rc.step.dst).trans hReqS.1
  have hGenS_HT := compileComp_hop1_inst_okAt_onOHT hwWin qcSpec.A qcSpec.qc hqcHT hXbS
    hOps.2.1 hU.handle
  obtain ⟨hlBS, _, htimeS, hokS⟩ := compilePhase_compOKGHT_of_genOKCFHT pcS hGenS_HT
    (Nat.le_add_left _ 3)
  let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
  let hp_cur := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)
  let hp_next := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1)
  have htPre : W0.rc.step.tPre = bhQueryTD w n + 5 := rfl
  have htSuf : W0.rc.step.tSuf = 14 + (3 + 2 * cliNatTSS ℓ) := rfl
  have hfS : W0.fS gq = cliHop1FS S ℓ b qStart nIO gq := rfl
  have hStepHp := step_hp2Kind_bounds HB Δ_init Δ_fin hremPos hremLe
    (tB_le_of_phase_bud (tD := bhQueryTD w n) (step_bud_congr htPre.symm rfl htSuf.symm hfS.symm hBud))
  have hRespTS : ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer S ℓ w X25519Pt []).time
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq, v.1) + 5) ≤ cliNatTSS ℓ :=
    fun v hv => resp_tS_le_cliNatTSS (cliRespPairSer_tS_le S ℓ w X25519Pt gq v.1)
      (hRespBits (m + 1) s gq hReach hlen v hv)
  have hinGq : InOK w HB ((cliBhGame S ℓ).encQ gq) :=
    compNat_inOK hw0 hFitsNIO (hlen.trans (n_le_sessionIOBound ℓ qep n))
  have hTchS_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pH tH snap (BitCodec.encode gq)) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO :=
    touched_where_congr_pc_prog P_sat.handle hpcS
      (cliHandlePC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw4 RAMMacros.none
        qcSpec.A FB HB 3 roomS hp_cur hp_next Hm xS
        (compLen E EC P_sat.handle) (35 * costAtS P_sat.handle ρ + W0.XS ρ)
        (bhQueryTD w n) (cliNatTSS ℓ) hHmB _ hlBS P_sat.handle gq hRespTS hW_SS hLayS'
        hStepHp.1 hStepHp.2 snap hsnapTch hInv hinGq (bhQueryTD_mono hlen) (htimeS ρ)
        hFitsS_aEnc hokS tH)
  have hHaltS := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step P_sat.handle hTotS
    hroomS (35 * costAtS P_sat.handle ρ + W0.XS ρ) tH snap
    (BitCodec.encode gq) ρ le_rfl hFuelS le_rfl id
    (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq (W0.InvN m rem'))
    hFitsS_s hDsS hTchS_wire
    (fun out snap' =>
      out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
      BitCodec.encode gq ++ out =
        BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
      ∃ s', W0.InvN m rem' snap' s' ∧ W0.Reach m s')
    (fun out _ v hv hRel => by
      have hOutEq : out = @BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) := by
        have h1 := hRel.1
        rw [hRel.2.1] at h1
        dsimp only [id] at h1
        rw [← encode_bhCli_sigma_eq gq ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)] at h1
        exact List.append_cancel_left h1
      exact ⟨by rw [hOutEq]; exact hRespCli (m + 1) s gq hReach hlen v hv,
        hRel.1, v.2, hRel.2.2.2, hReachS m s hm hReach gq hlen v hv⟩)
  refine ⟨ramPhaseHaltsStepAt_of_haltsAt W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ)
      rfl rfl hHaltS (fun h => touched_wireIso eW ansW (fun hW0 => hTchS_wire hW0) h),
    ?_⟩
  have hEC : asmExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc concreteCompMapCfmCode = EC := rfl
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hwB : 23 * w + 30 ≤ 128 * 35 := hwB_35_arith hwWin.2
  have hqcCanK := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
    (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
    (fun g x _ ⟨hlenX, bq, hkq, hbs⟩ => by
      refine ⟨bq, hkq, ?_, ?_, hbs⟩
      · rw [hbs, List.length_cons] at hlenX; omega
      · rw [hbs, List.length_cons])
  have hCanSK : GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
      (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
      (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
      w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle)
      (compReq E EC P_sat.handle)
      (fun ρ' => 35 * costAtS P_sat.handle ρ' + exactX qcSpec.A E EC P_sat.handle ρ')
      P_sat.handle :=
    genCanonCF_congr_EC P_sat.handle hEC
      (asmCompileComp_canonAtOn_on E sc qcSpec.qc concreteCompMapCfmCode
        hExtOn hSampOK hqcCanK (concreteLoopCanonOK sc qcSpec.qc (le_refl 35))
        (by decide) hwB (compXB_congr_EC P_sat.handle hEC.symm hXbS) hOps.2.1 hU.handle)
  show RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
    (compilePhase w E EC W0.rc.step P_sat.handle) tH ansW snap (BitCodec.encode gq)
  generalize (tH : ℕ) = fuelH
  exact hop1_step_canon_kindMatch S ℓ qep w n hwWin hℓ P_sat W0.rc.step W0.XS (W0.InvN m rem')
    fuelH snap s gq hCanSK hroomS le_rfl hFitsS_s (hQDomK (m + 1) s gq hReach hlen) hDsS

private theorem abstract_cliHop1_handle_halts_canon (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1AbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    let pH := compilePhase w E EC W0.rc.step P_sat.handle
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w (phaseFuel 35 W0.rc.step P_sat.handle) ks ws.game gq
      RAMPhaseHaltsStepAt W w pH tH 1 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out snap' =>
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            W0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pH tH ansW
        snap (BitCodec.encode gq) := by
  dsimp only
  intro m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen
  obtain ⟨hHalt, hCan⟩ := abstract_cliHop1_handle_halts_canon_flat S ℓ qep b qStart qs w n hwWin hℓ
    hWC hFitsRam P_sat Reach H m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen
  generalize stepFuel w
    (phaseFuel 35 (cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach).rc.step P_sat.handle)
    [hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n), hop1KFuel1 (sessionIOBound ℓ qep n)]
    (adapterWire S ℓ).game gq = T at hHalt hCan ⊢
  exact ⟨ramPhaseHaltsStepAt_mono_post (MPrimGA ℓ X25519Pt + BhGA S ℓ) (fun _ _ h => h.2) hHalt,
    ramPhaseCanonQueriesWhere_mono (MPrimGA ℓ X25519Pt + BhGA S ℓ)
      (hop1OnlyBhQBufOK S ℓ (sessionIOBound ℓ qep n)) hCan
      (fun _ _ ⟨bq, _, hL, hR, hB⟩ => ⟨hR ▸ Nat.add_le_add_right hL 1, bq, hB⟩)⟩

private theorem abstract_cliHop1_finish_halts_canon (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1AbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let pF := compilePhase w E EC W0.rc.fin P_sat.finish
    let tF := phaseFuel 35 W0.rc.fin P_sat.finish
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    ∀ m rem snap s (bOut : Bool),
      m ≤ qTot → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      W0.InvN m rem snap s → W0.Reach m s →
      RAMPhaseHaltsStepAt W w pF tF 0 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
        snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pF tF ansW
        snap (BitCodec.encode bOut) := by
  intro hw0 qcSpec E EC W0 nIO qDR qTot counts c_exec pF tF W ansW m rem snap s bOut hm hremLe
    hsnapTch hInv hReach
  have ⟨h1, h2, h3, _, h5, h6, _⟩ := H
  have ⟨hOps, hNodes, hSz, hU⟩ := h1
  have ⟨_, _, _, _, _, _, cIEq, cFEq⟩ := h2
  have ⟨_, _, _, hXbF, hXbFLe⟩ := h3
  have ⟨_, _, hFitsF⟩ := h5
  have ⟨_, _, hQDomF⟩ := h6
  let J := adapterCompileIfaceR S ℓ w hw0
  let eW := adapterWireIsoR S ℓ w hw0
  let ws := adapterWire S ℓ
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
  obtain ⟨_, _, _, _, _, hReqF, _, _, hLayF⟩ :=
    cliHop1RC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmB := cliHop1Hm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hTSS_ge23 : 23 ≤ cliNatTSS ℓ := cliNatTSS_ge_23 ℓ
  have hW_SF : NatWidthAt w Hm 23 := natWidthAt_of_le hw0 hFitsRam hTSS_ge23 hHmB
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hFitsF_s := hFitsF m s bOut hm hReach
  have hFitsF_aEnc : compFitsW w (aEnc ℓ X25519Pt) qcSpec.A P_sat.finish
      (.cons s (.cons bOut .nil)) :=
    compFitsW_congr_enc P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt) hFitsF_s
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  obtain ⟨_, _, hTotF, _, _, hCanF⟩ := abstract_cliHop1_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  have hDsF := abstract_cliHop1_dsFin S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H
    m rem snap s bOut hm hremLe hInv hReach
  let roomF := 3 + compReq E EC P_sat.finish
  let pcF := compFinishPC ℓ w X25519Pt hw0 FB roomF 5000 (compLen E EC P_sat.finish) (w + 50) 23 3
  have hpcF : pcF = W0.rc.fin := rfl
  have hLayF' : LayoutOK FB HB 3 roomF := hLayF
  have hroomF : compReq E EC P_sat.finish ≤ W0.rc.fin.room :=
    (Nat.le_add_left _ W0.rc.fin.dst).trans hReqF.1
  have hGenF_HT := compileComp_hop1_inst_okOnHT hwWin qcSpec.A qcSpec.qc hqcHT hXbF hOps.2.2 hU.finish
  obtain ⟨hlBF, _, htimeF, hokF⟩ := compilePhase_compOKGHT_of_genOKCHT pcF hGenF_HT
    (Nat.le_add_left _ 3)
  have hHpFin : hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + Δ_fin ≤ Hm :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin
  have hinB : InOK w HB (BitCodec.encode bOut) :=
    compNat_inOK hw0 hFitsNIO (encode_bool_le_sessionIOBound ℓ qep n bOut)
  have hTchF_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pF tF snap (BitCodec.encode bOut)) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO :=
    touched_where_congr_pc_prog P_sat.finish hpcF
      (compFinishPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
        qcSpec.A FB HB 3 roomF
        (hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm 5000
        (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23
        (le_trans (Nat.add_le_add_left hTSS_ge23 Hm) hHmB)
        _ hlBF P_sat.finish hW_SF hLayF' hHpFin le_rfl le_rfl snap hsnapTch hInv
        (BitCodec.encode bOut) rfl hinB
        (le_trans (htimeF (.cons s (.cons bOut .nil))) (Nat.add_le_add_left (hXbFLe s bOut) _))
        hFitsF_aEnc hokF tF)
  have hDsF_bits : DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      W0.rc.fin pF (compLen E EC P_sat.finish)
      (35 * P_sat.finish.cost + W0.rc.fin.xMax) snap (BitCodec.encode bOut)
      P_sat.finish (.cons s (.cons bOut .nil)) id (fun p o => p.1 = BitCodec.encode o) :=
    desSerOKG_congr_pc_prog P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm hpcF
      (compFinishPC_desSerOKG_bits_at hw0 RAMMacros.none qcSpec.A FB HB 3 roomF
        (hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm 5000
        (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23 _ hlBF
        P_sat.finish hW_SF hLayF' hHpFin le_rfl le_rfl hInv hinB)
  have hHaltF := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.fin P_sat.finish hTotF
    hroomF (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF snap (BitCodec.encode bOut)
    (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (hXbFLe s bOut) _) le_rfl le_rfl id
    (fun p o => p.1 = BitCodec.encode o) hFitsF_s hDsF_bits hTchF_wire
    (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
    (fun out _ v _ hRel => ⟨v, [], by change out = BitCodec.encode v at hRel; rw [hRel]; cases v <;> rfl⟩)
  refine ⟨ramPhaseHaltsStepAt_of_haltsAt W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ)
      rfl rfl hHaltF (fun h => touched_wireIso eW ansW (fun hW0 => hTchF_wire hW0) h),
    ?_⟩
  have hCanPhaseF := ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A (hop1DomPred S ℓ w nIO hw0)
    (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.fin P_sat.finish hCanF hroomF
    (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF snap (BitCodec.encode bOut)
    (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (hXbFLe s bOut) _) id
    (fun p o => ws.cOut.decodeOut p.1 = o)
    hFitsF_s (hQDomF s bOut) hDsF
  exact ramPhaseCanonQueriesWhere_congr_prog hCanPhaseF rfl

/-- Core assembly of `CliHop1PhaseResidualOKOf` over an **abstract** `(P_sat, Reach)`, so kernel
checking is `O(1)` in the AST size of `cliAdapterHop1PureSat`. -/
private theorem abstract_cliHop1PhaseResidualOKOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : Hop1AbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    CliHop1PhaseResidualOKOf S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ)
      P_sat (cliHop1PhaseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach) := by
  have ⟨h1, h2, h3, h4, h5, _, _⟩ := H
  have ⟨_, hNodes, hSz, hU⟩ := h1
  have ⟨_, _, _, _, _, _, cIEq, cFEq⟩ := h2
  have ⟨hXbI, hXbILe, hXbS, hXbF, hXbFLe⟩ := h3
  have ⟨hReachI, hReachS⟩ := h4
  have ⟨hFitsI, hFitsS, hFitsF⟩ := h5
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  obtain ⟨hCapsI, hCapsS, hCapsF, hReqI, hReqS, hReqF, _, _, _⟩ :=
    cliHop1RC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  exact ⟨hCapsI, hCapsS, hCapsF, hReqI, hReqS, hReqF,
    cliHop1_of_tInit_add_tFin_le S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq,
    hReachI, hReachS, hXbI, hXbILe, hXbS, hXbF,
    fun _ _ _ s bOut _ _ _ _ => hXbFLe s bOut,
    hFitsI,
    fun m _ gq _ s hm _ _ hlen _ hR => hFitsS m s gq hm hR hlen,
    fun m _ _ s bOut hm _ _ hR => hFitsF m s bOut hm hR,
    fun gq _ => cliHop1FS_le_stepFuel_of S ℓ qep b qStart w n hwWin hℓ P_sat gq,
    abstract_cliHop1_dsInit S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H,
    abstract_cliHop1_stepCore S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H,
    abstract_cliHop1_dsFin S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H,
    abstract_cliHop1_init_halts_canon S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H,
    abstract_cliHop1_handle_halts_canon S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H,
    abstract_cliHop1_finish_halts_canon S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H⟩

private theorem cliHop1_sub1 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hq192 : qStart < 2 ^ 192) :
    Hop1Sub1 S ℓ w hwWin (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) :=
  let ⟨hOps, hNodes, hSz⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b (hwPos hwWin) hq192
  ⟨hOps, hNodes, hSz, cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w (hwPos hwWin)⟩

private theorem cliHop1_sub2 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) :
    Hop1Sub2 S ℓ b qStart w hwWin (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) :=
  let ⟨sI, sH, sF, qI, qH, qF⟩ := cliAdapterHop1PureSat_simple_and_queries S ℓ b qStart w (hwPos hwWin)
  let ⟨cI, _, cF, _⟩ := cliAdapterHop1PureSat_exact_metrics S ℓ b qStart w (hwPos hwWin)
  ⟨sI, sH, sF, qI, qH, qF, cI, cF⟩

private theorem cliHop1_sub3 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    Hop1Sub3 S ℓ w hwWin hℓ (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) :=
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let hA := cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)
  ⟨hop1_compXB_init S ℓ b qStart w hwWin hA qcSpec.qc,
   hop1_exactX_init_le S ℓ b qStart w hwWin hA qcSpec.qc,
   hop1_compXB_handle S ℓ b qStart w hwWin hA qcSpec.qc,
   hop1_compXB_finish S ℓ b qStart w hwWin hA qcSpec.qc,
   hop1_exactX_finish_le S ℓ b qStart w hwWin hA qcSpec.qc⟩

private theorem cliHop1_sub4 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    Hop1Sub4 S ℓ (b.q_total + qStart + qDR) w n hwWin hℓ
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
      (Hop1Reach S ℓ b qStart w (hwPos hwWin)) :=
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let hA := cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)
  ⟨hop1Reach_init S ℓ b qStart w (b.q_total + qStart + qDR) hwWin qcSpec.A,
   hop1Reach_step S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA⟩

private theorem cliHop1_sub5 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    Hop1Sub5 S ℓ (b.q_total + qStart + qDR) w n hwWin hℓ
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
      (Hop1Reach S ℓ b qStart w (hwPos hwWin)) :=
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let hA := cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)
  ⟨hop1_compFitsW_init S ℓ b qStart w hwWin qcSpec.A,
   hop1_compFitsW_handle S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
   hop1_compFitsW_finish S ℓ b qStart w hwWin (qTot := b.q_total + qStart + qDR) qcSpec.A⟩

private theorem cliHop1_sub6 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    Hop1Sub6 S ℓ qep w n hwWin hℓ
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
      (Hop1Reach S ℓ b qStart w (hwPos hwWin)) :=
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let hA := cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)
  let nIO := sessionIOBound ℓ qep n
  ⟨hop1_wireQDom_init S ℓ b qStart w nIO (hwPos hwWin) qcSpec.A,
   @hop1_wireQDom_handle_kindMatch S ℓ qep b qStart qDR w n hwWin hS hℓ hWC qcSpec.A hA,
   hop1_wireQDom_finish S ℓ b qStart w nIO (hwPos hwWin) qcSpec.A⟩

private theorem cliHop1_sub7 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    Hop1Sub7 S ℓ qep b qStart w n hwWin hℓ
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
      (Hop1Reach S ℓ b qStart w (hwPos hwWin)) :=
  let hA := cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)
  let hQXQ := cliHop1QueryCodeTotal_xq_bounds S ℓ w hwWin
  ⟨hop1_resp_bits_le S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
   hop1_resp_bits_le_ansBound S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
   hop1_resp_bits_le_cliBudget S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
   hop1_step_budget_kind0 S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQXQ,
   hop1_step_budget_kind1 S ℓ qep b qStart w n hwWin hA hQXQ⟩

private theorem cliHop1_abstractSpec (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    Hop1AbstractSpec S ℓ qep b qStart qDR w n hwWin hℓ
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
      (Hop1Reach S ℓ b qStart w (hwPos hwWin)) :=
  have hq192 : qStart < 2 ^ 192 :=
    lt_of_le_of_lt hWC.1 (Nat.pow_lt_pow_right (by decide) (sub2_lt_192 hwWin.2))
  ⟨cliHop1_sub1 S ℓ b qStart w hwWin hS hq192,
   cliHop1_sub2 S ℓ b qStart w hwWin,
   cliHop1_sub3 S ℓ b qStart w hwWin hℓ,
   cliHop1_sub4 S ℓ qep b qStart qDR w n hwWin hS hℓ hWC,
   cliHop1_sub5 S ℓ qep b qStart qDR w n hwWin hS hℓ hWC,
   cliHop1_sub6 S ℓ qep b qStart qDR w n hwWin hS hℓ hWC,
   cliHop1_sub7 S ℓ qep b qStart qDR w n hwWin hS hℓ hWC⟩

/-- **Unified `CliHop1PhaseResidual` constructor (`cliHop1PhaseResidualInst`)**:
instantiates `CliHop1PhaseResidual` under `Hop1WidthCore` and `Fits w (ramTime c_exec qTot nIO)`,
covering **both** the general `RAMWidthOK` regime AND Regime A `w = 64, n = 2 ^ 20, q_total = 2 ^ 24`. -/
noncomputable def cliHop1PhaseResidualInst (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (sessionIOBound ℓ qep n))) :
    CliHop1PhaseResidual S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) where
  w0 := cliHop1PhaseWitness S ℓ qep b qStart qs w n hwWin hℓ
  ok := abstract_cliHop1PhaseResidualOKOf S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (Hop1Reach S ℓ b qStart w (hwPos hwWin))
    (cliHop1_abstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ hWC)

/-- Direct `CliHop1PhaseResidual` constructor under the `CompiledCliHop1ForNative` hypothesis
`RAMWidthOK w (16 * ramTime c_exec qTot nIO) nIO`. -/
noncomputable def cliHop1PhaseResidual_of_ramWidthOK (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    CliHop1PhaseResidual S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) :=
  cliHop1PhaseResidualInst S ℓ qep b qStart qs w n hwWin hS hℓ
    (hop1WidthCore_of_ramWidthOK hwWin hW) (fits_ramTime_of_ramWidthOK hW)

/-- Strengthened handle-phase halting + kind-preserving canonical-query theorem for
`cliHop1PhaseResidual_of_ramWidthOK` (exposes `out.length ≤ nAns` and `hop1KindMatchQBufOK`
for flat Bank-`0..3` CLI 2-stage Session linking). -/
theorem cliHop1_handle_halts_canon_flat (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let W := MPrimGA ℓ X25519Pt + BhGA S ℓ
    let ansW := ansBudgetSum (W₁ := MPrimGA ℓ X25519Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ)
    let ws := adapterWire S ℓ
    ∀ m rem snap s (gq : (BhCliGA S ℓ).Domain),
      m < qTot → 0 < rem (bhQueryKind gq) → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO) →
      H.w0.InvN (m + 1) rem snap s → H.w0.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
      RAMPhaseHaltsStepAt W w R₁.handleP tH 1 H.w0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO)
        (fun out snap' =>
          out.length ≤ cliGameAnsBudget S ℓ qep gq ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', H.w0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            H.w0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) R₁.handleP tH ansW
        snap (BitCodec.encode gq) :=
  let hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  abstract_cliHop1_handle_halts_canon_flat S ℓ qep b qStart qs w n hwWin hℓ hWC
    (fits_ramTime_of_ramWidthOK hW)
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (Hop1Reach S ℓ b qStart w (hwPos hwWin))
    (cliHop1_abstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ hWC)

/-- Concrete wrapper of `hop1_resp_bits_le_cliBudget` against the opaque
`cliHop1PhaseResidual_of_ramWidthOK` witness `H.w0.Reach` and `cliHop1QueryCodecSpecTotal`. -/
theorem cliHop1_resp_bits_le_cliBudget (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    ∀ (m : ℕ) (s : (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).σ.denote)
      (gq : (BhCliGA S ℓ).Domain),
      H.w0.Reach m s →
      (BitCodec.encode gq).length ≤ n →
      ∀ v ∈ gsupp (adapterCompileIfaceR S ℓ w (hwPos hwWin))
          (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
          (wireEval (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).handle
            (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))),
        (@BitCodec.encode ((BhCliGA S ℓ).Range gq)
          (_root_.MainSecurity.OracleRangeCodec.codec gq)
          ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)).length ≤
          cliGameAnsBudget S ℓ qep gq :=
  hop1_resp_bits_le_cliBudget S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ
    (hop1WidthCore_of_ramWidthOK hwWin hW) (cliHop1AnsPred_bounds S ℓ w (hwPos hwWin))

private theorem wideBits_const_le_390_hop1 {N : ℕ} (r : Fin numRegs) {v : ℕ} (hv : v ≤ 2 ^ 193) :
    Computational.Proofs.WordRAM.Compile.CodeSize.wideBits N (_root_.MainSecurity.RAMInstr.const r v) ≤ 390 := by
  have hr : r.val < 16 := by simpa [numRegs] using r.isLt
  have h16 : 16 ≤ 2 ^ 193 := by norm_num
  have hfm : Computational.Proofs.WordRAM.Compile.CodeSize.fmax
      (_root_.MainSecurity.RAMInstr.const r v) ≤ 2 ^ 193 := by
    dsimp only [Computational.Proofs.WordRAM.Compile.CodeSize.fmax]; omega
  have h193 : _root_.MainSecurity.natFieldBits (2 ^ 193) = 390 := by
    simpa using Computational.Proofs.WordRAM.Compile.DescBits.natFieldBits_two_pow 193
  exact (Computational.Proofs.WordRAM.Compile.CodeSize.wideBits_le N _).trans
    ((Computational.Proofs.WordRAM.Compile.DescBits.natFieldBits_mono hfm).trans (by omega))

private theorem wideBits_const_zero_of_le_hop1 {N : ℕ} (h15 : 15 ≤ N) (r : Fin numRegs) {v : ℕ}
    (hv : v ≤ N) :
    Computational.Proofs.WordRAM.Compile.CodeSize.wideBits N (_root_.MainSecurity.RAMInstr.const r v) = 0 := by
  have hr : r.val < 16 := by simpa [numRegs] using r.isLt
  dsimp only [Computational.Proofs.WordRAM.Compile.CodeSize.wideBits,
    Computational.Proofs.WordRAM.Compile.CodeSize.fmax]
  exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) hv) h

private theorem cliHop1RC_of_caps27 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (hNodes : compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000)
    (hlI : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.init ≤ 2 ^ 24)
    (hlH : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.handle ≤ 2 ^ 24)
    (hlF : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc) P_sat.finish ≤ 2 ^ 24) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let rc := cliHop1RC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.init.pre +
        Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
      (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧
      rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 27) ∧
    (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.step.pre +
        Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
      (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧
      rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 27) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.fin.pre +
        Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
      (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧
      rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 27) := by
  intro hw0 qcSpec E EC rc
  have hw192 : w ≤ 192 := hwWin.2
  have hlI' : compLen E EC P_sat.init ≤ 2 ^ 24 := hlI
  have hlH' : compLen E EC P_sat.handle ≤ 2 ^ 24 := hlH
  have hlF' : compLen E EC P_sat.finish ≤ 2 ^ 24 := hlF
  have h15 : 15 ≤ (2 : ℕ) ^ 27 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 27 := by norm_num
  have hw27 : w ≤ 2 ^ 27 := hw192.trans (by norm_num)
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := le_trans (by omega : 9 * ℓ + 2 ≤ 9000002) (by norm_num)
  have nIO_lt : sessionIOBound ℓ qep n < 2 ^ 192 :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (by omega))
  have hFB193 : compNatFB (sessionIOBound ℓ qep n) ≤ 2 ^ 193 := by
    dsimp only [compNatFB]
    have : (8 : ℕ) < 2 ^ 192 := by norm_num
    have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  have hHB193 : compNatHB (sessionIOBound ℓ qep n) ≤ 2 ^ 193 := by
    dsimp only [compNatHB]
    have : (756000016 : ℕ) < 2 ^ 192 := by norm_num
    have h2 : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
    omega
  obtain ⟨hER, _, _⟩ := hop1EMF_extBounds_193 ℓ w hwWin.1 hw192 h9ell
  have hscR : SampR 7 (adapterSampCodeR S ℓ w hw0) := atomicSampCodeR_R hw0 (by decide) rfl
  have rI : compReq E EC P_sat.init ≤ 7 * compNodes P_sat.init :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (le_refl 7) hER hscR qcSpec.qc_r P_sat.init
  have rS : compReq E EC P_sat.handle ≤ 7 * compNodes P_sat.handle :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (le_refl 7) hER hscR qcSpec.qc_r P_sat.handle
  have rF : compReq E EC P_sat.finish ≤ 7 * compNodes P_sat.finish :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (le_refl 7) hER hscR qcSpec.qc_r P_sat.finish
  have hInitPC := natInitPC_size_wide (S := atomicSig ℓ X25519Pt) (N₀ := 2 ^ 27)
    (enc := aEnc ℓ X25519Pt) hw0 h15 hw27
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n))
    (3 + compReq E EC P_sat.init) 50000 (compLen E EC P_sat.init) (w + 25) 10
    (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w []) (dst := 3) (by norm_num)
    (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, unitSerA_len_eq]; omega)
  rw [unitLayA_phaseDesLen, unitSerA_len_eq] at hInitPC
  have hFinPC := natFinishPC_size_wide (S := atomicSig ℓ X25519Pt) (N₀ := 2 ^ 27)
    (enc := aEnc ℓ X25519Pt) hw0 h15 hw27
    (compNatFB (sessionIOBound ℓ qep n))
    (3 + compReq E EC P_sat.finish) 5000 (compLen E EC P_sat.finish) (w + 50) 23
    (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []) (dst := 3) (by norm_num)
    (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, boolSerA_len_eq]; omega)
  rw [boolLayA_phaseDesLen, boolSerA_len_eq] at hFinPC
  have hsL := bhRespPairSer_len_le S ℓ w X25519Pt (π := []) (by simp)
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hStepPC := compHandlePC_size_wide S ℓ w (2 ^ 27) X25519Pt (hwFour hwWin) h512 hw27
    (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.handle)
    (hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) + hop1KFuel1 (sessionIOBound ℓ qep n))
    (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) (dst := 3) (by norm_num)
    (by rw [hbhLen]; omega)
  have hStepLen : (compHandlePC S ℓ w X25519Pt (hwFour hwWin) (compNatFB (sessionIOBound ℓ qep n))
        (3 + compReq E EC P_sat.handle)
        (hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) + hop1KFuel1 (sessionIOBound ℓ qep n))
        (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3).pre.length +
      (compHandlePC S ℓ w X25519Pt (hwFour hwWin) (compNatFB (sessionIOBound ℓ qep n))
        (3 + compReq E EC P_sat.handle)
        (hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) + hop1KFuel1 (sessionIOBound ℓ qep n))
        (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3).suf.length ≤ 15266 := by
    simp only [compHandlePC, List.length_append,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.bhQueryDesCode_length,
      Computational.Proofs.WordRAM.Compile.Phase.stStoreCode,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.pairQLoadCode_length,
      Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.natSerSufS_length,
      List.length_cons, List.length_nil]
    omega
  have hHBw := wideBits_const_le_390_hop1 (N := 2 ^ 27)
    Computational.Proofs.WordRAM.Compile.Interface.regHp hHB193
  have hFBw := wideBits_const_le_390_hop1 (N := 2 ^ 27)
    Computational.Proofs.WordRAM.Compile.Interface.regFp hFB193
  have h8ell : Computational.Proofs.WordRAM.Compile.CodeSize.wideBits (2 ^ 27)
      (_root_.MainSecurity.RAMInstr.const Computational.Proofs.WordRAM.Compile.MacroWord.Nav.rN
        (8 * ℓ)) = 0 :=
    wideBits_const_zero_of_le_hop1 h15 _ (by omega)
  have hrcI : rc.init = Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC hw0
      (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n))
      (3 + compReq E EC P_sat.init) 50000 (compLen E EC P_sat.init) (w + 25) 10
      (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w) 3 := rfl
  have hrcS : rc.step = compHandlePC S ℓ w X25519Pt (hwFour hwWin)
      (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.handle)
      (hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) + hop1KFuel1 (sessionIOBound ℓ qep n))
      (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3 :=
    cliHandlePC_eq_compHandlePC S ℓ w X25519Pt (hwFour hwWin)
      (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.handle)
      (hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) + hop1KFuel1 (sessionIOBound ℓ qep n))
      (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hrcF : rc.fin = Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC hw0
      (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.finish) 5000
      (compLen E EC P_sat.finish) (w + 50) 23
      (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w) 3 := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hrcI]; have := hInitPC.1; omega
  · rw [hrcI, hInitPC.2.1]; omega
  · rw [hrcI]; exact fun k hk => (hInitPC.2.2 k hk).trans (by norm_num)
  · change 3 + compReq E EC P_sat.init ≤ 2 ^ 27; omega
  · rw [hrcS]; exact hStepLen
  · rw [hrcS, hStepPC.2.1, h8ell]; omega
  · rw [hrcS]; exact fun k hk => (hStepPC.2.2.1 k hk).trans (by norm_num)
  · change 3 + compReq E EC P_sat.handle ≤ 2 ^ 27; omega
  · rw [hrcF]; have := hFinPC.1; omega
  · rw [hrcF, hFinPC.2.1]; omega
  · rw [hrcF]; exact fun k hk => (hFinPC.2.2 k hk).trans (by norm_num)
  · change 3 + compReq E EC P_sat.finish ≤ 2 ^ 27; omega

/-- Tight `N = 2 ^ 27` `PhaseCode` framing bounds on
`(cliHop1PhaseResidual_of_ramWidthOK ...).w0.rc`: exact framing lengths
(`init ≤ 39`, `step ≤ 15266`, `fin ≤ 63`), `wideSum (2 ^ 27)` (`≤ 780`, `≤ 390`, `≤ 390`),
`offs ≤ 2 ^ 27`, and `dst + compReq ≤ 2 ^ 27`. -/
theorem cliHop1PhaseResidual_of_ramWidthOK_rc_caps27 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    (hlI : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).init ≤ 2 ^ 24)
    (hlH : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).handle ≤ 2 ^ 24)
    (hlF : compLen (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).finish ≤ 2 ^ 24) :
    let rc := (cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.rc
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.init.pre +
        Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
      (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧
      rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 27) ∧
    (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.step.pre +
        Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
      (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧
      rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 27) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
      Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.fin.pre +
        Computational.Proofs.WordRAM.Compile.CodeSize.wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
      (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧
      rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 27) := by
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  have hq192 : qStart < 2 ^ 192 :=
    lt_of_le_of_lt hWC.1 (Nat.pow_lt_pow_right (by decide) (sub2_lt_192 hwWin.2))
  obtain ⟨_, hNodes, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b (hwPos hwWin) hq192
  exact cliHop1RC_of_caps27 S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ hWC
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)) hNodes hlI hlH hlF

end PhaseResidualInst

end Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
