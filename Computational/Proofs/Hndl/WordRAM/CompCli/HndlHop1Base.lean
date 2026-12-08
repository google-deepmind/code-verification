/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile -- proof-setup: allow-public-import hop1KindMatchQBufOK appears in exported handle_halts_canon_flat theorem
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst -- proof-setup: allow-public-import CliHop1PhaseResidual and cliHop1Transducer appear in exported definitions
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal -- proof-setup: allow-public-import cliHop1QueryCodecSpecTotal appears in exported signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers -- proof-setup: allow-public-import compNatHB appears in exported invariant preservation theorem
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in exported tight relocation bound
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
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
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Ring

/-!
# Additive Transparent-Invariant Base Residual for the Hop-1 CLI Adapter (`HndlHop1Base`)

Constructs `hndlHop1BaseResidual : CliHop1PhaseResidual ...` read-only from the existing
`CliHop1Inst`/`CliHop1PureBounds`/`CliHop1QueryTotal`/`CliHop1Touched`/`CliHop1TouchedAt`
theorems (with zero edits to `Computational/Proofs/WordRAM/**`), and exports the exact
propositional lemmas needed by `HndlHop1Wrap`:

1. `hndlHop1Base_sMem_eq`: `(hndlHop1BaseResidual ...).w0.S_mem = ramTime c_exec qTot nIO`.
2. `hndlHop1Base_invN_preserved_of_lowMem`: preserves `InvN` (`NatInv2Kind`) and `Reach`
   (`Hop1Reach`) when a prologue gadget leaves registers `0..15` and heap memory
   `≥ compNatHB nIO` untouched while decrementing `rem (bhQueryKind gq)` by `1`.
3. `hndlHop1Base_handle_halts_canon_flat`: handle-phase halting + `out.length ≤ nAns` +
   `hop1KindMatchQBufOK` for `cliHop1Transducer ... (hndlHop1BaseResidual ...)`.
4. `hndlHop1Base_relocBitsTight_le`: sharp `relocTransducer1BitsTight ≤ 126,500,000` and
   exact phase length bounds (`initP ≤ 340`, `handleP ≤ 91267`, `finishP ≤ 114`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum
  natFieldBits nativeWire ramInstrBits ramProgramBits ramQueryIOK ramRunPhase ramTime ramTime0
  ramTimeK runnerIOK stepFuel)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (bhKindCounts bhQueryKind cliGameSmSpec)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA MPrimGA cliAdapterStepCostMin mprimAnsBudget
  sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG adapterWire cliBhGame)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty atomicPureOps atomicSig)
open Computational.Proofs.E2E.Dsl.CliAdapterCosted (finish_cost_cliToModelAdapterProg
  init_cost_cliToModelAdapterProg)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteCompileComp_canonOn_on
  concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonCF WireQDom asmCompileComp_canonAtOn_on
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes fmax wideBits wideSum
  wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExtWOp RedOps compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  compilePhase_length phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compileRedB desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW SampCode SampL SampR
  asmExtCodeC compReq_concreteExtCodeC_le_nodes concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr gsupp numRegs regHp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regSt)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (ramProgramBits16_le)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  ramRunHaltsAt_mono_post)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliAdapterHop1PureSat_simple_and_queries
  hop1KindMatchQBufOK)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (CliHop1PhaseResidual CliHop1PhaseResidualOKOf
  CliHop1PhaseWitness Hop1StepRelCanon NoSamples adapterCompileIfaceR adapterSampCodeR adapterWireIsoR
  cliAdapterHop1PureSat cliAdapterHop1PureSat_exact_metrics cliAdapterHop1PureSat_queriesIn_active
  cliAdapterHop1PureSat_static_bounds cliHop1Transducer e2eBhAdapterCodecSat hop1ActiveTag hop1EMF
  hop1EMF_extBounds_193 hop1EMF_extOKOn hop1ExtraTbl hop1KFuel0 hop1KFuel1 hop1OnlyBhQBufOK
  hop1PureOpOK hop1_split_cost_le_two_stepCostMin pureAdapterRedOf qStart_and_width_bounds)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (Hop1Reach Hop1WidthCore cliNatTSS
  hop1DomPred hop1KindMatchDomPred hop1Reach_init hop1Reach_step hop1WidthCore_of_ramWidthOK
  hop1_compFitsW_finish hop1_compFitsW_handle hop1_compFitsW_init hop1_compXB_finish
  hop1_compXB_handle hop1_compXB_init hop1_exactX_finish_le hop1_exactX_init_le hop1_resp_bits_le
  hop1_resp_bits_le_ansBound hop1_step_budget_kind0 hop1_step_budget_kind1 hop1_wireQDom_finish
  hop1_wireQDom_handle hop1_wireQDom_handle_kindMatch hop1_wireQDom_init)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalGenOKCF compFinishPC_desSerOKG_at
  compFinishPC_touched_where_at compInitPC_desSerOK_at compInitPC_touched_where_at
  desSerOKG_totalGenOKCF_halts_wireIso simpleComp_totalGenOKCF)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (SimpleComp
  cliHop1AnsPred_bounds cliHop1QueryCodeTotal cliHop1QueryCodeTotal_canonOn_inst
  cliHop1QueryCodeTotal_okOnHT_inst cliHop1QueryCodeTotal_totalOn_inst
  cliHop1QueryCodeTotal_xq_bounds cliHop1QueryCodecSpecTotal)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc (cliAdapterHop1Prog_tight_bounds
  cliAdapterHop1PureSat_tight_eq cliHop1QueryCodeTotal_queryW_27 compLen_hop1_le
  compileComp_genW_op_noSamples hop1EMF_extWOp_27 hop1OpLen hop1OpW hop1TagLen tightCompLen)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched (cliHandlePC cliRespPairSer
  cliRespPairSer_tS_le compileComp_hop1_okAt_onOHT compileComp_hop1_okOnHT
  compilePhase_compOKGHT_of_genOKCFHT compilePhase_compOKGHT_of_genOKCHT hop1WireShortAns
  shortAnsNonemptyAt_hop1_uncond touched_wireIso cliHandlePC_touched_where_at
  cliHandle_dsStep_strong_at)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliAdapterHop1Handle cliAdapterHop1Prog
  cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryDesLen bhQueryTD
  bhQueryTD_mono bhRespPairSer_len_le boolLayA boolLayA_layEnc boolLayA_layMaxK boolLayA_layOK
  boolLayA_noList boolLayA_phaseDesLen boolSerA boolSerA_bits boolSerA_time compFinishPC compHandlePC
  compHandlePC_size_wide compInitPC pcCaps_of_bhPhase_wide sp_boolSerA sp_unitSerA unitLayA
  unitLayA_layMaxK unitLayA_noList unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt PlainGen QueryCountsOK
  compileComp_concreteExtCodeC_counts plainExt_compFullEMFInst plainExt_loopBase
  plainGen_atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (codeQueryNS keyIndChalSer
  keyIndRespDesCode nwSerCodeS qSeg1S zeroLenGuardBlk)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isPlainInstr
  plainProg_append plainProg_cons plainProg_counts_zero progHaltCount progHaltCount_append
  progMacroCount progMacroCount_append progQueryCount progQueryCount_append)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compLen_concreteExtCodeC_le_nodes_size_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK compNat_layoutOK_of_req_le two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compFullTbl compUnInl)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats (advHaltSitesAux_length_eq_progHaltCount
  advQH_sum_le_length advQuerySitesAux_length_eq_progQueryCount relocTransducer1BitsTight_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel withKindFuels)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natFinishPC_size_wide natInitPC_size_wide
  pcCaps_of_init_wide pcCaps_of_step_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind NatInvAt NatWidthAt hp2Kind
  hp2Kind_mono hp2Kind_step_nonzero hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)

/-! ## §1. Concrete `RedCode`, `PCCaps`, `LayoutOK`, and Heap Ceiling -/

section ConcreteRC

private noncomputable def baseRC_of (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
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

private theorem cliHandlePC_eq_compHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD tS dst : ℕ) :
    cliHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst =
      compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst := rfl

private theorem pccaps_mono_cP {N₀ c₁ c₂ : ℕ} {pc : PhaseCode} (h : PCCaps N₀ c₁ pc)
    (hc : c₁ ≤ c₂) : PCCaps N₀ c₂ pc := ⟨h.1.trans hc, h.2⟩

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
    lI ≤ 16384 * 100000 + 50000 ∧ lS ≤ 16384 * 100000 + 50000 ∧ lF ≤ 16384 * 100000 + 50000 ∧
    3 + rI ≤ 2 ^ 193 ∧ 3 + rI ≤ 7 * 108000000 ∧
    3 + rS ≤ 2 ^ 193 ∧ 3 + rS ≤ 7 * 108000000 ∧
    3 + rF ≤ 2 ^ 193 ∧ 3 + rF ≤ 7 * 108000000 := by
  have : 3 + 7 * 100000 ≤ (2 : ℕ) ^ 193 := by norm_num
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem baseRC_of_pccaps_and_layout (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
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
    let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    PCCaps (2 ^ 193) 16384 rc.init ∧ PCCaps (2 ^ 193) 16384 rc.step ∧ PCCaps (2 ^ 193) 16384 rc.fin ∧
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
  have rI : compReq E EC P_sat.init ≤ 7 * compNodes P_sat.init :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (le_refl 7) hER hscR qcSpec.qc_r P_sat.init
  have rS : compReq E EC P_sat.handle ≤ 7 * compNodes P_sat.handle :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      (le_refl 7) hER hscR qcSpec.qc_r P_sat.handle
  have rF : compReq E EC P_sat.finish ≤ 7 * compNodes P_sat.finish :=
    compReq_concreteExtCodeC_le_nodes E (adapterSampCodeR S ℓ w hw0) qcSpec.qc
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
    bhKindCounts b qStart qDR 0 ≤ b.q_total + qStart + qDR := by dsimp [bhKindCounts]; omega

private theorem bhKindCounts_one_le (b : QueryBudget) (qStart qDR : ℕ) :
    bhKindCounts b qStart qDR 1 ≤ b.q_total + qStart + qDR := by dsimp [bhKindCounts]; omega

private theorem hm_ramTime_arith {w ci cf ci0 cf0 hc c0 c1 qStart qTot c_exec nIO tss : ℕ}
    (hw : w ≤ 192) (hci : ci ≤ 24) (hcf : cf ≤ 4) (htss : tss < 6000000000)
    (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) (hc0 : c0 ≤ qTot) (hc1 : c1 ≤ qTot) (hqS : qStart ≤ qTot)
    (hSplit : (ci0 + cf0) + c0 * hc + c1 * 200 ≤ 2 * c_exec) :
    ((nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
      c0 * (16384 * hc + 600 * (nIO + 1)) +
      c1 * (16384 * 200 + 380 * (nIO + 1)) +
      ((w + 50) + (35 * cf + 5000))) + tss + qStart ≤
      65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [h28] at hnIO
  have hBase : (nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
      ((w + 50) + (35 * cf + 5000)) + tss ≤ 1024 * (nIO + 1) := by omega
  have hCost : 16384 * (c0 * hc + c1 * 200) ≤ 65536 * c_exec := by omega
  have hIO : (c0 * 600 + c1 * 380) * (nIO + 1) + qStart ≤ 1024 * (qTot * (nIO + 1)) := by
    have hq : c0 * 600 + c1 * 380 + qStart ≤ 1024 * qTot := by omega
    have hqS' : qStart ≤ qStart * (nIO + 1) := Nat.le_mul_of_pos_right qStart (Nat.succ_pos nIO)
    calc (c0 * 600 + c1 * 380) * (nIO + 1) + qStart
        ≤ (c0 * 600 + c1 * 380) * (nIO + 1) + qStart * (nIO + 1) := Nat.add_le_add_left hqS' _
      _ = (c0 * 600 + c1 * 380 + qStart) * (nIO + 1) := (Nat.add_mul _ _ _).symm
      _ ≤ (1024 * qTot) * (nIO + 1) := Nat.mul_le_mul_right (nIO + 1) hq
      _ = 1024 * (qTot * (nIO + 1)) := by ring
  have hLHS : ((nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
      c0 * (16384 * hc + 600 * (nIO + 1)) +
      c1 * (16384 * 200 + 380 * (nIO + 1)) +
      ((w + 50) + (35 * cf + 5000))) + tss + qStart =
      16384 * (c0 * hc + c1 * 200) +
      ((nIO + 756000016) + ((w + 25) + (35 * ci + 50000)) +
        ((w + 50) + (35 * cf + 5000)) + tss) +
      ((c0 * 600 + c1 * 380) * (nIO + 1) + qStart) := by ring
  have hRHS : 65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 =
      65536 * c_exec + 1024 * (nIO + 1) + 1024 * (qTot * (nIO + 1)) + 1024 := by ring
  rw [hLHS, hRHS]; omega

private theorem baseHm_of_add_tSS_add_qStart_le_ramTime (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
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
    Hm + cliNatTSS ℓ + qStart ≤ ramTime c_exec qTot nIO := by
  intro nIO qTot counts c_exec HB Δ_init Δ₀ Δ₁ Δ_fin Hm
  have hcI24 : P_sat.init.cost ≤ 24 :=
    cIEq.trans_le (init_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)
  have hcF4 : P_sat.finish.cost ≤ 4 :=
    cFEq.trans_le (finish_cost_cliToModelAdapterProg (S := S) (ℓ := ℓ) x25519DecT x25519EncT)
  dsimp only [Hm, hp2Kind, HB, compNatHB, Δ_init, Δ₀, hop1KFuel0, Δ₁, hop1KFuel1, Δ_fin,
    ramTime, ramTimeK, ramQueryIOK, ramTime0]
  exact hm_ramTime_arith hwWin.2 hcI24 hcF4 (cliNatTSS_lt_6e9 hℓ)
    (two_pow_28_le_sessionIOBound ℓ qep n) (bhKindCounts_zero_le b qStart qDR)
    (bhKindCounts_one_le b qStart qDR) (by omega)
    (hop1_split_cost_le_two_stepCostMin S ℓ b qStart qDR)

private theorem baseHm_of_add_tSS_le_ramTime (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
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
    Hm + cliNatTSS ℓ ≤ ramTime c_exec qTot nIO :=
  le_trans (Nat.le_add_right _ qStart)
    (baseHm_of_add_tSS_add_qStart_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq)

private theorem base_of_tInit_add_tFin_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (cIEq : P_sat.init.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).init.cost)
    (cFEq : P_sat.finish.cost = (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT).finish.cost) :
    let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
    let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    phaseFuel 35 rc.init P_sat.init + phaseFuel 35 rc.fin P_sat.finish ≤
      16384 * (R_prog.init.cost + R_prog.finish.cost) + ((qTot + 1) * (nIO + 1) + 1024) := by
  intro R_prog rc nIO qTot
  have hw192 : w ≤ 192 := hwWin.2
  have hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO := two_pow_28_le_sessionIOBound ℓ qep n
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [h28] at hnIO
  have hqn : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left (nIO + 1) (Nat.succ_pos qTot)
  have htPI : rc.init.tPre ≤ 300 := by
    dsimp only [rc, baseRC_of, compInitPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC]; omega
  have htSI : rc.init.tSuf ≤ 50 := by
    dsimp only [rc, baseRC_of, compInitPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC]; omega
  have htPF : rc.fin.tPre ≤ 300 := by
    dsimp only [rc, baseRC_of, compFinishPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC]; omega
  have htSF : rc.fin.tSuf ≤ 60 := by
    dsimp only [rc, baseRC_of, compFinishPC, Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFinishPC]; omega
  have hxI : rc.init.xMax = 50000 := rfl
  have hxF : rc.fin.xMax = 5000 := rfl
  unfold phaseFuel
  rw [hxI, hxF, cIEq, cFEq]
  dsimp only [R_prog]
  omega

private def cliHop1FS (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ)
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
    let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    let nIO := sessionIOBound ℓ qep n
    let ks := [hop1KFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    cliHop1FS S ℓ b qStart nIO gq ≤
      stepFuel w (phaseFuel 35 rc.step P_sat.handle) ks (adapterWire S ℓ).game gq := by
  intro rc nIO ks
  exact le_stepFuel
    (cliHop1FS_le_tStep gq (xMax_le_phaseFuel_arith rc.step.tPre P_sat.handle.cost
      (hop1KFuel0 S ℓ b qStart nIO + hop1KFuel1 nIO) rc.step.tSuf))
    (cliHop1FS_le_getD_io gq)

end ConcreteRC

/-! ## §2. `hndlHop1BaseResidual` & Transparent Invariant Preservation -/

section BaseResidual

private theorem desSerOKG_mono_rel {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₁)
    (hImp : ∀ pair v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel₁ pair (m v) → Rel₂ pair (m v)) :
    DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := h
  refine ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS,
    fun tm htm v c' hpc hd hv => ?_⟩
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hsuf tm htm v c' hpc hd hv
  exact ⟨hp1, hp2, hp3, hImp _ v hv hp4⟩

private theorem desSerOK_congr_pc_prog {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {E : ExtCode O} {EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I}
    {w : ℕ} {M : RAMMacros} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool}
    {pc₁ pc₂ : PhaseCode} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (henc : enc₁ = enc₂) (hpc : pc₁ = pc₂)
    (h : DesSerOK I w M enc₁ pc₁
      (phaseProg pc₁ (compileComp w E EC cm pc₁.offs pc₁.dst pc₁.pre.length))
      lB tB snap bs t ρ m Rel) :
    DesSerOK I w M enc₂ pc₂ (compilePhase w E EC pc₂ cm) lB tB snap bs t ρ m Rel := by
  subst henc; subst hpc; exact h

private theorem desSerOKG_congr_pc_prog {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {E : ExtCode O} {EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I}
    {w : ℕ} {M : RAMMacros} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc₁ pc₂ : PhaseCode} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (henc : enc₁ = enc₂) (hpc : pc₁ = pc₂)
    (h : DesSerOKG I w M enc₁ Ans pc₁
      (phaseProg pc₁ (compileComp w E EC cm pc₁.offs pc₁.dst pc₁.pre.length))
      lB tB snap bs cm ρ m Rel) :
    DesSerOKG I w M enc₂ Ans pc₂ (compilePhase w E EC pc₂ cm) lB tB snap bs cm ρ m Rel := by
  subst henc; subst hpc; exact h

private theorem touched_where_congr_pc_prog {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {E : ExtCode O} {EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop} {w fuel B : ℕ}
    {pc₁ pc₂ : PhaseCode} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    {snap : RAMSnapshot numRegs} {bs : List Bool} (hpc : pc₁ = pc₂)
    (h : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (phaseProg pc₁ (compileComp w E EC cm pc₁.offs pc₁.dst pc₁.pre.length))
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none
          (compilePhase w E EC pc₂ cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hpc; exact h

private theorem compFitsW_congr_enc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    (henc : enc₁ = enc₂) (h : compFitsW w enc₁ A cm ρ) : compFitsW w enc₂ A cm ρ := by
  subst henc; exact h

private theorem compXB_congr_EC {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T} {A : AnsPred I} {E : ExtCode O}
    {EC₁ EC₂ : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {X : Env Γ → ℕ}
    (hEC : EC₁ = EC₂) (h : CompXB A E EC₁ cm X) : CompXB A E EC₂ cm X := by
  subst hEC; exact h

private theorem totalGenOKCF_congr_EC_Q {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} {E : ExtCode O}
    {EC₁ EC₂ : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {F_time : Env Γ → ℕ}
    (cm : Comp O I Γ t) {Q₁ Q₂ : ℕ} (hEC : EC₁ = EC₂) (hQ : Q₁ = Q₂)
    (h : TotalGenOKCF P w enc A (compileComp w E EC₁ cm) (compLen E EC₁ cm) (compReq E EC₁ cm)
      F_time cm Q₁) :
    TotalGenOKCF P w enc A (compileComp w E EC₂ cm) (compLen E EC₂ cm) (compReq E EC₂ cm)
      F_time cm Q₂ := by
  subst hEC; subst hQ; exact h

private theorem genCanonCF_congr_EC {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} {E : ExtCode O}
    {EC₁ EC₂ : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {F_time : Env Γ → ℕ} (cm : Comp O I Γ t) (hEC : EC₁ = EC₂)
    (h : GenCanonCF P Q qBufOK w enc A (compileComp w E EC₁ cm) (compLen E EC₁ cm)
      (compReq E EC₁ cm) F_time cm) :
    GenCanonCF P Q qBufOK w enc A (compileComp w E EC₂ cm) (compLen E EC₂ cm)
      (compReq E EC₂ cm) F_time cm := by
  subst hEC; exact h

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
    (hΔ : hp_cur + (tD + tB) ≤ Hm) (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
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
        (BitCodec.encode q1 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r); simp
  · change (false :: false :: false :: true :: BitCodec.encode q2) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false :: false :: true ::
        (BitCodec.encode q2 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r); simp
  · change (false :: false :: true :: BitCodec.encode q3) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false :: true ::
        (BitCodec.encode q3 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r); simp
  · change (false :: true :: BitCodec.encode q4) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: true ::
        (BitCodec.encode q4 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r); simp
  · change (true :: BitCodec.encode q5) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      true ::
        (BitCodec.encode q5 ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r); simp

private theorem encode_bhCli_sigma_eq {S : Setup} {ℓ : ℕ}
    (gq : (BhCliGA S ℓ).Domain) (r : (BhCliGA S ℓ).Range gq) :
    BitCodec.encode gq ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec gq) r =
      BitCodec.encode (⟨gq, r⟩ : Σ q' : (BhCliGA S ℓ).Domain, (BhCliGA S ℓ).Range q') := by
  rcases gq with (kq | cq) | ⟨idx, sq⟩
  · change (false :: false :: BitCodec.encode kq) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: false ::
        (BitCodec.encode kq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r); simp
  · change (false :: true :: BitCodec.encode cq) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r =
      false :: true ::
        (BitCodec.encode cq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec _) r); simp
  · change (true :: (BitCodec.encode idx ++ BitCodec.encode sq)) ++
        @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec (G := cliGameSmSpec ℓ (BitVec 512)) sq) r =
      true :: (BitCodec.encode idx ++
        BitCodec.encode (⟨sq, r⟩ :
          Σ q' : (cliGameSmSpec ℓ (BitVec 512)).Domain, (cliGameSmSpec ℓ (BitVec 512)).Range q'))
    rw [← encode_sm_sigma_eq sq r]; simp [List.append_assoc]

private theorem ramPhaseHaltsStepAt_of_haltsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w T Q B Sp : ℕ} {ansW : spec.Domain → ℕ}
    {p p' : RAMProgram numRegs} {post : List Bool → RAMSnapshot numRegs → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hw : 0 < w)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt spec ansW)
    (hp : p = p')
    (hHalts : Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.RAMPhaseHaltsAt
      spec w RAMMacros.none p T Q Sp ansW
      (fun out snap' => (∀ a ∈ snap'.touched, a < B) ∧ post out snap') snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p' T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    RAMPhaseHaltsStepAt spec w p' T Q Sp ansW
      (fun s => ∀ a ∈ s, a < B) post snap bs := by
  subst hp
  obtain ⟨c₀, hload₀, hrun₀⟩ :=
    ramPhaseHaltsAt_to_ramPhaseHaltsStepAt spec hw hNE le_rfl hHalts hTch
  exact ⟨c₀, hload₀, ramRunHaltsAt_mono_post spec (fun _ _ ⟨⟨_, hpost⟩, _⟩ => hpost) hrun₀⟩

private theorem desSerOKG_totalGenOKCF_haltPc_wireIso {S₀ : Sig} {O : Ops S₀} {ι₀ : Type}
    {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : Computational.Proofs.WordRAM.Session.WireTransport.WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t)
    {g : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen} {lB req Q : ℕ} {F_time : Env Γ → ℕ}
    (hTot : TotalGenOKCF (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w enc Ans g lB req F_time cm Q)
    (hroom : req ≤ pc.room) (tB fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : F_time ρ ≤ tB) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW w enc Ans cm ρ)
    (hDS : DesSerOKG I w RAMMacros.none enc Ans pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel) :
    let p := phaseProg pc (g pc.offs pc.dst pc.pre.length)
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ _root_.MainSecurity.supportAnsAt (spec := W) ansW
        (ramRunPhase (spec := W) w RAMMacros.none p fuel snap bs) →
      c_end.pc = p.length - 1 := by
  intro p out c_end hmem
  let P := ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)
  have hmemW : some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
      (ramRunPhase (spec := W) w RAMMacros.none p fuel snap bs) := by
    rwa [← Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.supportAnsAt_eq_supportWhere]
  rw [Computational.Proofs.WordRAM.Session.WireTransport.ramRunPhase_transport e] at hmemW
  have hmemS : some (out, c_end) ∈ supportWhere P
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs) :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.supportWhere_wireIso_subset e P
      (ShortAnsAt W ansW)
      (fun q a => (Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.shortAnsAt_wireIso_iff e ansW q a).1)
      _ hmemW
  have ho_sim : some (out, c_end) ∈ support
      (simulateQ (Computational.Proofs.WordRAM.Form1.RestrictSupport.implWhere P)
        (ramRunPhase (spec := wireSpec I) w RAMMacros.none p fuel snap bs)) := by
    rwa [← Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_eq_support_simulateQ]
  obtain ⟨hl, time, htb, ok⟩ := hTot
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  have hblk := Computational.Proofs.WordRAM.RamLib.Spec.blockAt_append pc.pre
    (g pc.offs pc.dst pc.pre.length) (pc.suf ++ [.halt pc.ptr pc.len])
  have ht : time ρ ≤ tB := (htb ρ).trans hFB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hDS
  obtain ⟨Fz, ⟨_, hJ⟩, hnn0, _⟩ := ok p pc.offs pc.dst pc.room pc.pre.length hroom hblk ρ hb
  have hc0 : c0.pc = 0 := Computational.Proofs.WordRAM.Compile.PhaseSim.ramLoad_pc hload
  have hP1 : (gP c0).pc = pc.pre.length := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hpreT := Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre ht
  have hB1 : Computational.Proofs.WordRAM.RamLib.Spec.BlockSpec (spec := wireSpec I)
      w RAMMacros.none p pc.pre.length lB (fun c => c = gP c0) (fun _ _ => True) (time ρ)
      (fun _ => Option.map Prod.snd <$> Fz (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpreT, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (Fz (gP c0)) → z.2.pc = pc.pre.length + lB ∧
      Computational.Proofs.WordRAM.Compile.Interface.FrameDiscipline w enc t hb pc.dst pc.room
        (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpreT, hfits⟩ z.1 z.2 hz; ⟨hp.1, hp.2.2⟩
  have hsufz := fun z (hz : some z ∈ support (Fz (gP c0))) =>
    hsuf (time ρ) ht z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hhalt : p[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [p, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0 by omega]
  obtain ⟨z, hz, hEq, _⟩ := Computational.Proofs.WordRAM.Form1.PhaseOKHalts.phase3_sim_halts
    (Computational.Proofs.WordRAM.Form1.RestrictSupport.implWhere P) w RAMMacros.none p fuel snap bs
    hload hP (Fz (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1) hS pc.ptr pc.len hhalt
    (by omega) (hnn0 (gP c0)) (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
    (some (out, c_end)) ho_sim
  have hzr := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset _ _ hz
  have hcEq : c_end = Computational.Proofs.WordRAM.Form1.PhaseFromSpec.haltCfg w pc.ptr pc.len (gS z.2) :=
    (Prod.mk.inj (Option.some.inj hEq)).2
  have hSpost := (hS.post z.2 ⟨(hexit z hzr).1, (hsufz z hzr).1⟩ (gS z.2) (by simp)).1.1
  have hpLen : p.length = pc.pre.length + lB + pc.suf.length + 1 := by
    simp [p, phaseProg, hlen]; omega
  rw [hcEq]
  change (gS z.2).pc = p.length - 1
  omega

private theorem step_hp2Kind_bounds {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart nIO tB : ℕ} {counts rem : Fin 2 → ℕ} {gq : (BhCliGA S ℓ).Domain}
    (HB Δ_init Δ_fin : ℕ) (hremPos : 0 < rem (bhQueryKind gq))
    (hremLe : ∀ k, rem k ≤ counts k) (htB : tB ≤ cliHop1FS S ℓ b qStart nIO gq) :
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

private noncomputable def baseWitnessOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) :
    CliHop1PhaseWitness S ℓ P_sat.σ (e2eBhAdapterCodecSat S ℓ X25519Pt w).Q where
  rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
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

private def BaseSub1 (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) : Prop :=
  RedOps (hop1PureOpOK ℓ) P_sat ∧
  compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤ 100000 ∧
  P_sat.size ≤ 50000 ∧
  RedQueriesIn (@hop1ActiveTag S ℓ w (hwPos hwWin)) P_sat

private def BaseSub2 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hwWin : RAMWordWindow w)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool) : Prop :=
  let R_prog := cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT
  SimpleComp P_sat.init ∧ SimpleComp P_sat.handle ∧ SimpleComp P_sat.finish ∧
  P_sat.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
  P_sat.handle.queries (fun _ => 1) (fun _ => 0) = 1 ∧
  P_sat.finish.queries (fun _ => 1) (fun _ => 0) = 0 ∧
  P_sat.init.cost = R_prog.init.cost ∧ P_sat.finish.cost = R_prog.finish.cost

private def BaseSub3 (S : Setup) (ℓ w : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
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

private def BaseSub4 (S : Setup) (ℓ qTot w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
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

private def BaseSub5 (S : Setup) (ℓ qTot w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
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

private def BaseSub6 (S : Setup) (ℓ qep w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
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
    WireQDom J qcSpec.A (hop1DomPred S ℓ w nIO hw0)
      (wireEval P_sat.handle
        (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))) ∧
  (∀ s bOut, WireQDom J qcSpec.A (hop1DomPred S ℓ w nIO hw0)
    (wireEval P_sat.finish (.cons s (.cons bOut .nil))))

private def BaseSub7 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart w n : ℕ)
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

private def BaseAbstractSpec (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop) : Prop :=
  let qTot := b.q_total + qStart + qDR
  BaseSub1 S ℓ w hwWin P_sat ∧ BaseSub2 S ℓ b qStart w hwWin P_sat ∧
  BaseSub3 S ℓ w hwWin hℓ P_sat ∧ BaseSub4 S ℓ qTot w n hwWin hℓ P_sat Reach ∧
  BaseSub5 S ℓ qTot w n hwWin hℓ P_sat Reach ∧ BaseSub6 S ℓ qep w n hwWin hℓ P_sat Reach ∧
  BaseSub7 S ℓ qep b qStart w n hwWin hℓ P_sat Reach

private theorem abstract_tot_and_canon (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w nIO : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (h1 : BaseSub1 S ℓ w hwWin P_sat) (h2 : BaseSub2 S ℓ b qStart w hwWin P_sat)
    (h3 : BaseSub3 S ℓ w hwWin hℓ P_sat) :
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
    GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (hop1DomPred S ℓ w nIO hw0)
      (hop1OnlyBhQBufOK S ℓ nIO) w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      (compileComp w E EC P_sat.init) (compLen E EC P_sat.init) (compReq E EC P_sat.init)
      (fun ρ => 35 * P_sat.init.cost + exactX qcSpec.A E EC P_sat.init ρ) P_sat.init ∧
    GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (hop1DomPred S ℓ w nIO hw0)
      (hop1OnlyBhQBufOK S ℓ nIO) w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle) (compReq E EC P_sat.handle)
      (fun ρ => 35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) P_sat.handle ∧
    GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) (hop1DomPred S ℓ w nIO hw0)
      (hop1OnlyBhQBufOK S ℓ nIO) w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      (compileComp w E EC P_sat.finish) (compLen E EC P_sat.finish) (compReq E EC P_sat.finish)
      (fun ρ => 35 * P_sat.finish.cost + exactX qcSpec.A E EC P_sat.finish ρ) P_sat.finish := by
  intro hw0 qcSpec J eW sc E EC ansW
  have hEC : asmExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc concreteCompMapCfmCode = EC := rfl
  obtain ⟨hOps, _, _, hU⟩ := h1
  obtain ⟨hSimpI, hSimpH, hSimpF, hQI0, hQH1, hQF0, _, _⟩ := h2
  obtain ⟨hXbI, _, hXbS, hXbF, _⟩ := h3
  have hqcTot := cliHop1QueryCodeTotal_totalOn_inst S ℓ w hwWin hℓ (B_cost := 35)
  have hqcCan := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) (fun _ _ _ h => h)
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hwWin.2; omega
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

private theorem abstract_dsInit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : BaseAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let ws := adapterWire S ℓ
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) W0.rc.init
      (compilePhase w E EC W0.rc.init P_sat.init) (compLen E EC P_sat.init)
      (35 * P_sat.init.cost + W0.rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode ())
      (.prod .unit P_sat.σ) (.cons () .nil : Env [.unit]) id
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
    baseRC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmB := baseHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hW_SI : NatWidthAt w Hm 10 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left (le_trans (by decide : 10 ≤ 50000)
      (Nat.le_add_left 50000 _)) Hm).trans hHmB)⟩
  obtain ⟨hTotI, _, _, _, _, _⟩ := abstract_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  let roomI := 3 + compReq E EC P_sat.init
  let pcI := compInitPC ℓ w X25519Pt hw0 FB HB roomI 50000 (compLen E EC P_sat.init) (w + 25) 10 3
  have hHpI : HB + Δ_init ≤ hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - counts 0) (counts 1 - counts 1) ∧
      hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - counts 0) (counts 1 - counts 1) ≤ Hm := by
    rw [Nat.sub_self, Nat.sub_self, hp2Kind_zero]
    exact ⟨le_rfl, (hp2Kind_zero HB Δ_init Δ₀ Δ₁).symm.trans_le
      ((hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ Δ_fin))⟩
  exact desSerOK_congr_pc_prog P_sat.init (sEnc_eq_aEnc ℓ X25519Pt).symm rfl
    (compInitPC_desSerOK_at hw0 RAMMacros.none FB HB 3 roomI
      (hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - counts 0) (counts 1 - counts 1)) Hm 50000
      (compLen E EC P_sat.init) (35 * P_sat.init.cost + 50000) (w + 25) 10 _
      (hTotI.1 pcI.offs pcI.dst pcI.pre.length) ws.cIn ws.cAIn
      rfl rfl hW_SI hLayI hHpI.1 hHpI.2 le_rfl le_rfl)

private theorem abstract_stepCore (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : BaseAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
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
  have ⟨hRespBits, hRespAns, hKind0, hKind1⟩ := h7
  let hw4 := hwFour hwWin
  let nIO := sessionIOBound ℓ qep n
  let FB := compNatFB nIO
  let HB := compNatHB nIO
  let Δ_init := (w + 25) + (35 * P_sat.init.cost + 50000)
  let Δ₀ := hop1KFuel0 S ℓ b qStart nIO
  let Δ₁ := hop1KFuel1 nIO
  let Δ_fin := (w + 50) + (35 * P_sat.finish.cost + 5000)
  let Hm := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0) (counts 1) + Δ_fin
  have hBud0 : (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
      (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ cliHop1FS S ℓ b qStart nIO gq := by
    rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hk | hk
    · have hkV : (bhQueryKind gq).val = 0 := by rw [hk]; rfl
      unfold cliHop1FS; rw [hkV]; exact hKind0 (m + 1) s gq hReach hk hlen
    · have hkV : (bhQueryKind gq).val = 1 := by rw [hk]; rfl
      unfold cliHop1FS; rw [hkV]; exact hKind1 s gq hk hlen
  refine ⟨hBud0, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hLayS, _⟩ :=
    baseRC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmB := baseHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hW_SS : NatWidthAt w Hm (cliNatTSS ℓ) := ⟨hw0, fits_mono hFitsRam hHmB⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  obtain ⟨_, hTotS, _, _, _, _⟩ := abstract_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  let roomS := 3 + compReq E EC P_sat.handle
  let xS := Δ₀ + Δ₁
  let pcS := cliHandlePC S ℓ w X25519Pt hw4 FB roomS xS (compLen E EC P_sat.handle)
    (bhQueryTD w n) (cliNatTSS ℓ) 3
  let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
  let hp_cur := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)
  let hp_next := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1)
  have hStepHp := step_hp2Kind_bounds HB Δ_init Δ_fin hremPos hremLe
    (by omega : bhQueryTD w n + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) ≤
      cliHop1FS S ℓ b qStart nIO gq)
  have hRespTS : ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer S ℓ w X25519Pt []).time
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq, v.1) + 5) ≤ cliNatTSS ℓ :=
    fun v hv =>
      (cliRespPairSer_tS_le S ℓ w X25519Pt gq v.1).trans
        (Nat.add_le_add (Nat.mul_le_mul_left 64 (hRespBits (m + 1) s gq hReach hlen v hv))
          (by decide : 5000 ≤ 50000))
  have hinGq : InOK w HB ((cliBhGame S ℓ).encQ gq) :=
    compNat_inOK hw0 hFitsNIO (hlen.trans (by unfold nIO sessionIOBound sessionGameAnsBound; omega))
  have hDs0 : DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step
      (compilePhase w E EC W0.rc.step P_sat.handle) (compLen E EC P_sat.handle)
      (35 * costAtS P_sat.handle ρ + W0.XS ρ) snap (ws.game.encQ gq) P_sat.handle ρ id
      (fun p v =>
        (p.1 = @BitCodec.encode ((BhCliG S ℓ).Range gq)
            (_root_.MainSecurity.OracleRangeCodec.codec gq)
            ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) ∧
          (cliBhGame S ℓ).decR gq p.1 = (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1) ∧
        NatInvAt w (aEnc ℓ X25519Pt) HB hp_next Hm P_sat.σ p.2 v.2) :=
    desSerOKG_congr_pc_prog P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt).symm rfl
      (cliHandle_dsStep_strong_at hw4 RAMMacros.none qcSpec.A FB HB 3 roomS
        hp_cur hp_next Hm xS (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD w n) (cliNatTSS ℓ) _
        (hTotS.1 pcS.offs pcS.dst pcS.pre.length)
        P_sat.handle hRespTS hW_SS hLayS hStepHp.1 hStepHp.2 hInv hinGq (bhQueryTD_mono hlen))
  refine desSerOKG_mono_rel hDs0 (fun p v hv ⟨⟨hBitsEq, hDecEq⟩, hInv'⟩ => ?_)
  have hAnsLe := hRespAns (m + 1) s gq hReach hlen v hv
  refine ⟨?_, hDecEq, by rw [hBitsEq]; exact hAnsLe, hInv'⟩
  change BitCodec.encode gq ++ p.1 =
    BitCodec.encode (⟨gq, (cliBhGame S ℓ).decR gq p.1⟩ : Σ q', (BhCliGA S ℓ).Range q')
  rw [hDecEq, hBitsEq]
  exact encode_bhCli_sigma_eq gq ((e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq v.1)

private theorem abstract_dsFin (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : BaseAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let J := adapterCompileIfaceR S ℓ w hw0
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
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
    baseRC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmB := baseHm_of_add_tSS_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  have hW_SF : NatWidthAt w Hm 23 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left (le_trans (by decide : 23 ≤ 50000)
      (Nat.le_add_left 50000 _)) Hm).trans hHmB)⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  obtain ⟨_, _, hTotF, _, _, _⟩ := abstract_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  let roomF := 3 + compReq E EC P_sat.finish
  let pcF := compFinishPC ℓ w X25519Pt hw0 FB roomF 5000 (compLen E EC P_sat.finish) (w + 50) 23 3
  have hHpFin : hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + Δ_fin ≤ Hm :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin
  have hinB : InOK w HB (ws.cAOut.encode bOut) :=
    compNat_inOK hw0 hFitsNIO ((le_of_eq (by cases bOut <;> rfl)).trans
      ((by norm_num : 1 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n)))
  exact desSerOKG_congr_pc_prog P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm rfl
    (compFinishPC_desSerOKG_at hw0 RAMMacros.none qcSpec.A FB HB 3 roomF
      (hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm 5000
      (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23 _
      (hTotF.1 pcF.offs pcF.dst pcF.pre.length)
      P_sat.finish ws.cAOut ws.cOut rfl rfl hW_SF hLayF hHpFin le_rfl le_rfl hInv hinB)

private theorem abstract_init_halts_canon (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : BaseAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach)
    (slack : ℕ) (hSlack : slack ≤ qStart) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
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
      (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO - slack)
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
    baseRC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmBQ := baseHm_of_add_tSS_add_qStart_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  change Hm + cliNatTSS ℓ + qStart ≤ ramTime c_exec qTot nIO at hHmBQ
  have hHmB : Hm + cliNatTSS ℓ ≤ ramTime c_exec qTot nIO - slack := by omega
  have hTSS_ge23 : 23 ≤ cliNatTSS ℓ := le_trans (by decide : 23 ≤ 50000) (Nat.le_add_left 50000 _)
  have hW_SI : NatWidthAt w Hm 10 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left ((by decide : 10 ≤ 23).trans hTSS_ge23) Hm).trans
      (le_trans hHmB (Nat.sub_le _ _)))⟩
  have hFitsI_aEnc : compFitsW w (aEnc ℓ X25519Pt) qcSpec.A P_sat.init (.cons () .nil) :=
    compFitsW_congr_enc P_sat.init (sEnc_eq_aEnc ℓ X25519Pt) hFitsI
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  obtain ⟨hTotI, _, _, hCanI, _, _⟩ := abstract_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  have hDsI := abstract_dsInit S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H
  let roomI := 3 + compReq E EC P_sat.init
  let pcI := compInitPC ℓ w X25519Pt hw0 FB HB roomI 50000 (compLen E EC P_sat.init) (w + 25) 10 3
  have hroomI : compReq E EC P_sat.init ≤ W0.rc.init.room :=
    (Nat.le_add_left _ W0.rc.init.dst).trans hReqI.1
  have hGenI_HT := compileComp_hop1_okOnHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0)
    qcSpec.A qcSpec.qc hqcHT hXbI hOps.1 hU.init
  obtain ⟨hlBI, _, htimeI, hokI⟩ := compilePhase_compOKGHT_of_genOKCHT pcI hGenI_HT (Nat.le_add_left _ 3)
  have hHp0 : HB + Δ_init ≤ hp2Kind HB Δ_init Δ₀ Δ₁ 0 0 ∧ hp2Kind HB Δ_init Δ₀ Δ₁ 0 0 ≤ Hm := by
    rw [hp2Kind_zero]
    exact ⟨le_rfl, (hp2Kind_zero HB Δ_init Δ₀ Δ₁).symm.trans_le
      ((hp2Kind_mono (Nat.zero_le _) (Nat.zero_le _)).trans (Nat.le_add_right _ Δ_fin))⟩
  have hTchI_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pI tI (RAMSnapshot.empty numRegs)
          (BitCodec.encode ())) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO - slack :=
    touched_where_congr_pc_prog P_sat.init rfl
      (compInitPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
        qcSpec.A FB HB 3 roomI (hp2Kind HB Δ_init Δ₀ Δ₁ 0 0) Hm 50000
        (compLen E EC P_sat.init) (35 * P_sat.init.cost + 50000) (w + 25) 10
        (le_trans (Nat.add_le_add_left ((by decide : 10 ≤ 23).trans hTSS_ge23) Hm) hHmB)
        _ hlBI P_sat.init hW_SI hLayI hHp0.1 hHp0.2 le_rfl le_rfl (BitCodec.encode ()) rfl
        (le_trans (htimeI (.cons () .nil)) (Nat.add_le_add_left hXbILe _))
        hFitsI_aEnc hokI tI)
  have hHaltI := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.init P_sat.init hTotI
    hroomI (35 * P_sat.init.cost + W0.rc.init.xMax) tI (RAMSnapshot.empty numRegs)
    (BitCodec.encode ()) (.cons () .nil) (Nat.add_le_add_left hXbILe _) le_rfl (Nat.sub_le _ _) id
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2)
    hFitsI (desSerOKG_of_desSerOK hDsI) hTchI_wire
    (fun _ snap₀ => ∃ s₀, W0.InvN qTot counts snap₀ s₀ ∧ W0.Reach qTot s₀)
    (fun _ snap₀ v hv hRel => ⟨v.2, hRel.2, hReachI v hv⟩)
  refine ⟨ramPhaseHaltsStepAt_of_haltsAt W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ)
      rfl hHaltI (fun h => touched_wireIso eW ansW (fun hW0 => hTchI_wire hW0) h),
    ramPhaseCanonQueriesWhere_of_desSerOK_wireIso eW ansW w
      (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A (hop1DomPred S ℓ w nIO hw0)
      (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.init P_sat.init hCanI hroomI
      (35 * P_sat.init.cost + W0.rc.init.xMax) tI (RAMSnapshot.empty numRegs) (BitCodec.encode ())
      (.cons () .nil) (Nat.add_le_add_left hXbILe _) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ W0.InvN qTot counts p.2 q.2)
      hFitsI hQDomI hDsI⟩

private theorem ramPhaseCanonQueriesWhere_congr_prog_b {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {qBufOK : ℕ → List Bool → Prop} {p₁ p₂ : RAMProgram r}
    {ansW : W.Domain → ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere W w qBufOK p₁ T ansW snap bs) (hp : p₁ = p₂) :
    RAMPhaseCanonQueriesWhere W w qBufOK p₂ T ansW snap bs :=
  hp ▸ h

private theorem hop1_step_canon_kindMatch_b (S : Setup) (ℓ qep : ℕ) (w n : ℕ)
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
    RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO)
      (compilePhase w E EC pc P_sat.handle)
      tH ansW snap (BitCodec.encode gq) ∧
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
  have hCan2 := ramPhaseCanonQueriesWhere_congr_prog_b hCan rfl
  exact ⟨Computational.Proofs.WordRAM.Compile.CanonQueries.ramPhaseCanonQueriesWhere_mono W
      (fun _ _ ⟨bq, _, hL, hRL, hEq⟩ => ⟨hRL.symm ▸ Nat.add_le_add_right hL 1, bq, hEq⟩) hCan2,
    hCan2⟩

private theorem proj_both_to_res {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {r w : ℕ}
    {pH : RAMProgram r} {tH S_mem : ℕ} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {P₁ P₂ : List Bool → RAMSnapshot r → Prop}
    {qBuf1 qBuf2 : ℕ → List Bool → Prop} {snap : RAMSnapshot r} {bs : List Bool} {Extra : Prop}
    (hImp : ∀ out snap', P₁ out snap' → P₂ out snap')
    (h : RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK P₁ snap bs ∧
      RAMPhaseCanonQueriesWhere W w qBuf1 pH tH ansW snap bs ∧
      RAMPhaseCanonQueriesWhere W w qBuf2 pH tH ansW snap bs ∧ Extra) :
    RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK P₂ snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBuf1 pH tH ansW snap bs :=
  ⟨⟨h.1.choose, h.1.choose_spec.1, ramRunHaltsAt_mono_post W hImp h.1.choose_spec.2⟩, h.2.1⟩

private theorem proj_both_to_flat {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {r w : ℕ}
    {pH : RAMProgram r} {tH S_mem : ℕ} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBuf1 qBuf2 : ℕ → List Bool → Prop} {snap : RAMSnapshot r} {bs : List Bool} {Extra : Prop}
    (h : RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK post snap bs ∧
      RAMPhaseCanonQueriesWhere W w qBuf1 pH tH ansW snap bs ∧
      RAMPhaseCanonQueriesWhere W w qBuf2 pH tH ansW snap bs ∧ Extra) :
    RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK post snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBuf2 pH tH ansW snap bs :=
  ⟨h.1, h.2.2.1⟩

private theorem proj_both_to_flat_extra {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {r w : ℕ}
    {pH : RAMProgram r} {tH S_mem : ℕ} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {qBuf1 qBuf2 : ℕ → List Bool → Prop} {snap : RAMSnapshot r} {bs : List Bool} {Extra : Prop}
    (h : RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK post snap bs ∧
      RAMPhaseCanonQueriesWhere W w qBuf1 pH tH ansW snap bs ∧
      RAMPhaseCanonQueriesWhere W w qBuf2 pH tH ansW snap bs ∧ Extra) :
    RAMPhaseHaltsStepAt W w pH tH 1 S_mem ansW memOK post snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBuf2 pH tH ansW snap bs ∧ Extra :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

private theorem and4_of_pair {A B C D : Prop} (a : A) (bc : B ∧ C) (d : D) : A ∧ B ∧ C ∧ D :=
  ⟨a, bc.1, bc.2, d⟩

set_option maxHeartbeats 800000 in
private theorem abstract_handle_halts_canon_both (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : BaseAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach)
    (hQDomK : ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
        (wireEval P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil))))
    (slack : ℕ) (hSlack : slack ≤ qStart) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let nAns := sessionGameAnsBound ℓ qep n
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
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO - slack) →
      W0.InvN (m + 1) rem snap s → W0.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w (phaseFuel 35 W0.rc.step P_sat.handle) ks ws.game gq
      RAMPhaseHaltsStepAt W w pH tH 1 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO - slack)
        (fun out snap' =>
          out.length ≤ nAns ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            W0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) pH tH ansW
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pH tH ansW
        snap (BitCodec.encode gq) ∧
      (∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ _root_.MainSecurity.supportAnsAt (spec := W) ansW
          (ramRunPhase (spec := W) w RAMMacros.none pH tH snap (BitCodec.encode gq)) →
        c_end.pc = pH.length - 1) := by
  intro hw0 qcSpec E EC W0 nAns nIO qDR qTot counts c_exec ks pH W ansW ws m rem snap s gq hm
    hremPos hremLe hsnapTch hInv hReach hlen tH
  have ⟨h1, h2, h3, h4, h5, _, h7⟩ := H
  have ⟨hOps, hNodes, hSz, hU⟩ := h1
  have ⟨_, _, _, _, _, _, cIEq, cFEq⟩ := h2
  have ⟨_, _, hXbS, _, _⟩ := h3
  have ⟨_, hReachS⟩ := h4
  have ⟨_, hFitsS, _⟩ := h5
  have ⟨hRespBits, _, _, _⟩ := h7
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
    baseRC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmBQ := baseHm_of_add_tSS_add_qStart_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  change Hm + cliNatTSS ℓ + qStart ≤ ramTime c_exec qTot nIO at hHmBQ
  have hHmB : Hm + cliNatTSS ℓ ≤ ramTime c_exec qTot nIO - slack := by omega
  have hW_SS : NatWidthAt w Hm (cliNatTSS ℓ) := ⟨hw0, fits_mono hFitsRam (le_trans hHmB (Nat.sub_le _ _))⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hFitsS_s := hFitsS m s gq hm hReach hlen
  have hFitsS_aEnc : compFitsW w (aEnc ℓ X25519Pt) qcSpec.A P_sat.handle ρ :=
    compFitsW_congr_enc P_sat.handle (sEnc_eq_aEnc ℓ X25519Pt) hFitsS_s
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  obtain ⟨_, hTotS, _, _, _, _⟩ := abstract_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  obtain ⟨hBud, hDsS⟩ := abstract_stepCore S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam
    P_sat Reach H m rem gq snap s hm hremPos hremLe hlen hInv hReach
  have hFuelS : W0.rc.step.tPre + (35 * costAtS P_sat.handle ρ + W0.XS ρ) +
      W0.rc.step.tSuf + 1 ≤ tH :=
    hBud.trans (cliHop1FS_le_stepFuel_of S ℓ qep b qStart w n hwWin hℓ P_sat gq)
  let roomS := 3 + compReq E EC P_sat.handle
  let xS := Δ₀ + Δ₁
  let pcS := cliHandlePC S ℓ w X25519Pt hw4 FB roomS xS (compLen E EC P_sat.handle)
    (bhQueryTD w n) (cliNatTSS ℓ) 3
  have hroomS : compReq E EC P_sat.handle ≤ W0.rc.step.room :=
    (Nat.le_add_left _ W0.rc.step.dst).trans hReqS.1
  have hGenS_HT := compileComp_hop1_okAt_onOHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0)
    qcSpec.A qcSpec.qc hqcHT hXbS hOps.2.1 hU.handle
  obtain ⟨hlBS, _, htimeS, hokS⟩ := compilePhase_compOKGHT_of_genOKCFHT pcS hGenS_HT (Nat.le_add_left _ 3)
  let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
  let hp_cur := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)
  let hp_next := hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem' 0) (counts 1 - rem' 1)
  have hStepHp := step_hp2Kind_bounds HB Δ_init Δ_fin hremPos hremLe
    (show bhQueryTD w n + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) ≤
        cliHop1FS S ℓ b qStart nIO gq by
      change (bhQueryTD w n + 5) + (35 * costAtS P_sat.handle ρ + exactX qcSpec.A E EC P_sat.handle ρ) +
        (14 + (3 + 2 * cliNatTSS ℓ)) + 1 ≤ cliHop1FS S ℓ b qStart nIO gq at hBud
      omega)
  have hRespTS : ∀ v ∈ gsupp J qcSpec.A (wireEval P_sat.handle ρ),
      2 + 3 + (5 + (cliRespPairSer S ℓ w X25519Pt []).time
        ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq, v.1) + 5) ≤ cliNatTSS ℓ :=
    fun v hv =>
      (cliRespPairSer_tS_le S ℓ w X25519Pt gq v.1).trans
        (Nat.add_le_add (Nat.mul_le_mul_left 64 (hRespBits (m + 1) s gq hReach hlen v hv))
          (by decide : 5000 ≤ 50000))
  have hinGq : InOK w HB ((cliBhGame S ℓ).encQ gq) :=
    compNat_inOK hw0 hFitsNIO (hlen.trans (by unfold nIO sessionIOBound sessionGameAnsBound; omega))
  have hTchS_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pH tH snap (BitCodec.encode gq)) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO - slack :=
    touched_where_congr_pc_prog P_sat.handle rfl
      (cliHandlePC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw4 RAMMacros.none
        qcSpec.A FB HB 3 roomS hp_cur hp_next Hm xS (compLen E EC P_sat.handle)
        (35 * costAtS P_sat.handle ρ + W0.XS ρ) (bhQueryTD w n) (cliNatTSS ℓ) hHmB _ hlBS
        P_sat.handle gq hRespTS hW_SS hLayS hStepHp.1 hStepHp.2 snap hsnapTch hInv hinGq
        (bhQueryTD_mono hlen) (htimeS ρ) hFitsS_aEnc hokS tH)
  have hHaltS := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step P_sat.handle hTotS
    hroomS (35 * costAtS P_sat.handle ρ + W0.XS ρ) tH snap (BitCodec.encode gq) ρ le_rfl hFuelS
    (Nat.sub_le _ _) id (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq (W0.InvN m rem')) hFitsS_s hDsS hTchS_wire
    (fun out snap' =>
      out.length ≤ nAns ∧
      BitCodec.encode gq ++ out =
        BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
      ∃ s', W0.InvN m rem' snap' s' ∧ W0.Reach m s')
    (fun _ _ v hv hRel => ⟨hRel.2.2.1, hRel.1, v.2, hRel.2.2.2, hReachS m s hm hReach gq hlen v hv⟩)
  have hPcS : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ _root_.MainSecurity.supportAnsAt (spec := W) ansW
        (ramRunPhase (spec := W) w RAMMacros.none pH tH snap (BitCodec.encode gq)) →
      c_end.pc = pH.length - 1 := fun hmem =>
    desSerOKG_totalGenOKCF_haltPc_wireIso eW ansW w
      (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.step P_sat.handle hTotS
      hroomS (35 * costAtS P_sat.handle ρ + W0.XS ρ) tH snap (BitCodec.encode gq) ρ le_rfl hFuelS
      id (Hop1StepRelCanon S ℓ w nAns hw0 P_sat gq (W0.InvN m rem')) hFitsS_s hDsS hmem
  have hEC : asmExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc concreteCompMapCfmCode = EC := rfl
  have hExtOn := hop1EMF_extOKOn ℓ w 35 hwWin.1 (by norm_num)
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ X25519Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcSpec.A hwWin.1 rfl
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hwWin.2; omega
  have hqcCanK := cliHop1QueryCodeTotal_canonOn_inst S ℓ w hwWin hℓ (B_cost := 35)
    (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
    (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
    (fun g x _ ⟨hlenX, bq, hkq, hbs⟩ => by
      refine ⟨bq, hkq, ?_, ?_, hbs⟩
      · rw [hbs, List.length_cons] at hlenX; omega
      · rw [hbs, List.length_cons])
  have hCanSK : GenCanonCF (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
      (hop1KindMatchDomPred S ℓ w nIO hw0 (bhQueryKind gq))
      (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) w (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      (compileComp w E EC P_sat.handle) (compLen E EC P_sat.handle) (compReq E EC P_sat.handle)
      (fun ρ' => 35 * costAtS P_sat.handle ρ' + exactX qcSpec.A E EC P_sat.handle ρ') P_sat.handle :=
    genCanonCF_congr_EC P_sat.handle hEC
      (asmCompileComp_canonAtOn_on E sc qcSpec.qc concreteCompMapCfmCode
        hExtOn hSampOK hqcCanK (concreteLoopCanonOK sc qcSpec.qc (le_refl 35))
        (by decide) hwB (compXB_congr_EC P_sat.handle hEC.symm hXbS) hOps.2.1 hU.handle)
  refine and4_of_pair
    (ramPhaseHaltsStepAt_of_haltsAt W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ)
      rfl hHaltS (fun h => touched_wireIso eW ansW (fun hW0 => hTchS_wire hW0) h))
    ?_ hPcS
  show RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO)
      (compilePhase w E EC W0.rc.step P_sat.handle) tH ansW snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq))
      (compilePhase w E EC W0.rc.step P_sat.handle) tH ansW snap (BitCodec.encode gq)
  generalize (tH : ℕ) = fuelH
  exact hop1_step_canon_kindMatch_b S ℓ qep w n hwWin hℓ P_sat W0.rc.step W0.XS (W0.InvN m rem')
    fuelH snap s gq hCanSK hroomS le_rfl hFitsS_s (hQDomK (m + 1) s gq hReach hlen) hDsS

private theorem abstract_finish_halts_canon (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : BaseAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach)
    (slack : ℕ) (hSlack : slack ≤ qStart) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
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
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO - slack) →
      W0.InvN m rem snap s → W0.Reach m s →
      RAMPhaseHaltsStepAt W w pF tF 0 W0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO - slack)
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
    baseRC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHmBQ := baseHm_of_add_tSS_add_qStart_le_ramTime S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq
  change Hm + cliNatTSS ℓ + qStart ≤ ramTime c_exec qTot nIO at hHmBQ
  have hHmB : Hm + cliNatTSS ℓ ≤ ramTime c_exec qTot nIO - slack := by omega
  have hTSS_ge23 : 23 ≤ cliNatTSS ℓ := le_trans (by decide : 23 ≤ 50000) (Nat.le_add_left 50000 _)
  have hW_SF : NatWidthAt w Hm 23 :=
    ⟨hw0, fits_mono hFitsRam ((Nat.add_le_add_left hTSS_ge23 Hm).trans (le_trans hHmB (Nat.sub_le _ _)))⟩
  have hFitsNIO : Fits w nIO :=
    lt_of_lt_of_le hWC.2.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le w 20))
  have hFitsF_s := hFitsF m s bOut hm hReach
  have hFitsF_aEnc : compFitsW w (aEnc ℓ X25519Pt) qcSpec.A P_sat.finish (.cons s (.cons bOut .nil)) :=
    compFitsW_congr_enc P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt) hFitsF_s
  have hqcHT := cliHop1QueryCodeTotal_okOnHT_inst S ℓ w hwWin hℓ (B_cost := 35)
  obtain ⟨_, _, hTotF, _, _, hCanF⟩ := abstract_tot_and_canon S ℓ b qStart w nIO hwWin hℓ P_sat h1 h2 h3
  have hDsF := abstract_dsFin S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H
    m rem snap s bOut hm hremLe hInv hReach
  let roomF := 3 + compReq E EC P_sat.finish
  let pcF := compFinishPC ℓ w X25519Pt hw0 FB roomF 5000 (compLen E EC P_sat.finish) (w + 50) 23 3
  have hroomF : compReq E EC P_sat.finish ≤ W0.rc.fin.room :=
    (Nat.le_add_left _ W0.rc.fin.dst).trans hReqF.1
  have hGenF_HT := compileComp_hop1_okOnHT hwWin RAMMacros.none (hop1WireShortAns S ℓ w hw0)
    qcSpec.A qcSpec.qc hqcHT hXbF hOps.2.2 hU.finish
  obtain ⟨hlBF, _, htimeF, hokF⟩ := compilePhase_compOKGHT_of_genOKCHT pcF hGenF_HT (Nat.le_add_left _ 3)
  have hHpFin : hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1) + Δ_fin ≤ Hm :=
    Nat.add_le_add_right (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) Δ_fin
  have hinB : InOK w HB (BitCodec.encode bOut) :=
    compNat_inOK hw0 hFitsNIO ((le_of_eq (by cases bOut <;> rfl)).trans
      ((by norm_num : 1 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n)))
  have hTchF_wire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none pF tF snap (BitCodec.encode bOut)) →
      ∀ a ∈ c_end.touched, a < ramTime c_exec qTot nIO - slack :=
    touched_where_congr_pc_prog P_sat.finish rfl
      (compFinishPC_touched_where_at (ShortAnsAt (wireSpec J) (ansW ∘ eW.toQ)) hw0 RAMMacros.none
        qcSpec.A FB HB 3 roomF (hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm
        5000 (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23
        (le_trans (Nat.add_le_add_left hTSS_ge23 Hm) hHmB) _ hlBF P_sat.finish hW_SF hLayF hHpFin
        le_rfl le_rfl snap hsnapTch hInv (BitCodec.encode bOut) rfl hinB
        (le_trans (htimeF (.cons s (.cons bOut .nil))) (Nat.add_le_add_left (hXbFLe s bOut) _))
        hFitsF_aEnc hokF tF)
  have hDsF_bits : DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A
      W0.rc.fin pF (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + W0.rc.fin.xMax) snap
      (BitCodec.encode bOut) P_sat.finish (.cons s (.cons bOut .nil)) id
      (fun p o => p.1 = BitCodec.encode o) :=
    desSerOKG_congr_pc_prog P_sat.finish (sEnc_eq_aEnc ℓ X25519Pt).symm rfl
      (compFinishPC_desSerOKG_bits_at hw0 RAMMacros.none qcSpec.A FB HB 3 roomF
        (hp2Kind HB Δ_init Δ₀ Δ₁ (counts 0 - rem 0) (counts 1 - rem 1)) Hm 5000
        (compLen E EC P_sat.finish) (35 * P_sat.finish.cost + 5000) (w + 50) 23 _ hlBF
        P_sat.finish hW_SF hLayF hHpFin le_rfl le_rfl hInv hinB)
  have hHaltF := desSerOKG_totalGenOKCF_halts_wireIso eW ansW w
    (@sEnc (atomicSig ℓ X25519Pt) _) qcSpec.A W0.rc.fin P_sat.finish hTotF
    hroomF (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF snap (BitCodec.encode bOut)
    (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (hXbFLe s bOut) _) le_rfl (Nat.sub_le _ _) id
    (fun p o => p.1 = BitCodec.encode o) hFitsF_s hDsF_bits hTchF_wire
    (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
    (fun out _ v _ hRel => ⟨v, [], by change out = BitCodec.encode v at hRel; rw [hRel]; cases v <;> rfl⟩)
  exact ⟨ramPhaseHaltsStepAt_of_haltsAt W hw0 (shortAnsNonemptyAt_hop1_uncond S ℓ)
      rfl hHaltF (fun h => touched_wireIso eW ansW (fun hW0 => hTchF_wire hW0) h),
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW ansW w (@sEnc (atomicSig ℓ X25519Pt) _)
      qcSpec.A (hop1DomPred S ℓ w nIO hw0) (hop1OnlyBhQBufOK S ℓ nIO) W0.rc.fin P_sat.finish hCanF
      hroomF (35 * P_sat.finish.cost + W0.rc.fin.xMax) tF snap (BitCodec.encode bOut)
      (.cons s (.cons bOut .nil)) (Nat.add_le_add_left (hXbFLe s bOut) _) id
      (fun p o => ws.cOut.decodeOut p.1 = o) hFitsF_s (hQDomF s bOut) hDsF⟩

set_option maxHeartbeats 800000 in
private theorem base_abstractSpec (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart qDR) :
    BaseAbstractSpec S ℓ qep b qStart qDR w n hwWin hℓ
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
      (Hop1Reach S ℓ b qStart w (hwPos hwWin)) := by
  have hw0 := hwPos hwWin
  have hq192 : qStart < 2 ^ 192 :=
    lt_of_le_of_lt hWC.1 (Nat.pow_lt_pow_right (by decide) (by have := hwWin.2; omega))
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let hA := cliHop1AnsPred_bounds S ℓ w hw0
  let hQXQ := cliHop1QueryCodeTotal_xq_bounds S ℓ w hwWin
  let ⟨hOps, hNodes, hSz⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  let ⟨sI, sH, sF, qI, qH, qF⟩ := cliAdapterHop1PureSat_simple_and_queries S ℓ b qStart w hw0
  let ⟨cI, _, cF, _⟩ := cliAdapterHop1PureSat_exact_metrics S ℓ b qStart w hw0
  exact ⟨⟨hOps, hNodes, hSz, cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0⟩,
    ⟨sI, sH, sF, qI, qH, qF, cI, cF⟩,
    ⟨hop1_compXB_init S ℓ b qStart w hwWin hA qcSpec.qc,
     hop1_exactX_init_le S ℓ b qStart w hwWin hA qcSpec.qc,
     hop1_compXB_handle S ℓ b qStart w hwWin hA qcSpec.qc,
     hop1_compXB_finish S ℓ b qStart w hwWin hA qcSpec.qc,
     hop1_exactX_finish_le S ℓ b qStart w hwWin hA qcSpec.qc⟩,
    ⟨hop1Reach_init S ℓ b qStart w (b.q_total + qStart + qDR) hwWin qcSpec.A,
     hop1Reach_step S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA⟩,
    ⟨hop1_compFitsW_init S ℓ b qStart w hwWin qcSpec.A,
     hop1_compFitsW_handle S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
     hop1_compFitsW_finish S ℓ b qStart w hwWin (qTot := b.q_total + qStart + qDR) qcSpec.A⟩,
    ⟨hop1_wireQDom_init S ℓ b qStart w (sessionIOBound ℓ qep n) hw0 qcSpec.A,
     hop1_wireQDom_handle S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
     hop1_wireQDom_finish S ℓ b qStart w (sessionIOBound ℓ qep n) hw0 qcSpec.A⟩,
    ⟨hop1_resp_bits_le S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
     hop1_resp_bits_le_ansBound S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA,
     hop1_step_budget_kind0 S ℓ qep b qStart qDR w n hwWin hS hℓ hWC hA hQXQ,
     hop1_step_budget_kind1 S ℓ qep b qStart w n hwWin hA hQXQ⟩⟩

private theorem fitsRam_of_hW {S : Setup} {ℓ qep : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {w n : ℕ}
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    Fits w (ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)) := by
  let R := ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
    (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)
  let nIO := sessionIOBound ℓ qep n
  have hlog : Nat.log 2 ((16 * R + nIO + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
  have hne : (16 * R + nIO + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  exact lt_of_le_of_lt
    (le_trans (by omega : R ≤ 16 * R + nIO + 1) (Nat.le_mul_of_pos_right _ (by omega))) hlt

private theorem abstract_hndlHop1PhaseResidualOKOf (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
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
    (H : BaseAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach)
    (hQDomK : ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
        (wireEval P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))) :
    CliHop1PhaseResidualOKOf S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ)
      P_sat (baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach) := by
  have ⟨h1, h2, h3, h4, h5, _, _⟩ := H
  have ⟨_, hNodes, hSz, hU⟩ := h1
  have ⟨_, _, _, _, _, _, cIEq, cFEq⟩ := h2
  have ⟨hXbI, hXbILe, hXbS, hXbF, hXbFLe⟩ := h3
  have ⟨hReachI, hReachS⟩ := h4
  have ⟨hFitsI, hFitsS, hFitsF⟩ := h5
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  obtain ⟨hCapsI, hCapsS, hCapsF, hReqI, hReqS, hReqF, _, _, _⟩ :=
    baseRC_of_pccaps_and_layout S ℓ qep b qStart qDR w n hwWin hℓ hWC P_sat hNodes hSz hU
  have hHBoth := abstract_handle_halts_canon_both S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam
    P_sat Reach H hQDomK 0 (Nat.zero_le _)
  exact ⟨hCapsI, hCapsS, hCapsF, hReqI, hReqS, hReqF,
    base_of_tInit_add_tFin_le S ℓ qep b qStart qDR w n hwWin hℓ P_sat cIEq cFEq,
    hReachI, hReachS, hXbI, hXbILe, hXbS, hXbF,
    fun _ _ _ s bOut _ _ _ _ => hXbFLe s bOut,
    hFitsI,
    fun m _ gq _ s hm _ _ hlen _ hR => hFitsS m s gq hm hR hlen,
    fun m _ _ s bOut hm _ _ hR => hFitsF m s bOut hm hR,
    fun gq _ => cliHop1FS_le_stepFuel_of S ℓ qep b qStart w n hwWin hℓ P_sat gq,
    abstract_dsInit S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H,
    abstract_stepCore S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H,
    abstract_dsFin S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H,
    abstract_init_halts_canon S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H 0 (Nat.zero_le _),
    fun m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen =>
      proj_both_to_res (fun _ _ ⟨_, hEq, hS⟩ => ⟨hEq, hS⟩)
        (hHBoth m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen),
    abstract_finish_halts_canon S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam P_sat Reach H 0 (Nat.zero_le _)⟩

/-- Additive `CliHop1PhaseResidual` whose `InvN` (`NatInv2Kind`), `Reach` (`Hop1Reach`),
`S_mem` (`ramTime`), and `rc` (`baseRC_of`) are transparent inside this module so
`hndlHop1Base_invN_preserved_of_lowMem`, `hndlHop1Base_handle_halts_canon_flat`, and
`hndlHop1Base_relocBitsTight_le` are proved directly without modifying `CliHop1Compile.lean`. -/
noncomputable def hndlHop1BaseResidual (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    CliHop1PhaseResidual S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) where
  w0 := baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (Hop1Reach S ℓ b qStart w (hwPos hwWin))
  ok :=
    let hWC := hop1WidthCore_of_ramWidthOK hwWin hW
    abstract_hndlHop1PhaseResidualOKOf S ℓ qep b qStart qs w n hwWin hℓ hWC (fitsRam_of_hW hW)
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
      (Hop1Reach S ℓ b qStart w (hwPos hwWin))
      (base_abstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ hWC)
      (@hop1_wireQDom_handle_kindMatch S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ
        hWC (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)))

theorem hndlHop1Base_sMem_eq (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.S_mem =
      ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) := by
  rfl

theorem hndlHop1Base_invN_preserved_of_lowMem (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n))
    {m : ℕ} {rem : Fin 2 → ℕ} {snap snap' : RAMSnapshot numRegs}
    {s : (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).σ.denote}
    (gq : (BhCliGA S ℓ).Domain)
    (hrem : ∀ k, rem k ≤ bhKindCounts b qStart (∑ j ∈ Finset.range qStart, qs j) k)
    (_hpos : 0 < rem (bhQueryKind gq))
    (hInv : (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.InvN (m + 1) rem snap s)
    (hReach : (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.Reach (m + 1) s)
    (hRegs : snap'.data.regs = snap.data.regs)
    (hMemHi : ∀ a ≥ compNatHB (sessionIOBound ℓ qep n), snap'.data.mem a = snap.data.mem a) :
    (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.InvN m
        (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s ∧
      (hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW).w0.Reach m s := by
  refine ⟨?_, hReach⟩
  change NatInv2Kind w (aEnc ℓ X25519Pt) (compNatHB (sessionIOBound ℓ qep n)) _ _ _ _ _ _ _ snap' s
  change NatInv2Kind w (aEnc ℓ X25519Pt) (compNatHB (sessionIOBound ℓ qep n)) _ _ _ _ _ _ _ snap s at hInv
  unfold NatInv2Kind NatInvAt at hInv ⊢
  obtain ⟨hLo, hHi, _, hRepr⟩ := hInv
  have hRepr' : Repr w (aEnc ℓ X25519Pt) (compNatHB (sessionIOBound ℓ qep n))
      (snap'.data.regs regHp) snap'.data.mem _ s (snap'.data.regs regSt) := by
    rw [hRegs]
    exact Repr_stable w (aEnc ℓ X25519Pt) (fun a ha _ => hMemHi a ha) _ s _ hRepr
  have hc0Le : bhKindCounts b qStart (∑ j ∈ Finset.range qStart, qs j) 0 - rem 0 ≤
      bhKindCounts b qStart (∑ j ∈ Finset.range qStart, qs j) 0 -
        Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) 0 := by
    by_cases h0 : bhQueryKind gq = 0
    · rw [h0, Function.update_self]; have := hrem 0; omega
    · rw [Function.update_of_ne (Ne.symm h0)]
  have hc1Le : bhKindCounts b qStart (∑ j ∈ Finset.range qStart, qs j) 1 - rem 1 ≤
      bhKindCounts b qStart (∑ j ∈ Finset.range qStart, qs j) 1 -
        Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1) 1 := by
    by_cases h1 : bhQueryKind gq = 1
    · rw [h1, Function.update_self]; have := hrem 1; omega
    · rw [Function.update_of_ne (Ne.symm h1)]
  exact ⟨hRegs ▸ hLo, le_trans (hRegs ▸ hHi) (hp2Kind_mono hc0Le hc1Le),
    le_trans (hp2Kind_mono (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_add_right _ _), hRepr'⟩

private theorem abstract_hndlHop1_handle_halts_canon_flat (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWC : Hop1WidthCore w ℓ qep n b.q_total qStart (∑ k ∈ Finset.range qStart, qs k))
    (hFitsRam : Fits w (ramTime
      (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n)))
    (P_sat : CostedReduction (atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool)
    (Reach : ℕ → P_sat.σ.denote → Prop)
    (H : BaseAbstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ P_sat Reach)
    (hQDomK : ∀ m s (gq : (BhCliGA S ℓ).Domain), Reach m s → (BitCodec.encode gq).length ≤ n →
      WireQDom (adapterCompileIfaceR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A
        (hop1KindMatchDomPred S ℓ w (sessionIOBound ℓ qep n) (hwPos hwWin) (bhQueryKind gq))
        (wireEval P_sat.handle (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq) .nil)))) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let W0 := baseWitnessOf S ℓ qep b qStart qs w n hwWin hℓ P_sat Reach
    let nAns := sessionGameAnsBound ℓ qep n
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
          out.length ≤ nAns ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', W0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            W0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) pH tH ansW
        snap (BitCodec.encode gq) := by
  have hBoth := abstract_handle_halts_canon_both S ℓ qep b qStart qs w n hwWin hℓ hWC hFitsRam
    P_sat Reach H hQDomK 0 (Nat.zero_le _)
  exact fun m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen =>
    proj_both_to_flat (hBoth m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen)

theorem hndlHop1Base_handle_halts_canon_flat (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    let nAns := sessionGameAnsBound ℓ qep n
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
          out.length ≤ nAns ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', H.w0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            H.w0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) R₁.handleP tH ansW
        snap (BitCodec.encode gq) := by
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  exact abstract_hndlHop1_handle_halts_canon_flat S ℓ qep b qStart qs w n hwWin hℓ hWC
    (fitsRam_of_hW hW)
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (Hop1Reach S ℓ b qStart w (hwPos hwWin))
    (base_abstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ hWC)
    (@hop1_wireQDom_handle_kindMatch S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ
      hWC (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)))

/-- Disjointness headroom: `qStart` words fit cleanly at the top of `[0, ramTime c_exec qTot nIO)`
strictly above `compNatHB nIO` and all addresses ever touched by `R₁`. -/
theorem hndlHop1Base_corrBase_gt_HB (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (n : ℕ) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    compNatHB nIO + qStart ≤ ramTime c_exec qTot nIO := by
  intro nIO qDR qTot c_exec
  have hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO := two_pow_28_le_sessionIOBound ℓ qep n
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [h28] at hnIO
  have hq : qStart ≤ qStart * (nIO + 1) := Nat.le_mul_of_pos_right qStart (Nat.succ_pos nIO)
  have hqTot : qStart * (nIO + 1) ≤ qTot * (nIO + 1) := Nat.mul_le_mul_right (nIO + 1) (by omega)
  dsimp only [compNatHB, ramTime, ramTimeK, ramQueryIOK, ramTime0]
  have hExp : 1024 * ((qTot + 1) * (nIO + 1)) = 1024 * (nIO + 1) + 1024 * (qTot * (nIO + 1)) := by ring
  rw [hExp]
  omega

theorem lt13_numRegs : 13 < numRegs := by unfold numRegs; omega
theorem lt14_numRegs : 14 < numRegs := by unfold numRegs; omega

private theorem phaseProg_last_eq (pc : PhaseCode) (body : RAMProgram numRegs) :
    0 < (phaseProg pc body).length ∧
    (phaseProg pc body)[(phaseProg pc body).length - 1]? = some (.halt pc.ptr pc.len) := by
  have hEq : phaseProg pc body = (pc.pre ++ body ++ pc.suf) ++ [.halt pc.ptr pc.len] := by
    simp [phaseProg, List.append_assoc]
  rw [hEq]
  generalize pc.pre ++ body ++ pc.suf = l
  exact ⟨by simp, by
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl⟩

/-- The final instruction of `R₁.handleP` is `.halt ⟨13, _⟩ ⟨14, _⟩` (`regOut`, `regLen`). -/
theorem hndlHop1Base_handle_last_eq (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    0 < R₁.handleP.length ∧
    R₁.handleP[R₁.handleP.length - 1]? =
      some (.halt (⟨13, lt13_numRegs⟩ : Fin R₁.r) (⟨14, lt14_numRegs⟩ : Fin R₁.r)) := by
  intro H R₁
  have hRes := phaseProg_last_eq H.w0.rc.step
    (compileComp w (hop1EMF ℓ w)
      (concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) (adapterSampCodeR S ℓ w (hwPos hwWin))
        (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).qc)
      (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin)).handle
      H.w0.rc.step.offs H.w0.rc.step.dst H.w0.rc.step.pre.length)
  have hPtr : H.w0.rc.step.ptr = ⟨13, lt13_numRegs⟩ := rfl
  have hLen : H.w0.rc.step.len = ⟨14, lt14_numRegs⟩ := rfl
  rw [hPtr, hLen] at hRes
  exact hRes

/-- Tightened init-phase halting with all touched addresses `< ramTime - qStart` (disjoint from
the `[corrBase, ramTime)` FS corruption-flag array). -/
theorem hndlHop1Base_init_halts_canon_lt (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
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
    RAMPhaseHaltsStepAt W w R₁.initP R₁.tInit 0 H.w0.S_mem ansW
      (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO - qStart)
      (fun _ snap₀ => ∃ s₀, H.w0.InvN qTot counts snap₀ s₀ ∧ H.w0.Reach qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.initP R₁.tInit ansW
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  exact abstract_init_halts_canon S ℓ qep b qStart qs w n hwWin hℓ hWC (fitsRam_of_hW hW)
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (Hop1Reach S ℓ b qStart w (hwPos hwWin))
    (base_abstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ hWC)
    qStart le_rfl

/-- Tightened handle-phase halting + canonical queries + exact last-PC halt, with all touched
addresses `< ramTime - qStart` (disjoint from `[corrBase, ramTime)`). -/
theorem hndlHop1Base_handle_halts_canon_flat_lt (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R₁ := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    let nAns := sessionGameAnsBound ℓ qep n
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
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO - qStart) →
      H.w0.InvN (m + 1) rem snap s → H.w0.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ n →
      let tH := stepFuel w R₁.tStep R₁.tStepK ws.game gq
      RAMPhaseHaltsStepAt W w R₁.handleP tH 1 H.w0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO - qStart)
        (fun out snap' =>
          out.length ≤ nAns ∧
          BitCodec.encode gq ++ out =
            BitCodec.encode (⟨gq, ws.game.decR gq out⟩ : Σ q', (BhCliGA S ℓ).Range q') ∧
          ∃ s', H.w0.InvN m (Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)) snap' s' ∧
            H.w0.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W w (hop1KindMatchQBufOK S ℓ nIO (bhQueryKind gq)) R₁.handleP tH ansW
        snap (BitCodec.encode gq) ∧
      (∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ _root_.MainSecurity.supportAnsAt (spec := W) ansW
          (ramRunPhase (spec := W) w RAMMacros.none R₁.handleP tH snap (BitCodec.encode gq)) →
        c_end.pc = R₁.handleP.length - 1) := by
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  have hBoth := abstract_handle_halts_canon_both S ℓ qep b qStart qs w n hwWin hℓ hWC
    (fitsRam_of_hW hW)
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (Hop1Reach S ℓ b qStart w (hwPos hwWin))
    (base_abstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ hWC)
    (@hop1_wireQDom_handle_kindMatch S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ
      hWC (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ).A (cliHop1AnsPred_bounds S ℓ w (hwPos hwWin)))
    qStart le_rfl
  exact fun m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen =>
    proj_both_to_flat_extra (hBoth m rem snap s gq hm hremPos hremLe hsnapTch hInv hReach hlen)

/-- Tightened finish-phase halting with all touched addresses `< ramTime - qStart` (disjoint from
`[corrBase, ramTime)`). -/
theorem hndlHop1Base_finish_halts_canon_lt (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ)
    (hwWin : RAMWordWindow w) (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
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
    ∀ m rem snap s (bOut : Bool),
      m ≤ qTot → (∀ k, rem k ≤ counts k) →
      (∀ a ∈ snap.touched, a < ramTime c_exec qTot nIO - qStart) →
      H.w0.InvN m rem snap s → H.w0.Reach m s →
      RAMPhaseHaltsStepAt W w R₁.finishP R₁.tFin 0 H.w0.S_mem ansW
        (fun touched => ∀ a ∈ touched, a < ramTime c_exec qTot nIO - qStart)
        (fun out _ => ∃ y tail, BitCodec.decode (α := Bool) out = some (y, tail))
        snap (BitCodec.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W w (hop1OnlyBhQBufOK S ℓ nIO) R₁.finishP R₁.tFin ansW
        snap (BitCodec.encode bOut) := by
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  exact abstract_finish_halts_canon S ℓ qep b qStart qs w n hwWin hℓ hWC (fitsRam_of_hW hW)
    (cliAdapterHop1PureSat S ℓ b qStart w (hwPos hwWin))
    (Hop1Reach S ℓ b qStart w (hwPos hwWin))
    (base_abstractSpec S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hS hℓ hWC)
    qStart le_rfl

end BaseResidual

/-! ## §3. Sharp Length, `descBits`, and `relocTransducer1BitsTight` Bounds -/

section TightReloc

private theorem wideBits_const_le_390_b {N : ℕ} (r : Fin numRegs) {v : ℕ} (hv : v ≤ 2 ^ 193) :
    wideBits N (RAMInstr.const r v) ≤ 390 := by
  have hr : r.val < 16 := by simpa [numRegs] using r.isLt
  have hfm : fmax (RAMInstr.const r v) ≤ 2 ^ 193 := by
    dsimp only [fmax]
    have : 16 ≤ (2 : ℕ) ^ 193 := by norm_num
    omega
  have h193 : natFieldBits (2 ^ 193) = 390 := by simpa using natFieldBits_two_pow 193
  exact (Computational.Proofs.WordRAM.Compile.CodeSize.wideBits_le N _).trans
    ((Computational.Proofs.WordRAM.Compile.DescBits.natFieldBits_mono hfm).trans (by omega))

private theorem wideBits_const_zero_of_le_b {N : ℕ} (h15 : 15 ≤ N) (r : Fin numRegs) {v : ℕ}
    (hv : v ≤ N) : wideBits N (RAMInstr.const r v) = 0 := by
  have hr : r.val < 16 := by simpa [numRegs] using r.isLt
  dsimp only [wideBits, fmax]
  exact ite_eq_left_iff.2 fun h => absurd (max_le (by omega) hv) h

private theorem baseRC_of_caps27 (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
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
    let rc := baseRC_of S ℓ qep b qStart w n hwWin hℓ P_sat
    (rc.init.pre.length + rc.init.suf.length ≤ 39 ∧
      wideSum (2 ^ 27) rc.init.pre + wideSum (2 ^ 27) rc.init.suf ≤ 780 ∧
      (∀ k ∈ rc.init.offs, k ≤ 2 ^ 27) ∧ rc.init.dst + compReq E EC P_sat.init ≤ 2 ^ 27) ∧
    (rc.step.pre.length + rc.step.suf.length ≤ 15266 ∧
      wideSum (2 ^ 27) rc.step.pre + wideSum (2 ^ 27) rc.step.suf ≤ 390 ∧
      (∀ k ∈ rc.step.offs, k ≤ 2 ^ 27) ∧ rc.step.dst + compReq E EC P_sat.handle ≤ 2 ^ 27) ∧
    (rc.fin.pre.length + rc.fin.suf.length ≤ 63 ∧
      wideSum (2 ^ 27) rc.fin.pre + wideSum (2 ^ 27) rc.fin.suf ≤ 390 ∧
      (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 27) ∧ rc.fin.dst + compReq E EC P_sat.finish ≤ 2 ^ 27) := by
  intro hw0 qcSpec E EC rc
  change compLen E EC P_sat.init ≤ 2 ^ 24 at hlI
  change compLen E EC P_sat.handle ≤ 2 ^ 24 at hlH
  change compLen E EC P_sat.finish ≤ 2 ^ 24 at hlF
  have hw192 : w ≤ 192 := hwWin.2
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
    (fun o _ => sp_unitSerA [] o) (by rw [unitLayA_phaseDesLen, unitSerA_len_eq]; omega)
  rw [unitLayA_phaseDesLen, unitSerA_len_eq] at hInitPC
  have hFinPC := natFinishPC_size_wide (S := atomicSig ℓ X25519Pt) (N₀ := 2 ^ 27)
    (enc := aEnc ℓ X25519Pt) hw0 h15 hw27 (compNatFB (sessionIOBound ℓ qep n))
    (3 + compReq E EC P_sat.finish) 5000 (compLen E EC P_sat.finish) (w + 50) 23
    (boolLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := X25519Pt) w []) (dst := 3) (by norm_num)
    (fun o ho => sp_boolSerA [] o ho) (by rw [boolLayA_phaseDesLen, boolSerA_len_eq]; omega)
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
  have hHBw := wideBits_const_le_390_b (N := 2 ^ 27) regHp hHB193
  have hFBw := wideBits_const_le_390_b (N := 2 ^ 27)
    Computational.Proofs.WordRAM.Compile.Interface.regFp hFB193
  have h8ell : wideBits (2 ^ 27)
      (RAMInstr.const Computational.Proofs.WordRAM.Compile.MacroWord.Nav.rN (8 * ℓ)) = 0 :=
    wideBits_const_zero_of_le_b h15 _ (by omega)
  have hrcI : rc.init = Computational.Proofs.WordRAM.Native.PqPhaseCodec.natInitPC hw0
      (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n))
      (3 + compReq E EC P_sat.init) 50000 (compLen E EC P_sat.init) (w + 25) 10
      (unitLayA (ℓ := ℓ) (Pt := X25519Pt)) trivial (unitSerA (ℓ := ℓ) (Pt := X25519Pt) w) 3 := rfl
  have hrcS : rc.step = compHandlePC S ℓ w X25519Pt (hwFour hwWin)
      (compNatFB (sessionIOBound ℓ qep n)) (3 + compReq E EC P_sat.handle)
      (hop1KFuel0 S ℓ b qStart (sessionIOBound ℓ qep n) + hop1KFuel1 (sessionIOBound ℓ qep n))
      (compLen E EC P_sat.handle) (bhQueryTD w n) (cliNatTSS ℓ) 3 :=
    cliHandlePC_eq_compHandlePC S ℓ w X25519Pt (hwFour hwWin) _ _ _ _ _ _ _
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

private theorem compilePhase_len_and_bits16_le_27 {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {w : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hw : w ≤ 2 ^ 27) (hEW : ExtWOp (2 ^ 27) opW E) (hQW : QueryW (2 ^ 27) qc)
    (pc : PhaseCode) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (hNs : NoSamples cm)
    {cP cL Wpc : ℕ}
    (hLenP : pc.pre.length + pc.suf.length ≤ cP)
    (hWideP : wideSum (2 ^ 27) pc.pre + wideSum (2 ^ 27) pc.suf ≤ Wpc)
    (hOffs : ∀ k ∈ pc.offs, k ≤ 2 ^ 27)
    (hd : pc.dst + compReq E (concreteExtCodeC sc qc) cm ≤ 2 ^ 27)
    (hcL : compLen E (concreteExtCodeC sc qc) cm ≤ cL)
    (hl : cP + cL + 1 ≤ 2 ^ 27) :
    (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 ∧
    ramProgramBits (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      70 + 102 * (cP + cL + 1) + Wpc + compLitW cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op_noSamples E sc qc (by norm_num : 15 ≤ (2 : ℕ) ^ 27)
    hw hEW hQW cm hNs pc.offs pc.dst pc.pre.length hOffs hd (by omega)
  have hlen : (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤ cP + cL + 1 := by
    rw [compilePhase_length, h1]; omega
  have hh : wideBits (2 ^ 27) (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := by simpa [numRegs] using pc.ptr.isLt
    have hq : pc.len.val < 16 := by simpa [numRegs] using pc.len.isLt
    dsimp only [wideBits, fmax]
    exact ite_eq_left_iff.2 fun h => absurd (max_le (le_trans (Nat.le_of_lt hp) (by norm_num))
      (le_trans (Nat.le_of_lt hq) (by norm_num))) h
  have hwide : wideSum (2 ^ 27) (compilePhase w E (concreteExtCodeC sc qc) pc cm) ≤
      Wpc + compLitW cm + compOpW opW cm := by
    simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh,
      show wideSum (2 ^ 27) ([] : List (RAMInstr numRegs)) = 0 from rfl]; omega
  have hprog := ramProgramBits16_le (by norm_num : 15 ≤ (2 : ℕ) ^ 27) (hlen.trans hl)
  rw [show natFieldBits (2 ^ 27) = 58 by simpa using natFieldBits_two_pow 27] at hprog
  have hmul : 102 * (compilePhase w E (concreteExtCodeC sc qc) pc cm).length ≤
      102 * (cP + cL + 1) := Nat.mul_le_mul_left 102 hlen
  exact ⟨hlen, by omega⟩

private theorem plainProg_app {r : ℕ} {p q : RAMProgram r} (hp : PlainProg p) (hq : PlainProg q) :
    PlainProg (p ++ q) := plainProg_append.mpr ⟨hp, hq⟩

private theorem plainProg_cons' {r : ℕ} {i : RAMInstr r} {p : RAMProgram r}
    (hi : isPlainInstr i = true) (hp : PlainProg p) : PlainProg (i :: p) :=
  plainProg_cons.mpr ⟨hi, hp⟩

private theorem plainProg_flatMap {r : ℕ} {α : Type} (l : List α) (f : α → RAMProgram r)
    (hf : ∀ x ∈ l, PlainProg (f x)) : PlainProg (l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.flatMap_cons]
      exact plainProg_app (hf a (by simp)) (ih fun x hx => hf x (by simp [hx]))

private theorem plainProg_iteC {cnd : _root_.MainSecurity.RAMCond numRegs} {o : ℕ}
    {el th : ℕ → List (RAMInstr numRegs)}
    (hel : ∀ o', PlainProg (el o')) (hth : ∀ o', PlainProg (th o')) :
    PlainProg (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.iteC cnd o el th) := by
  unfold Computational.Proofs.WordRAM.Compile.MacroWord.Ser.iteC
  exact plainProg_cons' rfl (plainProg_app (hel _) (plainProg_cons' rfl (hth _)))

private theorem plainProg_navCode (π : List Bool) :
    PlainProg (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode π) := by
  unfold Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps
  refine plainProg_cons' rfl (plainProg_flatMap π _ fun b _ => ?_)
  cases b <;> rfl

private theorem plainProg_wrConstSeq (lenR : Fin numRegs) (bs : List Bool) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Native.SerI.wrConstSeq lenR bs o) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b tl ih =>
      unfold Computational.Proofs.WordRAM.Native.SerI.wrConstSeq
      exact plainProg_app (by cases b <;> rfl) (ih _)

private theorem plainProg_nserPrefixed {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t π)
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.SerI.nserPrefixed h13 pre A).code o) :=
  plainProg_app (plainProg_wrConstSeq lenR pre o) (hA _)

private theorem plainProg_nserBranch {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t u : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val)
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t (π ++ [true]))
    (B : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, PlainProg (A.code o)) (hB : ∀ o, PlainProg (B.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.PqPhaseLaySer.nserBranch h13 A B).code o) :=
  plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC hB hA))

private theorem plainProg_sessFlatSer {S : Sig} [_root_.ReductionDsl.SigCodec S] {w : ℕ}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat t = true)
      (π : List Bool) (o : ℕ),
      PlainProg ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (w := w) h13 t ht π).code o)
  | .base _, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .unit, _, _, _ => rfl
  | .bool, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .nat, _, π, _ => plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .opt t, ht, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 t ht (π ++ [false]) _)) (fun _ => rfl))
  | .prod t u, ht, π, o =>
      plainProg_app (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [false]) o)
        (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _)
  | .sum t u, ht, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_cons' rfl (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 u (Bool.and_eq_true_iff.1 ht).2 (π ++ [true]) _))
        (fun _ => plainProg_app rfl (plainProg_sessFlatSer h13 t (Bool.and_eq_true_iff.1 ht).1 (π ++ [true]) _))))
  | .list _, ht, _, _ | .tbl _, ht, _, _ => Bool.noConfusion ht

private theorem plainProg_sidChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre π : List Bool) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sidChalSer
      (ℓ := ℓ) (Pt := Pt) S w h13 pre π).code o) := by
  unfold Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sidChalSer
  exact plainProg_nserBranch h13 _ _
    (plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _))
    (plainProg_nserBranch h13 _ _
      (plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _))
      (plainProg_nserBranch h13 _ _
        (plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _))
        (plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _)))) o

private theorem plainProg_keyIndChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : ℕ) :
    PlainProg ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).code o) := by
  unfold keyIndChalSer
  repeat (
    refine plainProg_nserBranch h13 _ _ (fun _ => ?_) (fun _ => ?_) _
    · first
      | exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) _
      | exact plainProg_sidChalSer S w h13 _ _ _)
  exact plainProg_nserPrefixed h13 _ _ (plainProg_sessFlatSer h13 _ _ _) _

private theorem plainProg_nwSerCodeS {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {stk : ℕ} {t : Ty S}
    (S0 : Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS w enc lenR stk t [])
    (src : Fin numRegs) (o : ℕ) (hS : ∀ o', PlainProg (S0.code o')) :
    PlainProg (nwSerCodeS S0 src o) := plainProg_app rfl (plainProg_app (hS _) rfl)

private theorem plainProg_ofNSerI {S₀ : Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {lenR : Fin numRegs} {t : Ty S₀} {π : List Bool}
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t π)
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI A).code o) := hA o

private theorem plainProg_nserNat {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (π : List Bool) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Native.SerI.nserNat (S := S) (w := w) (enc := enc)
      h13 π).code o) := by
  unfold Computational.Proofs.WordRAM.Native.SerI.nserNat
  exact plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)

private theorem plainProg_cliSessIdxSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (gS : _root_.ReductionDsl.E2ESessionTag) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched.cliSessIdxSer
      (ℓ := ℓ) (Pt := Pt) w gS).code o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched.cliSessIdxSer
    Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.nsersProd
  exact plainProg_app
    (plainProg_ofNSerI _ (plainProg_nserPrefixed _ _ _ (plainProg_nserNat _ _)) _)
    (plainProg_ofNSerI _ (plainProg_nserPrefixed _ _ _ (plainProg_sessFlatSer _ _ _ _)) _)

private theorem plainProg_cpFrame (fr : Computational.Proofs.WordRAM.Native.Layout.Frame) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Native.Code.cpFrame fr o) := by
  induction fr generalizing o with
  | fixed k => rfl
  | listFixed k => rfl
  | seq f g ihf ihg =>
      unfold Computational.Proofs.WordRAM.Native.Code.cpFrame
      exact plainProg_app (ihf o) (ihg _)

mutual
private theorem plainProg_ndes {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (L : Computational.Proofs.WordRAM.Native.Layout.Lay t)
    (hL : Computational.Proofs.WordRAM.Native.Des.LayW w L) (o : ℕ),
    PlainProg ((Computational.Proofs.WordRAM.Native.Des.ndes w enc hw L hL).code o)
  | _, .unit, _, _ | _, .bool, _, _ | _, .nat, _, _ | _, .natFix _, _, _ => rfl
  | _, .base _ fr, _, o => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesI.ndesBase,
        Computational.Proofs.WordRAM.Native.Code.rdBase]
      exact plainProg_app (plainProg_cons' rfl (plainProg_app (plainProg_cpFrame fr _) rfl)) rfl
  | _, .opt L, hL, _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesComb.ndesOpt,
        Computational.Proofs.WordRAM.Native.DesComb.ndesOptCode]
      exact plainProg_app rfl (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hL _) rfl)) (fun _ => rfl))
  | _, .sum L M, hLM, _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesComb.ndesSum,
        Computational.Proofs.WordRAM.Native.DesComb.ndesSumCode]
      exact plainProg_app rfl (plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw M hLM.2 _) rfl))
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLM.1 _) rfl)))
  | _, .prod L M, hLM, o => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesComb.ndesProd]
      exact plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLM.1 _)
        (plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw M hLM.2 _) rfl)))
  | _, .list L, hL, _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesList.ndesList,
        Computational.Proofs.WordRAM.Native.DesList.ndesListCode]
      exact plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl
        (plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hL _)
          (plainProg_app rfl (plainProg_app rfl (plainProg_cons' rfl rfl)))))))
  | _, .tag T, hT, _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ndes,
        Computational.Proofs.WordRAM.Native.DesTag.ndesTag,
        Computational.Proofs.WordRAM.Native.DesTag.ndesTagCode]
      exact plainProg_app rfl (plainProg_app rfl (plainProg_ntag w enc hw T hT.2 _))

private theorem plainProg_ntag {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (T : Computational.Proofs.WordRAM.Native.Layout.TagLay t)
    (hT : Computational.Proofs.WordRAM.Native.Des.TagW w T) (o : ℕ),
    PlainProg ((Computational.Proofs.WordRAM.Native.Des.ntag w enc hw T hT).code o)
  | _, .one L, hL, o => plainProg_ndes w enc hw L hL o
  | _, .cons L T, hLT, _ => by
      dsimp only [Computational.Proofs.WordRAM.Native.Des.ntag,
        Computational.Proofs.WordRAM.Native.DesTag.ntagCons,
        Computational.Proofs.WordRAM.Native.DesTag.ntagConsCode]
      exact plainProg_iteC
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ntag w enc hw T hLT.2 _) rfl))
        (fun _ => plainProg_app rfl (plainProg_app (plainProg_ndes w enc hw L hLT.1 _) rfl))
end

private theorem plainProg_nwCode {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Computational.Proofs.WordRAM.Native.Layout.Lay t}
    (D : Computational.Proofs.WordRAM.Native.DesI.NDesI w enc L)
    (inp off dstR : Fin numRegs) (o : ℕ) (hD : ∀ o', PlainProg (D.code o')) :
    PlainProg (Computational.Proofs.WordRAM.Native.DesFOKN.nwCode D inp off dstR o) := by
  unfold Computational.Proofs.WordRAM.Native.DesFOKN.nwCode
  exact plainProg_app rfl (plainProg_app (hD _) rfl)

private theorem plainProg_sLayKDesCode (ℓ kPt w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sLayKDesCode
      ℓ kPt w Pt hw t h o) :=
  plainProg_nwCode _ _ _ _ _ (plainProg_ndes w _ hw _ _)

private theorem plainProg_ctlClampDesCode (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.ctlClampDesCode ℓ w hw0 o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.ctlClampDesCode
  exact plainProg_app rfl (plainProg_iteC (plainProg_sLayKDesCode ℓ _ w X25519Pt hw0 _ _) (fun _ => rfl))

private theorem plainProg_rrClampDesCode (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrClampDesCode ℓ w hw0 o) := by
  have hBody : PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrCheckBody0 w o) := by
    unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrCheckBody0
      Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrSomeArm0
      Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrAcceptedArm0
      Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrInnerIte0
      Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrChkNat0
    exact plainProg_app (plainProg_app (plainProg_app rfl rfl)
      (plainProg_iteC (fun _ => plainProg_app rfl (plainProg_iteC (fun _ =>
        plainProg_app (plainProg_app (plainProg_app rfl rfl) rfl)
          (plainProg_iteC (fun _ => plainProg_app (plainProg_app (plainProg_app rfl rfl) rfl)
            (plainProg_iteC (fun _ => rfl) (fun _ => rfl))) (fun _ => rfl))) (fun _ => rfl)))
        (fun _ => rfl))) rfl
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrClampDesCode
  exact plainProg_app hBody (plainProg_iteC (plainProg_sLayKDesCode ℓ _ w X25519Pt hw0 _ _) (fun _ => rfl))

private theorem counts_codeQueryNS_zero_le_b {stk lS lG : ℕ}
    {serC desC : ℕ → List (RAMInstr numRegs)} {cap : ℕ}
    (hS : ∀ o, PlainProg (serC o)) (hD : ∀ o, PlainProg (desC o))
    {offs : Computational.Proofs.WordRAM.Compile.Interface.Slots} {dst o : ℕ} :
    progQueryCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
    progHaltCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 1 ∧
    progMacroCount (codeQueryNS stk serC (zeroLenGuardBlk cap) desC lS lG offs dst o) ≤ 0 := by
  obtain ⟨s1, s2, s3⟩ := plainProg_counts_zero (hS (o + 6))
  obtain ⟨d1, d2, d3⟩ := plainProg_counts_zero (hD (o + 6 + lS + 1 + lG + 4))
  have hG : progQueryCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 ∧
      progHaltCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 1 ∧
      progMacroCount (zeroLenGuardBlk cap (o + 6 + lS + 1)) = 0 := ⟨rfl, rfl, rfl⟩
  obtain ⟨p1, p2, p3⟩ := plainProg_counts_zero (p := qSeg1S stk (offs.headD 0)) rfl
  obtain ⟨q1, q2, q3⟩ := plainProg_counts_zero (p := Computational.Proofs.WordRAM.Compile.QueryGN.qSeg3N) rfl
  obtain ⟨r1, r2, r3⟩ := plainProg_counts_zero (p := Computational.Proofs.WordRAM.Compile.Prims.storeSlot
    Computational.Proofs.WordRAM.Compile.Phase.regX
    Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
  simp only [codeQueryNS, progQueryCount_append, progHaltCount_append, progMacroCount_append]
  have hQ' : ∀ a b c d : Fin numRegs, progQueryCount [RAMInstr.query (r := numRegs) a b c d] = 1 ∧
      progHaltCount [RAMInstr.query (r := numRegs) a b c d] = 0 ∧
      progMacroCount [RAMInstr.query (r := numRegs) a b c d] = 0 := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  simp only [hQ']
  omega

private def hop1TagQ {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → ℕ
  | .inl (.inr (.inr _)) => 1
  | _ => 0

private theorem queryCountsOK_cliHop1QueryCodeTotal_b (S : Setup) (ℓ w : ℕ)
    (hw0 : 0 < w) (hw4 : 4 ≤ w) (capS : ℕ) :
    QueryCountsOK (cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS)
      (@hop1TagQ S ℓ w hw0) (@hop1TagQ S ℓ w hw0) (@hop1TagQ S ℓ w hw0) := by
  have hAll : ∀ g offs dst o,
      progQueryCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ g ∧
      progHaltCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ g ∧
      progMacroCount ((cliHop1QueryCodeTotal S ℓ w hw0 hw4 capS).gQ g offs dst o) ≤ hop1TagQ g := by
    intro g offs dst o
    rcases g with (⟨_, _⟩ | (s | g0)) | _
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
      obtain ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := Computational.Proofs.WordRAM.Compile.Prims.storeSlot
        Computational.Proofs.WordRAM.Compile.Phase.regX
        Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
      omega
    · exact nomatch s
    · cases g0 with
      | ki =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_b
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_ofNSerI _
              (plainProg_keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w
                Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true, false, false])))
            (fun o' => plainProg_nwCode _ _ _ _ o' (plainProg_ndes w _ _ _ _))
            (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
      | ctl =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_b
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_ofNSerI _
              (plainProg_sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w
                Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true, false, true] [])))
            (plainProg_ctlClampDesCode ℓ w hw0) (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
      | tr | ch =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_b
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_cliSessIdxSer (Pt := X25519Pt) w _))
            (plainProg_sLayKDesCode ℓ _ w X25519Pt hw0 _ _) (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
      | dl | ij =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_b
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_cliSessIdxSer (Pt := X25519Pt) w _))
            (plainProg_rrClampDesCode ℓ w hw0) (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
      | cr =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le_b
            (desC := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.optBaseTailDesCode w)
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_cliSessIdxSer (Pt := X25519Pt) w _))
            (fun o' => by
              unfold Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.optBaseTailDesCode
              exact plainProg_app rfl (plainProg_iteC (fun _ => rfl) (fun _ => rfl)))
            (offs := offs) (dst := dst) (o := o)
          exact ⟨q1, h1, m1.trans (Nat.zero_le 1)⟩
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
      obtain ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := Computational.Proofs.WordRAM.Compile.Prims.storeSlot
        Computational.Proofs.WordRAM.Compile.Phase.regX
        Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
      omega
  exact ⟨fun g offs dst o => (hAll g offs dst o).1,
    fun g offs dst o => (hAll g offs dst o).2.1, fun g offs dst o => (hAll g offs dst o).2.2⟩

private theorem plainExt_hop1EMF_b (ℓ w : ℕ) (hWin : RAMWordWindow w) : PlainExt (hop1EMF ℓ w) := by
  have hFull := plainExt_compFullEMFInst ℓ X25519Pt w hWin
  have hLoop := plainExt_loopBase (atomicPureOps ℓ X25519Pt)
  have hEqOp : ∀ o : (atomicPureOps ℓ X25519Pt).Op, o ≠ .spqrStateSplit →
      (hop1ExtraTbl ℓ X25519Pt w) o =
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compExtraTblInst
          ℓ X25519Pt w hWin) o := by
    intro o ho
    rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compExtraTblInst_eq_orElse]
    cases o with
    | spqrStateSplit => exact absurd rfl ho
    | encodeSessionRecord =>
        simp [hop1ExtraTbl, InlineTbl.orElse,
          Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl,
          Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord.atomicEncodeSessionRecordTbl]
    | _ =>
        simp [hop1ExtraTbl, InlineTbl.orElse,
          Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit.atomicSpqrStateSplitTbl,
          Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord.atomicEncodeSessionRecordTbl]
  refine ⟨hFull.findB, hFull.anyB, hFull.mapB, hFull.foldrB, fun o ga la hga => ?_⟩
  by_cases ho : o = .spqrStateSplit
  · subst ho
    change PlainGen (Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE
      (Computational.Proofs.WordRAM.Compile.LoopBaseExt.loopBase (atomicPureOps ℓ X25519Pt))
      (compFullTbl ℓ X25519Pt w (hop1ExtraTbl ℓ X25519Pt w)) |>.op .spqrStateSplit ga la)
    dsimp only [Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
      InlineTbl.orElse, hop1ExtraTbl]
    cases hB : (Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compBaseMFTbl
        ℓ X25519Pt w) .spqrStateSplit with
    | none => simp only [reduceCtorEq, ↓reduceDIte]; exact hLoop.op .spqrStateSplit ga la hga
    | some io =>
        have hF := hFull.op .spqrStateSplit ga la hga
        dsimp only [compFullEMFInst, compFullEMF,
          Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
          InlineTbl.orElse] at hF
        rw [hB] at hF; exact hF
  · have hF := hFull.op o ga la hga
    dsimp only [hop1EMF, compFullEMFInst, compFullEMF,
      Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
      InlineTbl.orElse] at hF ⊢
    rw [hEqOp o ho]; exact hF

private theorem compQW_reSampC_b {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f) qW
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f cm) = compQW qW cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, compQW,
        compQW_reSampC_b f qW c, compQW_reSampC_b f qW k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, compQW,
        compQW_reSampC_b f qW c, compQW_reSampC_b f qW d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, compQW, compQW_reSampC_b f qW b]

private theorem compQW_compUnInl_b {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp cm),
      compQW qW (compUnInl cm h) = compQW qW cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, h => by simp [compUnInl, compQW, compQW_compUnInl_b qW c h.1, compQW_compUnInl_b qW k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp [compUnInl, compQW, compQW_compUnInl_b qW c h.2.1, compQW_compUnInl_b qW d h.2.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h => by
      simp [compUnInl, compQW, compQW_compUnInl_b qW b h.2]
  | _, _, .consumeFirstM _ _ b _, h => by simp [compUnInl, compQW, compQW_compUnInl_b qW b h.2.1]
  | _, _, .foldM _ _ _ b, h => by simp [compUnInl, compQW, compQW_compUnInl_b qW b h.2.2]

private theorem compQW_renameM_b {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) :
    ∀ {Γ Γ' : List (Ty S)} {t : Ty S}
      (ρ : ∀ ⦃u⦄, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Γ' u) (cm : Comp O I Γ t),
      compQW qW (cm.renameM ρ) = compQW qW cm
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW, compQW_renameM_b qW ρ c,
        compQW_renameM_b qW (_root_.ReductionDsl.liftRen ρ) k]
  | _, _, _, ρ, .ite _ c d => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW, compQW_renameM_b qW ρ c, compQW_renameM_b qW ρ d]
  | _, _, _, ρ, .caseOpt _ c d => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW, compQW_renameM_b qW ρ c,
        compQW_renameM_b qW (_root_.ReductionDsl.liftRen ρ) d]
  | _, _, _, ρ, .caseSum _ c d => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW,
        compQW_renameM_b qW (_root_.ReductionDsl.liftRen ρ) c,
        compQW_renameM_b qW (_root_.ReductionDsl.liftRen ρ) d]
  | _, _, _, ρ, .iter _ _ b | _, _, _, ρ, .findM _ _ b | _, _, _, ρ, .anyM _ _ b
  | _, _, _, ρ, .mapM _ _ b | _, _, _, ρ, .consumeFirstM _ _ b _ => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW,
        compQW_renameM_b qW (_root_.ReductionDsl.liftRen ρ) b]
  | _, _, _, ρ, .foldM _ _ _ b => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW,
        compQW_renameM_b qW (_root_.ReductionDsl.liftRen (_root_.ReductionDsl.liftRen ρ)) b]

private theorem compQW_liftE_zero_b {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I : Iface S T₁)
    (E : Computational.Proofs.ReductionDsl.OpQuery.TEmbed T₁ T₂)
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T₂)
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T₂)
    (qW : (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I E tbl stbl).Tag → ℕ)
    (hZero : ∀ op, qW (.inl op) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compQW qW (Computational.Proofs.ReductionDsl.OpQuery.liftE I E tbl stbl e) = 0
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      split_ifs
      · rfl
      · simp [compQW, compQW_liftE_zero_b I E tbl stbl qW hZero a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      split_ifs
      · rfl
      · simp [compQW, _root_.ReductionDsl.Comp.wk1, compQW_renameM_b,
          compQW_liftE_zero_b I E tbl stbl qW hZero a, compQW_liftE_zero_b I E tbl stbl qW hZero b]
  | _, _, .letE a b => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      split_ifs
      · rfl
      · simp [compQW, compQW_liftE_zero_b I E tbl stbl qW hZero a, compQW_liftE_zero_b I E tbl stbl qW hZero b]
  | _, _, .ite a b c => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      split_ifs
      · rfl
      · simp [compQW, _root_.ReductionDsl.Comp.wk1, compQW_renameM_b,
          compQW_liftE_zero_b I E tbl stbl qW hZero a,
          compQW_liftE_zero_b I E tbl stbl qW hZero b, compQW_liftE_zero_b I E tbl stbl qW hZero c]
  | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      split_ifs
      · rfl
      · simp [compQW, compQW_renameM_b, compQW_liftE_zero_b I E tbl stbl qW hZero a,
          compQW_liftE_zero_b I E tbl stbl qW hZero b, compQW_liftE_zero_b I E tbl stbl qW hZero c]
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      split_ifs
      · rfl
      · simp [compQW, compQW_renameM_b, compQW_liftE_zero_b I E tbl stbl qW hZero a,
          compQW_liftE_zero_b I E tbl stbl qW hZero b]
  | _, _, .tset a b c => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      split_ifs
      · rfl
      · simp [compQW, _root_.ReductionDsl.Comp.wk1, _root_.ReductionDsl.Comp.wk2, compQW_renameM_b,
          compQW_liftE_zero_b I E tbl stbl qW hZero a,
          compQW_liftE_zero_b I E tbl stbl qW hZero b, compQW_liftE_zero_b I E tbl stbl qW hZero c]
  | _, _, .op o a => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      split_ifs
      · simp [compQW, compQW_liftE_zero_b I E tbl stbl qW hZero a, hZero]
      · rfl
      · simp [compQW, compQW_liftE_zero_b I E tbl stbl qW hZero a]

private theorem compQW_liftC_b {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I : Iface S T₁)
    (E : Computational.Proofs.ReductionDsl.OpQuery.TEmbed T₁ T₂)
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T₂)
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T₂)
    (qW : (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I E tbl stbl).Tag → ℕ)
    (hZeroOp : ∀ op, qW (.inl op) = 0) (hZeroS : ∀ s, qW (.inr (.inl s)) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW qW (Computational.Proofs.ReductionDsl.OpQuery.liftC I E tbl stbl cm) =
        compQW (fun g => qW (.inr (.inr g))) cm
  | _, _, .ret e => by
      simpa [Computational.Proofs.ReductionDsl.OpQuery.liftC, compQW] using
        compQW_liftE_zero_b I E tbl stbl qW hZeroOp e
  | _, _, .bind c k => by
      simp [Computational.Proofs.ReductionDsl.OpQuery.liftC, compQW,
        compQW_liftC_b I E tbl stbl qW hZeroOp hZeroS c,
        compQW_liftC_b I E tbl stbl qW hZeroOp hZeroS k]
  | _, _, .ite b c d => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      split_ifs <;>
        simp [compQW, _root_.ReductionDsl.Comp.wk1, compQW_renameM_b,
          compQW_liftE_zero_b I E tbl stbl qW hZeroOp b,
          compQW_liftC_b I E tbl stbl qW hZeroOp hZeroS c,
          compQW_liftC_b I E tbl stbl qW hZeroOp hZeroS d]
  | _, _, .caseOpt e c d | _, _, .caseSum e c d => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      split_ifs <;>
        simp [compQW, compQW_renameM_b, compQW_liftE_zero_b I E tbl stbl qW hZeroOp e,
          compQW_liftC_b I E tbl stbl qW hZeroOp hZeroS c,
          compQW_liftC_b I E tbl stbl qW hZeroOp hZeroS d]
  | _, _, .sample s e => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      by_cases hs : (stbl s).isSome = true <;>
        by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true
      · simp [hs, hq, compQW, hZeroS]
      · simp [hs, hq, compQW, compQW_liftE_zero_b I E tbl stbl qW hZeroOp e, hZeroS]
      · simp [hs, hq, compQW]
      · simp [hs, hq, compQW, compQW_liftE_zero_b I E tbl stbl qW hZeroOp e]
  | _, _, .query g e => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true
      · simp [hq, compQW]
      · simp [hq, compQW, compQW_liftE_zero_b I E tbl stbl qW hZeroOp e]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      split_ifs <;>
        simp [compQW, compQW_renameM_b, compQW_liftE_zero_b I E tbl stbl qW hZeroOp e,
          compQW_liftC_b I E tbl stbl qW hZeroOp hZeroS b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      split_ifs <;>
        simp [compQW, compQW_renameM_b, compQW_liftE_zero_b I E tbl stbl qW hZeroOp l,
          compQW_liftE_zero_b I E tbl stbl qW hZeroOp mk,
          compQW_liftC_b I E tbl stbl qW hZeroOp hZeroS p]
  | _, _, .foldM _ l z fn => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      split_ifs <;>
        simp [compQW, compQW_renameM_b, compQW_liftE_zero_b I E tbl stbl qW hZeroOp l,
          compQW_liftE_zero_b I E tbl stbl qW hZeroOp z,
          compQW_liftC_b I E tbl stbl qW hZeroOp hZeroS fn]

private theorem compQW_inlR_b {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I₁ : Iface S T) (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ S T)
    (qW : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest I₁ Rt).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I₁ Γ t),
      compQW qW (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR I₁ Rt cm) =
        compQW (fun g => qW (.inl g)) cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR, compQW,
        compQW_inlR_b I₁ Rt qW c, compQW_inlR_b I₁ Rt qW k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR, compQW,
        compQW_inlR_b I₁ Rt qW c, compQW_inlR_b I₁ Rt qW d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR, compQW, compQW_inlR_b I₁ Rt qW b]

private theorem compQW_mapComp_b {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (hO : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.OpsHom S₁ S₂ O₁ O₂)
    (hI : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.IfaceHom S₁ S₂ I₁ I₂ hO.fSort hO.toDen)
    (qW : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t),
      compQW qW (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp hO hI cm) =
        compQW (fun g => qW (hI.fTag g)) cm
  | _, _, .ret _ => rfl
  | _, _, .sample _ _ | _, _, .query _ _ => by
      dsimp only [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp]
      have hC : ∀ {Γ' : List (Ty S₂)} {t₁ t₂ : Ty S₂} (ht : t₁ = t₂) (cm' : Comp O₂ I₂ Γ' t₁),
          compQW qW (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castComp ht cm') = compQW qW cm' :=
        fun ht _ => by subst ht; rfl
      rw [hC]; rfl
  | _, _, .bind c k => by
      simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp, compQW,
        compQW_mapComp_b hO hI qW c, compQW_mapComp_b hO hI qW k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp, compQW,
        compQW_mapComp_b hO hI qW c, compQW_mapComp_b hO hI qW d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp, compQW, compQW_mapComp_b hO hI qW b]

private def hop1E2ETagQ_b : _root_.ReductionDsl.E2EAdapterTag → ℕ := fun _ => 1

private theorem compQW_pureAdapterRedOf_b (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt)
    (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction
      (_root_.ReductionDsl.atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (_root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (BhCliG S ℓ) (_root_.CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt)
      .unit .unit .bool .bool)
    (qW : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterIface ℓ X25519Pt (BhG S ℓ) MP₀
      (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)).Tag → ℕ)
    (hZeroOp : ∀ g, qW (.inl (.inl g)) = 0)
    (hZeroS : ∀ g, qW (.inl (.inr (.inl g))) = 0) :
    let P := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.pureAdapterRedOf S ℓ MP₀ w hw0 R_orig
    compQW qW P.init =
      compQW (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
        (fun g => qW (.inl (.inr (.inr g)))) R_orig.init ∧
    compQW qW P.handle =
      compQW (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
        (fun g => qW (.inl (.inr (.inr g)))) R_orig.handle ∧
    compQW qW P.finish =
      compQW (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
        (fun g => qW (.inl (.inr (.inr g)))) R_orig.finish := by
  intro P
  let I_r := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ X25519Pt (BhG S ℓ)
  let Tbl := Computational.Proofs.ReductionDsl.OpQueryModelSim.modelAdapterTbl (BhG S ℓ) MP₀
  let Rest := Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterRest ℓ X25519Pt (BhG S ℓ)
  have hStep : ∀ {Γ t}
      (cm : Comp (_root_.ReductionDsl.atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
        (_root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) Γ t)
      (hOp : CompOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
        (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR
          (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I_r Emb Tbl
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I_r)) Rest
          (Computational.Proofs.ReductionDsl.OpQuery.liftC I_r Emb Tbl
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I_r)
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
              (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
              (Computational.Proofs.WordRAM.Form1.ReSampModelLink.atomicSampFn ℓ X25519Pt w hw0)
              cm)))),
      compQW qW (compUnInl _ hOp) =
        compQW (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
          (fun g => qW (.inl (.inr (.inr g)))) cm := fun cm hOp =>
    (compQW_compUnInl_b qW _ hOp).trans
      ((compQW_inlR_b (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I_r Emb Tbl
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I_r)) Rest qW _).trans
        ((compQW_liftC_b I_r Emb Tbl (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I_r)
            (fun g => qW (.inl g)) hZeroOp hZeroS _).trans
          (compQW_reSampC_b (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
            (Computational.Proofs.WordRAM.Form1.ReSampModelLink.atomicSampFn ℓ X25519Pt w hw0)
            (fun g => qW (.inl (.inr (.inr g)))) cm)))
  exact ⟨hStep R_orig.init _, hStep R_orig.handle _, hStep R_orig.finish _⟩

private theorem compQW_hop1_of_prog_b (S : Setup) (ℓ : ℕ) (w : ℕ) (hw0 : 0 < w)
    (R_prog : Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.CliToModelAdapterProgHonest
      S ℓ x25519DecT x25519EncT) :
    let R_at := Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterOpsHom ℓ x25519DecT x25519EncT)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt)
      (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterCodecHom S ℓ X25519Pt) R_prog
    let P_sat := Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.withAdapterCodecSat w
      (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.pureAdapterRedOf S ℓ
        (Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds.adapterBaseMP ℓ) w hw0 R_at)
    compQW (@hop1TagQ S ℓ w hw0) P_sat.init =
      compQW (hop1E2ETagQ_b ∘ (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag)
        R_prog.init ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.handle =
      compQW (hop1E2ETagQ_b ∘ (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag)
        R_prog.handle ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.finish =
      compQW (hop1E2ETagQ_b ∘ (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag)
        R_prog.finish := by
  intro R_at P_sat
  obtain ⟨hP1, hP2, hP3⟩ := compQW_pureAdapterRedOf_b S ℓ
    (Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds.adapterBaseMP ℓ) w hw0 R_at
    (@hop1TagQ S ℓ w hw0) (fun _ => rfl) (fun _ => rfl)
  have hCastCtx : ∀ {Γ₁ Γ₂ t₁ t₂} (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂)
      (cm : Comp (_root_.ReductionDsl.atomicAdapterOps ℓ x25519DecT x25519EncT)
        (_root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt) Γ₁ t₁),
      compQW (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
        (fun g => @hop1TagQ S ℓ w hw0 (.inl (.inr (.inr g))))
        (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castCompCtx hΓ ht cm) =
      compQW (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
        (fun g => @hop1TagQ S ℓ w hw0 (.inl (.inr (.inr g)))) cm := by
    intro _ _ _ _ hΓ ht _; subst hΓ; subst ht; rfl
  have hTagEq : (fun g : (_root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt).Tag =>
      @hop1TagQ S ℓ w hw0 (.inl (.inr (.inr g)))) = hop1E2ETagQ_b := rfl
  refine ⟨hP1.trans (by rw [hTagEq]; exact compQW_mapComp_b _ _ _ R_prog.init), ?_,
    hP3.trans (by rw [hTagEq]; exact compQW_mapComp_b _ _ _ R_prog.finish)⟩
  refine hP2.trans ?_
  dsimp only [R_at, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction]
  refine (hCastCtx _ _ _).trans ?_
  rw [hTagEq]
  exact compQW_mapComp_b _ _ _ R_prog.handle

private theorem compQW_hop1_tight_b (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    compQW (@hop1TagQ S ℓ w hw0) P_sat.init = 0 ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.handle ≤ 50 ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.finish = 0 := by
  dsimp only
  obtain ⟨hI, hH, hF⟩ := compQW_hop1_of_prog_b S ℓ w hw0
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT)
  refine ⟨hI.trans rfl, hH.trans_le ?_, hF.trans rfl⟩
  simp only [cliAdapterHop1Prog,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliToModelAdapterProg,
    cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1, cliAdapterSmDispatch,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterTrArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterChArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterDlArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterIjArm,
    Computational.Proofs.E2E.Dsl.TablesHonest.adapterCrArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliQuery,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
    CryptoVerification.E2E.Costed.e2eAdapterIface,
    compQW, Function.comp_apply, hop1E2ETagQ_b]
  omega

set_option maxHeartbeats 800000 in
/-- Sharp `relocTransducer1BitsTight ≤ 126,500,000` and exact phase lengths for
`cliHop1Transducer ... (hndlHop1BaseResidual ...)`. -/
theorem hndlHop1Base_relocBitsTight_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := hndlHop1BaseResidual S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    relocTransducer1BitsTight R ≤ 126500000 ∧
    R.initP.length ≤ 340 ∧ R.handleP.length ≤ 91267 ∧ R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 := by
  intro H R
  have hw0 := hwPos hwWin
  have hWC := hop1WidthCore_of_ramWidthOK hwWin hW
  obtain ⟨_, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
  let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
  let sc := adapterSampCodeR S ℓ w hw0
  let E := hop1EMF ℓ w
  let EC := concreteExtCodeC (O := atomicPureOps ℓ X25519Pt) sc qcSpec.qc
  let rc := H.w0.rc
  obtain ⟨⟨nsI, nsH, nsF⟩, ⟨tlI, tlH, tlF⟩, ⟨owI, owH, owF⟩, ⟨lwI, lwH, lwF⟩, _⟩ :=
    cliAdapterHop1PureSat_tight_eq S ℓ b qStart w hw0
  obtain ⟨pLenI, pLenH, pLenF, pOpW, pLitW⟩ := cliAdapterHop1Prog_tight_bounds hS ℓ b hq192
  have hU := cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0
  obtain ⟨_, hNodes, _⟩ := cliAdapterHop1PureSat_static_bounds hS ℓ b hw0 hq192
  have hlI300 : compLen E EC P_sat.init ≤ 300 :=
    (compLen_hop1_le hwWin hℓ _ P_sat.init nsI hU.init).trans (le_of_eq_of_le tlI pLenI)
  have hlH76k : compLen E EC P_sat.handle ≤ 76000 :=
    (compLen_hop1_le hwWin hℓ _ P_sat.handle nsH hU.handle).trans (le_of_eq_of_le tlH pLenH)
  have hlF50 : compLen E EC P_sat.finish ≤ 50 :=
    (compLen_hop1_le hwWin hℓ _ P_sat.finish nsF hU.finish).trans (le_of_eq_of_le tlF pLenF)
  obtain ⟨⟨hILenP, hIWideP, hIOffs, hIDst⟩, ⟨hSLenP, hSWideP, hSOffs, hSDst⟩,
      ⟨hFLenP, hFWideP, hFOffs, hFDst⟩⟩ :=
    baseRC_of_caps27 S ℓ qep b qStart (∑ k ∈ Finset.range qStart, qs k) w n hwWin hℓ hWC P_sat
      hNodes (hlI300.trans (by norm_num)) (hlH76k.trans (by norm_num)) (hlF50.trans (by norm_num))
  have hw27 : w ≤ 2 ^ 27 := hwWin.2.trans (by norm_num)
  have hEW := hop1EMF_extWOp_27 ℓ w hwWin.1 hwWin.2 hℓ
  have hQW := cliHop1QueryCodeTotal_queryW_27 S hwWin hℓ
  obtain ⟨hLI, pIBits⟩ := compilePhase_len_and_bits16_le_27 E sc qcSpec.qc hw27 hEW hQW
    rc.init P_sat.init nsI hILenP hIWideP hIOffs hIDst hlI300 (by norm_num)
  obtain ⟨hLH, pHBits⟩ := compilePhase_len_and_bits16_le_27 E sc qcSpec.qc hw27 hEW hQW
    rc.step P_sat.handle nsH hSLenP hSWideP hSOffs hSDst hlH76k (by norm_num)
  obtain ⟨hLF, pFBits⟩ := compilePhase_len_and_bits16_le_27 E sc qcSpec.qc hw27 hEW hQW
    rc.fin P_sat.finish nsF hFLenP hFWideP hFOffs hFDst hlF50 (by norm_num)
  have hOpW : compOpW hop1OpW P_sat.init + compOpW hop1OpW P_sat.handle +
      compOpW hop1OpW P_sat.finish ≤ 26000 := by rw [owI, owH, owF]; exact pOpW
  have hLitW : compLitW P_sat.init + compLitW P_sat.handle + compLitW P_sat.finish ≤ 5000 := by
    rw [lwI, lwH, lwF]; exact pLitW
  have hDesc : R.descBits ≤ 9388312 := by
    change ramProgramBits (compilePhase w E EC rc.init P_sat.init) +
      ramProgramBits (compilePhase w E EC rc.step P_sat.handle) +
      ramProgramBits (compilePhase w E EC rc.fin P_sat.finish) ≤ 9388312
    dsimp only [EC]
    omega
  obtain ⟨hQWI, hQWH, hQWF⟩ := compQW_hop1_tight_b S ℓ b qStart w hw0
  have hE := plainExt_hop1EMF_b ℓ w hwWin
  have hS_gen : ∀ s, PlainGen (sc.gS s) := fun s => plainGen_atomicSampCodeR hw0 rfl s
  have hQ_ok := queryCountsOK_cliHop1QueryCodeTotal_b S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  obtain ⟨cQI, cHI, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.init rc.init.offs rc.init.dst rc.init.pre.length
  obtain ⟨cQH, cHH, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.handle rc.step.offs rc.step.dst rc.step.pre.length
  obtain ⟨cQF, cHF, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.finish rc.fin.offs rc.fin.dst rc.fin.pre.length
  have hPhaseQH : ∀ {Γ t} (pc : PhaseCode)
      (cm : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) Γ t),
      4929 * progQueryCount (compilePhase w E EC pc cm) +
        1409 * progHaltCount (compilePhase w E EC pc cm) ≤
      4929 * (pc.pre.length + pc.suf.length) +
        4929 * progQueryCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) +
        1409 * progHaltCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) + 1409 := by
    intro Γ t pc cm
    unfold compilePhase phaseProg
    have hPre := advQH_sum_le_length 0 pc.pre
    have hSuf := advQH_sum_le_length 0 pc.suf
    rw [advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount] at hPre hSuf
    simp only [progQueryCount_append, progHaltCount_append]
    have hhq : progQueryCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 0 := rfl
    have hhh : progHaltCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 1 := rfl
    omega
  have hPI := hPhaseQH rc.init P_sat.init
  have hPH := hPhaseQH rc.step P_sat.handle
  have hPF := hPhaseQH rc.fin P_sat.finish
  have hEqI : compilePhase w E EC rc.init P_sat.init = R.initP := rfl
  have hEqH : compilePhase w E EC rc.step P_sat.handle = R.handleP := rfl
  have hEqF : compilePhase w E EC rc.fin P_sat.finish = R.finishP := rfl
  rw [hEqI] at hPI; rw [hEqH] at hPH; rw [hEqF] at hPF
  dsimp only [EC] at hPI hPH hPF
  change rc.init.pre.length + rc.init.suf.length ≤ 39 at hILenP
  change rc.step.pre.length + rc.step.suf.length ≤ 15266 at hSLenP
  change rc.fin.pre.length + rc.fin.suf.length ≤ 63 at hFLenP
  change compQW (@hop1TagQ S ℓ w hw0) P_sat.init = 0 at hQWI
  change compQW (@hop1TagQ S ℓ w hw0) P_sat.handle ≤ 50 at hQWH
  change compQW (@hop1TagQ S ℓ w hw0) P_sat.finish = 0 at hQWF
  change 4929 * progQueryCount (r := R.r) R.initP + 1409 * progHaltCount (r := R.r) R.initP ≤ _ at hPI
  change 4929 * progQueryCount (r := R.r) R.handleP + 1409 * progHaltCount (r := R.r) R.handleP ≤ _ at hPH
  change 4929 * progQueryCount (r := R.r) R.finishP + 1409 * progHaltCount (r := R.r) R.finishP ≤ _ at hPF
  have hRel := relocTransducer1BitsTight_eq R
  rw [advQuerySitesAux_length_eq_progQueryCount, advQuerySitesAux_length_eq_progQueryCount,
    advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount,
    advHaltSitesAux_length_eq_progHaltCount, advHaltSitesAux_length_eq_progHaltCount] at hRel
  change R.initP.length ≤ 340 at hLI
  change R.handleP.length ≤ 91267 at hLH
  change R.finishP.length ≤ 114 at hLF
  exact ⟨by omega, hLI, hLH, hLF, by omega⟩

end TightReloc

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Base
