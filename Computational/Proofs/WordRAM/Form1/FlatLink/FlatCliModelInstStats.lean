/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd -- proof-setup: allow-public-import keyIndPqMFRedsTOf, KeyIndNatFuels, UnboundedSide appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Tight27 -- proof-setup: allow-public-import cliHop1Transducer, cliHop1PhaseResidual_of_ramWidthOK, cliHop1QueryCodecSpecTotal appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc -- proof-setup: allow-public-import haltedKindWideTransducer, HaltedKindRedCodeResidualWide, kindNatRC appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec -- proof-setup: allow-public-import ki1TimeReq4 appears in public time-slack signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link -- proof-setup: allow-public-import ki2Stage1TimeReq4, ki2Stage2TimeReq4 appear in public time-slack signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight, relocTransducer2BitsTight appear in public signatures
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.CliAdapterCosted
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PqMFTightReloc
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Touched
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Mathlib.Tactic.Ring

/-!
# Concrete Relocation-Bit Statistics, `df ≤ 9` Time-Slack, & `abortOnLongAns` Wrapper (`FlatCliModelInstStats`)

Untrusted, proofs only (`0` edits to `Specifications/`, `Theorems/`, `Link/`, `Compile/`, `Cli/`,
`Composition/`, `FlatBank3.lean`; `0` `sorry`, `std3` axioms only).

Provides all quantitative relocation bounds, time-slack lemmas, and semantic answer-truncation
bridges shared by the concrete flat-link instantiations for Model (`j = 0`) and CLI (`j = 1`):

1. **§1. Site-Count & `advDispFuel` Bridges:**
   `advQuerySitesAux_length_eq_countQuery`, `advHaltSitesAux_length_eq_countHalt`,
   `advQuerySitesAux_length_eq_progQueryCount`, `advHaltSitesAux_length_eq_progHaltCount`,
   `advQH_sum_le_length`, and `advDispFuel` monotonicity/concrete bounds.
2. **§2. Exact `relocTransducer{1,2}BitsTight` & `advDispFuel` on All 5 Concrete Transducers:**
   * `keyInd_sig_relocBitsTight_le`: `≤ 431,046,558` bits, `qSites ≤ 268`, `advDispFuel ≤ 9`.
   * `keyInd_gdh_relocBitsTight_le`: `≤ 446,729,094` bits, `qSites ≤ 280`, `advDispFuel ≤ 9`.
   * `keyInd_shcr_relocBitsTight_le`: `≤ 541,887,868` bits, `qSites ≤ 172/168`, `advDispFuel ≤ 8`.
   * `haltedKindWideTransducer_relocBitsTight_le`: `≤ 330,452,040` bits, `qSites ≤ 83`, `advDispFuel ≤ 7`.
   * `cliHop1Transducer_relocBitsTight_le`: `≤ 354,000,000` bits, `qSites ≤ 91,267`, `advDispFuel ≤ 17`.
3. **§3. `df ≤ 9` / `df ≤ 8` `pqxdhTimeH` Time-Slack Lemmas:**
   `ki1TimeReq4_le_pqxdhTimeH_df9`, `ki2Stage1TimeReq4_le_pqxdhTimeH_df8`, and
   `ki2Stage2TimeReq4_le_pqxdhTimeH_df8` whenever `subTimeBudget + linkOverhead b.q_total (keyIndNIO n) ≤ T_sub`.
4. **§4. Semantic `abortOnLongAns20` Wrapper:**
   Aborts with `pure false` on any `(MPrimGA ℓ Pt + keyIndSpec S)` answer exceeding
   `ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)`, simultaneously preserving:
   * `eqOnAnsAt` at `fun _ => n` (for `n ≤ ramWireMax = 2 ^ 20`),
   * `eqOnAnsAt` at `keyIndAnsBudget S` (`2 ^ 17 ≤ 2 ^ 20`) → `KeyInd1KeyRoAdvantage` invariance,
   * unconditional `IsQueryBoundP`, `QueryBounded`, and `AllQueriesFit n` on unrestricted oracles!
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec LawfulBitCodec OracleRAMTransducer RAMInstr
  RAMKindBudget RAMKindBudget2 RAMProgram RAMTwoStageTotalTime RAMWidthOK RAMWordWindow ShortAnsAt
  TwoStageRAMTransducer ansBudgetSum eqOnAnsAt linkOverhead ramKindIO ramProgramBits ramQueryIOK
  ramTime ramTime0 ramTimeK ramWireMax restrictAnsAt wordsFor)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery KeyIndResponse
  Primitives QueryBounded QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget pqxdhTimeH
  ramWireMin)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (BHDRCtlQuery bhCtlUnStart)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle cliAdapterStepCostMin mprimAnsBudget
  sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhCliG BhG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (AtomicPureOp Comp Expr Iface Ops Sig Ty atomicPureOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (keyInd_gdh_rawStats
  keyInd_gdh_raw_descBits_le keyInd_shcr_rawStats keyInd_shcr_raw_descBits_le keyInd_sig_rawStats
  keyInd_sig_raw_descBits_le)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (countHalt countQuery)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Compile (cliHop1PhaseResidual_of_ramWidthOK
  cliHop1PhaseResidual_of_ramWidthOK_rc_caps27)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (NoSamples
  adapterCompileIfaceR adapterSampCodeR cliAdapterHop1PureR cliAdapterHop1PureSat
  cliAdapterHop1PureSat_queriesIn_active cliHop1Transducer hop1ActiveTag hop1EMF hop1ExtraTbl
  pureAdapterRedOf qStart_and_width_bounds)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal (cliHop1QueryCodeTotal
  cliHop1QueryCodecSpecTotal ctlClampDesCode_length rrClampDesCode_length)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Tight27
  (cliHop1Transducer_raw_len_and_descBits_le)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1TightDesc (cliAdapterHop1Prog_tight_bounds
  cliAdapterHop1PureSat_tight_eq cliHop1QueryCodeTotal_lQ_eq compLen_hop1_le hop1E2ETagLen
  hop1OpLen hop1TagLen)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (cliAdapterHop1Atomic
  cliAdapterHop1Handle cliAdapterHop1Prog cliAdapterKiOrCtlArmHop1 cliAdapterSmDispatch)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
  (keyInd1KeyRo_advantage_eq_of_eqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
  (haltedKindWideTransducer_raw_len_and_descBits)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt PlainGen QueryCountsOK
  compileComp_concreteExtCodeC_counts compilePhase_counts_le kindMTag kindQTag
  plainExt_compFullEMFInst plainExt_loopBase plainGen_atomicSampCodeR plainProg_compFinishPC
  plainProg_compHandlePC plainProg_compInitPC queryCountsOK_compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (codeQueryNS codeQueryNS_length
  keyIndChalSer keyIndRespDesCode keyIndRespDesCode_length nwSerCodeS nwSerCodeS_length
  optBaseTailDesCode_length qSeg1S sLayKDesCode_length zeroLenGuardBlk zeroLenGuardBlk_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PlainProg isHaltInstr
  isPlainInstr isQueryInstr kindPhaseLenSum plainProg_append plainProg_cons plainProg_counts_zero
  progHaltCount progHaltCount_append progHaltCount_le_length progMacroCount progMacroCount_append
  progMacroCount_le_length progQueryCount progQueryCount_append progQueryCount_le_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW
  kindTransducer_raw_stats_of_uCompG)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits (redsHalted_kindRed_cresLe)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (HaltedKindRedCodeResidualWide
  compExtraTblInst compExtraTblInst_eq_orElse compFullEMFInst compTwoOpsInst
  haltedKindWideBaseTransducer haltedKindWideTransducer)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindSampCode hwPos zeroStepAtZero)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (eqOnAnsAt_mono
  mprim_shortAns_nonempty)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compFullTbl compUnInl)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (keyIndPqMFRedsTOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedSide keyIndNIO)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispFuel advDispFuel_le_of_lt_pow
  advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose1Exec (ki1PerK4 ki1PerUnif4
  ki1TimeReq4)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link (ki2PerPostK4 ki2PerPostUnif4
  ki2PerPreK4 ki2PerPreUnif4 ki2Stage1TimeReq4 ki2Stage2TimeReq4)

/-! ## §1. Site-Count & `advDispFuel` Bridges -/

section SiteBridges

theorem advQuerySitesAux_length_eq_countQuery {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advQuerySitesAux pc p).length = countQuery p
  | _, [] => rfl
  | pc, i :: tl => by
      have ih := advQuerySitesAux_length_eq_countQuery (pc + 1) tl
      cases i <;> simp [advQuerySitesAux, countQuery, ih]

theorem advHaltSitesAux_length_eq_countHalt {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advHaltSitesAux pc p).length = countHalt p
  | _, [] => rfl
  | pc, i :: tl => by
      have ih := advHaltSitesAux_length_eq_countHalt (pc + 1) tl
      cases i <;> simp [advHaltSitesAux, countHalt, ih]

theorem advQuerySitesAux_length_eq_progQueryCount {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advQuerySitesAux pc p).length = progQueryCount p
  | _, [] => rfl
  | pc, i :: tl => by
      have ih := advQuerySitesAux_length_eq_progQueryCount (pc + 1) tl
      cases i <;> simp [advQuerySitesAux, progQueryCount, isQueryInstr, List.countP_cons, ih]

theorem advHaltSitesAux_length_eq_progHaltCount {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r), (advHaltSitesAux pc p).length = progHaltCount p
  | _, [] => rfl
  | pc, i :: tl => by
      have ih := advHaltSitesAux_length_eq_progHaltCount (pc + 1) tl
      cases i <;> simp [advHaltSitesAux, progHaltCount, isHaltInstr, List.countP_cons, ih]

theorem advQH_sum_le_length {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advQuerySitesAux pc p).length + (advHaltSitesAux pc p).length ≤ p.length
  | _, [] => le_rfl
  | pc, i :: tl => by
      have ih := advQH_sum_le_length (pc + 1) tl
      cases i <;> simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons] <;> omega

theorem relocTransducer1BitsTight_eq (R : OracleRAMTransducer) :
    relocTransducer1BitsTight R =
      R.descBits + 443 * (R.initP.length + R.handleP.length + R.finishP.length) +
        4929 * ((advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handleP).length +
          (advQuerySitesAux 0 R.finishP).length) +
        1409 * ((advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handleP).length +
          (advHaltSitesAux 0 R.finishP).length) +
        1518 := by
  unfold relocTransducer1BitsTight relocPhaseBitsTight OracleRAMTransducer.descBits
  ring

theorem relocTransducer2BitsTight_eq (R : TwoStageRAMTransducer) :
    relocTransducer2BitsTight R =
      R.descBits +
        443 * (R.initP.length + R.handlePreP.length + R.chDoneP.length +
          R.resumeP.length + R.handlePostP.length + R.finishP.length) +
        4929 * ((advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handlePreP).length +
          (advQuerySitesAux 0 R.chDoneP).length + (advQuerySitesAux 0 R.resumeP).length +
          (advQuerySitesAux 0 R.handlePostP).length + (advQuerySitesAux 0 R.finishP).length) +
        1409 * ((advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handlePreP).length +
          (advHaltSitesAux 0 R.chDoneP).length + (advHaltSitesAux 0 R.resumeP).length +
          (advHaltSitesAux 0 R.handlePostP).length + (advHaltSitesAux 0 R.finishP).length) +
        3036 := by
  unfold relocTransducer2BitsTight relocPhaseBitsTight TwoStageRAMTransducer.descBits
  ring

end SiteBridges

/-! ## §2. Exact `relocTransducer{1,2}BitsTight` & `advDispFuel` on All 5 Concrete Transducers -/

section ConcreteRelocStats

private theorem reloc1_of_counts (R : OracleRAMTransducer) {B L Q H d : ℕ}
    (hDesc : R.descBits ≤ B)
    (hLen : R.initP.length + R.handleP.length + R.finishP.length ≤ L)
    (hQ : countQuery R.initP + countQuery R.handleP + countQuery R.finishP ≤ Q)
    (hH : countHalt R.initP + countHalt R.handleP + countHalt R.finishP ≤ H)
    (hd : 1 ≤ d) (hQlt : Q < 2 ^ d) :
    relocTransducer1BitsTight R ≤ B + 443 * L + 4929 * Q + 1409 * H + 1518 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ L ∧
    (advQuerySitesAux 0 R.initP).length ≤ Q ∧
    (advQuerySitesAux 0 R.handleP).length ≤ Q ∧
    (advQuerySitesAux 0 R.finishP).length ≤ Q ∧
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ d ∧
    advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ d ∧
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ d := by
  rw [← advQuerySitesAux_length_eq_countQuery 0, ← advQuerySitesAux_length_eq_countQuery 0,
    ← advQuerySitesAux_length_eq_countQuery 0] at hQ
  rw [← advHaltSitesAux_length_eq_countHalt 0, ← advHaltSitesAux_length_eq_countHalt 0,
    ← advHaltSitesAux_length_eq_countHalt 0] at hH
  have hRel := relocTransducer1BitsTight_eq R
  exact ⟨by omega, hLen, by omega, by omega, by omega,
    advDispFuel_le_of_lt_pow hd (by omega), advDispFuel_le_of_lt_pow hd (by omega),
    advDispFuel_le_of_lt_pow hd (by omega)⟩

/-- Exact `relocTransducer1BitsTight`, raw phase lengths, query-site counts, and `advDispFuel ≤ 9`
for `KeyInd.sig` (`≤ 431,046,558` bits). -/
theorem keyInd_sig_relocBitsTight_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n F).sig
    relocTransducer1BitsTight R ≤ 431046558 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 756303 ∧
    (advQuerySitesAux 0 R.initP).length ≤ 268 ∧
    (advQuerySitesAux 0 R.handleP).length ≤ 268 ∧
    (advQuerySitesAux 0 R.finishP).length ≤ 268 ∧
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 9 := by
  have st := keyInd_sig_rawStats hs F
  exact reloc1_of_counts (L := 756303) (d := 9) _ (keyInd_sig_raw_descBits_le hs F) (by have := st.len1_le; have := st.len2_le; have := st.len3_le; omega)
    st.qrys_le st.hlts_le (by decide) (by decide)

/-- Exact `relocTransducer1BitsTight`, raw phase lengths, query-site counts, and `advDispFuel ≤ 9`
for `KeyInd.gdh` (`≤ 446,729,094` bits). -/
theorem keyInd_gdh_relocBitsTight_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n F).gdh
    relocTransducer1BitsTight R ≤ 446729094 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 785663 ∧
    (advQuerySitesAux 0 R.initP).length ≤ 280 ∧
    (advQuerySitesAux 0 R.handleP).length ≤ 280 ∧
    (advQuerySitesAux 0 R.finishP).length ≤ 280 ∧
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 9 := by
  have st := keyInd_gdh_rawStats hs F
  exact reloc1_of_counts (L := 785663) (d := 9) _ (keyInd_gdh_raw_descBits_le hs F) (by have := st.len1_le; have := st.len2_le; have := st.len3_le; omega)
    st.qrys_le st.hlts_le (by decide) (by decide)

/-- Exact `relocTransducer2BitsTight`, raw phase lengths, query-site counts, and `advDispFuel ≤ 8`
for 2-stage `KeyInd.shcr` (`≤ 541,887,868` bits). -/
theorem keyInd_shcr_relocBitsTight_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (F : KeyIndNatFuels) :
    let R := (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr
    relocTransducer2BitsTight R ≤ 541887868 ∧
    R.initP.length + R.handlePreP.length + R.chDoneP.length ≤ 483603 ∧
    R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 488003 ∧
    ((advQuerySitesAux 0 R.initP).length ≤ 172 ∧
     (advQuerySitesAux 0 R.handlePreP).length ≤ 172 ∧
     (advQuerySitesAux 0 R.chDoneP).length ≤ 172 ∧
     (advQuerySitesAux 0 R.resumeP).length ≤ 168 ∧
     (advQuerySitesAux 0 R.handlePostP).length ≤ 168 ∧
     (advQuerySitesAux 0 R.finishP).length ≤ 168) ∧
    (advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.handlePreP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.chDoneP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.resumeP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.handlePostP).length ≤ 8 ∧
     advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 8) := by
  dsimp only
  set R := (keyIndPqMFRedsTOf S b hs.1.1 n F).shcr
  have st := keyInd_shcr_rawStats hs F
  have hDesc : R.descBits ≤ 109300000 := keyInd_shcr_raw_descBits_le hs F
  have hL1 : R.initP.length ≤ 14501 := st.len1_le
  have hL2 : R.handlePreP.length ≤ 457001 := st.len2_le
  have hL3 : R.chDoneP.length ≤ 12101 := st.len3_le
  have hL4 : R.resumeP.length ≤ 64001 := st.len4_le
  have hL5 : R.handlePostP.length ≤ 408001 := st.len5_le
  have hL6 : R.finishP.length ≤ 16001 := st.len6_le
  have hQ1 : countQuery R.initP + countQuery R.handlePreP + countQuery R.chDoneP ≤ 172 := st.qrys1_le
  have hQ2 : countQuery R.resumeP + countQuery R.handlePostP + countQuery R.finishP ≤ 168 := st.qrys2_le
  have hH1 : countHalt R.initP + countHalt R.handlePreP + countHalt R.chDoneP ≤ 175 := st.hlts1_le
  have hH2 : countHalt R.resumeP + countHalt R.handlePostP + countHalt R.finishP ≤ 171 := st.hlts2_le
  rw [← advQuerySitesAux_length_eq_countQuery 0, ← advQuerySitesAux_length_eq_countQuery 0,
    ← advQuerySitesAux_length_eq_countQuery 0] at hQ1 hQ2
  rw [← advHaltSitesAux_length_eq_countHalt 0, ← advHaltSitesAux_length_eq_countHalt 0,
    ← advHaltSitesAux_length_eq_countHalt 0] at hH1 hH2
  have hRel := relocTransducer2BitsTight_eq R
  refine ⟨by omega, by omega, by omega,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R.initP).length < 2 ^ 8),
     advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R.handlePreP).length < 2 ^ 8),
     advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R.chDoneP).length < 2 ^ 8),
     advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R.resumeP).length < 2 ^ 8),
     advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R.handlePostP).length < 2 ^ 8),
     advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R.finishP).length < 2 ^ 8)⟩⟩

private theorem zeroStepAtZero_apply_eq_local (qTot : ℕ) (R : OracleRAMTransducer)
    (f : OracleRAMTransducer → ℕ) (h : f { R with tStep := 0 } = f R) :
    f (zeroStepAtZero qTot R) = f R := by
  unfold zeroStepAtZero
  by_cases hq : qTot = 0
  · simp only [hq, ↓reduceIte]; exact h
  · simp only [hq, ↓reduceIte]

/-- Exact `relocTransducer1BitsTight`, raw phase lengths, query-site counts (`≤ 83`), and
`advDispFuel ≤ 7` for Composition `#66 kindRed` (`haltedKindWideTransducer`, `≤ 330,452,040` bits). -/
theorem haltedKindWideTransducer_relocBitsTight_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hrc : res.rc = kindNatRC S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res
    relocTransducer1BitsTight R_kind ≤ 330452040 ∧
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 ∧
    (advQuerySitesAux 0 R_kind.initP).length ≤ 83 ∧
    (advQuerySitesAux 0 R_kind.handleP).length ≤ 83 ∧
    (advQuerySitesAux 0 R_kind.finishP).length ≤ 83 ∧
    advDispFuel (advQuerySitesAux 0 R_kind.initP).length ≤ 7 ∧
    advDispFuel (advQuerySitesAux 0 R_kind.handleP).length ≤ 7 ∧
    advDispFuel (advQuerySitesAux 0 R_kind.finishP).length ≤ 7 := by
  dsimp only [haltedKindWideTransducer, haltedKindWideBaseTransducer]
  rw [hrc]
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [res.f0, res.f1])
  change relocTransducer1BitsTight R_kind ≤ 330452040 ∧
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 ∧
    (advQuerySitesAux 0 R_kind.initP).length ≤ 83 ∧
    (advQuerySitesAux 0 R_kind.handleP).length ≤ 83 ∧
    (advQuerySitesAux 0 R_kind.finishP).length ≤ 83 ∧
    advDispFuel (advQuerySitesAux 0 R_kind.initP).length ≤ 7 ∧
    advDispFuel (advQuerySitesAux 0 R_kind.handleP).length ≤ 7 ∧
    advDispFuel (advQuerySitesAux 0 R_kind.finishP).length ≤ 7
  obtain ⟨hLen, _, hDesc, hQW⟩ := kindTransducer_raw_stats_of_uCompG S ℓ MP qep w n hWin hLaw
    hPtW b qStart qs hW qTot res.f0 res.f1
    (redsHalted_kindRed_cresLe (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst)
  change R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 at hLen
  change R_kind.descBits ≤ 64030312 at hDesc
  have hE : PlainExt E := plainExt_compFullEMFInst ℓ Pt w hWin
  have hS : ∀ s, PlainGen
      ((compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).gS s) :=
    fun s => plainGen_atomicSampCodeR (hwPos hWin) rfl s
  have hQ : QueryCountsOK qcs.qc
      (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (kindMTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) :=
    queryCountsOK_compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin)
  have hP1 := plainProg_compInitPC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compNatHB (sessionIOBound ℓ qep n)) (compReq E EC Rk.init)
    Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst.kindXI
    (compLen E EC Rk.init)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTDI w)
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTSI 3
  have hP2 := plainProg_compHandlePC S ℓ w Pt (hwFour hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rk.handle)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst.kindXS
      ((Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C
        MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed.handle.cost)
      (sessionIOBound ℓ qep n))
    (compLen E EC Rk.handle)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTDS w
      (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTSS ℓ) 3
  have hP3 := plainProg_compFinishPC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rk.finish)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst.kindXF
      ((Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C
        MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed.finish.cost))
    (compLen E EC Rk.finish)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTDF w)
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTSF 3
  obtain ⟨hQ1, hH1, _⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.init hP1.1 hP1.2 Rk.init
  obtain ⟨hQ2, hH2, _⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.step hP2.1 hP2.2 Rk.handle
  obtain ⟨hQ3, hH3, _⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.fin hP3.1 hP3.2 Rk.finish
  have hQSum := hQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) 1 1
    (fun _ _ => le_rfl) (fun _ => le_rfl)
  change compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.init +
      compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.handle +
      compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.finish ≤ 80 * 1 + 3 * 1 at hQSum
  have hQ1eq : progQueryCount R_kind.initP =
      progQueryCount (compilePhase w E (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc) rc.init Rk.init) :=
    zeroStepAtZero_apply_eq_local qTot _ (fun X => progQueryCount X.initP) rfl
  have hQ2eq : progQueryCount R_kind.handleP =
      progQueryCount (compilePhase w E (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc) rc.step Rk.handle) :=
    zeroStepAtZero_apply_eq_local qTot _ (fun X => progQueryCount X.handleP) rfl
  have hQ3eq : progQueryCount R_kind.finishP =
      progQueryCount (compilePhase w E (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc) rc.fin Rk.finish) :=
    zeroStepAtZero_apply_eq_local qTot _ (fun X => progQueryCount X.finishP) rfl
  have hH1eq : progHaltCount R_kind.initP =
      progHaltCount (compilePhase w E (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc) rc.init Rk.init) :=
    zeroStepAtZero_apply_eq_local qTot _ (fun X => progHaltCount X.initP) rfl
  have hH2eq : progHaltCount R_kind.handleP =
      progHaltCount (compilePhase w E (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc) rc.step Rk.handle) :=
    zeroStepAtZero_apply_eq_local qTot _ (fun X => progHaltCount X.handleP) rfl
  have hH3eq : progHaltCount R_kind.finishP =
      progHaltCount (compilePhase w E (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc) rc.fin Rk.finish) :=
    zeroStepAtZero_apply_eq_local qTot _ (fun X => progHaltCount X.finishP) rfl
  have hQI : (advQuerySitesAux 0 R_kind.initP).length = progQueryCount R_kind.initP :=
    advQuerySitesAux_length_eq_progQueryCount 0 _
  have hQH : (advQuerySitesAux 0 R_kind.handleP).length = progQueryCount R_kind.handleP :=
    advQuerySitesAux_length_eq_progQueryCount 0 _
  have hQF : (advQuerySitesAux 0 R_kind.finishP).length = progQueryCount R_kind.finishP :=
    advQuerySitesAux_length_eq_progQueryCount 0 _
  have hHI : (advHaltSitesAux 0 R_kind.initP).length = progHaltCount R_kind.initP :=
    advHaltSitesAux_length_eq_progHaltCount 0 _
  have hHH : (advHaltSitesAux 0 R_kind.handleP).length = progHaltCount R_kind.handleP :=
    advHaltSitesAux_length_eq_progHaltCount 0 _
  have hHF : (advHaltSitesAux 0 R_kind.finishP).length = progHaltCount R_kind.finishP :=
    advHaltSitesAux_length_eq_progHaltCount 0 _
  have hRel := relocTransducer1BitsTight_eq R_kind
  refine ⟨by omega, hLen, by omega, by omega, by omega,
    advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R_kind.initP).length < 2 ^ 7),
    advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R_kind.handleP).length < 2 ^ 7),
    advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R_kind.finishP).length < 2 ^ 7)⟩

/-! ### Hop-1 CLI Adapter (`cliHop1Transducer`) `PlainExt`, `QueryCountsOK`, and `relocTransducer1BitsTight` -/

private theorem plainExt_hop1EMF (ℓ w : ℕ) (hWin : RAMWordWindow w) :
    PlainExt (hop1EMF ℓ w) := by
  have hFull := plainExt_compFullEMFInst ℓ X25519Pt w hWin
  have hLoop := plainExt_loopBase (atomicPureOps ℓ X25519Pt)
  have hEqOp : ∀ o : AtomicPureOp, o ≠ .spqrStateSplit →
      hop1ExtraTbl ℓ X25519Pt w o = compExtraTblInst ℓ X25519Pt w hWin o := by
    intro o ho
    rw [compExtraTblInst_eq_orElse]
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
    | none =>
        simp only [reduceCtorEq, ↓reduceDIte]
        exact hLoop.op .spqrStateSplit ga la hga
    | some io =>
        have hF := hFull.op .spqrStateSplit ga la hga
        dsimp only [compFullEMFInst, compFullEMF,
          Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
          InlineTbl.orElse] at hF
        rw [hB] at hF
        exact hF
  · have hF := hFull.op o ga la hga
    dsimp only [hop1EMF, compFullEMFInst, compFullEMF,
      Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE,
      Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE, compFullTbl,
      InlineTbl.orElse] at hF ⊢
    rw [hEqOp o ho]
    exact hF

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
    PlainProg (Computational.Proofs.WordRAM.Compile.MacroWord.Ser.iteC cnd o el th) :=
  plainProg_cons' rfl (plainProg_app (hel _) (plainProg_cons' rfl (hth _)))

private theorem plainProg_navCode (π : List Bool) :
    PlainProg (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode π) :=
  plainProg_cons' rfl (plainProg_flatMap π _ fun b _ => by cases b <;> rfl)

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
  | .base _, _, π, _ | .bool, _, π, _ | .nat, _, π, _ =>
      plainProg_app (plainProg_navCode π) (plainProg_cons' rfl rfl)
  | .unit, _, _, _ => rfl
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
    PlainProg (nwSerCodeS S0 src o) :=
  plainProg_app rfl (plainProg_app (hS _) rfl)

private theorem plainProg_ofNSerI {S₀ : Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {lenR : Fin numRegs} {t : Ty S₀} {π : List Bool}
    (A : Computational.Proofs.WordRAM.Native.SerI.NSerI w enc lenR t π)
    (hA : ∀ o, PlainProg (A.code o)) (o : ℕ) :
    PlainProg ((Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.NSerS.ofNSerI A).code o) :=
  hA o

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
  | fixed _ | listFixed _ => rfl
  | seq _ _ ihf ihg =>
      unfold Computational.Proofs.WordRAM.Native.Code.cpFrame
      exact plainProg_app (ihf o) (ihg _)

mutual
private theorem plainProg_ndes {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (L : Computational.Proofs.WordRAM.Native.Layout.Lay t)
    (hL : Computational.Proofs.WordRAM.Native.Des.LayW w L) (o : ℕ),
    PlainProg ((Computational.Proofs.WordRAM.Native.Des.ndes w enc hw L hL).code o)
  | _, .unit, _, _ | _, .bool, _, _ | _, .nat, _, _ | _, .natFix _, _, _ => rfl
  | _, .base _ fr, _, _ => by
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
  | _, .prod L M, hLM, _ => by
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
    (t : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sLayKDesCode
      ℓ kPt w Pt hw t h o) :=
  plainProg_nwCode _ _ _ _ _ (plainProg_ndes w _ hw _ _)

private theorem plainProg_keyIndRespDesCode (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.keyIndRespDesCode ℓ w Pt hw4 o) :=
  plainProg_nwCode _ _ _ _ _ (plainProg_ndes w _ _ _ _)

private theorem plainProg_optBaseTailDesCode (w o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.optBaseTailDesCode w o) := by
  unfold Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.optBaseTailDesCode
  exact plainProg_app rfl (plainProg_iteC (fun _ => rfl) (fun _ => rfl))

private theorem plainProg_ctlClampDesCode (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.ctlClampDesCode ℓ w hw0 o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.ctlClampDesCode
  exact plainProg_app rfl (plainProg_iteC (plainProg_sLayKDesCode ℓ _ w X25519Pt hw0 _ _) (fun _ => rfl))

private theorem plainProg_rrCheckBody0 (w o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrCheckBody0 w o) := by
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

private theorem plainProg_rrClampDesCode (ℓ w : ℕ) (hw0 : 0 < w) (o : ℕ) :
    PlainProg (Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrClampDesCode ℓ w hw0 o) := by
  unfold Computational.Proofs.WordRAM.Form1.Cli.CliHop1QueryTotal.rrClampDesCode
  exact plainProg_app (plainProg_rrCheckBody0 w o)
    (plainProg_iteC (plainProg_sLayKDesCode ℓ _ w X25519Pt hw0 _ _) (fun _ => rfl))

private theorem counts_query_stats (a b c d : Fin numRegs) :
    progQueryCount [RAMInstr.query (r := numRegs) a b c d] = 1 ∧
    progHaltCount [RAMInstr.query (r := numRegs) a b c d] = 0 ∧
    progMacroCount [RAMInstr.query (r := numRegs) a b c d] = 0 := ⟨rfl, rfl, rfl⟩

private theorem counts_codeQueryNS_zero_le {stk lS lG : ℕ}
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
  simp only [codeQueryNS, progQueryCount_append, progHaltCount_append, progMacroCount_append,
    counts_query_stats]
  omega

private def hop1E2ETagQ : _root_.ReductionDsl.E2EAdapterTag → ℕ := fun _ => 1

private def hop1TagQ {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w} :
    (adapterCompileIfaceR S ℓ w hw0).Tag → ℕ
  | .inl (.inr (.inr _)) => 1
  | _ => 0

private theorem queryCountsOK_cliHop1QueryCodeTotal_tight (S : Setup) (ℓ w : ℕ)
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
    · have finish : ∀ {a b c : ℕ}, a ≤ 1 → b ≤ 1 → c ≤ 0 → a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 :=
        fun ha hb hc => ⟨ha, hb, hc.trans (Nat.zero_le 1)⟩
      cases g0 with
      | ki =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_ofNSerI _
              (plainProg_keyIndChalSer (ℓ := ℓ) (Pt := X25519Pt) S w
                Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true, false, false])))
            (plainProg_keyIndRespDesCode ℓ w X25519Pt hw4) (offs := offs) (dst := dst) (o := o)
          exact finish q1 h1 m1
      | ctl =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_ofNSerI _
              (plainProg_sidChalSer (ℓ := ℓ) (Pt := X25519Pt) S w
                Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true, false, true] [])))
            (plainProg_ctlClampDesCode ℓ w hw0) (offs := offs) (dst := dst) (o := o)
          exact finish q1 h1 m1
      | tr | ch =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_cliSessIdxSer (Pt := X25519Pt) w _))
            (plainProg_sLayKDesCode ℓ _ w X25519Pt hw0 _ _) (offs := offs) (dst := dst) (o := o)
          exact finish q1 h1 m1
      | dl | ij =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_cliSessIdxSer (Pt := X25519Pt) w _))
            (plainProg_rrClampDesCode ℓ w hw0) (offs := offs) (dst := dst) (o := o)
          exact finish q1 h1 m1
      | cr =>
          dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
          obtain ⟨q1, h1, m1⟩ := counts_codeQueryNS_zero_le
            (fun o' => plainProg_nwSerCodeS _ _ o' (plainProg_cliSessIdxSer (Pt := X25519Pt) w _))
            (plainProg_optBaseTailDesCode w) (offs := offs) (dst := dst) (o := o)
          exact finish q1 h1 m1
    · dsimp only [cliHop1QueryCodeTotal, hop1TagQ]
      obtain ⟨h1, h2, h3⟩ := plainProg_counts_zero (p := Computational.Proofs.WordRAM.Compile.Prims.storeSlot
        Computational.Proofs.WordRAM.Compile.Phase.regX
        Computational.Proofs.WordRAM.Compile.QueryG.regD dst) rfl
      omega
  exact ⟨fun g offs dst o => (hAll g offs dst o).1,
    fun g offs dst o => (hAll g offs dst o).2.1,
    fun g offs dst o => (hAll g offs dst o).2.2⟩

private theorem compQW_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f) qW
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f cm) = compQW qW cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, compQW, compQW_reSampC f qW c, compQW_reSampC f qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC, compQW, compQW_reSampC f qW b]

private theorem compQW_compUnInl {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp cm),
      compQW qW (compUnInl cm h) = compQW qW cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, h => by simp [compUnInl, compQW, compQW_compUnInl qW c h.1, compQW_compUnInl qW k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp [compUnInl, compQW, compQW_compUnInl qW c h.2.1, compQW_compUnInl qW d h.2.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h => by
      simp [compUnInl, compQW, compQW_compUnInl qW b h.2]
  | _, _, .consumeFirstM _ _ b _, h => by simp [compUnInl, compQW, compQW_compUnInl qW b h.2.1]
  | _, _, .foldM _ _ _ b, h => by simp [compUnInl, compQW, compQW_compUnInl qW b h.2.2]

private theorem compQW_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qW : I.Tag → ℕ) :
    ∀ {Γ Γ' : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Γ' u)
      (cm : Comp O I Γ t), compQW qW (cm.renameM ρ) = compQW qW cm
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ρ, .bind c k | _, _, _, ρ, .caseOpt _ c k => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW, compQW_renameM qW ρ c, compQW_renameM qW (_root_.ReductionDsl.liftRen ρ) k]
  | _, _, _, ρ, .ite _ c d => by simp [_root_.ReductionDsl.Comp.renameM, compQW, compQW_renameM qW ρ c, compQW_renameM qW ρ d]
  | _, _, _, ρ, .caseSum _ c d => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW, compQW_renameM qW (_root_.ReductionDsl.liftRen ρ) c, compQW_renameM qW (_root_.ReductionDsl.liftRen ρ) d]
  | _, _, _, ρ, .iter _ _ b | _, _, _, ρ, .findM _ _ b | _, _, _, ρ, .anyM _ _ b
  | _, _, _, ρ, .mapM _ _ b | _, _, _, ρ, .consumeFirstM _ _ b _ => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW, compQW_renameM qW (_root_.ReductionDsl.liftRen ρ) b]
  | _, _, _, ρ, .foldM _ _ _ b => by
      simp [_root_.ReductionDsl.Comp.renameM, compQW, compQW_renameM qW (_root_.ReductionDsl.liftRen (_root_.ReductionDsl.liftRen ρ)) b]

private theorem compQW_guardQ {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I : Iface S T₁}
    (E : Computational.Proofs.ReductionDsl.OpQuery.TEmbed T₁ T₂)
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T₂)
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T₂)
    (qW : (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I E tbl stbl).Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (c : Comp O (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I E tbl stbl) Γ t)
    (hc : compQW qW c = 0) :
    compQW qW (Computational.Proofs.ReductionDsl.OpQuery.guardQ tbl e c) = 0 := by
  unfold Computational.Proofs.ReductionDsl.OpQuery.guardQ; split_ifs <;> [rfl; exact hc]

private theorem compQW_liftE_zero {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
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
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      compQW_guardQ E tbl stbl qW _ _ (by simp [compQW, compQW_liftE_zero I E tbl stbl qW hZero a])
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      compQW_guardQ E tbl stbl qW _ _ (by
        simp [compQW, _root_.ReductionDsl.Comp.wk1, compQW_renameM, compQW_liftE_zero I E tbl stbl qW hZero a, compQW_liftE_zero I E tbl stbl qW hZero b])
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c | _, _, .tset a b c =>
      compQW_guardQ E tbl stbl qW _ _ (by
        simp [compQW, _root_.ReductionDsl.Comp.wk1, _root_.ReductionDsl.Comp.wk2, compQW_renameM,
          compQW_liftE_zero I E tbl stbl qW hZero a, compQW_liftE_zero I E tbl stbl qW hZero b, compQW_liftE_zero I E tbl stbl qW hZero c])
  | _, _, .op o a => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE]; split_ifs
      · simp [compQW, compQW_liftE_zero I E tbl stbl qW hZero a, hZero]
      · exact compQW_guardQ E tbl stbl qW _ _ (by simp [compQW, compQW_liftE_zero I E tbl stbl qW hZero a])

private theorem compQW_liftC {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I : Iface S T₁)
    (E : Computational.Proofs.ReductionDsl.OpQuery.TEmbed T₁ T₂)
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T₂)
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T₂)
    (qW : (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I E tbl stbl).Tag → ℕ)
    (hZeroOp : ∀ op, qW (.inl op) = 0) (hZeroS : ∀ s, qW (.inr (.inl s)) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compQW qW (Computational.Proofs.ReductionDsl.OpQuery.liftC I E tbl stbl cm) =
        compQW (fun g => qW (.inr (.inr g))) cm
  | _, _, .ret e => by simpa [Computational.Proofs.ReductionDsl.OpQuery.liftC, compQW] using compQW_liftE_zero I E tbl stbl qW hZeroOp e
  | _, _, .bind c k => by
      simp [Computational.Proofs.ReductionDsl.OpQuery.liftC, compQW, compQW_liftC I E tbl stbl qW hZeroOp hZeroS c, compQW_liftC I E tbl stbl qW hZeroOp hZeroS k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      split_ifs <;> simp [compQW, _root_.ReductionDsl.Comp.wk1, compQW_renameM, compQW_liftE_zero I E tbl stbl qW hZeroOp b,
        compQW_liftC I E tbl stbl qW hZeroOp hZeroS c, compQW_liftC I E tbl stbl qW hZeroOp hZeroS d]
  | _, _, .sample s e => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      by_cases hs : (stbl s).isSome = true <;> by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true <;>
        simp [hs, hq, compQW, compQW_liftE_zero I E tbl stbl qW hZeroOp e, hZeroS]
  | _, _, .query g e => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      by_cases hq : Computational.Proofs.ReductionDsl.OpQuery.qFree tbl e = true <;>
        simp [hq, compQW, compQW_liftE_zero I E tbl stbl qW hZeroOp e]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      split_ifs <;> simp [compQW, compQW_renameM, compQW_liftE_zero I E tbl stbl qW hZeroOp e, compQW_liftC I E tbl stbl qW hZeroOp hZeroS b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      split_ifs <;> simp [compQW, compQW_renameM, compQW_liftE_zero I E tbl stbl qW hZeroOp l,
        compQW_liftE_zero I E tbl stbl qW hZeroOp mk, compQW_liftC I E tbl stbl qW hZeroOp hZeroS p]
  | _, _, .foldM _ l z fn => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftC]
      split_ifs <;> simp [compQW, compQW_renameM, compQW_liftE_zero I E tbl stbl qW hZeroOp l,
        compQW_liftE_zero I E tbl stbl qW hZeroOp z, compQW_liftC I E tbl stbl qW hZeroOp hZeroS fn]

private theorem compQW_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I₁ : Iface S T) (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ S T)
    (qW : (Computational.Proofs.ReductionDsl.OpQuery.Iface.addRest I₁ Rt).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I₁ Γ t),
      compQW qW (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR I₁ Rt cm) = compQW (fun g => qW (.inl g)) cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR, compQW, compQW_inlR I₁ Rt qW c, compQW_inlR I₁ Rt qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR, compQW, compQW_inlR I₁ Rt qW b]

private theorem compQW_castComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qW : I.Tag → ℕ) {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (ht : t₁ = t₂) (cm : Comp O I Γ t₁) :
    compQW qW (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castComp ht cm) = compQW qW cm := by subst ht; rfl

private theorem compQW_mapComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (hO : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.OpsHom S₁ S₂ O₁ O₂)
    (hI : Computational.Proofs.E2E.Dsl.AtomicLiftDefs.IfaceHom S₁ S₂ I₁ I₂ hO.fSort hO.toDen)
    (qW : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (cm : Comp O₁ I₁ Γ t),
      compQW qW (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp hO hI cm) = compQW (fun g => qW (hI.fTag g)) cm
  | _, _, .ret _ => rfl
  | _, _, .sample _ _ | _, _, .query _ _ => by simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp, compQW_castComp, compQW]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp, compQW, compQW_mapComp hO hI qW c, compQW_mapComp hO hI qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp [Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapComp, compQW, compQW_mapComp hO hI qW b]

private theorem compQW_castCompCtx {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (qW : I.Tag → ℕ) {Γ₁ Γ₂ : List (Ty S)} {t₁ t₂ : Ty S}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (cm : Comp O I Γ₁ t₁) :
    compQW qW (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.castCompCtx hΓ ht cm) = compQW qW cm := by subst hΓ; subst ht; rfl

private theorem compQW_pureAdapterRedOf (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : _root_.ReductionDsl.CostedReduction
      (_root_.ReductionDsl.atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (_root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
      (BhCliG S ℓ) (_root_.CryptoVerification.E2E.e2eBhAdapterCodec S ℓ X25519Pt)
      .unit .unit .bool .bool)
    (qW : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.adapterIface ℓ X25519Pt (BhG S ℓ) MP₀
      (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)).Tag → ℕ)
    (hZeroOp : ∀ op, qW (.inl (.inl op)) = 0)
    (hZeroS : ∀ s, qW (.inl (.inr (.inl s))) = 0) :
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
      (hOp : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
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
    (compQW_compUnInl qW _ hOp).trans
      ((compQW_inlR (Computational.Proofs.ReductionDsl.OpQuery.withOpQ I_r Emb Tbl
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I_r)) Rest qW _).trans
        ((compQW_liftC I_r Emb Tbl (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl I_r)
            (fun g => qW (.inl g)) hZeroOp hZeroS _).trans
          (compQW_reSampC (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
            (Computational.Proofs.WordRAM.Form1.ReSampModelLink.atomicSampFn ℓ X25519Pt w hw0)
            (fun g => qW (.inl (.inr (.inr g)))) cm)))
  exact ⟨hStep R_orig.init _, hStep R_orig.handle _, hStep R_orig.finish _⟩

private theorem compQW_hop1_of_prog (S : Setup) (ℓ : ℕ) (w : ℕ) (hw0 : 0 < w)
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
      compQW (hop1E2ETagQ ∘ (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag)
        R_prog.init ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.handle =
      compQW (hop1E2ETagQ ∘ (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag)
        R_prog.handle ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.finish =
      compQW (hop1E2ETagQ ∘ (Computational.Proofs.E2E.Dsl.AtomicLiftDefs.adapterIfaceHom S ℓ X25519Pt).fTag)
        R_prog.finish := by
  intro R_at P_sat
  obtain ⟨hP1, hP2, hP3⟩ := compQW_pureAdapterRedOf S ℓ
    (Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds.adapterBaseMP ℓ) w hw0 R_at
    (@hop1TagQ S ℓ w hw0) (fun _ => rfl) (fun _ => rfl)
  refine ⟨hP1.trans (compQW_mapComp _ _ _ R_prog.init), ?_,
    hP3.trans (compQW_mapComp _ _ _ R_prog.finish)⟩
  refine hP2.trans ?_
  dsimp only [R_at, Computational.Proofs.E2E.Dsl.AtomicLiftDefs.mapCostedReduction]
  refine (compQW_castCompCtx (I := _root_.CryptoVerification.E2E.e2eBhAdapterIface S ℓ X25519Pt)
    (fun g => @hop1TagQ S ℓ w hw0 (.inl (.inr (.inr g)))) _ _ _).trans ?_
  exact compQW_mapComp _ _ _ R_prog.handle

private theorem compQW_hop1_tight_le (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ)
    (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1PureSat S ℓ b qStart w hw0
    compQW (@hop1TagQ S ℓ w hw0) P_sat.init = 0 ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.handle ≤ 50 ∧
    compQW (@hop1TagQ S ℓ w hw0) P_sat.finish = 0 := by
  dsimp only
  obtain ⟨hI, hH, hF⟩ := compQW_hop1_of_prog S ℓ w hw0
    (cliAdapterHop1Prog S ℓ b qStart x25519DecT x25519EncT)
  refine ⟨hI.trans rfl, hH.trans_le ?_, hF.trans rfl⟩
  simp only [cliAdapterHop1Prog, Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliToModelAdapterProg,
    cliAdapterHop1Handle, cliAdapterKiOrCtlArmHop1, cliAdapterSmDispatch,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterTrArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterChArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterDlArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCosted.cliAdapterIjArm,
    Computational.Proofs.E2E.Dsl.TablesHonest.adapterCrArm,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.cliQuery,
    Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
    CryptoVerification.E2E.Costed.e2eAdapterIface,
    compQW, Function.comp_apply, hop1E2ETagQ]
  omega

private theorem abstract_hop1_relocBitsTight_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart w n : ℕ) (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (P_sat : _root_.ReductionDsl.CostedReduction (_root_.ReductionDsl.atomicPureOps ℓ X25519Pt)
      (adapterCompileIfaceR S ℓ w (hwPos hwWin))
      (BhCliG S ℓ) (Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.e2eBhAdapterCodecSat S ℓ X25519Pt w)
      .unit .unit .bool .bool)
    (rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode)
    (hRaw :
      let hw0 := hwPos hwWin
      let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
      let E := hop1EMF ℓ w
      let EC := concreteExtCodeC (O := _root_.ReductionDsl.atomicPureOps ℓ X25519Pt)
        (adapterSampCodeR S ℓ w hw0) qcSpec.qc
      let nIO := sessionIOBound ℓ qep n
      let R := withKindFuels (compileRedB 35 w E EC P_sat rc)
        [Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.hop1KFuel0 S ℓ b qStart nIO,
         Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.hop1KFuel1 nIO]
      R.initP.length ≤ 340 ∧
      R.handleP.length ≤ 91267 ∧
      R.finishP.length ≤ 114 ∧
      R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧
      R.descBits ≤ 9388312)
    (hILenP : rc.init.pre.length + rc.init.suf.length ≤ 39)
    (hSLenP : rc.step.pre.length + rc.step.suf.length ≤ 15266)
    (hFLenP : rc.fin.pre.length + rc.fin.suf.length ≤ 63)
    (hQWI : compQW (@hop1TagQ S ℓ w (hwPos hwWin)) P_sat.init = 0)
    (hQWH : compQW (@hop1TagQ S ℓ w (hwPos hwWin)) P_sat.handle ≤ 50)
    (hQWF : compQW (@hop1TagQ S ℓ w (hwPos hwWin)) P_sat.finish = 0) :
    let hw0 := hwPos hwWin
    let qcSpec := cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ
    let E := hop1EMF ℓ w
    let EC := concreteExtCodeC (O := _root_.ReductionDsl.atomicPureOps ℓ X25519Pt)
      (adapterSampCodeR S ℓ w hw0) qcSpec.qc
    let nIO := sessionIOBound ℓ qep n
    let R := withKindFuels (compileRedB 35 w E EC P_sat rc)
      [Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.hop1KFuel0 S ℓ b qStart nIO,
       Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst.hop1KFuel1 nIO]
    relocTransducer1BitsTight R ≤ 126500000 ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 91267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧
    (advQuerySitesAux 0 R.initP).length ≤ 340 ∧
    (advQuerySitesAux 0 R.handleP).length ≤ 91267 ∧
    (advQuerySitesAux 0 R.finishP).length ≤ 114 ∧
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 17 ∧
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 7 := by
  intro hw0 qcSpec E EC nIO R
  change R.initP.length ≤ 340 ∧ R.handleP.length ≤ 91267 ∧ R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧ R.descBits ≤ 9388312 at hRaw
  obtain ⟨hLI, hLH, hLF, hLTot, hDesc⟩ := hRaw
  let sc := adapterSampCodeR S ℓ w hw0
  have hE := plainExt_hop1EMF ℓ w hwWin
  have hS_gen : ∀ s, PlainGen (sc.gS s) := fun s => plainGen_atomicSampCodeR hw0 rfl s
  have hQ_ok : QueryCountsOK qcSpec.qc (@hop1TagQ S ℓ w hw0) (@hop1TagQ S ℓ w hw0)
      (@hop1TagQ S ℓ w hw0) :=
    queryCountsOK_cliHop1QueryCodeTotal_tight S ℓ w hw0 (hwFour hwWin) (18 * ℓ + 2 ^ 26)
  obtain ⟨cQI, cHI, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.init rc.init.offs rc.init.dst rc.init.pre.length
  obtain ⟨cQH, cHH, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.handle rc.step.offs rc.step.dst rc.step.pre.length
  obtain ⟨cQF, cHF, _⟩ := compileComp_concreteExtCodeC_counts w E hE sc hS_gen qcSpec.qc
    _ _ _ hQ_ok P_sat.finish rc.fin.offs rc.fin.dst rc.fin.pre.length
  have hPhaseQH : ∀ {Γ t} (pc : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode)
      (cm : Comp (_root_.ReductionDsl.atomicPureOps ℓ X25519Pt)
        (adapterCompileIfaceR S ℓ w hw0) Γ t),
      4929 * progQueryCount (compilePhase w E EC pc cm) +
        1409 * progHaltCount (compilePhase w E EC pc cm) ≤
      4929 * (pc.pre.length + pc.suf.length) +
        4929 * progQueryCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) +
        1409 * progHaltCount (compileComp w E EC cm pc.offs pc.dst pc.pre.length) + 1409 := by
    intro Γ t pc cm
    unfold compilePhase Computational.Proofs.WordRAM.Compile.CompileRed.phaseProg
    have hPre := advQH_sum_le_length 0 pc.pre
    have hSuf := advQH_sum_le_length 0 pc.suf
    rw [advQuerySitesAux_length_eq_progQueryCount, advHaltSitesAux_length_eq_progHaltCount] at hPre hSuf
    simp only [progQueryCount_append, progHaltCount_append]
    have hhq : progQueryCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 0 := rfl
    have hhh : progHaltCount [RAMInstr.halt (r := numRegs) pc.ptr pc.len] = 1 := rfl
    omega
  have hPI : 4929 * progQueryCount R.initP + 1409 * progHaltCount R.initP ≤
      4929 * (rc.init.pre.length + rc.init.suf.length) +
        4929 * progQueryCount (compileComp w E (concreteExtCodeC sc qcSpec.qc) P_sat.init
          rc.init.offs rc.init.dst rc.init.pre.length) +
        1409 * progHaltCount (compileComp w E (concreteExtCodeC sc qcSpec.qc) P_sat.init
          rc.init.offs rc.init.dst rc.init.pre.length) + 1409 :=
    hPhaseQH rc.init P_sat.init
  have hPH : 4929 * progQueryCount R.handleP + 1409 * progHaltCount R.handleP ≤
      4929 * (rc.step.pre.length + rc.step.suf.length) +
        4929 * progQueryCount (compileComp w E (concreteExtCodeC sc qcSpec.qc) P_sat.handle
          rc.step.offs rc.step.dst rc.step.pre.length) +
        1409 * progHaltCount (compileComp w E (concreteExtCodeC sc qcSpec.qc) P_sat.handle
          rc.step.offs rc.step.dst rc.step.pre.length) + 1409 :=
    hPhaseQH rc.step P_sat.handle
  have hPF : 4929 * progQueryCount R.finishP + 1409 * progHaltCount R.finishP ≤
      4929 * (rc.fin.pre.length + rc.fin.suf.length) +
        4929 * progQueryCount (compileComp w E (concreteExtCodeC sc qcSpec.qc) P_sat.finish
          rc.fin.offs rc.fin.dst rc.fin.pre.length) +
        1409 * progHaltCount (compileComp w E (concreteExtCodeC sc qcSpec.qc) P_sat.finish
          rc.fin.offs rc.fin.dst rc.fin.pre.length) + 1409 :=
    hPhaseQH rc.fin P_sat.finish
  have hRel := relocTransducer1BitsTight_eq R
  have hQRI : (advQuerySitesAux 0 R.initP).length = progQueryCount R.initP :=
    advQuerySitesAux_length_eq_progQueryCount 0 _
  have hQRH : (advQuerySitesAux 0 R.handleP).length = progQueryCount R.handleP :=
    advQuerySitesAux_length_eq_progQueryCount 0 _
  have hQRF : (advQuerySitesAux 0 R.finishP).length = progQueryCount R.finishP :=
    advQuerySitesAux_length_eq_progQueryCount 0 _
  have hHRI : (advHaltSitesAux 0 R.initP).length = progHaltCount R.initP :=
    advHaltSitesAux_length_eq_progHaltCount 0 _
  have hHRH : (advHaltSitesAux 0 R.handleP).length = progHaltCount R.handleP :=
    advHaltSitesAux_length_eq_progHaltCount 0 _
  have hHRF : (advHaltSitesAux 0 R.finishP).length = progHaltCount R.finishP :=
    advHaltSitesAux_length_eq_progHaltCount 0 _
  have hQI_le : (advQuerySitesAux 0 R.initP).length ≤ 340 :=
    (le_trans (by rw [hQRI]; exact progQueryCount_le_length _) hLI)
  have hQH_le : (advQuerySitesAux 0 R.handleP).length ≤ 91267 :=
    (le_trans (by rw [hQRH]; exact progQueryCount_le_length _) hLH)
  have hQF_le : (advQuerySitesAux 0 R.finishP).length ≤ 114 :=
    (le_trans (by rw [hQRF]; exact progQueryCount_le_length _) hLF)
  refine ⟨by omega, hLI, hLH, hLF, hLTot, hQI_le, hQH_le, hQF_le,
    advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R.initP).length < 2 ^ 9),
    advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R.handleP).length < 2 ^ 17),
    advDispFuel_le_of_lt_pow (by decide) (by omega : (advQuerySitesAux 0 R.finishP).length < 2 ^ 7)⟩

set_option maxHeartbeats 800000 in
private theorem cliHop1Transducer_relocBitsTight_all (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    relocTransducer1BitsTight R ≤ 126500000 ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 91267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧
    (advQuerySitesAux 0 R.initP).length ≤ 340 ∧
    (advQuerySitesAux 0 R.handleP).length ≤ 91267 ∧
    (advQuerySitesAux 0 R.finishP).length ≤ 114 ∧
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 17 ∧
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 7 := by
  intro H R
  let hw0 := hwPos hwWin
  obtain ⟨_, hLI, hLH, hLF, hLTot, hDesc, _⟩ :=
    cliHop1Transducer_raw_len_and_descBits_le S ℓ qep b qStart qs w n hwWin hS hℓ hW
  obtain ⟨_, hq192, _, _⟩ := qStart_and_width_bounds hwWin hℓ hW
  obtain ⟨⟨nsI, nsH, nsF⟩, ⟨tlI, tlH, tlF⟩, _, _, _⟩ :=
    cliAdapterHop1PureSat_tight_eq S ℓ b qStart w hw0
  obtain ⟨pLenI, pLenH, pLenF, _, _⟩ := cliAdapterHop1Prog_tight_bounds hS ℓ b hq192
  have hAct := cliAdapterHop1PureSat_queriesIn_active S ℓ b qStart w hw0
  obtain ⟨⟨hILenP, _, _, _⟩, ⟨hSLenP, _, _, _⟩, ⟨hFLenP, _, _, _⟩⟩ :=
    cliHop1PhaseResidual_of_ramWidthOK_rc_caps27 S ℓ qep b qStart qs w n hwWin hS hℓ hW
      (((compLen_hop1_le hwWin hℓ _ _ nsI hAct.init).trans (le_of_eq_of_le tlI pLenI)).trans (by norm_num))
      (((compLen_hop1_le hwWin hℓ _ _ nsH hAct.handle).trans (le_of_eq_of_le tlH pLenH)).trans (by norm_num))
      (((compLen_hop1_le hwWin hℓ _ _ nsF hAct.finish).trans (le_of_eq_of_le tlF pLenF)).trans (by norm_num))
  obtain ⟨hQWI, hQWH, hQWF⟩ := compQW_hop1_tight_le S ℓ b qStart w hw0
  exact abstract_hop1_relocBitsTight_le S ℓ qep b qStart w n hwWin hℓ
    (cliAdapterHop1PureSat S ℓ b qStart w hw0) H.w0.rc
    ⟨hLI, hLH, hLF, hLTot, hDesc⟩ hILenP hSLenP hFLenP hQWI hQWH hQWF

/-- Tight `relocTransducer1BitsTight` bound (`≤ 126,500,000` bits) for `cliHop1Transducer`. -/
theorem cliHop1Transducer_relocBitsTight_le_tight (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    relocTransducer1BitsTight R ≤ 126500000 ∧
    R.initP.length ≤ 340 ∧
    R.handleP.length ≤ 91267 ∧
    R.finishP.length ≤ 114 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ :=
    cliHop1Transducer_relocBitsTight_all S ℓ qep b qStart qs w n hwWin hS hℓ hW
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Exact `relocTransducer1BitsTight`, raw phase lengths, query-site counts, and `advDispFuel ≤ 17`
for the Hop-1 CLI adapter `cliHop1Transducer`. -/
theorem cliHop1Transducer_relocBitsTight_le (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n : ℕ) (hwWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w
      (16 * ramTime (cliAdapterStepCostMin S ℓ b qStart (∑ k ∈ Finset.range qStart, qs k))
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
        (sessionIOBound ℓ qep n))
      (sessionIOBound ℓ qep n)) :
    let H := cliHop1PhaseResidual_of_ramWidthOK S ℓ qep b qStart qs w n hwWin hS hℓ hW
    let R := cliHop1Transducer S ℓ qep b qStart qs w n hwWin
      (cliHop1QueryCodecSpecTotal S ℓ w hwWin hℓ) H
    relocTransducer1BitsTight R ≤ 354000000 ∧
    R.initP.length + R.handleP.length + R.finishP.length ≤ 91721 ∧
    (advQuerySitesAux 0 R.initP).length ≤ 340 ∧
    (advQuerySitesAux 0 R.handleP).length ≤ 91267 ∧
    (advQuerySitesAux 0 R.finishP).length ≤ 114 ∧
    advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 9 ∧
    advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 17 ∧
    advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 7 := by
  obtain ⟨h1, _, _, _, h5, h6, h7, h8, h9, h10, h11⟩ :=
    cliHop1Transducer_relocBitsTight_all S ℓ qep b qStart qs w n hwWin hS hℓ hW
  exact ⟨le_trans h1 (by decide), h5, h6, h7, h8, h9, h10, h11⟩

end ConcreteRelocStats

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
