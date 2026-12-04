/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.TruncKindTransfer
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# `PCCaps`-Parameterized Native Transducer Chain & Query-Indexed 2-Stage Couplings (`HaltedPCCapsChain`, D1)

Untrusted, proofs only (`Computational/Proofs/`). Generalizes the `codecRC` / `codecRC2PW`-pinned
residuals of `HaltedCompNativeChain` and `HaltedNativeHolesInst` to arbitrary `rc : RedCode` and
`rc : RedCode2` certified via `PCCaps (2 ^ 193) cP` (`cP ≤ 2 ^ 20`), with query-indexed 2-stage
paused invariants `InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop`
and `ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop` matching L3's
`CompGameDesSer` (`compNatRC`, `compNatRC2SaveQ`, `InvPQT`, `cP = 16000`) 1:1:

1. **`PCCaps` Program-Size & Frame-Window Closures (§1):**
   * `pccaps1_descBits_le_two_pow_50` and `pccaps2_descBits_le_two_pow_50`: bound `descBits ≤ 2 ^ 50`,
     `256 * descBits ≤ modelAdviceBudget`, and `descBits < adviceBudget` for
     `zeroStepAtZero qTot (withKindFuels (compileRedB B w E EC R rc) ks)` and
     `withKindFuels2 (compileRed2B B w E EC R rc) ksPre ksPost` from `PCCaps (2 ^ 193) cP` and
     `dst ≤ 2 ^ 192` alone (`compReq` and `compLen` bounds at `2 ^ 193` are discharged automatically
     via `ExtR 7` / `SampR 7` / `QueryR 7` and `ExtLSize 16384`).
   * `compReq_haltedPureKindRedSat_le` and `compReq_haltedPurePrefixRed2Sat_le`: concrete
     `≤ 7 * 50,000,000` and `≤ 7 * 108,000,000` frame-window bounds on every phase of `Rk` and `Rp`.
2. **Query-Indexed Paused 2-Stage Kernel Couplings (§2):**
   * `MidRelQPausedT`, `Stage1RelQPausedT`, `runRAMStage1Loop_coupNQF_pausedT`,
     `eval1Kernel_coup_phases_kind_pausedT`, `eval2Kernel_coup_phases_kind_pausedT`, and
     `eval2Kernel_eq_phases_kind_pausedT`, allowing `InvP t snap pv s` and `ReachP t pv s` to depend
     on the paused `BhG` query `t` (as required by `CompGameDesSer.InvPQT`).
3. **1-Stage `HaltedKindRedCodeResidual` & Master Assembly (§3):**
   * `compiledHaltedKindForNative_of_redCode_residuals` and
     `compiledHaltedKindForNative_of_spqrSplit_and_redCode` (with `CompQuerySer` and
     `InlineEncodeSessionRecord` discharged unconditionally).
4. **2-Stage `HaltedPrefixRedCodeResidual` & Master Assembly (§4):**
   * `compiledHaltedPrefixForNative_of_redCode_residuals` and
     `compiledHaltedPrefixForNative_of_spqrSplit_and_redCode` (with `CompQuerySer` and
     `InlineEncodeSessionRecord` discharged unconditionally).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer OracleRangeCodec RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt
  TwoStageRAMTransducer TwoStageWireSpec WireCodec ansBudgetSum eqOnAnsAt evalRAMPhase ramTime
  restrictAnsAt runRAMStage1Loop runnerIOK specAnsAt stepFuel)
open _root_.MainSecurity.RAMBound (RAMKindBudget RAMKindBudget2 RAMTwoStageTotalTime adviceBudget
  ramKindIO)
open _root_.ReductionDsl (Comp CostedReduction Env GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty atomicPureOps atomicSig bits e2eKeyIndTargetIface prefixCtxT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery Primitives
  QueryBounded QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhClassifyTarget bhE2ECostBudget bhE2ECostBudgetMin
  bhE2ECostBudgetByKindN
  bhKindCounts bhModelSmDefault bhQueryKind e2eTargetGameCodec keyIndReductionBudget)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelAdviceBudget modelStepCostMin mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame kindWire modelDflt
  modelRAMTime modelRAMTimeByKind modelWireMin prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK RedCode compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries DesSerOKG PhaseOKG
  compileRedB phaseOKG_coup phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt answersInOpt_liftImpl
  compileRed2B coup_opt_of_implA)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW SampCode SampL
  SampR SampW compReq_concreteExtCodeC_le_nodes concreteExtCodeC concreteExtCodeC_extWC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK mkTransducer phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage optionT_lift_inj'
  runRAMStage1Loop_inl runRAMStage1Loop_inr_succ runRAMStage1Loop_inr_zero runRAMStage1Loop_pure
  wireChDone wireEval1 wireEval2 wireRun1 wireRun1_inl wireRun1_inr_succ wireRun1_inr_zero
  wireRun1_pure)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L atomicSampCodeR_R
  atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
  (CompiledHaltedKindForNative)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn compCostAtL
  compFullEMF_extBounds_193 compLen_concreteExtCodeC_le_nodes_size_on compilePhase_bits16_le_size_193
  concreteCompileComp_okAtL_on gen2_of_concreteOn_ops gen_of_concreteOn_ops
  haltedPureKindRedCd_ramKindBudget_sessionIO haltedPureKindRedCd_size_and_nodes_le
  haltedPureKindRedCd_time_le_modelRAMTime_sessionIO haltedPurePrefixRed2Cd_perKind_cost_le
  haltedPurePrefixRed2Cd_ramKindBudget2_sessionIO haltedPurePrefixRed2Cd_size_and_nodes_le
  haltedPurePrefixRed2Cd_time_le_modelRAMTime_sessionIO nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindChainWithin
  KindLoopWithin KindObsChain KindObsLoop KindStepRelCanon PreRelCanon PreRelPaused
  RAMPhaseMPrimCountAt allGameQueries_of_fit answersIn_restrictHonest_comp
  haltedPureKindRedSat_eq_cd haltedPurePrefixRed2Sat_eq_cd kindChain_exec_witness_of_dual
  kindChain_obs_kernel_of_red1_gen mpArgsOfBundle phaseOKG_mono_rel phaseOKG_support_of_answersIn
  phaseOK_support_of_answersIn prefixChain_honest_kernels_of_red2_gen prefixRed2_unif_split_3x_le
  ramPhaseHaltsAt_mono ramPhaseHaltsAt_of_stepAt ramPhaseHaltsStepAt_mono
  redsHalted_kindRed_unlifted_costs_le zeroStepAtZero_r)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (haltedKindKernel_eqOnAnsAt
  haltedKindResamp_spec haltedPrefixKernel_qb_and_joint haltedPurePrefixRed2Sat_stateDflt
  simMPrimAdv_eq_sim)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active
  haltedPurePrefixRed2Sat haltedPurePrefixRed2Sat_opSize_le_cap
  haltedPurePrefixRed2Sat_queriesIn_active haltedPurePrefixRed2Sat_totalCost_le
  nInst_succ_le_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  PrefixLiftQueryCodecSpec SpqrSplitInlineOp TwoUncoveredInlineOps
  eight_ell_add_1024_le_sessionIOBound extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_ok
  extraTblOfTwoOps_req extraTblOfTwoOps_w fits_and_succ_le_193_of_ramWidthOK
  nine_ell_add_23_le_sessionIOBound queryLOn_of_queryL twoUncoveredOfSpqrSplit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (compKindQueryCodecSpecInst prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  compKindSampCode e2eActiveTag hwPos zeroStepAtZero zeroStepAtZero_descBits zeroStepAtZero_total)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK prefixLiftIface
  prefixSampCode prefixWireBij stageOneModelImpl)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (CompiledHaltedPrefixForNative
  MPrimSessHonest RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred
  RAMStage1LoopHaltsOrAbortByKind RAMStage1LoopHonestRespPred RAMStage2PostLoopHaltsOrAbortByKind
  RAMStage2PostLoopHonestRespPred SessHonestAns)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono stepFuel_cons stepFuel_le'
  withKindFuels withKindFuels2 withKindFuels_descBits)
open Computational.Proofs.WordRAM.Form1.KindFuelSim2 (runRAMHandleLoop_coupNQF)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (restrictHonest)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.TruncKindTransfer (withKindFuels_compileRedB_kernel_eq_of_phases)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. `PCCaps` Program-Size (`≤ 2 ^ 50`) & Concrete Frame-Window (`compReq`) Closures -/

section PCCapsDescBits

/-- **1-stage `descBits ≤ 2 ^ 50` + `256 * descBits ≤ modelAdviceBudget` + `< adviceBudget`** for
`zeroStepAtZero qTot (withKindFuels (compileRedB B w E (concreteExtCodeC sc qc) R rc) ks)` from
`PCCaps (2 ^ 193) cP` and `dst ≤ 2 ^ 192` on `(rc.init, rc.step, rc.fin)`. -/
theorem pccaps1_descBits_le_two_pow_50 {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀} {B w qTot cP C Knodes Ksize Wop : Nat} {U : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (rc : RedCode) (ks : List Nat)
    (hw192 : w ≤ 192)
    (hEW : ExtWOp (2 ^ 193) (fun o => Wop + 54 * O.opSize o) E)
    (hEL : ExtLSize C E) (hER : ExtR 7 E)
    (hscW : SampW (2 ^ 193) sc) (hscL : SampL C sc) (hscR : SampR 7 sc)
    (hqcW : QueryW (2 ^ 193) qc) (hqcL : QueryLOn C U qc) (hqcR : QueryR 7 qc)
    (hU : RedQueriesIn U R)
    (hcI : PCCaps (2 ^ 193) cP rc.init)
    (hcS : PCCaps (2 ^ 193) cP rc.step)
    (hcF : PCCaps (2 ^ 193) cP rc.fin)
    (hdI : rc.init.dst ≤ 2 ^ 192)
    (hdS : rc.step.dst ≤ 2 ^ 192)
    (hdF : rc.fin.dst ≤ 2 ^ 192)
    (hC104 : 104 ≤ C) (hC : C ≤ 16384) (hcP : cP ≤ 2 ^ 20) (hWop : Wop ≤ 190000)
    (hNodes : compNodes R.init + compNodes R.handle + compNodes R.finish ≤ Knodes)
    (hKnodes : Knodes ≤ 108000000)
    (hSz : R.size ≤ Ksize) (hKsize : Ksize ≤ 108000000) :
    let EC := concreteExtCodeC sc qc
    let P := zeroStepAtZero qTot (withKindFuels (compileRedB B w E EC R rc) ks)
    P.descBits ≤ 2 ^ 50 ∧ 256 * P.descBits ≤ 2 ^ 58 ∧ P.descBits < adviceBudget := by
  intro EC P
  have hN : 15 ≤ (2 : Nat) ^ 193 := by norm_num
  have hw : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hECW : ExtWC (2 ^ 193) EC := concreteExtCodeC_extWC sc qc hN hscW hqcW
  have lI : compLen E EC R.init ≤ C * compNodes R.init + R.init.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL R.init hU.init
  have lS : compLen E EC R.handle ≤ C * compNodes R.handle + R.handle.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL R.handle hU.handle
  have lF : compLen E EC R.finish ≤ C * compNodes R.finish + R.finish.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL R.finish hU.finish
  have rI : compReq E EC R.init ≤ 7 * compNodes R.init :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.init
  have rS : compReq E EC R.handle ≤ 7 * compNodes R.handle :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.handle
  have rF : compReq E EC R.finish ≤ 7 * compNodes R.finish :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.finish
  have hszEq : R.init.size + R.handle.size + R.finish.size = R.size := rfl
  have hLenSum : compLen E EC R.init + compLen E EC R.handle + compLen E EC R.finish ≤
      16384 * 108000000 + 108000000 := by
    have hCK : C * (compNodes R.init + compNodes R.handle + compNodes R.finish) ≤
        16384 * 108000000 := Nat.mul_le_mul hC (hNodes.trans hKnodes)
    simp only [Nat.mul_add] at hCK
    linarith
  have h193 : 2 ^ 20 + (16384 * 108000000 + 108000000) + 1 ≤ 2 ^ 193 := by norm_num
  have hReq193 : (2 : Nat) ^ 192 + 7 * 108000000 ≤ 2 ^ 193 := by norm_num
  have hpreI : rc.init.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hcI.1
  have hpreS : rc.step.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hcS.1
  have hpreF : rc.fin.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hcF.1
  have p1 := compilePhase_bits16_le_size_193 E EC hw hEW hECW rc.init R.init hcI.1 hcI.2.1 hcI.2.2
    (by omega) (by linarith) (by linarith)
  have p2 := compilePhase_bits16_le_size_193 E EC hw hEW hECW rc.step R.handle hcS.1 hcS.2.1
    hcS.2.2 (by omega) (by linarith) (by linarith)
  have p3 := compilePhase_bits16_le_size_193 E EC hw hEW hECW rc.fin R.finish hcF.1 hcF.2.1 hcF.2.2
    (by omega) (by linarith) (by linarith)
  have hWn : Wop * compNodes R.init + Wop * compNodes R.handle + Wop * compNodes R.finish ≤
      190000 * 108000000 := by
    have h0 : Wop * (compNodes R.init + compNodes R.handle + compNodes R.finish) ≤
        190000 * 108000000 := Nat.mul_le_mul hWop (hNodes.trans hKnodes)
    simp only [Nat.mul_add] at h0; exact h0
  have hd_le : P.descBits ≤ 3 * 402 + 434 * (3 * 2 ^ 20 + (16384 * 108000000 + 108000000) + 3) +
      58 * 108000000 + 190000 * 108000000 := by
    simp only [Nat.reduceAdd] at p1 p2 p3
    have h434 : 434 * ((cP + compLen E EC R.init + 1) + (cP + compLen E EC R.handle + 1) +
        (cP + compLen E EC R.finish + 1)) ≤
        434 * (3 * 2 ^ 20 + (16384 * 108000000 + 108000000) + 3) :=
      Nat.mul_le_mul_left 434 (by omega)
    have h58 : 58 * (R.init.size + R.handle.size + R.finish.size) ≤ 58 * 108000000 :=
      Nat.mul_le_mul_left 58 (by omega)
    simp only [Nat.mul_add] at h434 h58
    dsimp only [P]
    rw [zeroStepAtZero_descBits, withKindFuels_descBits]
    dsimp only [compileRedB, mkTransducer, OracleRAMTransducer.descBits]
    omega
  have h50 : 3 * 402 + 434 * (3 * 2 ^ 20 + (16384 * 108000000 + 108000000) + 3) +
      58 * 108000000 + 190000 * 108000000 ≤ 2 ^ 50 := by norm_num
  have hd50 : P.descBits ≤ 2 ^ 50 := hd_le.trans h50
  refine ⟨hd50, ?_, ?_⟩
  · have : 256 * 2 ^ 50 = (2 : Nat) ^ 58 := by norm_num
    omega
  · unfold adviceBudget
    have : (2 : Nat) ^ 50 < 2 ^ 64 := by norm_num
    omega

/-- **2-stage `descBits ≤ 2 ^ 50` + `256 * descBits ≤ modelAdviceBudget` + `< adviceBudget`** for
`withKindFuels2 (compileRed2B B w E (concreteExtCodeC sc qc) R rc) ksPre ksPost` from
`PCCaps (2 ^ 193) cP` and `dst ≤ 2 ^ 192` on all 6 phases of `rc : RedCode2`. -/
theorem pccaps2_descBits_le_two_pow_50 {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀} {B w cP C Knodes Ksize Wop : Nat} {U : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (hw192 : w ≤ 192)
    (hEW : ExtWOp (2 ^ 193) (fun o => Wop + 54 * O.opSize o) E)
    (hEL : ExtLSize C E) (hER : ExtR 7 E)
    (hscW : SampW (2 ^ 193) sc) (hscL : SampL C sc) (hscR : SampR 7 sc)
    (hqcW : QueryW (2 ^ 193) qc) (hqcL : QueryLOn C U qc) (hqcR : QueryR 7 qc)
    (hU : RedQueriesIn2 U R)
    (hc1 : PCCaps (2 ^ 193) cP rc.init)
    (hc2 : PCCaps (2 ^ 193) cP rc.pre)
    (hc3 : PCCaps (2 ^ 193) cP rc.cd)
    (hc4 : PCCaps (2 ^ 193) cP rc.res)
    (hc5 : PCCaps (2 ^ 193) cP rc.post)
    (hc6 : PCCaps (2 ^ 193) cP rc.fin)
    (hd1 : rc.init.dst ≤ 2 ^ 192)
    (hd2 : rc.pre.dst ≤ 2 ^ 192)
    (hd3 : rc.cd.dst ≤ 2 ^ 192)
    (hd4 : rc.res.dst ≤ 2 ^ 192)
    (hd5 : rc.post.dst ≤ 2 ^ 192)
    (hd6 : rc.fin.dst ≤ 2 ^ 192)
    (hC104 : 104 ≤ C) (hC : C ≤ 16384) (hcP : cP ≤ 2 ^ 20) (hWop : Wop ≤ 190000)
    (hNodes : compNodes R.init + compNodes R.handlePre + compNodes R.chDone + compNodes R.resume +
      compNodes R.handlePost + compNodes R.finish ≤ Knodes)
    (hKnodes : Knodes ≤ 108000000)
    (hSz : R.size ≤ Ksize) (hKsize : Ksize ≤ 108000000) :
    let EC := concreteExtCodeC sc qc
    let P := withKindFuels2 (compileRed2B B w E EC R rc) ksPre ksPost
    P.descBits ≤ 2 ^ 50 ∧ 256 * P.descBits ≤ 2 ^ 58 ∧ P.descBits < adviceBudget := by
  intro EC P
  have hN : 15 ≤ (2 : Nat) ^ 193 := by norm_num
  have hw : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hECW : ExtWC (2 ^ 193) EC := concreteExtCodeC_extWC sc qc hN hscW hqcW
  have l1 : compLen E EC R.init ≤ C * compNodes R.init + R.init.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL R.init hU.init
  have l2 : compLen E EC R.handlePre ≤ C * compNodes R.handlePre + R.handlePre.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL R.handlePre hU.handlePre
  have l3 : compLen E EC R.chDone ≤ C * compNodes R.chDone + R.chDone.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL R.chDone hU.chDone
  have l4 : compLen E EC R.resume ≤ C * compNodes R.resume + R.resume.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL R.resume hU.resume
  have l5 : compLen E EC R.handlePost ≤ C * compNodes R.handlePost + R.handlePost.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL R.handlePost hU.handlePost
  have l6 : compLen E EC R.finish ≤ C * compNodes R.finish + R.finish.size :=
    compLen_concreteExtCodeC_le_nodes_size_on E sc qc hC104 hEL hscL hqcL R.finish hU.finish
  have r1 : compReq E EC R.init ≤ 7 * compNodes R.init :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.init
  have r2 : compReq E EC R.handlePre ≤ 7 * compNodes R.handlePre :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.handlePre
  have r3 : compReq E EC R.chDone ≤ 7 * compNodes R.chDone :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.chDone
  have r4 : compReq E EC R.resume ≤ 7 * compNodes R.resume :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.resume
  have r5 : compReq E EC R.handlePost ≤ 7 * compNodes R.handlePost :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.handlePost
  have r6 : compReq E EC R.finish ≤ 7 * compNodes R.finish :=
    compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.finish
  have hszEq : R.init.size + R.handlePre.size + R.chDone.size + R.resume.size +
      R.handlePost.size + R.finish.size = R.size := rfl
  have hLenSum : compLen E EC R.init + compLen E EC R.handlePre + compLen E EC R.chDone +
      compLen E EC R.resume + compLen E EC R.handlePost + compLen E EC R.finish ≤
      16384 * 108000000 + 108000000 := by
    have hCK : C * (compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
        compNodes R.resume + compNodes R.handlePost + compNodes R.finish) ≤ 16384 * 108000000 :=
      Nat.mul_le_mul hC (hNodes.trans hKnodes)
    simp only [Nat.mul_add] at hCK
    linarith
  have h193 : 2 ^ 20 + (16384 * 108000000 + 108000000) + 1 ≤ 2 ^ 193 := by norm_num
  have hReq193 : (2 : Nat) ^ 192 + 7 * 108000000 ≤ 2 ^ 193 := by norm_num
  have hpre1 : rc.init.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hc1.1
  have hpre2 : rc.pre.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hc2.1
  have hpre3 : rc.cd.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hc3.1
  have hpre4 : rc.res.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hc4.1
  have hpre5 : rc.post.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hc5.1
  have hpre6 : rc.fin.pre.length ≤ cP := le_trans (Nat.le_add_right _ _) hc6.1
  have p1 := compilePhase_bits16_le_size_193 E EC hw hEW hECW rc.init R.init hc1.1 hc1.2.1 hc1.2.2
    (by omega) (by linarith) (by linarith)
  have p2 := compilePhase_bits16_le_size_193 E EC hw hEW hECW rc.pre R.handlePre hc2.1 hc2.2.1
    hc2.2.2 (by omega) (by linarith) (by linarith)
  have p3 := compilePhase_bits16_le_size_193 E EC hw hEW hECW rc.cd R.chDone hc3.1 hc3.2.1 hc3.2.2
    (by omega) (by linarith) (by linarith)
  have p4 := compilePhase_bits16_le_size_193 E EC hw hEW hECW rc.res R.resume hc4.1 hc4.2.1
    hc4.2.2 (by omega) (by linarith) (by linarith)
  have p5 := compilePhase_bits16_le_size_193 E EC hw hEW hECW rc.post R.handlePost hc5.1 hc5.2.1
    hc5.2.2 (by omega) (by linarith) (by linarith)
  have p6 := compilePhase_bits16_le_size_193 E EC hw hEW hECW rc.fin R.finish hc6.1 hc6.2.1 hc6.2.2
    (by omega) (by linarith) (by linarith)
  have hWn : Wop * compNodes R.init + Wop * compNodes R.handlePre + Wop * compNodes R.chDone +
      Wop * compNodes R.resume + Wop * compNodes R.handlePost + Wop * compNodes R.finish ≤
      190000 * 108000000 := by
    have h0 : Wop * (compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
        compNodes R.resume + compNodes R.handlePost + compNodes R.finish) ≤ 190000 * 108000000 :=
      Nat.mul_le_mul hWop (hNodes.trans hKnodes)
    simp only [Nat.mul_add] at h0; exact h0
  have hd_le : P.descBits ≤ 6 * 402 + 434 * (6 * 2 ^ 20 + (16384 * 108000000 + 108000000) + 6) +
      58 * 108000000 + 190000 * 108000000 := by
    simp only [Nat.reduceAdd] at p1 p2 p3 p4 p5 p6
    have h434 : 434 * ((cP + compLen E EC R.init + 1) + (cP + compLen E EC R.handlePre + 1) +
        (cP + compLen E EC R.chDone + 1) + (cP + compLen E EC R.resume + 1) +
        (cP + compLen E EC R.handlePost + 1) + (cP + compLen E EC R.finish + 1)) ≤
        434 * (6 * 2 ^ 20 + (16384 * 108000000 + 108000000) + 6) :=
      Nat.mul_le_mul_left 434 (by omega)
    have h58 : 58 * (R.init.size + R.handlePre.size + R.chDone.size + R.resume.size +
        R.handlePost.size + R.finish.size) ≤ 58 * 108000000 :=
      Nat.mul_le_mul_left 58 (by omega)
    simp only [Nat.mul_add] at h434 h58
    dsimp only [P, withKindFuels2, compileRed2B, mkTwoStage, TwoStageRAMTransducer.descBits]
    omega
  have h50 : 6 * 402 + 434 * (6 * 2 ^ 20 + (16384 * 108000000 + 108000000) + 6) +
      58 * 108000000 + 190000 * 108000000 ≤ 2 ^ 50 := by norm_num
  have hd50 : P.descBits ≤ 2 ^ 50 := hd_le.trans h50
  refine ⟨hd50, ?_, ?_⟩
  · have : 256 * 2 ^ 50 = (2 : Nat) ^ 58 := by norm_num
    omega
  · unfold adviceBudget
    have : (2 : Nat) ^ 50 < 2 ^ 64 := by norm_num
    omega

private theorem compReq3_le_of_nodes {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀} {Knodes : ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hER : ExtR 7 E) (hscR : SampR 7 sc) (hqcR : QueryR 7 qc)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hNodes : compNodes R.init + compNodes R.handle + compNodes R.finish ≤ Knodes) :
    let EC := concreteExtCodeC sc qc
    compReq E EC R.init + compReq E EC R.handle + compReq E EC R.finish ≤ 7 * Knodes := by
  intro EC
  have rI := compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.init
  have rS := compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.handle
  have rF := compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.finish
  have h7 := Nat.mul_le_mul_left 7 hNodes
  simp only [Nat.mul_add] at h7
  dsimp only [EC]
  omega

private theorem compReq6_le_of_nodes {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀} {Knodes : ℕ}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hER : ExtR 7 E) (hscR : SampR 7 sc) (hqcR : QueryR 7 qc)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hNodes : compNodes R.init + compNodes R.handlePre + compNodes R.chDone + compNodes R.resume +
      compNodes R.handlePost + compNodes R.finish ≤ Knodes) :
    let EC := concreteExtCodeC sc qc
    compReq E EC R.init + compReq E EC R.handlePre + compReq E EC R.chDone +
      compReq E EC R.resume + compReq E EC R.handlePost + compReq E EC R.finish ≤ 7 * Knodes := by
  intro EC
  have r1 := compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.init
  have r2 := compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.handlePre
  have r3 := compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.chDone
  have r4 := compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.resume
  have r5 := compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.handlePost
  have r6 := compReq_concreteExtCodeC_le_nodes E sc qc (le_refl 7) hER hscR hqcR R.finish
  have h7 := Nat.mul_le_mul_left 7 hNodes
  simp only [Nat.mul_add] at h7
  dsimp only [EC]
  omega

/-- Concrete `compReq ≤ 7 * 50,000,000` bound on `haltedPureKindRedSat` for `LayoutOK` proofs. -/
theorem compReq_haltedPureKindRedSat_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    compReq E EC Rk.init + compReq E EC Rk.handle + compReq E EC Rk.finish ≤ 7 * 50000000 := by
  intro qDR qInst Rk E EC
  have h9ell := nine_ell_le_of_ramWidthOK hWin.2 hW
  obtain ⟨hER, _, _⟩ := compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 h9ell
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps)
    (extraTblOfTwoOps_w twoOps)
  have hscR : SampR 7 (compKindSampCode S ℓ Pt MP_args w (hwPos hWin)) :=
    atomicSampCodeR_R (hwPos hWin) (by decide) rfl
  have hRkCd := haltedPureKindRedSat_eq_cd S ℓ MP_args qep w hWin b qStart qDR qInst
  have hSzNodes := haltedPureKindRedCd_size_and_nodes_le S ℓ Pt MP_args qep w
    (sessionIOBound ℓ qep n) hWin b qStart qs (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW
  dsimp only at hSzNodes
  rw [← hRkCd] at hSzNodes
  exact compReq3_le_of_nodes E _ qcs.qc hER hscR qcs.qc_r Rk hSzNodes.2

/-- Concrete `compReq ≤ 7 * 108,000,000` bound on `haltedPurePrefixRed2Sat` for `LayoutOK` proofs. -/
theorem compReq_haltedPurePrefixRed2Sat_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Sat S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) qcs.qc
    compReq E EC Rp.init + compReq E EC Rp.handlePre + compReq E EC Rp.chDone +
      compReq E EC Rp.resume + compReq E EC Rp.handlePost + compReq E EC Rp.finish ≤
      7 * 108000000 := by
  intro qDR qInst Rp E EC
  have h9ell := nine_ell_le_of_ramWidthOK hWin.2 hW
  obtain ⟨hER, _, _⟩ := compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 h9ell
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps)
    (extraTblOfTwoOps_w twoOps)
  have hscR : SampR 7 (prefixSampCode ℓ Pt MP_args w (hwPos hWin)) :=
    atomicSampCodeR_R (hwPos hWin) (by decide) rfl
  have hRpCd := haltedPurePrefixRed2Sat_eq_cd S ℓ MP_args qep w (hwPos hWin) b qStart qDR qInst k
  have hSzNodes := haltedPurePrefixRed2Cd_size_and_nodes_le S ℓ Pt MP_args qep w
    (sessionIOBound ℓ qep n) hWin b qStart qs hk (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW
  dsimp only at hSzNodes
  rw [← hRpCd] at hSzNodes
  exact compReq6_le_of_nodes E _ qcs.qc hER hscR qcs.qc_r Rp hSzNodes.2

end PCCapsDescBits

/-! ## §2. Query-Indexed Paused 2-Stage Kernel Couplings (`MidRelQPausedT`, `Stage1RelQPausedT`) -/

section PausedQueryIndexedKernels

abbrev MidRelQPausedT := @HaltedCompNativeChain.MidRelQPausedT
abbrev Stage1RelQPausedT := @HaltedCompNativeChain.Stage1RelQPausedT
abbrev runRAMStage1Loop_coupNQF_pausedT := @HaltedCompNativeChain.runRAMStage1Loop_coupNQF_pausedT
abbrev eval1Kernel_coup_phases_kind_pausedT := @HaltedCompNativeChain.eval1Kernel_coup_phases_kind_pausedT
abbrev eval2Kernel_coup_phases_kind_pausedT := @HaltedCompNativeChain.eval2Kernel_coup_phases_kind_pausedT
abbrev eval2Kernel_eq_phases_kind_pausedT := @HaltedCompNativeChain.eval2Kernel_eq_phases_kind_pausedT

end PausedQueryIndexedKernels

/-! ## §3. 1-Stage `HaltedKindRedCodeResidual` (`rc : RedCode`, `PCCaps`) & Master Assembly -/

section KindRedCodeChain

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

theorem wireBij_impl_to_ans {S₀ : Sig} {ιW ιX : Type} {W : OracleSpec ιW}
    {X : OracleSpec ιX} {J : Iface S₀ (unifSpec + W)} (B : WireBij W J)
    (implX : QueryImpl (unifSpec + W) (OracleComp X)) (A : AnsPred J)
    (h : ∀ g z a, a ∈ support (implX (.inr (B.toQ g z))) → A g z (B.ansBack g z a))
    (g : J.Tag) (z : (J.dom g).denote) (u : (unifSpec + W).Range (J.enc g z))
    (hu : u ∈ support (implX (J.enc g z))) :
    A g z (J.dec g z u) := by
  have go : ∀ (q0 : (unifSpec + W).Domain) (hq : q0 = .inr (B.toQ g z))
      (f : (unifSpec + W).Range q0 → (J.cod g).denote) (hf : HEq f (B.ansBack g z))
      (v : (unifSpec + W).Range q0),
      v ∈ support (implX q0) → A g z (f v) := by
    rintro _ rfl f hf v hv
    cases eq_of_heq hf
    exact h g z v hv
  exact go (J.enc g z) (B.enc_eq g z) (J.dec g z) (B.dec_heq g z) u hu

private theorem isQueryBoundP_or_add {ι : Type} {spec : OracleSpec ι} {α : Type}
    {p₁ p₂ p : ι → Prop} [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p]
    (hsplit : ∀ t, p t → p₁ t ∨ p₂ t) {oa : OracleComp spec α} {n₁ n₂ : ℕ}
    (h₁ : oa.IsQueryBoundP p₁ n₁) (h₂ : oa.IsQueryBoundP p₂ n₂) :
    oa.IsQueryBoundP p (n₁ + n₂) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
  | pure _ => trivial
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂ ⊢
    refine ⟨?_, fun u => ?_⟩
    · by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · exact Or.inr (by have := h₁.1.resolve_left (not_not.mpr hp1); omega)
        · exact Or.inr (by have := h₂.1.resolve_left (not_not.mpr hp2); omega)
      · exact Or.inl hp
    · have k₁ := h₁.2 u
      have k₂ := h₂.2 u
      by_cases hp : p t
      · rcases hsplit t hp with hp1 | hp2
        · have _hpos := h₁.1.resolve_left (not_not.mpr hp1)
          simp only [hp1, ite_true] at k₁
          have k₂' : (mx u).IsQueryBoundP p₂ n₂ := k₂.mono (by split <;> omega)
          have := ih u k₁ k₂'
          simp only [hp, ite_true]
          exact this.mono (by omega)
        · have _hpos := h₂.1.resolve_left (not_not.mpr hp2)
          simp only [hp2, ite_true] at k₂
          have k₁' : (mx u).IsQueryBoundP p₁ n₁ := k₁.mono (by split <;> omega)
          have := ih u k₁' k₂
          simp only [hp, ite_true]
          exact this.mono (by omega)
      · simp only [hp, ite_false]
        have k₁' : (mx u).IsQueryBoundP p₁ n₁ := k₁.mono (by split <;> omega)
        have k₂' : (mx u).IsQueryBoundP p₂ n₂ := k₂.mono (by split <;> omega)
        exact (ih u k₁' k₂').mono le_rfl

theorem isRight_bound_of_bhTargetAdvPerInstanceBounded {S : Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    IsQueryBoundP B_A (fun q => q.isRight = true)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  have hB := targetAdvPerInstanceBounded_of_bh hBh
  rcases hB with ⟨_, _, _, hTot, _, _, hStart, hDr, _⟩
  refine isQueryBoundP_or_add
    (p₁ := fun q =>
      bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true ∨
      bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    (p₂ := fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    (fun q hq => by
      rcases q with _ | ((_ | _) | ⟨_, _⟩)
      · exact absurd hq (by simp)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
    (isQueryBoundP_or_add (fun _ hq => hq) hTot hStart) hDr

/-- **Satisfiable 1-stage `RedCode` + `PCCaps (2 ^ 193) cP` residual (`CompGameDesSer` + `Touched`)**:
parameterized directly by `rc : RedCode` (e.g. `CompGameDesSer.compNatRC` at `cP = 16000`),
avoiding word-padded `Phase.serPostCode w` and `pairLoadCode`. -/
structure HaltedKindRedCodeResidual {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (sessionIOBound ℓ qep n)) where
  rc : RedCode
  cP : ℕ
  cP_le : cP ≤ 2 ^ 20
  rc_caps :
    PCCaps (2 ^ 193) cP rc.init ∧
    PCCaps (2 ^ 193) cP rc.step ∧
    PCCaps (2 ^ 193) cP rc.fin
  rc_dst :
    rc.init.dst ≤ 2 ^ 192 ∧
    rc.step.dst ≤ 2 ^ 192 ∧
    rc.fin.dst ≤ 2 ^ 192
  f0 : ℕ
  f1 : ℕ
  B_step : ℕ
  cXF : ℕ
  cX_unif : ℕ
  cW_unif : ℕ
  c0_unif : ℕ
  XF : ℕ
  Xa : ℕ
  Xb : ℕ
  kF : ℕ
  kF0 : ℕ
  kA : ℕ
  kB : ℕ
  over_unif :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    (35 * 122 + cX_unif ≤ 65536 ∧ cW_unif ≤ 1024 ∧ c0_unif ≤ 1024) ∧
      phaseOverhead rc.init + qTot * phaseOverhead rc.step + phaseOverhead rc.fin ≤
        cX_unif * c + cW_unif * ((qTot + 1) * (nIO + 1)) + c0_unif
  kind_params :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    max 35 B_step * 122 + cXF ≤ 65536 ∧
      phaseOverhead rc.init + phaseOverhead rc.fin ≤
        cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF ∧
      f0 ≤ B_step * Rk.handle.cost + Xa ∧
      f1 ≤ B_step * (122 * (2 * bits (onlineClampedBudget b).q_total + 1610)) + Xb ∧
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0 ∧
      Xa ≤ kA * (nIO + 1) ∧
      Xb ≤ kB * (nIO + 1) ∧
      kF + kA + kB + 36 ≤ 1024 ∧
      kF0 ≤ 1024
  cInit : ℕ
  wInit : ℕ
  cFin : ℕ
  wFin : ℕ
  cStepK : Fin 2 → ℕ
  wStepK : Fin 2 → ℕ
  cw_caps_le :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_on := onlineClampedBudget b
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    cInit ≤ R_orig.init.cost ∧
    cFin ≤ R_orig.finish.cost ∧
    cStepK 0 ≤ R_orig.handle.cost ∧
    cStepK 1 ≤ min R_orig.handle.cost (2 * bits b_on.q_total + 1610) ∧
    wInit ≤ 21800 * R_orig.init.cost ∧
    wFin ≤ 21800 * R_orig.finish.cost ∧
    wStepK 0 ≤ 21800 * R_orig.handle.cost + 16 * (nIO + 1) ∧
    wStepK 1 ≤ 21800 * min R_orig.handle.cost (2 * bits b_on.q_total + 1610) + 16 * (nIO + 1)
  InvN : ℕ → RAMSnapshot numRegs →
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop
  InvHalt : ℕ → RAMSnapshot numRegs →
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop
  Reach : ℕ →
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop
  fS : (BhG S ℓ).Domain → ℕ
  XS : Env [(haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ,
    (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ
  xb_step :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      Rk.handle XS
  reach_ok :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∀ v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)), Reach qTot v.2) ∧
    (∀ m s, m < qTot → Reach (m + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach m v.2)
  phases_sim :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let ws := kindWire S ℓ Pt
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∃ XI, CompXB qcs.A E EC Rk.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
    (∃ XF0, CompXB qcs.A E EC Rk.finish XF0 ∧
      ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
        XF0 (.cons s (.cons bOut .nil)) ≤ rc.fin.xMax) ∧
    (compReq E EC Rk.init ≤ rc.init.room ∧
      compReq E EC Rk.handle ≤ rc.step.room ∧
      compReq E EC Rk.finish ≤ rc.fin.room) ∧
    (compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.init (.cons () .nil) ∧
      (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.handle
          (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.finish (.cons s (.cons bOut .nil)))) ∧
    (∀ t, Q_in t → fS t ≤ stepFuel w (phaseFuel 35 rc.step Rk.handle) [f0, f1] ws.game t) ∧
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init
      (compilePhase w E EC rc.init Rk.init) (compLen E EC Rk.init)
      (35 * Rk.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode ())
      (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) ∧
    (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
      rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
          XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ fS t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.step
          (compilePhase w E EC rc.step Rk.handle) (compLen E EC Rk.handle)
          (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
            XS (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) id
          (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w (hwPos hWin) Rk t (InvN m))) ∧
    (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.fin
        (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish)
        (35 * Rk.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut) Rk.finish
        (.cons s (.cons bOut .nil)) id
        (fun p o => ws.cOut.decodeOut p.1 = o))
  phases_halt :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let qBufOK : ℕ → List Bool → Prop := fun _ qbs =>
      match qbs with
      | false :: _ => True
      | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq
    (RAMPhaseHaltsStepAt W_chal w R_base.initP R_base.tInit R_base.tInit S_R ansChal memOK
        (fun _ snap₀ => ∃ s₀, InvHalt qTot snap₀ s₀ ∧ Reach qTot s₀)
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.initP R_base.tInit ansChal
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.initP R_base.tInit cInit ansChal
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.initP R_base.tInit wInit ansChal
        (RAMSnapshot.empty numRegs) (BitCodec.encode ())) ∧
    (∀ m snap s (gq : (BhGA S ℓ).Domain),
      m < qTot → InvHalt (m + 1) snap s → Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO →
      let tH := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq
      let ki := bhQueryKind gq
      RAMPhaseHaltsStepAt W_chal w R_base.handleP tH tH S_R ansChal memOK
        (fun outBits snap' =>
          outBits ≠ [] →
            (∃ ans : (BhGA S ℓ).Range gq,
              BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
                BitCodec.encode gq ++ outBits) ∧
            outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
            BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
            ∃ s', InvHalt m snap' s' ∧ Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.handleP tH ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.handleP tH (cStepK ki) ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.handleP tH (wStepK ki) ansChal
        snap (BitCodec.encode gq)) ∧
    (∀ m snap s (b_out : Bool),
      m ≤ qTot → InvHalt m snap s → Reach m s →
      RAMPhaseHaltsStepAt W_chal w R_base.finishP R_base.tFin R_base.tFin S_R ansChal memOK
        (fun _ _ => True) snap (BitCodec.encode b_out) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.finishP R_base.tFin ansChal
        snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.finishP R_base.tFin cFin ansChal
        snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.finishP R_base.tFin wFin ansChal
        snap (BitCodec.encode b_out))

end KindRedCodeChain

/-! ## §4. 2-Stage `HaltedPrefixRedCodeResidual` (`rc : RedCode2`, `PCCaps`, `InvP t`) & Master Assembly -/

section PrefixRedCodeChain

local instance instBhGRangeBitCodec2 {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-- **Satisfiable 2-stage `RedCode2` + `PCCaps (2 ^ 193) cP` + query-indexed `InvP t` residual
(`CompGameDesSer` + `Touched`)**: parameterized directly by `rc : RedCode2` (e.g.
`CompGameDesSer.compNatRC2SaveQ` at `cP = 16000`), `PausedT : (BhG S ℓ).Domain → Prop` (e.g.
`fun _ => True` or `fun t => ∃ cq, t = .inl (.inr cq)`), and query-indexed `InvP t` / `ReachP t`
(matching `CompGameDesSer.InvPQT`). -/
structure HaltedPrefixRedCodeResidual {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n)) where
  rc : RedCode2
  cP : ℕ
  cP_le : cP ≤ 2 ^ 20
  rc_caps :
    PCCaps (2 ^ 193) cP rc.init ∧
    PCCaps (2 ^ 193) cP rc.pre ∧
    PCCaps (2 ^ 193) cP rc.cd ∧
    PCCaps (2 ^ 193) cP rc.res ∧
    PCCaps (2 ^ 193) cP rc.post ∧
    PCCaps (2 ^ 193) cP rc.fin
  rc_dst :
    rc.init.dst ≤ 2 ^ 192 ∧
    rc.pre.dst ≤ 2 ^ 192 ∧
    rc.cd.dst ≤ 2 ^ 192 ∧
    rc.res.dst ≤ 2 ^ 192 ∧
    rc.post.dst ≤ 2 ^ 192 ∧
    rc.fin.dst ≤ 2 ^ 192
  a₁ : ℕ
  b₁ : ℕ
  a₂ : ℕ
  b₂ : ℕ
  B_step : ℕ
  cXF : ℕ
  cX_unif : ℕ
  cW_unif : ℕ
  c0_unif : ℕ
  XF : ℕ
  Xa : ℕ
  Xb : ℕ
  kF : ℕ
  kF0 : ℕ
  kA : ℕ
  kB : ℕ
  over_unif :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    (2 * 35 * 122 + cX_unif ≤ 65536 ∧ cW_unif ≤ 1024 ∧ c0_unif ≤ 1024) ∧
      phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin +
          qTot * max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤
        cX_unif * c + cW_unif * ((qTot + 1) * (nIO + 1)) + c0_unif
  kind_params :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    max 35 B_step * 244 + cXF ≤ 65536 ∧
      phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤
        cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF ∧
      max a₁ a₂ ≤ B_step * max Rp.handlePre.cost Rp.handlePost.cost + Xa ∧
      max b₁ b₂ ≤ B_step * (122 * 1689) + Xb ∧
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0 ∧
      Xa ≤ kA * (nIO + 1) ∧
      Xb ≤ kB * (nIO + 1) ∧
      kF + kA + kB + 36 ≤ 1024 ∧
      kF0 ≤ 1024
  qInit : ℕ
  qCD : ℕ
  qRes : ℕ
  qFin : ℕ
  qPreK : Fin 2 → ℕ
  qPostK : Fin 2 → ℕ
  q_caps_le :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    qInit ≤ Rp.init.cost ∧
      qCD ≤ Rp.chDone.cost ∧
      qRes ≤ Rp.resume.cost ∧
      qFin ≤ Rp.finish.cost ∧
      qPreK 0 ≤ Rp.handlePre.cost ∧
      qPostK 0 ≤ Rp.handlePost.cost ∧
      qPreK 1 ≤ min Rp.handlePre.cost (122 * 1689) ∧
      qPostK 1 ≤ min Rp.handlePost.cost (122 * 1689)
  PausedT : (BhG S ℓ).Domain → Prop
  Inv1 : ℕ → RAMSnapshot numRegs →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  Inv2 : ℕ → RAMSnapshot numRegs →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).π.denote →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  Inv1H : ℕ → RAMSnapshot numRegs →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  Inv2H : ℕ → RAMSnapshot numRegs →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  InvPH : (BhG S ℓ).Domain → RAMSnapshot numRegs →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).π.denote →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  Reach1 : ℕ →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  Reach2 : ℕ →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  ReachP : (BhG S ℓ).Domain →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).π.denote →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  fP : (BhG S ℓ).Domain → ℕ
  fO : (BhG S ℓ).Domain → ℕ
  XS₁ : Env [(haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ,
    (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ
  XS₂ : Env [(haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ,
    (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ
  xb_pre :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc) Rp.handlePre XS₁
  xb_post :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc) Rp.handlePost XS₂
  reach_ok :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let J := prefixLiftIface ℓ Pt MP w (hwPos hWin)
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∀ v ∈ gsupp J qcs.A (wireEval Rp.init (.cons () .nil)), Reach1 qTot v.2) ∧
    (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J qcs.A (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
        Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
    (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
    (∀ t pv s, PausedT t → Q_in t → ReachP t pv s → ∀ y : Bool,
      ∀ v ∈ gsupp J qcs.A (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
    (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J qcs.A (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2)
  phases_sim :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let J := prefixLiftIface ℓ Pt MP w (hwPos hWin)
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let ws := prefixWire S ℓ Pt
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
      fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    (∃ XI, CompXB qcs.A E EC Rp.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
    (∃ XC, CompXB qcs.A E EC Rp.chDone XC ∧
      ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
        XC (.cons s (.cons bOut .nil)) ≤ rc.cd.xMax) ∧
    (∃ XR, CompXB qcs.A E EC Rp.resume XR ∧
      ∀ t snap pv s (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s →
        XR (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax) ∧
    (∃ XF0, CompXB qcs.A E EC Rp.finish XF0 ∧
      ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        XF0 (.cons s (.cons bOut (.cons y .nil))) ≤ rc.fin.xMax) ∧
    (compReq E EC Rp.init ≤ rc.init.room ∧
      compReq E EC Rp.handlePre ≤ rc.pre.room ∧
      compReq E EC Rp.chDone ≤ rc.cd.room ∧
      compReq E EC Rp.resume ≤ rc.res.room ∧
      compReq E EC Rp.handlePost ≤ rc.post.room ∧
      compReq E EC Rp.finish ≤ rc.fin.room) ∧
    (compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.init (.cons () .nil) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.handlePre
          (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.chDone (.cons s (.cons bOut .nil))) ∧
      (∀ t snap pv s (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.resume
          (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.handlePost
          (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.finish
          (.cons s (.cons bOut (.cons y .nil))))) ∧
    (∀ t, Q_in t → fP t ≤ stepFuel w (phaseFuel 35 rc.pre Rp.handlePre) [a₁, b₁] ws.game t) ∧
    (∀ t, Q_in t → fO t ≤ stepFuel w (phaseFuel 35 rc.post Rp.handlePost) [a₂, b₂] ws.game t) ∧
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init
      (compilePhase w E EC rc.init Rp.init) (compLen E EC Rp.init)
      (35 * Rp.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ())
      (.prod .unit Rp.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) ∧
    (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      rc.pre.tPre + (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.pre
          (compilePhase w E EC rc.pre Rp.handlePre) (compLen E EC Rp.handlePre)
          (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRelCanon Rp t ws.game ws.cCh PausedT respOK (Inv1 m) (InvP t))) ∧
    (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.cd
        (compilePhase w E EC rc.cd Rp.chDone) (compLen E EC Rp.chDone)
        (35 * Rp.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp.chDone
        (.cons s (.cons bOut .nil)) id
        (fun p c => ws.cCh.decodeOut p.1 = c ∧ Inv2 qTot p.2 s)) ∧
    (∀ snap pv s t (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.res
        (compilePhase w E EC rc.res Rp.resume) (compLen E EC Rp.resume)
        (35 * Rp.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) Rp.resume
        (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
          ws.game.decR t p.1 = q.1 ∧ respOK t q.1 ∧ Inv2 qTot p.2 q.2)) ∧
    (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      rc.post.tPre + (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
          XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.post
          (compilePhase w E EC rc.post Rp.handlePost) (compLen E EC Rp.handlePost)
          (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) +
            XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
            ws.game.decR t p.1 = q.1 ∧ respOK t q.1 ∧ Inv2 m p.2 q.2)) ∧
    (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.fin
        (compilePhase w E EC rc.fin Rp.finish) (compLen E EC Rp.finish)
        (35 * Rp.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
        Rp.finish (.cons s (.cons bOut (.cons y .nil))) id
        (fun p o => ws.cOut.decodeOut p.1 = o))
  phases_halt :
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let W_chal := MPrimG ℓ Pt + SessG ℓ
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let ws := prefixWire S ℓ Pt
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let qBufOK₁ : ℕ → List Bool → Prop := fun _ bs => bs.head? = some false
    let qBufOK₂ : ℕ → List Bool → Prop := fun rawLen bs =>
      match bs with
      | false :: _ => True
      | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq
    (∀ x₁ : Unit, (ws.cIn₁.encode x₁).length ≤ nIO →
      RAMPhaseHaltsStepAt W_chal w R.initP R.tInit qInit S_R ansChal memOK
        (fun outBits snap₀ =>
          (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
          ∃ s₀, Inv1H qTot snap₀ s₀ ∧ Reach1 qTot s₀)
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.initP R.tInit ansChal
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)) ∧
    (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2),
      m < qTot → Inv1H (m + 1) snap s → Reach1 (m + 1) s →
      ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO →
      RAMPhaseHaltsStepAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t)
        (qPreK ki) S_R ansChal memOK
        (fun outBits snap' =>
          match outBits with
          | true :: chBits =>
              PausedT t ∧
              (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧
              ∃ pv s', InvPH t snap' pv s' ∧ ReachP t pv s'
          | false :: respBits =>
              respBits = BitCodec.encode (ws.game.decR t respBits) ∧
              ∃ s', Inv1H m snap' s' ∧ Reach1 m s'
          | [] => True)
        snap (ws.game.encQ t) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game t) ansChal snap (ws.game.encQ t)) ∧
    (∀ m snap s (bOut : Bool),
      m ≤ qTot → Inv1H m snap s → Reach1 m s → (ws.cAOut.encode bOut).length ≤ nIO →
      RAMPhaseHaltsStepAt W_chal w R.chDoneP R.tCD qCD S_R ansChal memOK
        (fun chBits snap' =>
          (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧
          ∃ s₂, Inv2H qTot snap' s₂ ∧ Reach2 qTot s₂)
        snap (ws.cAOut.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.chDoneP R.tCD ansChal
        snap (ws.cAOut.encode bOut)) ∧
    (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool),
      PausedT t → (ws.game.encQ t).length ≤ nIO → InvPH t snap pv s → ReachP t pv s →
      (ws.cIn₂.encode x₂).length ≤ nIO →
      RAMPhaseHaltsStepAt W_chal w R.resumeP R.tRes qRes S_R ansChal memOK
        (fun respBits snap₁ =>
          respBits = [] ∨
            (respBits = BitCodec.encode (ws.game.decR t respBits) ∧
              ∃ s₁, Inv2H qTot snap₁ s₁ ∧ Reach2 qTot s₁))
        snap (ws.cIn₂.encode x₂) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.resumeP R.tRes ansChal
        snap (ws.cIn₂.encode x₂)) ∧
    (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2),
      m < qTot → Inv2H (m + 1) snap s → Reach2 (m + 1) s →
      ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO →
      RAMPhaseHaltsStepAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t)
        (qPostK ki) S_R ansChal memOK
        (fun outBits snap' =>
          outBits = [] ∨
            (outBits = BitCodec.encode (ws.game.decR t outBits) ∧
              ∃ s', Inv2H m snap' s' ∧ Reach2 m s'))
        snap (ws.game.encQ t) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game t) ansChal snap (ws.game.encQ t)) ∧
    (∀ m snap s (bOut x₂ : Bool),
      m ≤ qTot → Inv2H m snap s → Reach2 m s →
      (ws.cAOut.encode bOut).length ≤ nIO → (ws.cIn₂.encode x₂).length ≤ nIO →
      RAMPhaseHaltsStepAt W_chal w R.finishP R.tFin qFin S_R ansChal memOK
        (fun outBits _ => ∃ out tail, ws.cOut.decode outBits = some (out, tail))
        snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.finishP R.tFin ansChal
        snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))

end PrefixRedCodeChain

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
