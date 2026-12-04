/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.BlobLenLe  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.ByteRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.SokD  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.TruncKindTransfer
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Shared Pure-Op `OpTableOKSize`, Active-Tag `SOKD` → `dynX`, & Wide `B_orig` Residual Kit (`HaltedCompPureKit`, D1-7)

Untrusted, proofs only (`Computational/Proofs/`), shared between D1 (`HaltedKindSOKD` /
`HaltedKindRedCodeInst`) and L3 (`HaltedPrefixRedCodeInst`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer
  OracleRangeCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer ansBudgetSum eqOnAnsAt
  ramRunHaltsAt ramTime restrictAnsAt runnerIOK specAnsAt stepFuel)
open _root_.MainSecurity.RAMBound (RAMKindBudget RAMKindBudget2 ramKindIO ramQueryIOK ramTime0 ramTimeK)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp CostedReduction Env Expr GameCodec Iface Ops
  Sig TwoStageCostedReduction Ty atomicPureOps atomicSig bits consumeFirstML e2eKeyIndTargetIface
  findML anyML foldML iterM mapML prefixCtxT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery Primitives
  QueryBounded QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhClassifyTarget bhE2ECostBudget bhE2ECostBudgetMin
  bhE2ECostBudgetByKindN
  bhKindCounts bhQueryKind e2eTargetGameCodec keyIndReductionBudget)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelAdviceBudget modelStepCostMin mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame kindWire modelRAMTime
  modelRAMTimeByKind modelWireMin prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted redsHalted_familyBounded)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK RedCode compilePhase phaseFuel phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries DesSerOKG PhaseOKG compileRedB
  compileRedB_tFin compileRedB_tInit phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (answersInOpt_liftImpl compileRed2B
  compileRed2B_tCD compileRed2B_tFin compileRed2B_tInit compileRed2B_tRes)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX exactX_le_dynX_size)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW SampL SampR SampW concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (atomicEncodeSessionRecordTbl atomicEncodeSessionRecordTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl atomicLitTbl_tblBnd)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_bnd0 spqrStateSplitOp spqrStateSplitOp_OK spqrStateSplitOp_genW_193
  spqrStateSplitOp_len_le spqrStateSplitOp_req_le)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard gsupp numRegs opFitsK wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp aExpr aExpr_sound)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_L atomicSampCodeR_R atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.BlobLenLe (CallLe bigW dynX_le_compSum_opCharge ioW_le_opCapL opCapL)
open Computational.Proofs.WordRAM.Form1.ByteRange (RX aExpr_calls)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  BhAnsWordWFSat RAMPhaseMPrimWordsAt bhAnsBudgetTight deqOnAnsAt restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpGuardCap prefixLiftAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly (CompiledHaltedKindForNative)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn compCostAtL
  compFullEMF_extBounds_193 concreteCompileComp_okAtL_on gen2_of_concreteOn_ops gen_of_concreteOn_ops
  haltedPureKindRedCd_perKind_cost_le haltedPureKindRedCd_size_and_nodes_le
  haltedPureKindRedCd_time_le_modelRAMTime_sessionIO haltedPurePrefixRed2Cd_perKind_cost_le
  haltedPurePrefixRed2Cd_size_and_nodes_le haltedPurePrefixRed2Cd_time_le_modelRAMTime_sessionIO
  five12_le_sessionIOBound nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindChainWithin
  KindLoopWithin KindObsChain KindObsLoop KindStepRelCanon PreRelCanon PreRelPaused
  RAMPhaseMPrimCountAt allGameQueries_of_fit answersIn_restrictHonest_comp
  haltedPureKindRedSat_eq_cd haltedPurePrefixRed2Sat_eq_cd kindChain_exec_witness_of_dual
  kindChain_obs_kernel_of_red1_gen mpArgsOfBundle phaseOKG_mono_rel phaseOKG_support_of_answersIn
  phaseOK_support_of_answersIn prefixChain_honest_kernels_of_red2_gen prefixRed2_unif_split_3x_le
  ramPhaseHaltsAt_mono ramPhaseHaltsAt_of_stepAt ramPhaseHaltsStepAt_mono
  redsHalted_kindRed_unlifted_costs_le zeroStepAtZero_r)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (haltedKindKernel_eqOnAnsAt
  haltedKindResamp_spec haltedPrefixKernel_qb_and_joint haltedPurePrefixRed2Sat_stateDflt simMPrimAdv_eq_sim)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound (targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active
  haltedPurePrefixRed2Sat haltedPurePrefixRed2Sat_opSize_le_cap haltedPurePrefixRed2Sat_queriesIn_active
  haltedPurePrefixRed2Sat_totalCost_le nInst_succ_le_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  PrefixLiftQueryCodecSpec SpqrSplitInlineOp TwoUncoveredInlineOps eight_ell_add_1024_le_sessionIOBound
  extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_ok extraTblOfTwoOps_req extraTblOfTwoOps_w
  fits_and_succ_le_193_of_ramWidthOK nine_ell_add_23_le_sessionIOBound queryLOn_of_queryL twoUncoveredOfSpqrSplit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain (MidRelQPausedT
  eval1Kernel_coup_phases_kind_pausedT eval2Kernel_eq_phases_kind_pausedT
  isRight_bound_of_bhTargetAdvPerInstanceBounded pccaps1_descBits_le_two_pow_50
  pccaps2_descBits_le_two_pow_50 wireBij_impl_to_ans)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (compKindQueryCodecSpecInst prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  compKindSampCode e2eActiveTag hwPos isNonHmacE2EOp zeroStepAtZero zeroStepAtZero_kindBudget zeroStepAtZero_total)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK prefixLiftIface prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (CompiledHaltedPrefixForNative
  MPrimSessHonest RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred
  RAMStage1LoopHaltsOrAbortByKind RAMStage1LoopHonestRespPred RAMStage2PostLoopHaltsOrAbortByKind
  RAMStage2PostLoopHonestRespPred)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compBaseMFTbl compFullEMF
  compFullEMF_extOKOn_cap compFullTbl compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_sigma lawful_prefixWire_sigma)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono ramKindBudget2_two
  ramKindBudget_two stepFuel_cons stepFuel_le' withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (restrictHonest)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.SokD (SOKD)
open Computational.Proofs.WordRAM.Form1.TruncKindTransfer (withKindFuels_compileRedB_kernel_eq_of_phases)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  sessExc sessExcB sessLeaf sessLeafCap sessLeafLe_of_sat sessLeaf_io_le sessPureHooks)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Unconditional `SpqrSplitInlineOp` (`97/97` Pure Ops) & `OpTableOKSize ... 1600 1600` -/

section PureOpTable

@[expose] def spqrSplitInlineOpInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hWin : RAMWordWindow w) :
    SpqrSplitInlineOp ℓ Pt w where
  opSpqrSplit := spqrStateSplitOp ℓ Pt w
  okSpqrSplit := spqrStateSplitOp_OK ℓ Pt w 35 hWin.1
  reqSpqrSplit := spqrStateSplitOp_req_le ℓ Pt w
  lenSpqrSplit := spqrStateSplitOp_len_le ℓ Pt w
  wSpqrSplit := spqrStateSplitOp_genW_193 ℓ Pt hWin.1 hWin.2

@[expose] def compTwoOpsInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hWin : RAMWordWindow w) :
    TwoUncoveredInlineOps ℓ Pt w := twoUncoveredOfSpqrSplit hWin (spqrSplitInlineOpInst ℓ Pt w hWin)

@[expose] def compExtraTblInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hWin : RAMWordWindow w) :
    InlineTbl (atomicPureOps ℓ Pt) := extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)

@[expose] def compFullEMFInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hWin : RAMWordWindow w) :
    ExtCode (atomicPureOps ℓ Pt) := compFullEMF ℓ Pt w (compExtraTblInst ℓ Pt w hWin)

theorem compExtraTblInst_eq_orElse (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hWin : RAMWordWindow w) :
    compExtraTblInst ℓ Pt w hWin = (atomicSpqrStateSplitTbl ℓ Pt w).orElse (atomicEncodeSessionRecordTbl ℓ Pt w) := by
  funext o; cases o <;> rfl

theorem compExtraTblInst_bnd1600 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hWin : RAMWordWindow w)
    {N : ℕ} (hwN : w ≤ N) :
    TblBnd (compExtraTblInst ℓ Pt w hWin) (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v) 7 4221 N (fun _ => 0) := by
  rw [compExtraTblInst_eq_orElse]
  exact TblBnd.orElse (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hWin.1 hwN (compSz ℓ Pt w) (fun _ => le_rfl))
    ((atomicEncodeSessionRecordTbl_bnd0 ℓ Pt w ((by decide : 15 ≤ 64).trans (hWin.1.trans hwN)) hwN (compSz ℓ Pt w) (fun _ => le_rfl)).mono
      (fun _ _ => by omega) le_rfl le_rfl (fun _ => le_rfl))

theorem compFullEMFInst_opTableOKSize (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hWin : RAMWordWindow w) :
    OpTableOKSize (compFullEMFInst ℓ Pt w hWin).opX (fun _ => True) 1600 1600 (compSz ℓ Pt w) := by
  have hw64 := hWin.1; have h15 : 15 ≤ w := by omega
  let X1600 : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ :=
    fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v
  let Lcap := max 4221 (4 * ((9 * compOpSizeCap + 1) / 64) + 14)
  let Wcap : AtomicPureOp → ℕ := fun o => 88 + 770 * (atomicPureOps ℓ Pt).cost o
  have hAll : TblBnd (compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin)) X1600 7 Lcap w Wcap :=
    TblBnd.orElse (TblBnd.orElse
      ((compMFTbl_bnd ℓ Pt w hw64 h15 le_rfl).mono (fun _ _ => by dsimp only [X1600]; omega) le_rfl (Nat.le_max_left _ _) (fun _ => le_rfl))
      ((atomicLitTbl_tblBnd ℓ Pt w compOpSizeCap hw64 h15 (compSz ℓ Pt w)).mono (fun _ _ => by dsimp only [X1600]; omega) le_rfl (Nat.le_max_right _ _) (fun _ => by dsimp only [Wcap]; omega)))
      ((compExtraTblInst_bnd1600 ℓ Pt w hWin le_rfl).mono (fun _ _ => le_rfl) le_rfl (Nat.le_max_left _ _) (fun _ => Nat.zero_le _))
  have hLoop : OpTableOKSize (loopBase (atomicPureOps ℓ Pt)).opX (fun _ => True) 1600 1600 (compSz ℓ Pt w) := fun _ _ _ => Nat.zero_le _
  exact fun o _ x => withInlineE_opTableOKSize (loopBase (atomicPureOps ℓ Pt))
    (compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin)) hLoop hAll o (Or.inr trivial) x

end PureOpTable

/-! ## §2. Active-Tag `gsupp` Finiteness, `compXB_exactX_on`, `compPureGateHooks`, & `dynX` Bounds -/

section ActiveTagDynX

@[expose] def activeAnsPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (U : I.Tag → Prop) (A : AnsPred I) : AnsPred I := fun g x y => U g ∧ A g x y

@[expose] def AllWireQueriesIn {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (U : I.Tag → Prop) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with | .inl _ => ∀ u, r u | .inr gx => U gx.1 ∧ ∀ y, r y) oa

private theorem allWireQueriesIn_bind {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {ob : α → OracleComp (unifSpec + wireSpec I) β} (ha : AllWireQueriesIn U oa) (hb : ∀ a, AllWireQueriesIn U (ob a)) :
    AllWireQueriesIn U (oa >>= ob) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hb a
  | query_bind t _ ih =>
      simp only [AllWireQueriesIn, construct_query_bind] at ha; rw [bind_assoc]; simp only [AllWireQueriesIn, construct_query_bind]
      rcases t with _ | _; · exact fun v => ih v (ha v)
      · exact ⟨ha.1, fun y => ih y (ha.2 y)⟩

private theorem allWireQueriesIn_coins {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (U : I.Tag → Prop) {α : Type} (p : ProbComp α) : AllWireQueriesIn U (simulateQ (wireCoins I) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [AllWireQueriesIn]
  | query_bind u _ ih =>
      rw [simulateQ_query_bind]
      refine allWireQueriesIn_bind ?_ ih
      dsimp only [wireCoins]; change AllWireQueriesIn U (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= pure)
      simp only [AllWireQueriesIn, construct_query_bind]; exact fun _ => trivial

private theorem allWireQueriesIn_iterM {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α : Type} {f : α → OracleComp (unifSpec + wireSpec I) α}
    (hf : ∀ a, AllWireQueriesIn U (f a)) : ∀ (n : ℕ) (a : α), AllWireQueriesIn U (iterM f n a)
  | 0, _ => by simp [iterM, AllWireQueriesIn]
  | n + 1, a => allWireQueriesIn_bind (hf a) (allWireQueriesIn_iterM hf n)

private theorem allWireQueriesIn_findML {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool}
    (hp : ∀ x, AllWireQueriesIn U (p x)) : ∀ xs : List α, AllWireQueriesIn U (findML p xs)
  | [] => by simp [findML, AllWireQueriesIn]
  | x :: xs => allWireQueriesIn_bind (hp x) fun b => by cases b <;> [exact allWireQueriesIn_findML hp xs; simp [AllWireQueriesIn]]

private theorem allWireQueriesIn_anyML {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool}
    (hp : ∀ x, AllWireQueriesIn U (p x)) : ∀ xs : List α, AllWireQueriesIn U (anyML p xs)
  | [] => by simp [anyML, AllWireQueriesIn]
  | x :: xs => allWireQueriesIn_bind (hp x) fun b => by cases b <;> [exact allWireQueriesIn_anyML hp xs; simp [AllWireQueriesIn]]

private theorem allWireQueriesIn_mapML {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α β : Type} {f : α → OracleComp (unifSpec + wireSpec I) β}
    (hf : ∀ x, AllWireQueriesIn U (f x)) : ∀ xs : List α, AllWireQueriesIn U (mapML f xs)
  | [] => by simp [mapML, AllWireQueriesIn]
  | x :: xs => allWireQueriesIn_bind (hf x) fun _ => allWireQueriesIn_bind (allWireQueriesIn_mapML hf xs) fun _ => by simp [AllWireQueriesIn]

private theorem allWireQueriesIn_consumeFirstML {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool}
    (mk : α → α) (hp : ∀ x, AllWireQueriesIn U (p x)) : ∀ xs : List α, AllWireQueriesIn U (consumeFirstML p mk xs)
  | [] => by simp [consumeFirstML, AllWireQueriesIn]
  | x :: xs => allWireQueriesIn_bind (hp x) fun b => by
      cases b; · exact allWireQueriesIn_bind (allWireQueriesIn_consumeFirstML mk hp xs) fun _ => by simp [AllWireQueriesIn]
      · simp [AllWireQueriesIn]

private theorem allWireQueriesIn_foldML {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α β : Type} {f : α → β → OracleComp (unifSpec + wireSpec I) β}
    (hf : ∀ x acc, AllWireQueriesIn U (f x acc)) : ∀ (xs : List α) (acc : β), AllWireQueriesIn U (foldML f acc xs)
  | [], _ => by simp [foldML, AllWireQueriesIn]
  | x :: xs, acc => allWireQueriesIn_bind (hf x acc) (allWireQueriesIn_foldML hf xs)

theorem wireEval_allWireQueriesIn {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ), QueriesIn U cm → AllWireQueriesIn U (wireEval cm ρ)
  | _, _, .ret _, _, _ => by simp [wireEval, AllWireQueriesIn]
  | _, _, .bind c k, ρ, h => allWireQueriesIn_bind (wireEval_allWireQueriesIn c ρ h.1) (fun x => wireEval_allWireQueriesIn k (.cons x ρ) h.2)
  | _, _, .ite _ c d, ρ, h => by dsimp only [wireEval]; split; exact wireEval_allWireQueriesIn c ρ h.1; exact wireEval_allWireQueriesIn d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by dsimp only [wireEval]; cases e.eval ρ with | none => exact wireEval_allWireQueriesIn n ρ h.1 | some x => exact wireEval_allWireQueriesIn s (.cons x ρ) h.2
  | _, _, .caseSum e l r, ρ, h => by dsimp only [wireEval]; cases e.eval ρ with | inl x => exact wireEval_allWireQueriesIn l (.cons x ρ) h.1 | inr y => exact wireEval_allWireQueriesIn r (.cons y ρ) h.2
  | _, _, .sample _ _, _, _ => allWireQueriesIn_coins U _
  | _, _, .query g e, ρ, hg => by
      dsimp only [wireEval]; change AllWireQueriesIn U (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure)
      simp only [AllWireQueriesIn, construct_query_bind]; exact ⟨hg, fun _ => trivial⟩
  | _, _, .iter n e body, ρ, hb => allWireQueriesIn_iterM (fun a => wireEval_allWireQueriesIn body (.cons a ρ) hb) n (e.eval ρ)
  | _, _, .findM _ _ p, ρ, hp => allWireQueriesIn_findML (fun x => wireEval_allWireQueriesIn p (.cons x ρ) hp) _
  | _, _, .anyM _ _ p, ρ, hp => allWireQueriesIn_anyML (fun x => wireEval_allWireQueriesIn p (.cons x ρ) hp) _
  | _, _, .mapM _ _ f, ρ, hf => allWireQueriesIn_mapML (fun x => wireEval_allWireQueriesIn f (.cons x ρ) hf) _
  | _, _, .consumeFirstM _ _ p mk, ρ, hp => allWireQueriesIn_consumeFirstML (fun x => mk.eval (.cons x ρ)) (fun x => wireEval_allWireQueriesIn p (.cons x ρ) hp) _
  | _, _, .foldM _ _ z f, ρ, hf => allWireQueriesIn_foldML (fun x acc => wireEval_allWireQueriesIn f (.cons x (.cons acc ρ)) hf) _ (z.eval ρ)

private theorem run_ansGuard_eq_activeAnsPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) (hoa : AllWireQueriesIn U oa) :
    (simulateQ (ansGuard I A) oa).run = (simulateQ (ansGuard I (activeAnsPred U A)) oa).run := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
      simp only [AllWireQueriesIn, construct_query_bind] at hoa
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, OptionT.run_bind]
      rcases t with _ | ⟨g, x⟩
      · exact bind_congr fun o => by cases o with | none => rfl | some v => exact ih v (hoa v)
      · rw [show ansGuard I A (.inr ⟨g, x⟩) = ansGuard I (activeAnsPred U A) (.inr ⟨g, x⟩) by simp only [ansGuard, activeAnsPred, hoa.1, true_and]]
        exact bind_congr fun o => by cases o with | none => rfl | some y => exact ih y (hoa.2 y)

theorem gsupp_eq_activeAnsPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} (A : AnsPred I) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) (hoa : AllWireQueriesIn U oa) :
    gsupp I A oa = gsupp I (activeAnsPred U A) oa := by simp only [gsupp, run_ansGuard_eq_activeAnsPred A oa hoa]

theorem gsuppFiniteAll_activeAnsPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {A : AnsPred I} (hA : ∀ g, U g → ∀ x, { y | A g x y }.Finite) :
    GsuppFiniteAll I (activeAnsPred U A) :=
  gsupp_finite_of_ansFinite (activeAnsPred U A) fun g x => by
    by_cases hg : U g; · exact (hA g hg x).subset fun _ h => h.2
    · convert Set.finite_empty; ext y; simp [activeAnsPred, hg]

theorem exactX_eq_activeAnsPred {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → exactX A E EC cm ρ = exactX (activeAnsPred U A) E EC cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .bind c k, ρ, h => by
      simp only [exactX, exactX_eq_activeAnsPred A E EC c ρ h.1, gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ h.1)]
      exact congrArg _ (congrArg sSup (Set.image_congr fun x _ => exactX_eq_activeAnsPred A E EC k (.cons x ρ) h.2))
  | _, _, .ite _ c d, ρ, h => by simp only [exactX]; congr 1; split; exact exactX_eq_activeAnsPred A E EC c ρ h.1; exact exactX_eq_activeAnsPred A E EC d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by simp only [exactX]; cases e.eval ρ with | none => simp only [Option.elim, exactX_eq_activeAnsPred A E EC n ρ h.1] | some v => simp only [Option.elim, exactX_eq_activeAnsPred A E EC s (.cons v ρ) h.2]
  | _, _, .caseSum e l r, ρ, h => by simp only [exactX]; cases e.eval ρ with | inl a => simp only [Sum.elim, exactX_eq_activeAnsPred A E EC l (.cons a ρ) h.1] | inr b => simp only [Sum.elim, exactX_eq_activeAnsPred A E EC r (.cons b ρ) h.2]
  | _, _, .iter _ e body, ρ, hb => by
      simp only [exactX]; congr 2; refine congrArg sSup ?_; ext v
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun a => ?_
      rw [gsupp_eq_activeAnsPred A _ (allWireQueriesIn_iterM (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hb) k (e.eval ρ)), exactX_eq_activeAnsPred A E EC body (.cons a ρ) hb]
  | _, _, .findM _ _ p, ρ, hp | _, _, .anyM _ _ p, ρ, hp | _, _, .mapM _ _ p, ρ, hp => by
      simp only [exactX]; congr 1; unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX; congr 1
      exact List.map_congr_left fun x _ => exactX_eq_activeAnsPred A E EC p (.cons x ρ) hp
  | _, _, .consumeFirstM _ _ p mk, ρ, hp => by
      simp only [exactX]; congr 1; unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX; congr 1
      exact List.map_congr_left fun x _ => congrArg (· + exprExtra E mk (.cons x ρ)) (exactX_eq_activeAnsPred A E EC p (.cons x ρ) hp)
  | _, _, .foldM _ l z f, ρ, hf => by
      simp only [exactX]; congr 2; refine congrArg sSup ?_; ext v
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => exists_congr fun acc => ?_
      rw [gsupp_eq_activeAnsPred A _ (allWireQueriesIn_foldML (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hf) ((l.eval ρ).take k) (z.eval ρ)),
        exactX_eq_activeAnsPred A E EC f (.cons x (.cons acc ρ)) hf]

theorem dynX_eq_activeAnsPred {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → dynX A W cm ρ = dynX (activeAnsPred U A) W cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .bind c k, ρ, h => by
      simp only [dynX, dynX_eq_activeAnsPred A W c ρ h.1, gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ h.1)]
      exact congrArg _ (congrArg sSup (Set.image_congr fun x _ => dynX_eq_activeAnsPred A W k (.cons x ρ) h.2))
  | _, _, .ite _ c d, ρ, h => by simp only [dynX]; congr 1; split; exact dynX_eq_activeAnsPred A W c ρ h.1; exact dynX_eq_activeAnsPred A W d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by simp only [dynX]; cases e.eval ρ with | none => simp only [Option.elim, dynX_eq_activeAnsPred A W n ρ h.1] | some v => simp only [Option.elim, dynX_eq_activeAnsPred A W s (.cons v ρ) h.2]
  | _, _, .caseSum e l r, ρ, h => by simp only [dynX]; cases e.eval ρ with | inl a => simp only [Sum.elim, dynX_eq_activeAnsPred A W l (.cons a ρ) h.1] | inr b => simp only [Sum.elim, dynX_eq_activeAnsPred A W r (.cons b ρ) h.2]
  | _, _, .iter _ e body, ρ, hb => by
      simp only [dynX]; congr 2; refine congrArg sSup ?_; ext v
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun a => ?_
      rw [gsupp_eq_activeAnsPred A _ (allWireQueriesIn_iterM (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hb) k (e.eval ρ)), dynX_eq_activeAnsPred A W body (.cons a ρ) hb]
  | _, _, .findM _ _ p, ρ, hp | _, _, .anyM _ _ p, ρ, hp | _, _, .mapM _ _ p, ρ, hp => by
      simp only [dynX]; congr 1; unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX; congr 1
      exact List.map_congr_left fun x _ => dynX_eq_activeAnsPred A W p (.cons x ρ) hp
  | _, _, .consumeFirstM _ _ p mk, ρ, hp => by
      simp only [dynX]; congr 1; unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX; congr 1
      exact List.map_congr_left fun x _ => congrArg (· + exprWork W.f mk (.cons x ρ)) (dynX_eq_activeAnsPred A W p (.cons x ρ) hp)
  | _, _, .foldM _ l z f, ρ, hf => by
      simp only [dynX]; congr 2; refine congrArg sSup ?_; ext v
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => exists_congr fun acc => ?_
      rw [gsupp_eq_activeAnsPred A _ (allWireQueriesIn_foldML (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hf) ((l.eval ρ).take k) (z.eval ρ)),
        dynX_eq_activeAnsPred A W f (.cons x (.cons acc ρ)) hf]

theorem sitesOK_iff_activeAnsPred {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I)
    (R : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → (SitesOK A R cm ρ ↔ SitesOK (activeAnsPred U A) R cm ρ)
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ => Iff.rfl
  | _, _, .bind c k, ρ, h => by
      simp only [SitesOK, gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ h.1)]
      exact and_congr (sitesOK_iff_activeAnsPred A R c ρ h.1) (forall_congr' fun x => imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R k (.cons x ρ) h.2)
  | _, _, .ite _ c d, ρ, h => by simp only [SitesOK]; exact and_congr_right fun _ => and_congr (imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R c ρ h.1) (imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R d ρ h.2)
  | _, _, .caseOpt e n s, ρ, h => by simp only [SitesOK]; exact and_congr_right fun _ => by cases e.eval ρ with | none => exact sitesOK_iff_activeAnsPred A R n ρ h.1 | some v => exact sitesOK_iff_activeAnsPred A R s (.cons v ρ) h.2
  | _, _, .caseSum e l r, ρ, h => by simp only [SitesOK]; exact and_congr_right fun _ => by cases e.eval ρ with | inl a => exact sitesOK_iff_activeAnsPred A R l (.cons a ρ) h.1 | inr b => exact sitesOK_iff_activeAnsPred A R r (.cons b ρ) h.2
  | _, _, .iter _ e body, ρ, hb => by
      simp only [SitesOK]
      refine and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun a => ?_
      rw [gsupp_eq_activeAnsPred A _ (allWireQueriesIn_iterM (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hb) k (e.eval ρ))]
      exact imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R body (.cons a ρ) hb
  | _, _, .findM _ _ p, ρ, hp | _, _, .anyM _ _ p, ρ, hp | _, _, .mapM _ _ p, ρ, hp => by
      simp only [SitesOK]; exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R p (.cons x ρ) hp
  | _, _, .consumeFirstM _ _ p _, ρ, hp => by
      simp only [SitesOK]; exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => and_congr_left fun _ => sitesOK_iff_activeAnsPred A R p (.cons x ρ) hp
  | _, _, .foldM _ l z f, ρ, hf => by
      simp only [SitesOK]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => forall_congr' fun acc => ?_
      rw [gsupp_eq_activeAnsPred A _ (allWireQueriesIn_foldML (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hf) ((l.eval ρ).take k) (z.eval ρ))]
      exact imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R f (.cons x (.cons acc ρ)) hf

theorem compXB_of_activeAnsPred {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hU : QueriesIn U cm) (h : CompXB (activeAnsPred U A) E EC cm X) : CompXB A E EC cm X := by
  induction h with
  | ret e X' hle => exact .ret e X' hle
  | bind c k X₁ X₂ X' _ _ hle ih1 ih2 =>
      exact .bind c k X₁ X₂ X' (ih1 hU.1) (ih2 hU.2) fun ρ =>
        ⟨(hle ρ).1, fun x hx => (hle ρ).2 x (by rwa [← gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ hU.1)])⟩
  | ite b c d X₁ X₂ X' _ _ hle ih1 ih2 => exact .ite b c d X₁ X₂ X' (ih1 hU.1) (ih2 hU.2) hle
  | caseOpt e n s X₁ X₂ X' _ _ hle ih1 ih2 => exact .caseOpt e n s X₁ X₂ X' (ih1 hU.1) (ih2 hU.2) hle
  | caseSum e l r X₁ X₂ X' _ _ hle ih1 ih2 => exact .caseSum e l r X₁ X₂ X' (ih1 hU.1) (ih2 hU.2) hle
  | sample s e X' hle => exact .sample s e X' hle
  | query g e X' hle => exact .query g e X' hle
  | iter n e body Xb Y X' _ hsup hle ih =>
      exact .iter n e body Xb Y X' (ih hU) (fun ρ k hk a ha => hsup ρ k hk a (by
        rwa [← gsupp_eq_activeAnsPred A _ (allWireQueriesIn_iterM (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hU) k (e.eval ρ))])) hle
  | findM K l p Xp X' _ hle ih => exact .findM K l p Xp X' (ih hU) hle
  | anyM K l p Xp X' _ hle ih => exact .anyM K l p Xp X' (ih hU) hle
  | mapM K l f Xf X' _ hle ih => exact .mapM K l f Xf X' (ih hU) hle
  | consumeFirstM K l p mk Xp X' _ hle ih => exact .consumeFirstM K l p mk Xp X' (ih hU) hle
  | foldM K l z f Xf Y X' _ hsup hle ih =>
      exact .foldM K l z f Xf Y X' (ih hU) (fun ρ k hk x hx acc ha => hsup ρ k hk x hx acc (by
        rwa [← gsupp_eq_activeAnsPred A _ (allWireQueriesIn_foldML (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hU) ((l.eval ρ).take k) (z.eval ρ))])) hle

theorem compXB_exactX_on {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hA : ∀ g, U g → ∀ x, { y | A g x y }.Finite) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (hU : QueriesIn U cm) :
    CompXB A E EC cm (exactX A E EC cm) := by
  rw [show exactX A E EC cm = exactX (activeAnsPred U A) E EC cm from funext fun ρ => exactX_eq_activeAnsPred A E EC cm ρ hU]
  exact compXB_of_activeAnsPred hU (compXB_exactX (activeAnsPred U A) E EC (gsuppFiniteAll_activeAnsPred hA) cm)

theorem exactX_le_dynX_size_on {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hA : ∀ g, U g → ∀ x, { y | A g x y }.Finite) {P : O.Op → Prop} {κc κw : ℕ}
    {sz : (o : O.Op) → (O.dom o).denote → ℕ} (hop : OpTableOKSize E.opX P κc κw sz)
    (ws : (s : I.smp.Samp) → (I.smp.sDom s).denote → ℕ) (wq : (g : I.Tag) → (I.dom g).denote → ℕ)
    (R : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → Prop)
    (hP : ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ), R e ρ → ExprCalls (fun o _ => P o) e ρ)
    (hsc : ∀ s {Γ : List (Ty S₀)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ → EC.sampX s (e.eval ρ) ≤ ws s (e.eval ρ))
    (hqc : ∀ g {Γ : List (Ty S₀)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ → EC.queryX g (e.eval ρ) ≤ wq g (e.eval ρ))
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (hU : QueriesIn U cm) (ρ : Env Γ) (hR : SitesOK A R cm ρ) :
    exactX A E EC cm ρ ≤ dynX A (SiteD.ofSize κc κw sz ws wq) cm ρ := by
  rw [exactX_eq_activeAnsPred A E EC cm ρ hU, dynX_eq_activeAnsPred A _ cm ρ hU]
  exact exactX_le_dynX_size (activeAnsPred U A) E EC (gsuppFiniteAll_activeAnsPred hA)
    hop ws wq R hP hsc hqc cm ρ ((sitesOK_iff_activeAnsPred A R cm ρ hU).1 hR)

theorem finite_of_wireBij_shortAnsAt {S₀ : Sig} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hSigma : LawfulBitCodec (Σ q : W.Domain, W.Range q)) {J : Iface S₀ (unifSpec + W)} (B : WireBij W J)
    (b : W.Domain → ℕ) (g : J.Tag) (x : (J.dom g).denote) (P : (J.cod g).denote → Prop)
    (hShort : ∀ y, P y → ShortAnsAt W b (B.toQ g x) (B.ansFwd g x y)) : { y | P y }.Finite := by
  let q := B.toQ g x; let N := (BitCodec.encode q).length + b q
  let φ : (J.cod g).denote → List Bool := fun y => BitCodec.encode (⟨q, B.ansFwd g x y⟩ : Σ q' : W.Domain, W.Range q')
  have hinj : Function.Injective φ := fun y₁ y₂ hEq => by
    let p₁ : Σ q' : W.Domain, W.Range q' := ⟨q, B.ansFwd g x y₁⟩
    let p₂ : Σ q' : W.Domain, W.Range q' := ⟨q, B.ansFwd g x y₂⟩
    have hd1 := hSigma p₁ []; have hd2 := hSigma p₂ []; simp only [List.append_nil] at hd1 hd2
    have hDec := congrArg (BitCodec.decode (α := Σ q' : W.Domain, W.Range q')) hEq
    rw [hd1, hd2] at hDec
    have hfwd : B.ansFwd g x y₁ = B.ansFwd g x y₂ := eq_of_heq (Sigma.mk.inj_iff.1 (Prod.mk.inj (Option.some.inj hDec)).1).2
    rw [← B.back_fwd g x y₁, hfwd, B.back_fwd g x y₂]
  exact ((List.finite_length_le Bool N).preimage hinj.injOn).subset fun y hy => hShort y hy

theorem compKindAnsPred_active_finite {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) :
    ∀ g, e2eActiveTag g → ∀ x, { y | compKindAnsPred S ℓ Pt MP w hw cap g x y }.Finite := by
  have hSig := lawful_kindWire_sigma S ℓ Pt hLaw; let B := compKindBij S ℓ Pt MP w hw
  intro g hg x; rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => e2eOpGuardCap ℓ o) (.inl (.inl ⟨o, ho⟩)) x _ fun _ h => h hg
  · nomatch s
  · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => cap) (.inl (.inr (.inr .keyInd))) x _ fun _ h => h
  · exact False.elim hg

theorem prefixLiftAnsPred_active_finite {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) :
    ∀ g, e2eActiveTag g → ∀ x, { y | prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x y }.Finite := by
  have hSig := lawful_prefixWire_sigma ℓ Pt hLaw; let B := prefixWireBij ℓ Pt MP w hw0
  intro g hg x; rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => e2eOpGuardCap ℓ o) (.inl (.inl ⟨o, ho⟩)) x _ fun _ h => h hg
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _
    · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => capS) (.inl (.inr (.inr .tr))) x _ fun _ h => h
    · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => capS) (.inl (.inr (.inr .ch))) x _ fun _ h => h
    · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => capS) (.inl (.inr (.inr .dl))) x _ fun _ h => h.1
    · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => capS) (.inl (.inr (.inr .ij))) x _ fun _ h => h.1
    · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => capS) (.inl (.inr (.inr .cr))) x _ fun _ h => h
  · exact False.elim hg

theorem sokd_sample {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} {H : OpHooks O}
    {PG : (t : Ty S₀) → Shp t → Prop} (hH : H.Sound enc) {Γ : List (Ty S₀)} {s : I.smp.Samp}
    {ε : AEnv Γ} {e : Expr O Γ (I.smp.sDom s)} {U : Shp (I.smp.sTy s)}
    (he : (aExpr w H ε e).2) (hpe : PG _ (aExpr w H ε e).1)
    (hsmp : ∀ x y, Sat enc _ (aExpr w H ε e).1 x → y ∈ support (I.smp.samp s x) →
      ValFitsW w enc (I.smp.sTy s) y ∧ Sat enc (I.smp.sTy s) U y) :
    SOKD w enc A H PG ε (.sample s e : Comp O I Γ (I.smp.sTy s)) U := fun ρ hρ =>
  let ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
  ⟨⟨⟨fe, fun y hy => (hsmp (e.eval ρ) y se hy).1⟩, fun y hy => (hsmp (e.eval ρ) y se (gsupp_coins_subset A _ hy)).2⟩, ⟨ε, hρ, he, hpe⟩⟩

theorem sokd_query {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} {H : OpHooks O}
    {PG : (t : Ty S₀) → Shp t → Prop} (hH : H.Sound enc) {Γ : List (Ty S₀)} {g : I.Tag}
    {ε : AEnv Γ} {e : Expr O Γ (I.dom g)} {U : Shp (I.cod g)}
    (he : (aExpr w H ε e).2) (hpe : PG _ (aExpr w H ε e).1)
    (hq : ∀ x y, Sat enc _ (aExpr w H ε e).1 x → A g x y →
      ValFitsW w enc (I.cod g) y ∧ Sat enc (I.cod g) U y) :
    SOKD w enc A H PG ε (.query g e : Comp O I Γ (I.cod g)) U := fun ρ hρ =>
  let ⟨fe, se⟩ := aExpr_sound w enc H hH e ε ρ hρ he
  ⟨⟨⟨fe, fun y hy => (hq (e.eval ρ) y se hy).1⟩, fun y hy => (hq (e.eval ρ) y se (gsupp_query_inr_subset A g (e.eval ρ) hy)).2⟩, ⟨ε, hρ, he, hpe⟩⟩

@[expose] def compPureCallExc {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (o : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom o)) : ℕ :=
  match o, s with
  | .bytesEq m₁ m₂, s' => min (sessExcB L G (.bytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1) (sessExcB L G (.bytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | .pbytesEq m₁ m₂, s' => min (sessExcB L G (.pbytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1) (sessExcB L G (.pbytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | o', s' => sessExc L G Nb K _ s' + sessExc L G Nb K _ (H.opShp o' s')

@[expose] def compPureGateHooks {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (w L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) : OpHooks (atomicPureOps ℓ Pt) where
  opShp := H.opShp
  opIo o s := H.opIo o s + 2 ^ w * compPureCallExc L G Nb K H o s

@[expose] def compPureHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (w L G Nb K : ℕ) :
    OpHooks (atomicPureOps ℓ Pt) := compPureGateHooks w L G Nb K (sessPureHooks ℓ Pt)

theorem compPureGateHooks_sound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (w L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt)) :
    (compPureGateHooks w L G Nb K H).Sound (aEnc ℓ Pt) :=
  fun o s x hx => let ⟨h1, h2⟩ := hH o s x hx; ⟨h1, h2.trans (Nat.le_add_right _ _)⟩

@[expose] def compPureCw (ℓ : ℕ) (Pt : Type) (L G Nb K : ℕ) (o : AtomicPureOp) : ℕ :=
  1600 * ((atomicPureOps ℓ Pt).cost o + opCapL (atomicPureOps ℓ Pt) (sessLeafCap ℓ L G) Nb K o)

private theorem compPureCallExc_zero_of_fits {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (w L G Nb K : ℕ) (hw : 0 < w) (H : OpHooks (atomicPureOps ℓ Pt))
    (o : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom o))
    (hf : Fits w (opFitsK * w * ((compPureGateHooks w L G Nb K H).opIo o s + 1))) :
    compPureCallExc L G Nb K H o s = 0 := by
  have hf' : opFitsK * w * (H.opIo o s + 2 ^ w * compPureCallExc L G Nb K H o s + 1) < 2 ^ w := hf
  rcases Nat.eq_zero_or_pos (compPureCallExc L G Nb K H o s) with h0 | hpos
  · exact h0
  · have := Nat.le_mul_of_pos_right (2 ^ w) hpos
    have := Nat.le_mul_of_pos_left (H.opIo o s + 2 ^ w * compPureCallExc L G Nb K H o s + 1) (Nat.mul_pos (by decide : 0 < opFitsK) hw)
    omega

private theorem blob_le_of_exc_zero' (L n w s1 s2 : ℕ) (hw : 0 < w)
    (hb : (n + w - 1) / w ≤ s1) (he : 9 * n + 1 ≤ s2) (hx : min (w * s1 - L) (s2 - (9 * L + 1)) = 0) : n ≤ L := by
  have := Nat.div_add_mod (n + w - 1) w; have := Nat.mod_lt (n + w - 1) hw; have := Nat.mul_le_mul_left w hb
  rcases Nat.min_eq_zero_iff.mp hx with h | h <;> omega

private theorem bytesEq_div_le {w L a b : ℕ} (hw64 : 64 ≤ w) (hmin : min a b ≤ L) :
    min a b / w + 1 ≤ (L + 31) / 32 + 1 := by
  have h1 := Nat.div_le_div_right (c := w) hmin
  have h2 := Nat.div_le_div_left hw64 (by norm_num : 0 < 64) (a := L)
  have h3 := (Nat.div_le_div_left (by norm_num : 32 ≤ 64) (by norm_num : 0 < 32) (a := L)).trans (Nat.div_le_div_right (by omega : L ≤ L + 31))
  omega

private theorem atomicPureOp_eq_or_other (o : AtomicPureOp) :
    (∃ m₁ m₂, o = .bytesEq m₁ m₂) ∨ (∃ m₁ m₂, o = .pbytesEq m₁ m₂) ∨
      ((∀ m₁ m₂, o ≠ .bytesEq m₁ m₂) ∧ (∀ m₁ m₂, o ≠ .pbytesEq m₁ m₂)) := by
  cases o with
  | bytesEq m₁ m₂ => exact Or.inl ⟨m₁, m₂, rfl⟩
  | pbytesEq m₁ m₂ => exact Or.inr (Or.inl ⟨m₁, m₂, rfl⟩)
  | _ => exact Or.inr (Or.inr ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩)

private theorem compPureCallExc_other {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (o : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom o))
    (h1 : ∀ m₁ m₂, o ≠ .bytesEq m₁ m₂) (h2 : ∀ m₁ m₂, o ≠ .pbytesEq m₁ m₂) :
    compPureCallExc L G Nb K H o s = sessExc L G Nb K _ s + sessExc L G Nb K _ (H.opShp o s) := by
  cases o with | bytesEq m₁ m₂ => exact absurd rfl (h1 m₁ m₂) | pbytesEq m₁ m₂ => exact absurd rfl (h2 m₁ m₂) | _ => rfl

private theorem compSz_other (ℓ : ℕ) (Pt : Type) (w : ℕ) (o : AtomicPureOp) (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (h1 : ∀ m₁ m₂, o ≠ .bytesEq m₁ m₂) (h2 : ∀ m₁ m₂, o ≠ .pbytesEq m₁ m₂) :
    compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x := by
  cases o with | bytesEq m₁ m₂ => exact absurd rfl (h1 m₁ m₂) | pbytesEq m₁ m₂ => exact absurd rfl (h2 m₁ m₂) | _ => rfl

theorem compPureOpWeight_le_of_gate {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    (o : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom o)) (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (hx : Sat (aEnc ℓ Pt) _ s x) (hf : Fits w (opFitsK * w * ((compPureGateHooks w L G Nb K H).opIo o s + 1))) :
    1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o x ≤ compPureCw ℓ Pt L G Nb K o := by
  have hex := compPureCallExc_zero_of_fits w L G Nb K (by omega) H o s hf
  rcases atomicPureOp_eq_or_other o with ⟨m₁, m₂, rfl⟩ | ⟨m₁, m₂, rfl⟩ | ⟨hnb, hnp⟩
  · rcases x with ⟨a, b⟩; dsimp only [compPureCallExc] at hex
    have hdiv := bytesEq_div_le hw64 <| (Nat.min_eq_zero_iff.mp hex).elim
      (fun h1 => (Nat.min_le_left _ _).trans (blob_le_of_exc_zero' L a.length m₁ s.1.1 s.1.2 m₁.pos hx.1.1 (by simpa [aEnc_bytes_length] using hx.1.2) h1))
      (fun h2 => (Nat.min_le_right _ _).trans (blob_le_of_exc_zero' L b.length m₂ s.2.1 s.2.2 m₂.pos hx.2.1 (by simpa [aEnc_bytes_length] using hx.2.2) h2))
    change 1600 * _ + 1600 * (min a.length b.length / w + 1) ≤ 1600 * (_ + (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1)); omega
  · rcases x with ⟨a, b⟩; dsimp only [compPureCallExc] at hex
    have hdiv := bytesEq_div_le hw64 <| (Nat.min_eq_zero_iff.mp hex).elim
      (fun h1 => (Nat.min_le_left _ _).trans (blob_le_of_exc_zero' L a.length m₁ s.1.1 s.1.2 m₁.pos hx.1.1 (by simpa [aEnc_pbytes_length] using hx.1.2) h1))
      (fun h2 => (Nat.min_le_right _ _).trans (blob_le_of_exc_zero' L b.length m₂ s.2.1 s.2.2 m₂.pos hx.2.1 (by simpa [aEnc_pbytes_length] using hx.2.2) h2))
    change 1600 * _ + 1600 * (min a.length b.length / w + 1) ≤ 1600 * (_ + (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1)); omega
  · rw [compPureCallExc_other L G Nb K H o s hnb hnp] at hex
    have hio := ioW_le_opCapL (O := atomicPureOps ℓ Pt) (sessLeaf_io_le ℓ L G) o x
      ⟨sessLeafLe_of_sat L G Nb K _ s x hx (Nat.eq_zero_of_add_eq_zero_right hex),
       sessLeafLe_of_sat L G Nb K _ _ _ (hH o s x hx).1 (Nat.eq_zero_of_add_eq_zero_left hex)⟩
    rw [compSz_other ℓ Pt w o x hnb hnp]; unfold compPureCw; rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _

private theorem foldrAll_of_all {α β : Type} (f : α → β → β) {Q : α → β → Prop} (hQ : ∀ x y, Q x y) :
    ∀ (xs : List α) (z : β), foldrAll f Q xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hQ x _, foldrAll_of_all f hQ xs z⟩

private theorem exprCalls_true {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ), ExprCalls (fun _ _ => True) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ a, ρ => ⟨exprCalls_true a ρ, trivial⟩
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ | _, _, .fst a, ρ | _, _, .snd a, ρ
  | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => exprCalls_true a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ | _, _, .and a b, ρ
  | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      ⟨exprCalls_true a ρ, exprCalls_true b ρ⟩
  | _, _, .letE a b, ρ => ⟨exprCalls_true a ρ, exprCalls_true b (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ => ⟨exprCalls_true c ρ, exprCalls_true a ρ, exprCalls_true b ρ⟩
  | _, _, .caseOpt e n s, ρ => ⟨exprCalls_true e ρ, by cases e.eval ρ with | none => exact exprCalls_true n ρ | some v => exact exprCalls_true s (.cons v ρ)⟩
  | _, _, .caseSum e l r, ρ => ⟨exprCalls_true e ρ, by cases e.eval ρ with | inl a => exact exprCalls_true l (.cons a ρ) | inr b => exact exprCalls_true r (.cons b ρ)⟩
  | _, _, .findB _ l q, ρ | _, _, .anyB _ l q, ρ | _, _, .mapB _ l q, ρ => ⟨exprCalls_true l ρ, fun x _ => exprCalls_true q (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, ρ => ⟨exprCalls_true l ρ, exprCalls_true z ρ, foldrAll_of_all _ (fun x acc => exprCalls_true f (.cons x (.cons acc ρ))) _ _⟩

@[expose] def compPureBigL {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) (L G Nb K : ℕ) (wq : I.Tag → ℕ) : SiteW (atomicPureOps ℓ Pt) I :=
  bigW (compPureCw ℓ Pt L G Nb K) (fun _ => 6) wq

private theorem dynX_le_of_sokd_gen {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {U_tag : I.Tag → Prop}
    (hWin : RAMWordWindow w) (sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode I)
    (hsc0 : ∀ s x, sc.XS s x = 0) (qc : QueryCode I) (A : AnsPred I) (hFin : ∀ g, U_tag g → ∀ x, { y | A g x y }.Finite)
    (L G Nb K : ℕ) (wq : I.Tag → ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    (PG : (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop)
    (hq : ∀ g (sh : Shp (I.dom g)) v, Sat (aEnc ℓ Pt) _ sh v → PG _ sh → qc.XQ g v + 6 ≤ wq g)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (cm : Comp (atomicPureOps ℓ Pt) I Γ t)
    (hU : QueriesIn U_tag cm) (ε : AEnv Γ) (U_out : Shp t)
    (hD : SOKD w (aEnc ℓ Pt) A (compPureGateHooks w L G Nb K H) PG ε cm U_out) :
    let E := compFullEMFInst ℓ Pt w hWin; let EC := concreteExtCodeC sc qc
    CompXB A E EC cm (exactX A E EC cm) ∧ ∀ ρ : Env Γ, EnvSat (aEnc ℓ Pt) ε ρ → exactX A E EC cm ρ ≤ compSum (compPureBigL I L G Nb K wq) cm := by
  intro E EC; refine ⟨compXB_exactX_on A E EC hFin cm hU, fun ρ hρ => ?_⟩
  have hH' := compPureGateHooks_sound w L G Nb K H hH
  refine (exactX_le_dynX_size_on A E EC hFin (compFullEMFInst_opTableOKSize ℓ Pt w hWin)
    (fun _ _ => 6) (fun g x => qc.XQ g x + 6) (fun e ρ' => RX w (aEnc ℓ Pt) (compPureGateHooks w L G Nb K H) PG e ρ')
    (fun _ _ _ => exprCalls_true _ _) (fun s' _ e ρ' _ => by change sc.XS s' (e.eval ρ') + 6 ≤ 6; rw [hsc0])
    (fun _ _ _ _ _ => le_rfl) cm hU ρ (hD ρ hρ).2).trans ?_
  exact dynX_le_compSum_opCharge A (SiteD.ofSize 1600 1600 (compSz ℓ Pt w) (fun _ _ => 6) (fun g x => qc.XQ g x + 6))
    (compPureCw ℓ Pt L G Nb K) (fun _ => 6) wq (fun e ρ' => RX w (aEnc ℓ Pt) (compPureGateHooks w L G Nb K H) PG e ρ')
    (fun e ρ' ⟨ε', hε', hok, _⟩ => aExpr_calls w (aEnc ℓ Pt) _ hH' _ (fun o s x hx hf => compPureOpWeight_le_of_gate hWin.1 L G Nb K H hH o s x hx hf) e ε' ρ' hε' hok)
    (fun _ _ _ _ _ => le_rfl) (fun g _ e ρ' ⟨ε', hε', hok, hpg⟩ => hq g _ _ (aExpr_sound w (aEnc ℓ Pt) _ hH' e ε' ρ' hε' hok).2 hpg)
    cm ρ (hD ρ hρ).2

private theorem atomicSampCodeR_XS {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {w : ℕ} (hw : 0 < w)
    (hI : I.smp = Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
      _root_.ReductionDsl.AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) := by rfl)
    (s : I.smp.Samp) (x : (I.smp.sDom s).denote) : (atomicSampCodeR w hw hI).XS s x = 0 :=
  unifSampCodeR_XS (atomicBaseRand ℓ Pt w hw) hI s x

theorem dynX_compKind_le_of_sokd {S : Setup} {ℓ qep w n : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (L G Nb K : ℕ) (wq : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag → ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt)) (PG : (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop)
    (hq : ∀ g (sh : Shp ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g)) v, Sat (aEnc ℓ Pt) _ sh v → PG _ sh →
      (compKindQueryCodecSpecInst S ℓ qep w n MP hWin hLaw hPtW).qc.XQ g v + 6 ≤ wq g)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w (hwPos hWin)) Γ t)
    (hU : QueriesIn e2eActiveTag cm) (ε : AEnv Γ) (U_out : Shp t)
    (hD : SOKD w (aEnc ℓ Pt) (compKindQueryCodecSpecInst S ℓ qep w n MP hWin hLaw hPtW).A (compPureGateHooks w L G Nb K H) PG ε cm U_out) :
    let qcs := compKindQueryCodecSpecInst S ℓ qep w n MP hWin hLaw hPtW
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP w (hwPos hWin)) qcs.qc
    CompXB qcs.A E EC cm (exactX qcs.A E EC cm) ∧
      ∀ ρ : Env Γ, EnvSat (aEnc ℓ Pt) ε ρ → exactX qcs.A E EC cm ρ ≤ compSum (compPureBigL (compKindIface S ℓ Pt MP w (hwPos hWin)) L G Nb K wq) cm :=
  dynX_le_of_sokd_gen hWin (compKindSampCode S ℓ Pt MP w (hwPos hWin))
    (fun s x => atomicSampCodeR_XS (I := compKindIface S ℓ Pt MP w (hwPos hWin)) (hwPos hWin) rfl s x) _ _
    (compKindAnsPred_active_finite (S := S) (cap := 9 * ℓ + 2 ^ 23) hLaw MP (hwPos hWin)) L G Nb K wq H hH PG hq cm hU ε U_out hD

theorem dynX_prefixLift_le_of_sokd {ℓ qep w n : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (L G Nb K : ℕ) (wq : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag → ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt)) (PG : (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop)
    (hq : ∀ g (sh : Shp ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g)) v, Sat (aEnc ℓ Pt) _ sh v → PG _ sh →
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc.XQ g v + 6 ≤ wq g)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t)
    (hU : QueriesIn e2eActiveTag cm) (ε : AEnv Γ) (U_out : Shp t)
    (hD : SOKD w (aEnc ℓ Pt) (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A (compPureGateHooks w L G Nb K H) PG ε cm U_out) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    CompXB qcs.A E EC cm (exactX qcs.A E EC cm) ∧
      ∀ ρ : Env Γ, EnvSat (aEnc ℓ Pt) ε ρ → exactX qcs.A E EC cm ρ ≤ compSum (compPureBigL (prefixLiftIface ℓ Pt MP w (hwPos hWin)) L G Nb K wq) cm :=
  dynX_le_of_sokd_gen hWin (prefixSampCode ℓ Pt MP w (hwPos hWin))
    (fun s x => atomicSampCodeR_XS (I := prefixLiftIface ℓ Pt MP w (hwPos hWin)) (hwPos hWin) rfl s x) _ _
    (prefixLiftAnsPred_active_finite (capM := 9 * ℓ + 2 ^ 23) (capS := sessionIOBound ℓ qep n) hLaw MP (hwPos hWin)) L G Nb K wq H hH PG hq cm hU ε U_out hD

end ActiveTagDynX

/-! ## §3. Wide `B_orig` + `memOK snap.touched`-Guarded Residuals & Master Assemblies -/

section WideResiduals

abbrev ramRunHaltsAt_with_memOK := @HaltedCompNativeChain.ramRunHaltsAt_with_memOK
abbrev ramPhaseHaltsStepAt_with_memOK := @HaltedCompNativeChain.ramPhaseHaltsStepAt_with_memOK

theorem redsHalted_prefixRed_unlifted_costs_le {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let cnt := bhKindCounts b qStart qDR
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
    (R_orig.init.cost + R_orig.chDone.cost + R_orig.resume.cost + R_orig.finish.cost) +
        cnt 0 * max R_orig.handlePre.cost R_orig.handlePost.cost + cnt 1 * 1689 ≤
      2 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  intro qDR qInst cnt R_orig; let b_on := onlineClampedBudget b
  have hOn : R_orig.totalCost (cnt 0) ≤ bhE2ECostBudget S b_on qStart qDR qInst qep ℓ := by
    have hFam := (redsHalted_familyBounded (Pt := Pt) S ℓ P C K qep decT encT b_on qStart qs).1.2 k hk
    have hEq : (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b_on qStart qDR qInst).prefixRed k = R_orig := by
      dsimp only [R_orig, redsHalted, b_on, onlineClampedBudget]; cases b; simp
    dsimp only [cnt]; rw [Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhKindCounts_zero]; rw [hEq] at hFam; exact hFam.1
  have hmul0 := Nat.mul_le_mul_left (cnt 0) ((Nat.le_add_right (max R_orig.handlePre.cost R_orig.handlePost.cost) (e2eTargetGameCodec S ℓ Pt).codecCost).trans (Nat.le_max_right (ReductionDsl.e2eSessionTargetIface ℓ Pt).uCost _))
  have hdsl : (R_orig.init.cost + R_orig.chDone.cost + R_orig.resume.cost + R_orig.finish.cost) +
      cnt 0 * max R_orig.handlePre.cost R_orig.handlePost.cost ≤ 2 * R_orig.totalCost (cnt 0) := by
    unfold TwoStageCostedReduction.totalCost; omega
  have hRo := Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.roStep_mul_le_roTableTerm (min b.q_on b.q_total) (min b.q_ro b.q_total) qStart qDR 1689 (by omega)
  dsimp only at hRo
  change (R_orig.init.cost + R_orig.chDone.cost + R_orig.resume.cost + R_orig.finish.cost) +
      cnt 0 * max R_orig.handlePre.cost R_orig.handlePost.cost + cnt 1 * 1689 ≤ 2 * CryptoVerification.E2E.bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
  rw [Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhE2ECostBudgetByKind_eq_online_add_roTable]
  change _ + min b.q_ro b.q_total * 1689 ≤ _; dsimp only [R_orig, cnt, qDR, qInst, b_on, onlineClampedBudget] at hOn hmul0 hdsl hRo ⊢; omega

private theorem wide_kindBudget_arith {M B_orig cXF CB fixL hL rL hO rO c0 c1 f0 f1 XF Xa Xb rio Tfix : ℕ}
    (hB : 35 * (M * 122) + M * B_orig + cXF ≤ 65536)
    (hCostL : fixL + c0 * hL + c1 * (122 * rL) ≤ M * 122 * CB)
    (hCostO : c0 * hO + c1 * rO ≤ M * CB)
    (hfix : Tfix ≤ 35 * fixL + cXF * CB + XF)
    (hf0 : f0 ≤ 35 * hL + B_orig * hO + Xa) (hf1 : f1 ≤ 35 * (122 * rL) + B_orig * rO + Xb) :
    Tfix + c0 * (f0 + rio) + c1 * (f1 + rio) ≤ 65536 * CB + (XF + c0 * (Xa + rio) + c1 * (Xb + rio)) := by
  have hL35 : 35 * fixL + c0 * (35 * hL) + c1 * (35 * (122 * rL)) ≤ 35 * (M * 122 * CB) := by
    rw [show 35 * fixL + c0 * (35 * hL) + c1 * (35 * (122 * rL)) = 35 * (fixL + c0 * hL + c1 * (122 * rL)) by ring]
    exact Nat.mul_le_mul_left 35 hCostL
  have hO_B : c0 * (B_orig * hO) + c1 * (B_orig * rO) ≤ M * B_orig * CB := by
    calc c0 * (B_orig * hO) + c1 * (B_orig * rO) = B_orig * (c0 * hO + c1 * rO) := by ring
      _ ≤ B_orig * (M * CB) := Nat.mul_le_mul_left B_orig hCostO
      _ = M * B_orig * CB := by ring
  have hsum : 35 * fixL + c0 * (35 * hL + B_orig * hO) + c1 * (35 * (122 * rL) + B_orig * rO) + cXF * CB ≤ 65536 * CB := by
    calc _ = (35 * fixL + c0 * (35 * hL) + c1 * (35 * (122 * rL))) + (c0 * (B_orig * hO) + c1 * (B_orig * rO)) + cXF * CB := by ring
      _ ≤ 35 * (M * 122 * CB) + M * B_orig * CB + cXF * CB := Nat.add_le_add_right (Nat.add_le_add hL35 hO_B) _
      _ = (35 * (M * 122) + M * B_orig + cXF) * CB := by ring
      _ ≤ 65536 * CB := Nat.mul_le_mul_right CB hB
  have h0 : c0 * (f0 + rio) ≤ c0 * (35 * hL + B_orig * hO) + c0 * (Xa + rio) :=
    (Nat.mul_le_mul_left c0 (Nat.add_le_add_right hf0 rio)).trans_eq (by ring)
  have h1 : c1 * (f1 + rio) ≤ c1 * (35 * (122 * rL) + B_orig * rO) + c1 * (Xb + rio) :=
    (Nat.mul_le_mul_left c1 (Nat.add_le_add_right hf1 rio)).trans_eq (by ring)
  omega

theorem ramKindBudget_wide_sessionIO {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (B_orig cXF qep w n : ℕ)
    (hw64 : 64 ≤ w) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (rc : RedCode) (f0 f1 : ℕ) {XF Xa Xb kF kF0 kA kB : ℕ}
    (hB : 35 * 122 + B_orig + cXF ≤ 65536)
    (hXF : let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
      phaseOverhead rc.init + phaseOverhead rc.fin ≤ cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF)
    (hf0 : let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
      let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
      let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
      f0 ≤ 35 * Rk.handle.cost + B_orig * R_orig.handle.cost + Xa)
    (hf1 : let b_on := onlineClampedBudget b; f1 ≤ 35 * (122 * (2 * bits b_on.q_total + 1610)) + B_orig * (2 * bits b_on.q_total + 1610) + Xb)
    (hXF_sc : let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0)
    (hXa_sc : Xa ≤ kA * (sessionIOBound ℓ qep n + 1)) (hXb_sc : Xb ≤ kB * (sessionIOBound ℓ qep n + 1))
    (hk : kF + kA + kB + 36 ≤ 1024) (hk0 : kF0 ≤ 1024) :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let cnt := bhKindCounts b qStart qDR
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]; let R_kind := zeroStepAtZero qTot R_base
    let Tm_kind := modelRAMTimeByKind S ℓ qep b qStart qs nIO
    RAMKindBudget R_base w nIO 2 cnt Tm_kind ∧ RAMKindBudget R_kind w nIO 2 cnt Tm_kind := by
  intro nIO qDR qInst qTot cnt Rk R_base R_kind Tm_kind
  let CB := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ; let cRo := 2 * bits (onlineClampedBudget b).q_total + 1610
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
  have hCostL := haltedPureKindRedCd_perKind_cost_le S ℓ Pt (mpArgsOfBundle MP) qep w (hwPos hWin) b qStart qs (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl (by simp only [e2eTargetGameCodecSat, e2eTargetGameCodec]; decide)
  dsimp only at hCostL; rw [← haltedPureKindRedSat_eq_cd S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst] at hCostL
  have hCostO := (redsHalted_kindRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qs).2; dsimp only at hCostO
  have hfix : (compileRedB 35 w E EC Rk rc).tInit + (compileRedB 35 w E EC Rk rc).tFin ≤ 35 * (Rk.init.cost + Rk.finish.cost) + cXF * CB + XF := by
    simp only [compileRedB_tInit, compileRedB_tFin]; unfold phaseOverhead at hXF; dsimp only [CB, qDR, qInst] at hXF ⊢; omega
  have hio := hio_of_scaled w nIO qTot cnt hw64 (five12_le_sessionIOBound ℓ qep n) (by dsimp only [cnt, bhKindCounts, qTot, qDR]; omega) (by dsimp only [cnt, bhKindCounts, qTot, qDR]; omega) hXF_sc hXa_sc hXb_sc hk hk0
  have hBase : RAMKindBudget R_base w nIO 2 cnt Tm_kind := by
    refine ramKindBudget_two (compileRedB 35 w E EC Rk rc) f0 f1 w nIO cnt _ ?_
    have hMain := (wide_kindBudget_arith (M := 1) (rio := ramKindIO w nIO) (by omega) (by simpa [Nat.one_mul] using hCostL) (by dsimp only [R_orig, cnt, cRo, CB, qDR, qInst] at hCostO ⊢; omega) hfix hf0 hf1).trans (Nat.add_le_add_left hio _)
    dsimp only [Tm_kind, modelRAMTimeByKind, ramTime, ramTimeK, ramQueryIOK, ramTime0, Rk, R_orig, CB, cnt, qTot, qDR, qInst, nIO] at hMain ⊢; omega
  exact ⟨hBase, (zeroStepAtZero_kindBudget qTot R_base w nIO 2 cnt Tm_kind).2 hBase⟩

theorem ramKindBudget2_wide_sessionIO {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (B_orig cXF qep w n : ℕ)
    (hw64 : 64 ≤ w) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (E : ExtCode (atomicPureOps ℓ Pt)) (EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ : ℕ) {XF Xa Xb kF kF0 kA kB : ℕ}
    (hB : 35 * 244 + 2 * B_orig + cXF ≤ 65536)
    (hXF : let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
      phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤ cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF)
    (ha : let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
      let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
      let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k
      max a₁ a₂ ≤ 35 * max Rp.handlePre.cost Rp.handlePost.cost + B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + Xa)
    (hb : max b₁ b₂ ≤ 35 * (122 * 1689) + B_orig * 1689 + Xb)
    (hXF_sc : let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qTot := b.q_total + qStart + qDR
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0)
    (hXa_sc : Xa ≤ kA * (sessionIOBound ℓ qep n + 1)) (hXb_sc : Xb ≤ kB * (sessionIOBound ℓ qep n + 1))
    (hk_sum : kF + kA + kB + 36 ≤ 1024) (hk0 : kF0 ≤ 1024) :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let cnt := bhKindCounts b qStart qDR
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    RAMKindBudget2 R w nIO 2 cnt (modelRAMTimeByKind S ℓ qep b qStart qs nIO) := by
  intro nIO qDR qInst cnt Rp R
  let CB := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ; let qTot := b.q_total + qStart + qDR
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k
  have hCostL := haltedPurePrefixRed2Cd_perKind_cost_le S ℓ Pt MP qep w (hwPos hWin) b qStart qs hk (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl (by simp only [e2eTargetGameCodecSat, e2eTargetGameCodec]; decide)
  dsimp only at hCostL; rw [← haltedPurePrefixRed2Sat_eq_cd S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k] at hCostL
  have hCostO := redsHalted_prefixRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qs hk; dsimp only at hCostO
  have hfix : (compileRed2B 35 w E EC Rp rc).tInit + (compileRed2B 35 w E EC Rp rc).tCD + (compileRed2B 35 w E EC Rp rc).tRes + (compileRed2B 35 w E EC Rp rc).tFin ≤
      35 * (Rp.init.cost + Rp.chDone.cost + Rp.resume.cost + Rp.finish.cost) + cXF * CB + XF := by
    simp only [compileRed2B_tInit, compileRed2B_tCD, compileRed2B_tRes, compileRed2B_tFin]; unfold phaseOverhead at hXF; dsimp only [CB, qDR, qInst] at hXF ⊢; omega
  have hio := hio_of_scaled w nIO qTot cnt hw64 (five12_le_sessionIOBound ℓ qep n) (by dsimp only [cnt, bhKindCounts, qTot, qDR]; omega) (by dsimp only [cnt, bhKindCounts, qTot, qDR]; omega) hXF_sc hXa_sc hXb_sc hk_sum hk0
  refine ramKindBudget2_two (compileRed2B 35 w E EC Rp rc) a₁ b₁ a₂ b₂ w nIO cnt _ ?_
  have hMain := (wide_kindBudget_arith (M := 2) (rio := ramKindIO w nIO) (by omega) (by simpa [show 2 * 122 = 244 by decide] using hCostL) (by dsimp only [R_orig, cnt, CB, qDR, qInst] at hCostO ⊢; omega) hfix ha hb).trans (Nat.add_le_add_left hio _)
  unfold modelRAMTimeByKind ramTime ramTimeK ramQueryIOK ramTime0
  exact hMain.trans_eq (Nat.add_assoc _ _ _).symm

structure HaltedKindRedCodeResidualWide {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n)) where
  rc : RedCode
  cP : ℕ
  cP_le : cP ≤ 2 ^ 20
  rc_caps : PCCaps (2 ^ 193) cP rc.init ∧ PCCaps (2 ^ 193) cP rc.step ∧ PCCaps (2 ^ 193) cP rc.fin
  rc_dst : rc.init.dst ≤ 2 ^ 192 ∧ rc.step.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192
  f0 : ℕ
  f1 : ℕ
  B_orig : ℕ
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
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    (35 * 122 + cX_unif ≤ 65536 ∧ cW_unif ≤ 1024 ∧ c0_unif ≤ 1024) ∧
      phaseOverhead rc.init + qTot * phaseOverhead rc.step + phaseOverhead rc.fin ≤ cX_unif * c + cW_unif * ((qTot + 1) * (nIO + 1)) + c0_unif
  kind_params :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let b_on := onlineClampedBudget b
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
    35 * 122 + B_orig + cXF ≤ 65536 ∧
      phaseOverhead rc.init + phaseOverhead rc.fin ≤ cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF ∧
      f0 ≤ 35 * Rk.handle.cost + B_orig * R_orig.handle.cost + Xa ∧
      f1 ≤ 35 * (122 * (2 * bits b_on.q_total + 1610)) + B_orig * (2 * bits b_on.q_total + 1610) + Xb ∧
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0 ∧ Xa ≤ kA * (nIO + 1) ∧ Xb ≤ kB * (nIO + 1) ∧ kF + kA + kB + 36 ≤ 1024 ∧ kF0 ≤ 1024
  cInit : ℕ
  wInit : ℕ
  cFin : ℕ
  wFin : ℕ
  cStepK : Fin 2 → ℕ
  wStepK : Fin 2 → ℕ
  cw_caps_le :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let b_on := onlineClampedBudget b
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
    cInit ≤ R_orig.init.cost ∧ cFin ≤ R_orig.finish.cost ∧ cStepK 0 ≤ R_orig.handle.cost ∧
    cStepK 1 ≤ min R_orig.handle.cost (2 * bits b_on.q_total + 1610) ∧
    wInit ≤ 21800 * R_orig.init.cost ∧ wFin ≤ 21800 * R_orig.finish.cost ∧
    wStepK 0 ≤ 21800 * R_orig.handle.cost + 16 * (nIO + 1) ∧
    wStepK 1 ≤ 21800 * min R_orig.handle.cost (2 * bits b_on.q_total + 1610) + 16 * (nIO + 1)
  InvN : ℕ → RAMSnapshot numRegs → (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop
  Reach : ℕ → (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop
  fS : (BhG S ℓ).Domain → ℕ
  XS : Env [(haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ
  xb_step :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)) (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc) Rk.handle XS
  reach_ok :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∀ v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)), Reach qTot v.2) ∧
    (∀ m s, m < qTot → Reach (m + 1) s → ∀ t, Q_in t → ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach m v.2)
  phases_sim :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst; let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps); let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let ws := kindWire S ℓ Pt; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∃ XI, CompXB qcs.A E EC Rk.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
    (∃ XF0, CompXB qcs.A E EC Rk.finish XF0 ∧ ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s → XF0 (.cons s (.cons bOut .nil)) ≤ rc.fin.xMax) ∧
    (compReq E EC Rk.init ≤ rc.init.room ∧ compReq E EC Rk.handle ≤ rc.step.room ∧ compReq E EC Rk.finish ≤ rc.fin.room) ∧
    (compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.init (.cons () .nil) ∧
      (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.finish (.cons s (.cons bOut .nil)))) ∧
    (∀ t, Q_in t → fS t ≤ stepFuel w (phaseFuel 35 rc.step Rk.handle) [f0, f1] ws.game t) ∧
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init (compilePhase w E EC rc.init Rk.init) (compLen E EC Rk.init)
      (35 * Rk.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode ()) (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) ∧
    (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
      rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) + XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ fS t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.step (compilePhase w E EC rc.step Rk.handle) (compLen E EC Rk.handle)
          (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) + XS (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) id (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w (hwPos hWin) Rk t (InvN m))) ∧
    (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.fin (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish)
        (35 * Rk.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut) Rk.finish (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o))
  phases_halt :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S; let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps); let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]; let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let qBufOK : ℕ → List Bool → Prop := fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq
    (RAMPhaseHaltsStepAt W_chal w R_base.initP R_base.tInit R_base.tInit S_R ansChal memOK (fun _ snap₀ => ∃ s₀, InvN qTot snap₀ s₀ ∧ Reach qTot s₀) (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.initP R_base.tInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.initP R_base.tInit cInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.initP R_base.tInit wInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ())) ∧
    (∀ m snap s (gq : (BhGA S ℓ).Domain), m < qTot → InvN (m + 1) snap s → Reach (m + 1) s → (BitCodec.encode gq).length ≤ nIO → memOK snap.touched →
      let tH := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq; let ki := bhQueryKind gq
      RAMPhaseHaltsStepAt W_chal w R_base.handleP tH tH S_R ansChal memOK
        (fun outBits snap' => outBits ≠ [] → (∃ ans : (BhGA S ℓ).Range gq, BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) = BitCodec.encode gq ++ outBits) ∧
          outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧ BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧ ∃ s', InvN m snap' s' ∧ Reach m s') snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.handleP tH ansChal snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.handleP tH (cStepK ki) ansChal snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.handleP tH (wStepK ki) ansChal snap (BitCodec.encode gq)) ∧
    (∀ m snap s (b_out : Bool), m ≤ qTot → InvN m snap s → Reach m s → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R_base.finishP R_base.tFin R_base.tFin S_R ansChal memOK (fun _ _ => True) snap (BitCodec.encode b_out) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.finishP R_base.tFin ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.finishP R_base.tFin cFin ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.finishP R_base.tFin wFin ansChal snap (BitCodec.encode b_out))

@[expose] def haltedKindWideBaseTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps qcs) : OracleRAMTransducer :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  withKindFuels (compileRedB 35 w E EC Rk res.rc) [res.f0, res.f1]

@[expose] def haltedKindWideTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps qcs) : OracleRAMTransducer :=
  zeroStepAtZero (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res)

private theorem wordCap_le_193 {w : ℕ} (hw192 : w ≤ 192) : wordCap w ≤ 2 ^ 193 := by
  unfold wordCap
  have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw192
  have h2 : (2 : ℕ) ^ 192 ≤ 2 ^ 193 := by norm_num
  omega

set_option maxRecDepth 1024 in
theorem haltedKindWideTransducer_bundle {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (_hLaw : LawfulBitCodec Pt)
    (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) (_hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (_hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) + modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs) :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ k ∈ Finset.range qStart, qs k; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let cnt := bhKindCounts b qStart qDR; let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩; let b_ki := keyIndReductionBudget S qStart b
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs res
    ∃ (S_R T_R_exec c_R_exec W_R_exec : ℕ),
      R_kind.r ≤ 256 ∧ S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
      c_R_exec ≤ c_min ∧ 2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
      KindChainWithin (Pt := Pt) S ℓ w nIO qTot (cnt 0) (cnt 1) S_R T_R_exec c_R_exec W_R_exec R_kind ∧
      KindObsChain S ℓ MP w nIO qTot (cnt 0) (cnt 1) R_kind ∧
      ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
        BhTargetAdvPerInstanceBounded S B_A b qStart qs → AllGameQueriesFit nIO B_A → AllBhKiQueriesFit S ℓ n B_A →
        ∃ oa_resamp : OracleComp (unifSpec + keyIndSpec S) Bool,
          QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki ∧ AllGameQueriesFit n oa_resamp ∧
          eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (R_kind.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot)) ∧
          deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) (Re.kindRed.eval (fun _ => B_A) ()) oa_resamp := by
  intro nIO qDR qInst qTot cnt c_min MP b_ki Re R_kind
  have hPt := (ptWidth_eq_and_le hPtWidth).2.2; let hw0 := hwPos hWin
  let twoOps := compTwoOpsInst ℓ Pt w hWin; let MP_args := mpArgsOfBundle MP
  let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  let extraTbl := extraTblOfTwoOps twoOps; let E := compFullEMF ℓ Pt w extraTbl
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (compKindSampCode S ℓ Pt MP_args w hw0) qcs.qc
  let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
  have hrLe : R_kind.r ≤ 256 := by rw [show R_kind.r = numRegs by unfold R_kind haltedKindWideTransducer; rw [zeroStepAtZero_r]; rfl]; decide
  obtain ⟨⟨hBK_u, hcW_u, hc0_u⟩, hover_u⟩ := res.over_unif
  have hTimeCd := haltedPureKindRedCd_time_le_modelRAMTime_sessionIO S ℓ Pt MP_args 35 qep w n hw0 b qStart qs (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl (by simp only [e2eTargetGameCodecSat, e2eTargetGameCodec]; decide) E EC res.rc [res.f0, res.f1] hover_u hBK_u hcW_u hc0_u
  dsimp only at hTimeCd; rw [← haltedPureKindRedSat_eq_cd S ℓ MP_args qep w hWin b qStart qDR qInst] at hTimeCd
  obtain ⟨hB_k, hXF_k, hf0_k, hf1_k, hXF_sc, hXa_sc, hXb_sc, hk_sum, hk0⟩ := res.kind_params
  obtain ⟨hKB_base, _⟩ := ramKindBudget_wide_sessionIO S ℓ MP res.B_orig res.cXF qep w n hWin.1 hWin b qStart qs E EC res.rc res.f0 res.f1 hB_k hXF_k hf0_k hf1_k hXF_sc hXa_sc hXb_sc hk_sum hk0
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  let InvH : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop := fun m snap s => res.InvN m snap s ∧ memOK snap.touched
  obtain ⟨hHInit0, hHStep0, hHFin0⟩ := res.phases_halt
  obtain ⟨hChainUnif, hChainKind, hObs, hKernelsAll⟩ :=
    kindChain_obs_kernel_of_red1_gen S ℓ MP w nIO qTot (cnt 0) (cnt 1) hw0 hWin.1 hWin.2 Rk
      (haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hW)
      (haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst)
      extraTbl (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A qcs.qc_ok (qcs.honest_to_A_sessionIO hWin hPt hP hSpqr)
      res.rc res.f0 res.f1 S_R res.cInit res.wInit res.cFin res.wFin res.cStepK res.wStepK res.InvN InvH res.Reach res.fS res.XS res.xb_step res.reach_ok res.phases_sim
      ⟨⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ ⟨hm, s₀, hI₀, hR₀⟩ => ⟨s₀, ⟨hI₀, hm⟩, hR₀⟩) (ramPhaseHaltsStepAt_with_memOK hHInit0.1), hHInit0.2⟩,
        fun m snap s gq hm hIH hR hlen => let hS := hHStep0 m snap s gq hm hIH.1 hR hlen hIH.2
          ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ ⟨hm', hp⟩ hne => let ⟨hA, hT, hWF, s', hI', hR'⟩ := hp hne; ⟨hA, hT, hWF, s', ⟨hI', hm'⟩, hR'⟩) (ramPhaseHaltsStepAt_with_memOK hS.1), hS.2⟩,
        fun m snap s b_out hm hIH hR => hHFin0 m snap s b_out hm hIH.1 hR hIH.2⟩
  have hBaseKB : R_base.tInit + cnt 0 * (res.f0 + ramKindIO w nIO) + cnt 1 * (res.f1 + ramKindIO w nIO) + R_base.tFin ≤ modelRAMTimeByKind S ℓ qep b qStart qs nIO := by
    have hsum := hKB_base.2; rw [Fin.sum_univ_two] at hsum
    change R_base.tInit + (cnt 0 * (res.f0 + ramKindIO w nIO) + cnt 1 * (res.f1 + ramKindIO w nIO)) + R_base.tFin ≤ modelRAMTimeByKind S ℓ qep b qStart qs nIO at hsum; omega
  obtain ⟨T_R_exec, c_R_exec, W_R_exec, hcExec, hBudExec, hChain⟩ :=
    kindChain_exec_witness_of_dual S ℓ MP qep w n b qStart qs R_base res.f0 res.f1 S_R res.cInit res.wInit res.cFin res.wFin res.cStepK res.wStepK hTimeCd.2 hBaseKB res.cw_caps_le hChainUnif hChainKind
  refine ⟨S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, le_rfl, hcExec, hBudExec, hChain, hObs, fun B_A hBh hFit hFitKi => ?_⟩
  obtain ⟨hQB, hFitRs, hDeq⟩ := haltedKindResamp_spec (Pt := Pt) S ℓ hS P C K qep decT encT b qStart qs w n hw0 hnMin B_A hBh hFitKi
  have himpl := wireBij_impl_to_ans (compKindBij S ℓ Pt MP_args w hw0) (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ MP_args.sim (keyIndSpec S)) qcs.A
    fun g z a ha => by dsimp only [MP_args, mpArgsOfBundle] at ha; rw [← simMPrimAdv_eq_sim MP (keyIndSpec S)] at ha; exact CompKindQueryCodecSpec.honest_to_A_sessionIO (MP := MP) hWin hPt hP hSpqr qcs g z a ha
  exact ⟨(reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw0) Re.kindRed).eval (fun _ => B_A) (), hQB, hFitRs,
    haltedKindKernel_eqOnAnsAt S ℓ MP qep w hWin b qStart qs (nInst_succ_le_two_pow_of_ramWidthOK hWin hW) R_base qcs.A himpl B_A
      ((hKernelsAll B_A hFit).2.2 (isRight_bound_of_bhTargetAdvPerInstanceBounded hBh)).1, hDeq⟩

set_option maxRecDepth 1024 in
theorem compiledHaltedKindForNative_of_wideRedCodeQ {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (qcsF : ∀ (qep w n : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w),
      LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      CompKindQueryCodecSpec S ℓ MP_args w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hRes :
      ∀ (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k), SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P → SpqrOutBounded P → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ), (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w), modelWireMin ≤ n →
        RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) + modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n) →
        HaltedKindRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (qcsF qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin hLaw hPtW)) :
    CompiledHaltedKindForNative (Pt := Pt) S ℓ := by
  intro hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs w n hWin hnMin nIO hW qDR qInst qTot cnt c_min MP b_ki Re
  let hw0 := hwPos hWin; let twoOps := compTwoOpsInst ℓ Pt w hWin; let MP_args := mpArgsOfBundle MP
  let qcs := qcsF qep w n MP_args hWin hLaw hPtWidth
  let res := hRes hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  let extraTbl := extraTblOfTwoOps twoOps; let E := compFullEMF ℓ Pt w extraTbl; let sc := compKindSampCode S ℓ Pt MP_args w hw0
  let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
  obtain ⟨hER, hEL8, hEW⟩ := compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 (nine_ell_le_of_ramWidthOK hWin.2 hW) extraTbl (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)
  have hSzNodes := haltedPureKindRedCd_size_and_nodes_le S ℓ Pt MP_args qep w nIO hWin b qStart qs (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW
  dsimp only at hSzNodes; rw [← haltedPureKindRedSat_eq_cd S ℓ MP_args qep w hWin b qStart qDR qInst] at hSzNodes
  have hDesc50 : R_kind.descBits ≤ 2 ^ 50 :=
    (pccaps1_descBits_le_two_pow_50 (B := 35) (qTot := qTot) E sc qcs.qc Rk res.rc [res.f0, res.f1] hWin.2 hEW (hEL8.mono (by decide)) hER
      (atomicSampCodeR_W hw0 (by norm_num) (wordCap_le_193 hWin.2) (by norm_num) rfl) (atomicSampCodeR_L (by have := hWin.1; omega) (by decide) rfl) (atomicSampCodeR_R hw0 (by decide) rfl)
      (qcs.qc_w (2 ^ 193) (by norm_num) (hWin.2.trans (by norm_num)) (fits_and_succ_le_193_of_ramWidthOK hWin hW).2 (by have := nine_ell_le_of_ramWidthOK hWin.2 hW; omega))
      (queryLOn_of_queryL (by decide) qcs.qc_l) qcs.qc_r (haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst)
      res.rc_caps.1 res.rc_caps.2.1 res.rc_caps.2.2 res.rc_dst.1 res.rc_dst.2.1 res.rc_dst.2.2
      (by decide) (le_refl 16384) res.cP_le (le_refl 190000) hSzNodes.2 (by decide : 50000000 ≤ 108000000) hSzNodes.1 (by decide : 50000000 ≤ 108000000)).1
  obtain ⟨S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hSR, hcExec, hBudExec, hChain, hObs, hB⟩ :=
    haltedKindWideTransducer_bundle S ℓ hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW qcs res
  exact ⟨R_kind, S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, hDesc50, hSR, hcExec, hBudExec, hChain, hObs, hB⟩

set_option maxRecDepth 1024 in
theorem compiledHaltedKindForNative_of_wideRedCode {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hRes :
      ∀ (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k), SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P → SpqrOutBounded P → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ), (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w), modelWireMin ≤ n →
        RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) + modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n) →
        HaltedKindRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (compKindQueryCodecSpecInst S ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin hLaw hPtW)) :
    CompiledHaltedKindForNative (Pt := Pt) S ℓ :=
  compiledHaltedKindForNative_of_wideRedCodeQ S ℓ (fun qep w n MP_args hWin hLaw hPtW => compKindQueryCodecSpecInst S ℓ qep w n MP_args hWin hLaw hPtW) hRes

local instance instBhGRangeBitCodecWide {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) : BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec t

structure HaltedPrefixRedCodeResidualWide {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n)) where
  rc : RedCode2
  cP : ℕ
  cP_le : cP ≤ 2 ^ 20
  rc_caps : PCCaps (2 ^ 193) cP rc.init ∧ PCCaps (2 ^ 193) cP rc.pre ∧ PCCaps (2 ^ 193) cP rc.cd ∧ PCCaps (2 ^ 193) cP rc.res ∧ PCCaps (2 ^ 193) cP rc.post ∧ PCCaps (2 ^ 193) cP rc.fin
  rc_dst : rc.init.dst ≤ 2 ^ 192 ∧ rc.pre.dst ≤ 2 ^ 192 ∧ rc.cd.dst ≤ 2 ^ 192 ∧ rc.res.dst ≤ 2 ^ 192 ∧ rc.post.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192
  a₁ : ℕ
  b₁ : ℕ
  a₂ : ℕ
  b₂ : ℕ
  B_orig : ℕ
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
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    (2 * 35 * 122 + cX_unif ≤ 65536 ∧ cW_unif ≤ 1024 ∧ c0_unif ≤ 1024) ∧
      phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin + qTot * max (phaseOverhead rc.pre) (phaseOverhead rc.post) ≤
        cX_unif * c + cW_unif * ((qTot + 1) * (nIO + 1)) + c0_unif
  kind_params :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k
    35 * 244 + 2 * B_orig + cXF ≤ 65536 ∧
      phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤ cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF ∧
      max a₁ a₂ ≤ 35 * max Rp.handlePre.cost Rp.handlePost.cost + B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + Xa ∧
      max b₁ b₂ ≤ 35 * (122 * 1689) + B_orig * 1689 + Xb ∧
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0 ∧ Xa ≤ kA * (nIO + 1) ∧ Xb ≤ kB * (nIO + 1) ∧ kF + kA + kB + 36 ≤ 1024 ∧ kF0 ≤ 1024
  qInit : ℕ
  qCD : ℕ
  qRes : ℕ
  qFin : ℕ
  qPreK : Fin 2 → ℕ
  qPostK : Fin 2 → ℕ
  q_caps_le :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    qInit ≤ Rp.init.cost ∧ qCD ≤ Rp.chDone.cost ∧ qRes ≤ Rp.resume.cost ∧ qFin ≤ Rp.finish.cost ∧
    qPreK 0 ≤ Rp.handlePre.cost ∧ qPostK 0 ≤ Rp.handlePost.cost ∧
    qPreK 1 ≤ min Rp.handlePre.cost (122 * 1689) ∧ qPostK 1 ≤ min Rp.handlePost.cost (122 * 1689)
  PausedT : (BhG S ℓ).Domain → Prop
  Inv1 : ℕ → RAMSnapshot numRegs → (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  Inv2 : ℕ → RAMSnapshot numRegs → (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).π.denote →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  Reach1 : ℕ → (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  Reach2 : ℕ → (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  ReachP : (BhG S ℓ).Domain → (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).π.denote →
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ.denote → Prop
  fP : (BhG S ℓ).Domain → ℕ
  fO : (BhG S ℓ).Domain → ℕ
  XS₁ : Env [(haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ
  XS₂ : Env [(haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ
  xb_pre :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)) (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc) Rp.handlePre XS₁
  xb_post :
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)) (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc) Rp.handlePost XS₂
  reach_ok :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let J := prefixLiftIface ℓ Pt MP w (hwPos hWin)
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k; let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∀ v ∈ gsupp J qcs.A (wireEval Rp.init (.cons () .nil)), Reach1 qTot v.2) ∧
    (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, Q_in t → ∀ v ∈ gsupp J qcs.A (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))), Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
    (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
    (∀ t pv s, PausedT t → Q_in t → ReachP t pv s → ∀ y : Bool, ∀ v ∈ gsupp J qcs.A (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
    (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, Q_in t → ∀ v ∈ gsupp J qcs.A (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2)
  post_honest_resp :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w (hwPos hWin))
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k; let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop := fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    ∀ m t s, Q_in t → m < qTot → Reach2 (m + 1) s → ∀ v ∈ support (simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl) (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)))), respOK t (Cd.rdec t v.1)
  phases_sim :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let J := prefixLiftIface ℓ Pt MP w (hwPos hWin)
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k; let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps); let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let ws := prefixWire S ℓ Pt; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop := fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    (∃ XI, CompXB qcs.A E EC Rp.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
    (∃ XC, CompXB qcs.A E EC Rp.chDone XC ∧ ∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s → XC (.cons s (.cons bOut .nil)) ≤ rc.cd.xMax) ∧
    (∃ XR, CompXB qcs.A E EC Rp.resume XR ∧ ∀ t snap pv s (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s → XR (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax) ∧
    (∃ XF0, CompXB qcs.A E EC Rp.finish XF0 ∧ ∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s → XF0 (.cons s (.cons bOut (.cons y .nil))) ≤ rc.fin.xMax) ∧
    (compReq E EC Rp.init ≤ rc.init.room ∧ compReq E EC Rp.handlePre ≤ rc.pre.room ∧ compReq E EC Rp.chDone ≤ rc.cd.room ∧
      compReq E EC Rp.resume ≤ rc.res.room ∧ compReq E EC Rp.handlePost ≤ rc.post.room ∧ compReq E EC Rp.finish ≤ rc.fin.room) ∧
    (compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.init (.cons () .nil) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.chDone (.cons s (.cons bOut .nil))) ∧
      (∀ t snap pv s (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.resume (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s → compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.finish (.cons s (.cons bOut (.cons y .nil))))) ∧
    (∀ t, Q_in t → fP t ≤ stepFuel w (phaseFuel 35 rc.pre Rp.handlePre) [a₁, b₁] ws.game t) ∧
    (∀ t, Q_in t → fO t ≤ stepFuel w (phaseFuel 35 rc.post Rp.handlePost) [a₂, b₂] ws.game t) ∧
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init (compilePhase w E EC rc.init Rp.init) (compLen E EC Rp.init)
      (35 * Rp.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (.prod .unit Rp.σ) (.cons () .nil : Env [.unit]) id (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) ∧
    (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      rc.pre.tPre + (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) + XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.pre (compilePhase w E EC rc.pre Rp.handlePre) (compLen E EC Rp.handlePre)
          (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) + XS₁ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id (PreRelCanon Rp t ws.game ws.cCh PausedT respOK (Inv1 m) (InvP t))) ∧
    (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.cd (compilePhase w E EC rc.cd Rp.chDone) (compLen E EC Rp.chDone)
        (35 * Rp.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp.chDone (.cons s (.cons bOut .nil)) id (fun p c => ws.cCh.decodeOut p.1 = c ∧ Inv2 qTot p.2 s)) ∧
    (∀ snap pv s t (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.res (compilePhase w E EC rc.res Rp.resume) (compLen E EC Rp.resume)
        (35 * Rp.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) Rp.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧ respOK t q.1 ∧ Inv2 qTot p.2 q.2)) ∧
    (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      rc.post.tPre + (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) + XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.post (compilePhase w E EC rc.post Rp.handlePost) (compLen E EC Rp.handlePost)
          (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) + XS₂ (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2))
          (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2)) ∧
    (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.fin (compilePhase w E EC rc.fin Rp.finish) (compLen E EC Rp.finish)
        (35 * Rp.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y) Rp.finish (.cons s (.cons bOut (.cons y .nil))) id (fun p o => ws.cOut.decodeOut p.1 = o))
  phases_halt :
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs; let qTot := b.q_total + qStart + qDR
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let W_chal := MPrimG ℓ Pt + SessG ℓ; let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps); let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]; let ws := prefixWire S ℓ Pt
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let qBufOK₁ : ℕ → List Bool → Prop := fun _ bs => bs.head? = some false
    let qBufOK₂ : ℕ → List Bool → Prop := fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq
    (∀ x₁ : Unit, (ws.cIn₁.encode x₁).length ≤ nIO →
      RAMPhaseHaltsStepAt W_chal w R.initP R.tInit qInit S_R ansChal memOK (fun outBits snap₀ => (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧ ∃ s₀, Inv1 qTot snap₀ s₀ ∧ Reach1 qTot s₀) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.initP R.tInit ansChal (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)) ∧
    (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s → ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t) (qPreK ki) S_R ansChal memOK
        (fun outBits snap' => match outBits with | true :: chBits => PausedT t ∧ (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧ ∃ pv s', InvP t snap' pv s' ∧ ReachP t pv s' | false :: respBits => respBits = BitCodec.encode (ws.game.decR t respBits) ∧ ∃ s', Inv1 m snap' s' ∧ Reach1 m s' | [] => True) snap (ws.game.encQ t) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t) ansChal snap (ws.game.encQ t)) ∧
    (∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s → (ws.cAOut.encode bOut).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.chDoneP R.tCD qCD S_R ansChal memOK (fun chBits snap' => (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧ ∃ s₂, Inv2 qTot snap' s₂ ∧ Reach2 qTot s₂) snap (ws.cAOut.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.chDoneP R.tCD ansChal snap (ws.cAOut.encode bOut)) ∧
    (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool), PausedT t → (ws.game.encQ t).length ≤ nIO → InvP t snap pv s → ReachP t pv s → (ws.cIn₂.encode x₂).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.resumeP R.tRes qRes S_R ansChal memOK (fun respBits snap₁ => respBits = [] ∨ (respBits = BitCodec.encode (ws.game.decR t respBits) ∧ ∃ s₁, Inv2 qTot snap₁ s₁ ∧ Reach2 qTot s₁)) snap (ws.cIn₂.encode x₂) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.resumeP R.tRes ansChal snap (ws.cIn₂.encode x₂)) ∧
    (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s → ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t) (qPostK ki) S_R ansChal memOK (fun outBits snap' => outBits = [] ∨ (outBits = BitCodec.encode (ws.game.decR t outBits) ∧ ∃ s', Inv2 m snap' s' ∧ Reach2 m s')) snap (ws.game.encQ t) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t) ansChal snap (ws.game.encQ t)) ∧
    (∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s → (ws.cAOut.encode bOut).length ≤ nIO → (ws.cIn₂.encode x₂).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.finishP R.tFin qFin S_R ansChal memOK (fun outBits _ => ∃ out tail, ws.cOut.decode outBits = some (out, tail)) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.finishP R.tFin ansChal snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))

@[expose] def haltedPrefixWideTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (res : HaltedPrefixRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs k twoOps qcs) : TwoStageRAMTransducer :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
  withKindFuels2 (compileRed2B 35 w E EC Rp res.rc) [res.a₁, res.b₁] [res.a₂, res.b₂]

private theorem prefixChain_memOK_of_gen {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (w nAns nIO qTot : ℕ) (counts : Fin 2 → ℕ) (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool prefixCtxT .bool .bool)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp) (hU : RedQueriesIn2 e2eActiveTag Rp)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (hExtra : ExtraPureMFTblOK ℓ w extraTbl)
    (qc : QueryCode (prefixLiftIface ℓ Pt MP w hw0)) (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (hqcOK : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 e2eActiveTag qc)
    (hHonest : let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0); ∀ g z a, MPrimSessHonest ℓ (e.toQ ⟨g, z⟩) a → A g z (e.ansBack ⟨g, z⟩ a))
    (rc : RedCode2) (a₁ b₁ a₂ b₂ S_R qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT : (BhG S ℓ).Domain → Prop) (Inv1 Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach1 Reach2 : ℕ → Rp.σ.denote → Prop) (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (fP fO : (BhG S ℓ).Domain → ℕ) (XS₁ XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (hXB1 : CompXB A (compFullEMF ℓ Pt w extraTbl) (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp.handlePre XS₁)
    (hXB2 : CompXB A (compFullEMF ℓ Pt w extraTbl) (concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc) Rp.handlePost XS₂)
    (hReach : let J := prefixLiftIface ℓ Pt MP w hw0; let Cd := e2eTargetGameCodecSat S ℓ Pt w; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      (∀ v ∈ gsupp J A (wireEval Rp.init (.cons () .nil)), Reach1 qTot v.2) ∧
      (∀ m s, m < qTot → Reach1 (m + 1) s → ∀ t, Q_in t → ∀ v ∈ gsupp J A (wireEval Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil))), Sum.elim (fun u => Reach1 m u.2) (fun u => ReachP t u.2.1 u.2.2) v) ∧
      (∀ m s, m ≤ qTot → Reach1 m s → Reach2 qTot s) ∧
      (∀ t pv s, PausedT t → Q_in t → ReachP t pv s → ∀ y : Bool, ∀ v ∈ gsupp J A (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 qTot v.2) ∧
      (∀ m s, m < qTot → Reach2 (m + 1) s → ∀ t, Q_in t → ∀ v ∈ gsupp J A (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 m v.2))
    (hPostResp : let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0); let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop := fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
      ∀ m t s, Q_in t → m < qTot → Reach2 (m + 1) s → ∀ v ∈ support (simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl) (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)))), respOK t (Cd.rdec t v.1))
    (hSim : let J := prefixLiftIface ℓ Pt MP w hw0; let Cd := e2eTargetGameCodecSat S ℓ Pt w; let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc; let ws := prefixWire S ℓ Pt; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop := fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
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
      DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init (compilePhase w E EC rc.init Rp.init) (compLen E EC Rp.init) (35 * Rp.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (.prod .unit Rp.σ) (.cons () .nil : Env [.unit]) id (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 qTot p.2 q.2) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        rc.pre.tPre + (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) + XS₁ (.cons s (.cons (Cd.qenc t) .nil))) + rc.pre.tSuf + 1 ≤ fP t ∧
          DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.pre (compilePhase w E EC rc.pre Rp.handlePre) (compLen E EC Rp.handlePre) (35 * compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) + XS₁ (.cons s (.cons (Cd.qenc t) .nil))) snap (ws.game.encQ t) Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) id (PreRelCanon Rp t ws.game ws.cCh PausedT respOK (Inv1 m) (InvP t))) ∧
      (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.cd (compilePhase w E EC rc.cd Rp.chDone) (compLen E EC Rp.chDone) (35 * Rp.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut) Rp.chDone (.cons s (.cons bOut .nil)) id (fun p c => ws.cCh.decodeOut p.1 = c ∧ Inv2 qTot p.2 s)) ∧
      (∀ snap pv s t (y : Bool), PausedT t → Q_in t → InvP t snap pv s → ReachP t pv s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.res (compilePhase w E EC rc.res Rp.resume) (compLen E EC Rp.resume) (35 * Rp.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) Rp.resume (.cons s (.cons pv (.cons y .nil))) (fun p => (Cd.rdec t p.1, p.2)) (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧ respOK t q.1 ∧ Inv2 qTot p.2 q.2)) ∧
      (∀ m t snap s, Q_in t → m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        rc.post.tPre + (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) + XS₂ (.cons s (.cons (Cd.qenc t) .nil))) + rc.post.tSuf + 1 ≤ fO t ∧
          DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.post (compilePhase w E EC rc.post Rp.handlePost) (compLen E EC Rp.handlePost) (35 * compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) + XS₂ (.cons s (.cons (Cd.qenc t) .nil))) snap (ws.game.encQ t) Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) (fun p => (Cd.rdec t p.1, p.2)) (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧ ws.game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2)) ∧
      (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.fin (compilePhase w E EC rc.fin Rp.finish) (compLen E EC Rp.finish) (35 * Rp.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y) Rp.finish (.cons s (.cons bOut (.cons y .nil))) id (fun p o => ws.cOut.decodeOut p.1 = o)))
    (hHalt : let W_chal := MPrimG ℓ Pt + SessG ℓ; let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
      let E := compFullEMF ℓ Pt w extraTbl; let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc
      let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]; let ws := prefixWire S ℓ Pt
      let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
      let qBufOK₁ : ℕ → List Bool → Prop := fun _ bs => bs.head? = some false
      let qBufOK₂ : ℕ → List Bool → Prop := fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq
      (∀ x₁ : Unit, (ws.cIn₁.encode x₁).length ≤ nIO → RAMPhaseHaltsStepAt W_chal w R.initP R.tInit qInit S_R ansChal memOK (fun outBits snap₀ => (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧ ∃ s₀, Inv1 qTot snap₀ s₀ ∧ Reach1 qTot s₀) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁) ∧ RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.initP R.tInit ansChal (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)) ∧
      (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s → ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched → RAMPhaseHaltsStepAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t) (qPreK ki) S_R ansChal memOK (fun outBits snap' => match outBits with | true :: chBits => PausedT t ∧ (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧ ∃ pv s', InvP t snap' pv s' ∧ ReachP t pv s' | false :: respBits => respBits = BitCodec.encode (ws.game.decR t respBits) ∧ ∃ s', Inv1 m snap' s' ∧ Reach1 m s' | [] => True) snap (ws.game.encQ t) ∧ RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t) ansChal snap (ws.game.encQ t)) ∧
      (∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s → (ws.cAOut.encode bOut).length ≤ nIO → memOK snap.touched → RAMPhaseHaltsStepAt W_chal w R.chDoneP R.tCD qCD S_R ansChal memOK (fun chBits snap' => (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧ ∃ s₂, Inv2 qTot snap' s₂ ∧ Reach2 qTot s₂) snap (ws.cAOut.encode bOut) ∧ RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.chDoneP R.tCD ansChal snap (ws.cAOut.encode bOut)) ∧
      (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool), PausedT t → (ws.game.encQ t).length ≤ nIO → InvP t snap pv s → ReachP t pv s → (ws.cIn₂.encode x₂).length ≤ nIO → memOK snap.touched → RAMPhaseHaltsStepAt W_chal w R.resumeP R.tRes qRes S_R ansChal memOK (fun respBits snap₁ => respBits = [] ∨ (respBits = BitCodec.encode (ws.game.decR t respBits) ∧ ∃ s₁, Inv2 qTot snap₁ s₁ ∧ Reach2 qTot s₁)) snap (ws.cIn₂.encode x₂) ∧ RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.resumeP R.tRes ansChal snap (ws.cIn₂.encode x₂)) ∧
      (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s → ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched → RAMPhaseHaltsStepAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t) (qPostK ki) S_R ansChal memOK (fun outBits snap' => outBits = [] ∨ (outBits = BitCodec.encode (ws.game.decR t outBits) ∧ ∃ s', Inv2 m snap' s' ∧ Reach2 m s')) snap (ws.game.encQ t) ∧ RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t) ansChal snap (ws.game.encQ t)) ∧
      (∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s → (ws.cAOut.encode bOut).length ≤ nIO → (ws.cIn₂.encode x₂).length ≤ nIO → memOK snap.touched → RAMPhaseHaltsStepAt W_chal w R.finishP R.tFin qFin S_R ansChal memOK (fun outBits _ => ∃ out tail, ws.cOut.decode outBits = some (out, tail)) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) ∧ RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.finishP R.tFin ansChal snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))) :
    let J := prefixLiftIface ℓ Pt MP w hw0; let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qc; let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns); let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    let RelM := MidRelQPausedT Rp Q_in PausedT (fun snap s => Inv2 qTot snap s ∧ Reach2 qTot s) (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s)
    RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True)
      (fun _ bs => bs.head? = some false) (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq) ∧
    RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
      (fun _ => True) (fun _ _ => True) (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) ∧
    (∀ (Adv : Unit → OracleComp (unifSpec + BhG S ℓ) Bool), (∀ a, AllGameQueries Q_in (Adv a)) →
      Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2) (simulateQ (liftImpl (implA J A)) (R.eval1Kernel w RAMMacros.none ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) Adv () qTot)) (simulateQ (liftImpl (implA J A)) (wireEval1 Rp Adv () qTot false))) ∧
    (∀ mid m, RelM mid m → ∀ y : Bool,
      Coup (· = ·) (simulateQ (liftImpl (implA J A)) (R.eval2Kernel w RAMMacros.none ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid y qTot)) (simulateQ (liftImpl (implA J A)) (wireEval2 Rp m y qTot false)) ∧
      simulateQ (implA J A) (R.eval2Kernel w RAMMacros.none ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid y qTot) = simulateQ (implA J A) (wireEval2 Rp m y qTot false)) := by
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  obtain ⟨hSI, hSC, hSR, hSF, hReq, hFits, hfP, hfO, dsI, dsP, dsC, dsR, dsO, dsF⟩ := hSim
  obtain ⟨hHInit0, hHPre0, hHCD0, hHRes0, hHPost0, hHFin0⟩ := hHalt
  exact prefixChain_honest_kernels_of_red2_gen S ℓ MP w nAns nIO qTot counts hw0 hw64 hw192 Rp hOps hU extraTbl hExtra qc A hqcOK hHonest
    rc a₁ b₁ a₂ b₂ S_R qInit qCD qRes qFin qPreK qPostK PausedT Inv1 Inv2 InvP
    (fun m snap s => Inv1 m snap s ∧ memOK snap.touched) (fun m snap s => Inv2 m snap s ∧ memOK snap.touched) (fun t snap pv s => InvP t snap pv s ∧ memOK snap.touched)
    Reach1 Reach2 ReachP (fun _ _ => True) fP fO XS₁ XS₂ hXB1 hXB2 hReach (fun m t s ht hm hR v hv _ => hPostResp m t s ht hm hR v hv)
    ⟨hSI, hSC, hSR, hSF, hReq, hFits, hfP, hfO, dsI, dsP, dsC, dsR,
      fun m t snap s ht hm hI hR => let ⟨hfle, hds⟩ := dsO m t snap s ht hm hI hR; ⟨hfle, by
        obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
        exact ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, fun tm htm v c' hpc hFD hv => let ⟨a1, a2, a3, b1, b2, b3⟩ := hsuf tm htm v c' hpc hFD hv; ⟨a1, a2, a3, b1, b2, trivial, b3⟩⟩⟩, dsF⟩
    ⟨fun x₁ hx₁ => let ⟨hSt, hCan⟩ := hHInit0 x₁ hx₁; ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ ⟨hm, hdec, s₀, hI₀, hR₀⟩ => ⟨hdec, s₀, ⟨hI₀, hm⟩, hR₀⟩) (ramPhaseHaltsStepAt_with_memOK hSt), hCan⟩,
      fun m snap s t ki hm hIH hR hki ht => let ⟨hSt, hCan⟩ := hHPre0 m snap s t ki hm hIH.1 hR hki ht hIH.2
        ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun outBits _ ⟨hm', hp⟩ => by
          cases outBits with | nil => trivial | cons hd tl => cases hd with | false => obtain ⟨hE, s', hI', hR'⟩ := hp; exact ⟨hE, s', ⟨hI', hm'⟩, hR'⟩ | true => obtain ⟨hP, hd, pv, s', hIP, hRP⟩ := hp; exact ⟨hP, hd, pv, s', ⟨hIP, hm'⟩, hRP⟩)
          (ramPhaseHaltsStepAt_with_memOK hSt), hCan⟩,
      fun m snap s bOut hm hIH hR hbOut => let ⟨hSt, hCan⟩ := hHCD0 m snap s bOut hm hIH.1 hR hbOut hIH.2
        ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ ⟨hm', hdec, s₂, hI₂, hR₂⟩ => ⟨hdec, s₂, ⟨hI₂, hm'⟩, hR₂⟩) (ramPhaseHaltsStepAt_with_memOK hSt), hCan⟩,
      fun snap pv s t x₂ hPau ht hIH hR hx₂ => let ⟨hSt, hCan⟩ := hHRes0 snap pv s t x₂ hPau ht hIH.1 hR hx₂ hIH.2
        ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ ⟨hm', hp⟩ => hp.elim Or.inl fun ⟨hE, s₁, hI₁, hR₁⟩ => Or.inr ⟨hE, s₁, ⟨hI₁, hm'⟩, hR₁⟩) (ramPhaseHaltsStepAt_with_memOK hSt), hCan⟩,
      fun m snap s t ki hm hIH hR hki ht => let ⟨hSt, hCan⟩ := hHPost0 m snap s t ki hm hIH.1 hR hki ht hIH.2
        ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ ⟨hm', hp⟩ => hp.elim Or.inl fun ⟨hE, s', hI', hR'⟩ => Or.inr ⟨hE, s', ⟨hI', hm'⟩, hR'⟩) (ramPhaseHaltsStepAt_with_memOK hSt), hCan⟩,
      fun m snap s bOut x₂ hm hIH hR hbOut hx₂ => hHFin0 m snap s bOut x₂ hm hIH.1 hR hbOut hx₂ hIH.2⟩

theorem compiledHaltedPrefixForNative_of_wideRedCode {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hRes :
      ∀ (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k), SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        (hP : CryptoWellFormedPrimitivesδ P) → (hSpqr : SpqrOutBounded P) → SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ), (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w), modelWireMin ≤ n →
        RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) + modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n) →
      ∀ k < qStart,
        HaltedPrefixRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin b qStart qs k (compTwoOpsInst ℓ Pt w hWin)
          (prefixLiftQueryCodecSpecInst ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin hLaw hPtW hP hSpqr)) :
    CompiledHaltedPrefixForNative (Pt := Pt) (2 ^ 58) S ℓ := by
  intro hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs w n hWin hnMin nAns nIO hW qDR qInst qTot counts c MP_args ansChal Re k hk
  have hPt := (ptWidth_eq_and_le hPtWidth).2.2; let hw0 := hwPos hWin; let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP_args hWin hLaw hPtWidth hP hSpqr
  let res := hRes hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW k hk
  let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  let Rp := haltedPurePrefixRed2Sat S ℓ MP_args qep w hw0 b qStart qDR qInst k
  let extraTbl := extraTblOfTwoOps twoOps; let E := compFullEMF ℓ Pt w extraTbl
  let sc := prefixSampCode ℓ Pt MP_args w hw0; let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) sc qcs.qc
  let R := haltedPrefixWideTransducer S ℓ MP_args qep w n hWin b qStart qs k twoOps qcs res
  obtain ⟨hER, hEL8, hEW⟩ := compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 (nine_ell_le_of_ramWidthOK hWin.2 hW) extraTbl (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)
  have hU := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP_args qep w hw0 b qStart qDR qInst k
  have hRpCd := haltedPurePrefixRed2Sat_eq_cd S ℓ MP_args qep w hw0 b qStart qDR qInst k
  have hSzNodes := haltedPurePrefixRed2Cd_size_and_nodes_le S ℓ Pt MP_args qep w nIO hWin b qStart qs hk (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW
  dsimp only at hSzNodes; rw [← hRpCd] at hSzNodes
  have hDesc50 : R.descBits ≤ 2 ^ 50 :=
    (pccaps2_descBits_le_two_pow_50 (B := 35) E sc qcs.qc Rp res.rc [res.a₁, res.b₁] [res.a₂, res.b₂] hWin.2 hEW (hEL8.mono (by decide)) hER
      (atomicSampCodeR_W hw0 (by norm_num) (wordCap_le_193 hWin.2) (by norm_num) rfl) (atomicSampCodeR_L (by have := hWin.1; omega) (by decide) rfl) (atomicSampCodeR_R hw0 (by decide) rfl)
      (qcs.qc_w (2 ^ 193) (by norm_num) (hWin.2.trans (by norm_num)) (fits_and_succ_le_193_of_ramWidthOK hWin hW).2 (by have := nine_ell_le_of_ramWidthOK hWin.2 hW; omega))
      (queryLOn_of_queryL (by decide) qcs.qc_l) qcs.qc_r hU res.rc_caps.1 res.rc_caps.2.1 res.rc_caps.2.2.1 res.rc_caps.2.2.2.1 res.rc_caps.2.2.2.2.1 res.rc_caps.2.2.2.2.2
      res.rc_dst.1 res.rc_dst.2.1 res.rc_dst.2.2.1 res.rc_dst.2.2.2.1 res.rc_dst.2.2.2.2.1 res.rc_dst.2.2.2.2.2
      (by decide) (le_refl 16384) res.cP_le (le_refl 190000) hSzNodes.2 (le_refl 108000000) hSzNodes.1 (le_refl 108000000)).1
  have hAdvB : 250 * R.descBits + 2 ^ 21 ≤ 2 ^ 58 := by
    have h0 : 250 * 2 ^ 50 + (2 : ℕ) ^ 21 ≤ 2 ^ 58 := by norm_num
    omega
  obtain ⟨⟨hBK_u, hcW_u, hc0_u⟩, hover_u⟩ := res.over_unif
  have hTimeCd := haltedPurePrefixRed2Cd_time_le_modelRAMTime_sessionIO S ℓ Pt MP_args 35 qep w n hw0 b qStart qs hk (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl (by simp only [e2eTargetGameCodecSat, e2eTargetGameCodec]; decide) E EC res.rc [res.a₁, res.b₁] [res.a₂, res.b₂] hover_u hBK_u hcW_u hc0_u
  dsimp only at hTimeCd; rw [← hRpCd] at hTimeCd
  obtain ⟨hB_k, hXF_k, ha_k, hb_k, hXF_sc, hXa_sc, hXb_sc, hk_sum, hk0⟩ := res.kind_params
  have hKB2 := ramKindBudget2_wide_sessionIO S ℓ MP_args res.B_orig res.cXF qep w n hWin.1 hWin b qStart qs hk E EC res.rc res.a₁ res.b₁ res.a₂ res.b₂ hB_k hXF_k ha_k hb_k hXF_sc hXa_sc hXb_sc hk_sum hk0
  obtain ⟨h3Unif, h3Split⟩ := prefixRed2_unif_split_3x_le S ℓ MP_args qep w n hWin b qStart qs hk res.qInit res.qCD res.qRes res.qFin res.qPreK res.qPostK res.q_caps_le
  obtain ⟨hChainHalt, hChainHonest, hK1, hK2_both⟩ :=
    prefixChain_memOK_of_gen S ℓ MP_args w nAns nIO qTot counts hw0 hWin.1 hWin.2 Rp
      (haltedPurePrefixRed2Sat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hk hW) hU extraTbl (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A qcs.qc_ok
      (qcs.honest_to_A_sessionIO hw0) res.rc res.a₁ res.b₁ res.a₂ res.b₂ S_R res.qInit res.qCD res.qRes res.qFin res.qPreK res.qPostK res.PausedT
      res.Inv1 res.Inv2 res.InvP res.Reach1 res.Reach2 res.ReachP res.fP res.fO res.XS₁ res.XS₂ res.xb_pre res.xb_post res.reach_ok res.post_honest_resp res.phases_sim res.phases_halt
  have hAHonest := wireBij_impl_to_ans (prefixWireBij ℓ Pt MP_args w hw0) (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)) qcs.A
    fun g z a ha => by simp only [restrictAnsPred, support_map, Set.mem_image] at ha; obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha; exact qcs.honest_to_A_sessionIO hw0 g z a' ha'
  let RelM := MidRelQPausedT Rp (fun t => (BitCodec.encode t).length ≤ nIO) res.PausedT (fun snap s => res.Inv2 qTot snap s ∧ res.Reach2 qTot s) (fun t snap pv s => res.InvP t snap pv s ∧ res.ReachP t pv s)
  obtain ⟨hQB, hJoint⟩ :=
    haltedPrefixKernel_qb_and_joint S ℓ MP_args qep w n hWin b qStart qs hk (nInst_succ_le_two_pow_of_ramWidthOK hWin hW) R Rp rfl
      (haltedPurePrefixRed2Sat_stateDflt S ℓ MP_args qep w hw0 b qStart qDR qInst k) qcs.A RelM
      (qcs.A_dflt (eight_ell_add_1024_le_sessionIOBound ℓ qep n)) (qcs.A_stage1 (nine_ell_add_23_le_sessionIOBound ℓ qep n))
      hAHonest (qcs.simHonest_sessionIO hw0 hPt hP hSpqr) (fun oa _ hFit => hK1 (fun _ => oa) (fun _ => allGameQueries_of_fit oa hFit)) (fun mid m hm flip => (hK2_both mid m hm flip).2)
  exact ⟨R, hDesc50, hAdvB, (by change numRegs ≤ 256; decide),
    ⟨S_R, modelRAMTime S ℓ qep b qStart qs nIO, modelRAMTimeByKind S ℓ qep b qStart qs nIO, res.qInit, res.qCD, res.qRes, res.qFin, res.qPreK, res.qPostK,
      le_rfl, h3Unif, h3Split, hTimeCd.2.1, hTimeCd.2.2.2.1, hTimeCd.1, hKB2, hChainHalt⟩, hChainHonest, hQB, hJoint⟩

end WideResiduals

/-! ## §5. Shared-RO `NoMPrimHkdfFree` Chain for `haltedKindWideTransducer` -/

section KindNoHkdf

open _root_.ReductionDsl (Var atomicE2EOps)
open CryptoVerification.E2E (bhTargetGameSpec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (KindNoHkdfChain KindNoHkdfLoop
  NoMPrimHkdfFree isSharedRoNoHkdfSafeMPrimQuery noMPrimHkdfFree_bind_iff noMPrimHkdfFree_map_iff
  noMPrimHkdfFree_pure noMPrimHkdfFree_query_bind_iff)

/-- Pointwise minimum of `mprimTightBudget ℓ` and `mprimAnsBudget ℓ`: satisfied by honest `MP`
(`mprim_tightShortAnsAt` + `mprim_shortAnsAt`), below `mprimTightBudget ℓ` (for
`CompKindQueryCodecSpec.A_of_shortAnsAt`), and below `mprimAnsBudget ℓ` (for `KindChainWithin`). -/
@[expose] def mprimMinBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (MPrimGA ℓ Pt).Domain → ℕ :=
  fun q => min (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprimTightBudget ℓ q)
    (mprimAnsBudget ℓ q)

/-- Honest combined `MPrimGA ℓ Pt` oracle (`primImpl MP.P + sessPrimImpl ...`) satisfies
`ShortAnsAt (MPrimGA ℓ Pt) (mprimMinBudget ℓ)` pointwise, combining `mprim_tightShortAnsAt`
and `mprim_shortAnsAt`. -/
theorem mprimMinBudget_shortAnsAt (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q)
    (ha : a ∈ support ((_root_.SignalPqxdh.primImpl MP.P +
      _root_.SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
        MP.sP.decT MP.sP.lam) q)) :
    ShortAnsAt (MPrimGA ℓ Pt) (mprimMinBudget ℓ) q a := by
  have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprim_tightShortAnsAt
    ℓ Pt hPt MP hP hSpqr q a ha
  have h2 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprim_shortAnsAt
    ℓ Pt hPt MP hP hSpqr q a ha
  unfold ShortAnsAt at h1 h2 ⊢
  unfold mprimMinBudget
  omega

/-- Joint short-answer budget on `MPrimGA ℓ Pt + keyIndSpec S` using `mprimMinBudget ℓ` and
`keyIndAnsBudget S`. -/
@[expose] def kindNoHkdfAnsBudget (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
  ansBudgetSum (W₂ := keyIndSpec S) (mprimMinBudget ℓ) (keyIndAnsBudget S)

theorem kindNoHkdfAnsBudget_le_ansChal {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain) :
    kindNoHkdfAnsBudget S ℓ q ≤ ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20) q := by
  rcases q with mp | kq
  · exact Nat.min_le_right _ _
  · dsimp only [kindNoHkdfAnsBudget, ansBudgetSum, keyIndAnsBudget]; omega

theorem kindNoHkdfAnsBudget_le_tight {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain) :
    kindNoHkdfAnsBudget S ℓ q ≤
      ansBudgetSum (W₂ := keyIndSpec S)
        (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprimTightBudget ℓ)
        (keyIndAnsBudget S) q := by
  rcases q with mp | kq
  · exact Nat.min_le_left _ _
  · exact le_rfl

private def exprOpsB {S₀ : Sig} {O : Ops S₀} (f : O.Op → Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o e => f o && exprOpsB f e
  | _, _, .mulK _ e | _, _, .divK _ e | _, _, .modK _ e | _, _, .not e
  | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e
  | _, _, .some e | _, _, .len e | _, _, .tconst e => exprOpsB f e
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprOpsB f a && exprOpsB f b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c =>
    exprOpsB f a && exprOpsB f b && exprOpsB f c

private def compOpsB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (f : O.Op → Bool) : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpsB f e
  | _, _, .bind a b => compOpsB f a && compOpsB f b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
    exprOpsB f a && compOpsB f b && compOpsB f c
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    exprOpsB f e && compOpsB f b
  | _, _, .consumeFirstM _ l p mk => exprOpsB f l && compOpsB f p && exprOpsB f mk
  | _, _, .foldM _ l z f' => exprOpsB f l && exprOpsB f z && compOpsB f f'

private theorem exprOps_of_exprOpsB {S₀ : Sig} {O : Ops S₀} (f : O.Op → Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : exprOpsB f e = true) :
    ExprOps (fun o => f o = true) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o e ih =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    exact ⟨h.1, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp only [exprOpsB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩

private theorem compOps_of_compOpsB {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : O.Op → Bool) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
    (h : compOpsB f c = true) :
    CompOps (fun o => f o = true) c := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_of_exprOpsB f e h
  | bind _ _ ih1 ih2 =>
    simp only [compOpsB, Bool.and_eq_true] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    simp only [compOpsB, Bool.and_eq_true] at h
    exact ⟨exprOps_of_exprOpsB f b h.1.1, ih1 h.1.2, ih2 h.2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp only [compOpsB, Bool.and_eq_true] at h
    exact ⟨exprOps_of_exprOpsB f e h.1, ih h.2⟩
  | consumeFirstM _ l _ mk ih =>
    simp only [compOpsB, Bool.and_eq_true] at h
    exact ⟨exprOps_of_exprOpsB f l h.1.1, ih h.1.2, exprOps_of_exprOpsB f mk h.2⟩
  | foldM _ l z _ ih =>
    simp only [compOpsB, Bool.and_eq_true] at h
    exact ⟨exprOps_of_exprOpsB f l h.1.1, exprOps_of_exprOpsB f z h.1.2, ih h.2⟩

private theorem exprOpsB_renExpr {S₀ : Sig} {O : Ops S₀} (f : O.Op → Bool)
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (r : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    exprOpsB f (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr r e) =
      exprOpsB f e := by
  induction e generalizing Γ₂ <;>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr,
      exprOpsB, *]

private theorem compOpsB_renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : O.Op → Bool) {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (r : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    compOpsB f (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp r c) =
      compOpsB f c := by
  induction c generalizing Γ₂ <;>
    simp only [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp,
      compOpsB, exprOpsB_renExpr, *]

private theorem compOpsB_wk1Comp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : O.Op → Bool) {a b : Ty S₀} {Γ : List (Ty S₀)} (c : Comp O I [a] b) :
    compOpsB f (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp
      (Γ := Γ) c) = compOpsB f c :=
  compOpsB_renComp f _ c

private theorem exprOps_renExpr_noHkdf {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    ExprOps P (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renExpr f e) ↔
      ExprOps P e := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih f
  | op _ _ ih => exact and_congr Iff.rfl (ih f)
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 => exact and_congr (ih1 f) (ih2 f)
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    exact and_congr (ih1 f) (ih2 _)
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 f))
  | caseOpt _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))
  | caseSum _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 _) (ih3 _))
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))

private theorem compOps_renComp_noHkdf {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {P : O.Op → Prop} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    CompOps P (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.renComp f c) ↔
      CompOps P c := by
  induction c generalizing Γ₂ with
  | ret e | sample _ e | query _ e => exact exprOps_renExpr_noHkdf f e
  | bind _ _ ih1 ih2 => exact and_congr (ih1 f) (ih2 _)
  | ite b _ _ ih1 ih2 => exact and_congr (exprOps_renExpr_noHkdf f b) (and_congr (ih1 f) (ih2 f))
  | caseOpt b _ _ ih1 ih2 =>
    exact and_congr (exprOps_renExpr_noHkdf f b) (and_congr (ih1 f) (ih2 _))
  | caseSum b _ _ ih1 ih2 =>
    exact and_congr (exprOps_renExpr_noHkdf f b) (and_congr (ih1 _) (ih2 _))
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    exact and_congr (exprOps_renExpr_noHkdf f e) (ih _)
  | consumeFirstM _ l _ mk ih =>
    exact and_congr (exprOps_renExpr_noHkdf f l) (and_congr (ih _) (exprOps_renExpr_noHkdf _ mk))
  | foldM _ l z _ ih =>
    exact and_congr (exprOps_renExpr_noHkdf f l) (and_congr (exprOps_renExpr_noHkdf f z) (ih _))

private def isNoHkdfRaw {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT).Op → Bool
  | .inr (.inr .hkdfDerive96) => false
  | _ => true

private def isNoHkdfAtomicOp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inr (.inr (.inr (.inr .hkdfDerive96))) => false
  | _ => true

private def e2eActiveTagNoHkdf {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    {MP : ModelPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I).Tag → Prop
  | .inl (.inl ⟨o, _⟩) => isNoHkdfAtomicOp o = true
  | .inl (.inr (.inl _)) => False
  | .inl (.inr (.inr _)) => True
  | .inr _ => False

private theorem isNoHkdfAtomic_liftE2EOp_start {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT).Op)
    (h : isNoHkdfRaw o = true) :
    isNoHkdfAtomicOp
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EOp (Pt := Pt) o) = true := by
  rcases o with o | cc | c
  · cases o <;> rfl
  · cases cc <;> rfl
  · cases c <;> first | rfl | cases h

private theorem isNoHkdfAtomic_liftE2EOp_lifter {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT).Op)
    (h : isNoHkdfRaw o = true) :
    isNoHkdfAtomicOp
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EOp (Pt := Pt) o) = true := by
  rcases o with o | cc | c
  · cases o <;> rfl
  · cases cc <;> rfl
  · cases c <;> first | rfl | cases h

private theorem exprOps_castExprTy_start_noHkdf {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps P (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.castExprTy h e) ↔
      ExprOps P e := by
  cases h; exact Iff.rfl

private theorem exprOps_castExprTy_lifter_noHkdf {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps P (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy h e) ↔
      ExprOps P e := by
  cases h; exact Iff.rfl

private theorem exprOps_liftE2EExpr_start_noHkdf {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ t)
    (he : ExprOps (fun o => isNoHkdfRaw o = true) e) :
    ExprOps (fun o => isNoHkdfAtomicOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
    exact (exprOps_castExprTy_start_noHkdf _ _).2
      ⟨isNoHkdfAtomic_liftE2EOp_start o he.1,
        (exprOps_castExprTy_start_noHkdf _ _).2 (ih he.2)⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩

private theorem exprOps_liftE2EExpr_lifter_noHkdf {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ t)
    (he : ExprOps (fun o => isNoHkdfRaw o = true) e) :
    ExprOps (fun o => isNoHkdfAtomicOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
    exact (exprOps_castExprTy_lifter_noHkdf _ _).2
      ⟨isNoHkdfAtomic_liftE2EOp_lifter o he.1,
        (exprOps_castExprTy_lifter_noHkdf _ _).2 (ih he.2)⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩

private theorem compOps_liftE2ECoinComp_noHkdf {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (c : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) Γ t)
    (hc : CompOps (fun o => isNoHkdfRaw o = true) c) :
    CompOps (fun o => isNoHkdfAtomicOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2ECoinComp
        (Pt := Pt) I hsmp c) := by
  induction c with
  | ret e => exact exprOps_liftE2EExpr_lifter_noHkdf e hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    exact ⟨exprOps_liftE2EExpr_lifter_noHkdf b hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | query q _ => exact Empty.elim q
  | sample s e =>
    rcases I with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
    dsimp only at hsmp; subst hsmp
    rcases s with _ | _ | (_ | _) <;> exact exprOps_liftE2EExpr_lifter_noHkdf e hc
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    exact ⟨exprOps_liftE2EExpr_lifter_noHkdf e hc.1, ih hc.2⟩
  | consumeFirstM _ l _ mk ih =>
    exact ⟨exprOps_liftE2EExpr_lifter_noHkdf l hc.1, ih hc.2.1,
      exprOps_liftE2EExpr_lifter_noHkdf mk hc.2.2⟩
  | foldM _ l z _ ih =>
    exact ⟨exprOps_liftE2EExpr_lifter_noHkdf l hc.1,
      exprOps_liftE2EExpr_lifter_noHkdf z hc.2.1, ih hc.2.2⟩

private theorem exprOps_liftLet1E_noHkdf {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {argTy retTy : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) argTy))
    (bodyE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) [argTy] retTy)
    (hArg : ExprOps (fun o => isNoHkdfAtomicOp o = true) argE)
    (hBody : exprOpsB isNoHkdfRaw bodyE = true) :
    ExprOps (fun o => isNoHkdfAtomicOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E argE bodyE) :=
  ⟨hArg, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2
    (exprOps_liftE2EExpr_start_noHkdf bodyE (exprOps_of_exprOpsB isNoHkdfRaw bodyE hBody))⟩

private theorem exprOps_appLiftE_noHkdf {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) [a] b)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) a))
    (hArg : ExprOps (fun o => isNoHkdfAtomicOp o = true) argE)
    (hF : exprOpsB isNoHkdfRaw f = true) :
    ExprOps (fun o => isNoHkdfAtomicOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE f argE) :=
  ⟨hArg, (exprOps_renExpr_noHkdf _ _).2
    (exprOps_liftE2EExpr_lifter_noHkdf f (exprOps_of_exprOpsB isNoHkdfRaw f hF))⟩

private theorem compOps_appLiftC_noHkdf {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) [a] b)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt) a))
    (hArg : ExprOps (fun o => isNoHkdfAtomicOp o = true) argE)
    (hC : compOpsB isNoHkdfRaw c = true) :
    CompOps (fun o => isNoHkdfAtomicOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftC I hsmp c argE) :=
  ⟨hArg, (compOps_renComp_noHkdf _ _).2
    (compOps_liftE2ECoinComp_noHkdf I hsmp c (compOps_of_compOpsB isNoHkdfRaw c hC))⟩

private theorem b_optBytes32LitE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} (o : Option Bytes) :
    exprOpsB isNoHkdfRaw
      (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.optBytes32LitE
        (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Γ := Γ) o) = true := by
  cases o <;> rfl

private theorem b_sendAddrsE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (p : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ .bool) :
    exprOpsB isNoHkdfRaw (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE p) =
      exprOpsB isNoHkdfRaw p := by
  unfold Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE
  simp only [exprOpsB, b_optBytes32LitE, Bool.and_true]

private theorem b_expectedAddrsE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (p : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ .bool) :
    exprOpsB isNoHkdfRaw (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.expectedAddrsE p) =
      exprOpsB isNoHkdfRaw p := by
  unfold Computational.Proofs.E2E.Dsl.DrSessionSimHooks.expectedAddrsE
  simp only [exprOpsB, b_optBytes32LitE, Bool.and_true]

private theorem b_spqrSend {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _) :
    compOpsB isNoHkdfRaw (Computational.Proofs.E2E.Dsl.SpqrSimSend.spqrSendComp I e) =
      exprOpsB isNoHkdfRaw e := by
  unfold Computational.Proofs.E2E.Dsl.SpqrSimSend.spqrSendComp
  simp only [compOpsB]
  cases exprOpsB isNoHkdfRaw e <;> rfl

private theorem b_spqrRecv {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _) :
    compOpsB isNoHkdfRaw (Computational.Proofs.E2E.Dsl.SpqrSimRecv.spqrRecvComp I e) =
      exprOpsB isNoHkdfRaw e := by
  unfold Computational.Proofs.E2E.Dsl.SpqrSimRecv.spqrRecvComp
  simp only [compOpsB]
  cases exprOpsB isNoHkdfRaw e <;> rfl

private theorem b_drSend {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (argE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _) :
    compOpsB isNoHkdfRaw
        (Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendC
          (Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks ℓ P C K decT encT) I argE) =
      exprOpsB isNoHkdfRaw argE := by
  unfold Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendC
    Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks
    Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPostE
  simp only [compOpsB, exprOpsB, Computational.Proofs.E2E.Dsl.TablesHonest.e2eCryptoOp,
    isNoHkdfRaw, b_spqrSend, b_sendAddrsE, Bool.true_and, Bool.and_true]
  cases exprOpsB isNoHkdfRaw argE <;> rfl

private theorem b_drRecv {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoVerification.E2E.Costed.e2eSig ℓ) T}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (argE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _) :
    compOpsB isNoHkdfRaw
        (Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drReceiveC
          (Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks ℓ P C K decT encT) I argE) =
      exprOpsB isNoHkdfRaw argE := by
  unfold Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drReceiveC
    Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks
    Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drRecvFinishE
  simp only [compOpsB, exprOpsB, Computational.Proofs.E2E.Dsl.TablesHonest.e2eCryptoOp,
    isNoHkdfRaw, b_spqrRecv, b_expectedAddrsE, Bool.true_and, Bool.and_true]
  cases exprOpsB isNoHkdfRaw argE <;> rfl

private theorem b_drSendStageCallC {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    compOpsB isNoHkdfRaw
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC
        (ℓ := ℓ) (Pt := Pt) P C K decT encT) = true := by
  unfold Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC
  simp only [compOpsB, exprOpsB, compOpsB_renComp,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drSendInOracleCtx, b_drSend]
  rfl

private theorem b_drTrSendStageC {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (q Δ qep : ℕ) :
    compOpsB isNoHkdfRaw
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC
        (ℓ := ℓ) (Pt := Pt) P C K decT encT q Δ qep) = true := by
  unfold Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drTrSendStageC
  simp only [compOpsB, compOpsB_wk1Comp, b_drSendStageCallC, Bool.true_and]
  rfl

private theorem b_drChSendStageC {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (q Δ qep : ℕ) :
    compOpsB isNoHkdfRaw
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drChSendStageC
        (ℓ := ℓ) (Pt := Pt) P C K decT encT q Δ qep) = true := by
  unfold Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.drChSendStageC
  simp only [compOpsB, compOpsB_wk1Comp, b_drSendStageCallC, Bool.true_and]
  rfl

private theorem b_dlCoreUnlifted {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (q : ℕ) :
    compOpsB isNoHkdfRaw
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dlCoreUnlifted
        ℓ (Pt := Pt) P C K decT encT q) = true := by
  unfold Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dlCoreUnlifted
    Computational.Proofs.E2E.Dsl.DrSessionSim.drDlArmC
  simp only [compOpsB, b_drRecv]
  rfl

private theorem b_ijCoreUnlifted {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (q qep : ℕ) :
    compOpsB isNoHkdfRaw
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.ijCoreUnlifted
        ℓ (Pt := Pt) P C K decT encT q qep) = true := by
  unfold Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.ijCoreUnlifted
    Computational.Proofs.E2E.Dsl.DrSessionSim.drIjArmC
  simp only [compOpsB, b_drRecv]
  rfl

private theorem exprOps_initKemTrack_start_noHkdf {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (pqrKeyE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
    (hp : ExprOps (fun o => isNoHkdfAtomicOp o = true) pqrKeyE) :
    ExprOps (fun o => isNoHkdfAtomicOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKemFailSessionTrackE2EE pqrKeyE) := by
  simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKemFailSessionTrackE2EE,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKemTrackE2EE,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initV1BraidStE2EE,
    ExprOps, hp]
  repeat' constructor

private theorem exprOps_kemFailTracker_e2e_noHkdf {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (∀ {Γ} (pqrKeyE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) pqrKeyE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.initKemFailSessionTrackAtomicE
          (P := P) (C := C) (K := K) (decT := decT) (encT := encT) pqrKeyE)) ∧
    (∀ (q : ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ}
      (trE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (qBE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (rqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) trE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) qBE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) rqE →
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.stepKemFailSendAtomicC
          (P := P) (C := C) (K := K) (decT := decT) (encT := encT) q (I := I) trE qBE rqE)) ∧
    (∀ (L : ℕ) {Γ}
      (hwE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (qBE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (wE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) hwE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) qBE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) wE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.findRevHonestWireIdxAtomicE
          (P := P) (C := C) (K := K) (decT := decT) (encT := encT) L hwE qBE wE)) ∧
    (∀ (L : ℕ) {Γ}
      (qBE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (jOptE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (rrOptE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (trE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) qBE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) jOptE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) rrOptE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) trE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemOnDeliverPostAtomicE
          (P := P) (C := C) (K := K) (decT := decT) (encT := encT) L qBE jOptE rrOptE trE)) := by
  have hFix : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ}
      (esE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) esE →
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.issue1275FixEsC
          (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.e2eEmbed
            ℓ P C K decT encT) (I := I) esE) := by
    intro ι T I Γ esE hes
    simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.issue1275FixEsC,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.issue1275ScanStepE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.swapChunk64StepC,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.swapPairsStep64E,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.bytes2EqLitE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.boolOrE,
      Expr.v0, Expr.v1, Expr.v2, CompOps, ExprOps, hes]
    repeat' constructor
  have hExch : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ}
      (sE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (rE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) sE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) rE →
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.honestExchangeFailsC
          (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.e2eEmbed
            ℓ P C K decT encT) (I := I) sE rE) := by
    intro ι T I Γ sE rE hsE hrE
    dsimp only [
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.honestExchangeFailsC,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.e2eEmbed,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.embedE2EShape,
      CompOps, ExprOps]
    refine ⟨⟨⟨rfl, hsE⟩, hrE⟩, ?_, trivial, ?_, trivial, ?_, ?_⟩
    · simp [Expr.v0, ExprOps]; repeat' constructor
    · simp [Expr.v1, ExprOps]; repeat' constructor
    · exact hFix _ (by simp [Expr.v0, ExprOps])
    · simp [Expr.v0, Expr.v2, Expr.v3, ExprOps]; repeat' constructor
  have hCand : ∀ {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ'}
      (e1 : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (e2 : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (e3 : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) e1 →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) e2 →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) e3 →
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.nextKemCandC
          (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.e2eEmbed
            ℓ P C K decT encT) (I := I) e1 e2 e3) := by
    intro ι T I Γ' e1 e2 e3 he1 he2 he3
    dsimp only [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.nextKemCandC,
      CompOps, ExprOps]
    refine ⟨⟨he1, he2, he3⟩, ?_, ⟨?_, ⟨?_, trivial, trivial, ⟨hExch _ _ trivial ?_, ?_⟩, trivial⟩,
      trivial⟩, trivial⟩
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_cand,
        Expr.v0, ExprOps]
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_st,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_e,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.boolEqE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.ekSideIsAE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.isHeaderReceivedV1E,
        Expr.v0, ExprOps]
      repeat' constructor
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_c,
        Expr.v0, ExprOps]
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.encRandBvE,
        Expr.v2, ExprOps]
      repeat' constructor
    · simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.encRandBvE,
        Expr.v0, Expr.v1, Expr.v3, ExprOps]
      repeat' constructor
  have hPost : ∀ (q : ℕ) {Γ'}
      (e1 : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (e2 : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (e3 : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (e4 : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) e1 →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) e2 →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) e3 →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) e4 →
      ExprOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepPostKemSendE
          (Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.e2eEmbed
            ℓ P C K decT encT) q e1 e2 e3 e4) := by
    intro q Γ' e1 e2 e3 e4 he1 he2 he3 he4
    simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepPostKemSendE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trMk,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_e,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_c,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_st,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_sentB,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_sendCtr,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pSet,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.nextKemCoinsE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.isKeysUnsampledV1E,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.isHeaderReceivedV1E,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.encRandBvE,
      Expr.v0, Expr.v1, Expr.v2, ExprOps, he1, he2, he3, he4]
    repeat' constructor
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ pqrKeyE hpqr
    simp [Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.initKemFailSessionTrackAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.initKemFailSessionTrackE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.initKemFailTrackE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.initV1BraidStE,
      Expr.v0, ExprOps, hpqr]
    repeat' constructor
  · intro q ι T I Γ trE qBE rqE htr hqB hrq
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.stepKemFailSendAtomicC,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepKemFailSendC,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepKemFailSendPairC,
      CompOps, ExprOps]
    refine ⟨⟨⟨htr, hqB, hrq⟩, hCand _ _ _ trivial trivial trivial,
      hPost q _ _ _ _ trivial trivial trivial trivial⟩, ?_⟩
    simp [Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trCandIsSomeE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_cand,
      Expr.v0, ExprOps]
  · intro L Γ hwE qBE wE hhw hqB hw
    simp [Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.findRevHonestWireIdxAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.findRevHonestWireIdxE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.boolEqE,
      Expr.v0, Expr.v1, Expr.v2, ExprOps, hhw, hqB, hw]
    repeat' constructor
  · intro L Γ qBE jOptE rrOptE trE hqB hj hrr htr
    simp [Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemOnDeliverPostAtomicE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.kemOnDeliverPostE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.stepKemFailDeliverE,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.listNthOptB,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.b64Take48ToB32E,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_sentB,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_st,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_e,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.trE_c,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pGet,
      Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.pSet,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, ExprOps, hqB, hj, hrr, htr]
    repeat' constructor

private theorem compOps_haltedStepLocalSmGenC_noHkdf (S : Setup) {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt)
        (.list (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.atomicSmQT ℓ Pt))
    (hσH : ExprOps (fun o => isNoHkdfAtomicOp o = true) σHE)
    (hidx : ExprOps (fun o => isNoHkdfAtomicOp o = true) idxE)
    (hsq : ExprOps (fun o => isNoHkdfAtomicOp o = true) sqE) :
    CompOps (fun o => isNoHkdfAtomicOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC
        (S := S)
        (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt)
          ℓ P C K decT encT)
        I₀ hsmp b qStart qInst qep σHE idxE sqE) := by
  obtain ⟨hInitTr, hStepSend, hFindW, hPostDel⟩ :=
    exprOps_kemFailTracker_e2e_noHkdf (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT)
  have hSendBody : ∀ (q : ℕ) {Δctx},
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.finishHaltedSendBodyC
          (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I₀ q (Δctx := Δctx)) := by
    intro q Δctx
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.finishHaltedSendBodyC,
      CompOps, ExprOps]
    refine ⟨trivial, ?_, hStepSend q _ _ _ trivial trivial trivial, trivial, ?_, ?_⟩
    · simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.smRWireAtomicE, Expr.v0, ExprOps]
    · simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.smRWireAtomicE,
        Expr.v0, Expr.v2, ExprOps]
    · simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.smRWireAtomicE,
        Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.prependHonestWireAtomicE,
        Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.prependHonestWireE,
        Expr.v0, Expr.v1, Expr.v2, ExprOps]
  have hTr : ∀ (q qep' : ℕ) {Γ'}
      (gE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (sE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (aE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) gE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) sE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) aE →
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC
          I₀ hsmp q qep' gE sE aE) := by
    intro q qep' Γ' gE sE aE hg hs ha
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrArmC, CompOps, ExprOps]
    exact ⟨⟨hg, hs, ha⟩,
      compOps_appLiftC_noHkdf I₀ hsmp _ _ ⟨trivial, trivial⟩ (b_drTrSendStageC q _ qep'),
      ⟨trivial, trivial, trivial, trivial⟩, hSendBody q⟩
  have hCh : ∀ (q qep' : ℕ) {Γ'}
      (gE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (sE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (aE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) gE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) sE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) aE →
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC
          I₀ hsmp q qep' gE sE aE) := by
    intro q qep' Γ' gE sE aE hg hs ha
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChArmC, CompOps, ExprOps]
    exact ⟨⟨hg, hs, ha⟩,
      compOps_appLiftC_noHkdf I₀ hsmp _ _ ⟨trivial, trivial⟩ (b_drChSendStageC q _ qep'),
      ⟨trivial, trivial, trivial, trivial⟩, hSendBody q⟩
  have hRecv : ∀ (q qep' : ℕ) {Γ'}
      (gE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (sE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _)
      (tE : Expr (atomicE2EOps ℓ P C K decT encT) Γ' _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) gE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) sE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) tE →
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrRecvTailC
          I₀ hsmp q qep' gE sE tE) := by
    intro q qep' Γ' gE sE tE hg hs ht
    have hCoinDl := compOps_liftE2ECoinComp_noHkdf I₀ hsmp
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dlCoreUnlifted
        ℓ (Pt := Pt) P C K decT encT q)
      (compOps_of_compOpsB isNoHkdfRaw _ (b_dlCoreUnlifted q))
    have hCoinIj := compOps_liftE2ECoinComp_noHkdf I₀ hsmp
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.ijCoreUnlifted
        ℓ (Pt := Pt) P C K decT encT q qep')
      (compOps_of_compOpsB isNoHkdfRaw _ (b_ijCoreUnlifted q qep'))
    have hCoinCr := compOps_liftE2ECoinComp_noHkdf I₀ hsmp
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.crCoreUnlifted
        ℓ (Pt := Pt) P C K decT encT q)
      (compOps_of_compOpsB isNoHkdfRaw _ rfl)
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrRecvTailC,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrDlArmC,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrIjArmC,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrCrArmC,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedDlCore,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedIjCore,
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedCrCore,
      CompOps, ExprOps]
    refine ⟨⟨⟨hg, hs⟩, ht⟩, trivial,
      ⟨⟨trivial, trivial, trivial⟩, hFindW q _ _ _ trivial trivial trivial,
        ⟨⟨trivial, trivial⟩, ?_, trivial, ?_, ?_, trivial, (compOps_renComp_noHkdf _ _).2 hCoinDl⟩,
        trivial, trivial, hPostDel q _ _ _ _ trivial trivial trivial trivial, trivial⟩,
      trivial,
      ⟨⟨trivial, trivial, trivial⟩,
        ⟨⟨trivial, trivial⟩, ?_, trivial, ?_, ?_, ?_, trivial, (compOps_renComp_noHkdf _ _).2 hCoinIj⟩,
        trivial, trivial, trivial⟩,
      ⟨⟨trivial, trivial, trivial⟩,
        ⟨⟨trivial, trivial⟩, ?_, trivial, ?_, ?_, ?_, trivial, (compOps_renComp_noHkdf _ _).2 hCoinCr⟩,
        trivial, trivial, trivial⟩⟩
    all_goals
      simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dummySmQE,
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR1E,
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR2E,
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR3E,
        Expr.v0, ExprOps]
  have hInitZero : ∀ {Γ'}, ExprOps (fun o => isNoHkdfAtomicOp o = true)
      ((Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt)
        ℓ P C K decT encT).initTrackZeroE (Γ := Γ')) := by
    intro Γ'
    apply hInitTr
    simp [ExprOps]
    repeat' constructor
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC,
    Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, CompOps, ExprOps]
  refine ⟨⟨hσH, hidx, hsq⟩,
    exprOps_appLiftE_noHkdf _ _ ⟨trivial, trivial⟩ rfl,
    trivial, ⟨trivial, trivial, trivial⟩,
    ⟨?_, hInitZero, trivial⟩,
    ⟨trivial, hTr _ _ _ _ _ trivial trivial trivial,
      trivial, hCh _ _ _ _ _ trivial trivial trivial,
      hRecv _ _ _ _ _ trivial trivial trivial⟩,
    trivial,
    exprOps_appLiftE_noHkdf _ _ ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ rfl,
    ?_⟩
  · simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.atomicListGetOptE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, ExprOps]
  · simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.atomicListSetE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, ExprOps]

/-- **`RedOps isNoHkdfAtomicOp` on `(redsHalted ...).kindRed`**: the halted `KeyInd` reduction
never invokes `E2ECryptoOp.hkdfDerive96` in any phase (`init`, `handle`, or `finish`). -/
private theorem redsHalted_kindRed_noHkdf {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    RedOps (fun o => isNoHkdfAtomicOp o = true)
      (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed := by
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  have hInit : ∀ {Γ}, CompOps (fun o => isNoHkdfAtomicOp o = true)
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Γ := Γ)) := by
    intro Γ
    simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.emptyDrvStateAtomicE,
      CompOps, ExprOps]
  have hFinSpk : ∀ {Γ}
      (bmE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (sidE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (kr1E kr2E : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (acE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) bmE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) σHE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) sidE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) kr1E →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) kr2E →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) acE →
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedC
          (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          b_on qStart bmE σHE sidE kr1E kr2E acE) := by
    intro Γ bmE σHE sidE kr1E kr2E acE hbm hσH hsid hkr1 hkr2 hac
    dsimp only [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedC,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedE,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.wk1E, CompOps, ExprOps]
    refine ⟨hσH, exprOps_liftLet1E_noHkdf _ _
      ⟨(Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 hbm, trivial,
        (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 hsid,
        (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 hkr1,
        (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 hkr2,
        (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 hac⟩ rfl,
      trivial, ⟨trivial, trivial, trivial⟩, trivial, ⟨trivial, trivial, trivial⟩,
      trivial, trivial, ?_⟩
    exact ⟨trivial, exprOps_initKemTrack_start_noHkdf _ trivial, trivial⟩
  have hStepSm : ∀ {Γ}
      (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _)
      (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ _),
      ExprOps (fun o => isNoHkdfAtomicOp o = true) σHE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) idxE →
      ExprOps (fun o => isNoHkdfAtomicOp o = true) sqE →
      CompOps (fun o => isNoHkdfAtomicOp o = true)
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC
          (S := S)
          (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt)
            ℓ P C K decT encT)
          (e2eKeyIndTargetIface S ℓ Pt) rfl b_on qStart qInst qep σHE idxE sqE) :=
    fun σHE idxE sqE hσH hidx hsq =>
      compOps_haltedStepLocalSmGenC_noHkdf S (e2eKeyIndTargetIface S ℓ Pt) rfl
        b_on qStart qInst qep σHE idxE sqE hσH hidx hsq
  refine ⟨?_, ?_, ?_⟩
  · simp [redsHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted,
      Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
      Expr.v0, CompOps, ExprOps, hInit]
  · dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted,
      Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted,
      Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC,
      Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, CompOps, ExprOps]
    refine ⟨trivial,
      ⟨trivial,
        ⟨?_, ⟨trivial, trivial, ?_, trivial⟩, ⟨trivial, trivial⟩⟩,
        ⟨⟨⟨trivial, trivial⟩,
          ?_, ⟨trivial, trivial⟩, ?_, ?_,
          ⟨?_, trivial,
          hFinSpk _ _ _ _ _ _ ?_ trivial trivial trivial trivial trivial⟩,
          ⟨trivial, trivial⟩⟩,
          trivial, trivial⟩⟩,
      hStepSm _ _ _ trivial trivial trivial, trivial, trivial⟩
    · unfold Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.kiQueryOkClampedE
        Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.kiQueryOkE
      exact exprOps_liftLet1E_noHkdf _ _ ⟨trivial, trivial⟩ rfl
    · unfold Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.mirrorClampedE
      exact exprOps_liftLet1E_noHkdf _ _ ⟨trivial, trivial, trivial⟩ rfl
    · unfold Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.prepStartSpkClampedE
      exact exprOps_liftLet1E_noHkdf _ _ ⟨trivial, trivial⟩ rfl
    · simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, ExprOps]
    · simp [Computational.Proofs.E2E.Dsl.KindRedHalted.krIsDrKeyRespAtomicE, Expr.v0, ExprOps]
    · simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE, ExprOps]
    · simp [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvBitE, ExprOps]
  · dsimp only [redsHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted,
      Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindClampedE,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindE,
      Expr.v0, Expr.v1, CompOps, ExprOps]
    exact exprOps_liftLet1E_noHkdf _ _ ⟨trivial, trivial⟩ rfl

private theorem pureKindRedOf_queriesIn_activeNoHkdf (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (R_orig : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (hNoH : RedOps (fun o => isNoHkdfAtomicOp o = true) R_orig) :
    RedQueriesIn e2eActiveTagNoHkdf
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.pureKindRedOf S ℓ Pt MP w hw R_orig) := by
  let R₀ : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool :=
    reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) R_orig
  have hMono : ∀ o, isNoHkdfAtomicOp o = true →
      ∀ (h : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true),
        (@e2eActiveTagNoHkdf ℓ Pt _ (keyIndSpec S) MP
          (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw))
          (.inl (.inl ⟨o, h⟩)) := fun _ ho _ => ho
  have hRe : RedOps (fun o =>
      ∀ (h : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true),
        (@e2eActiveTagNoHkdf ℓ Pt _ (keyIndSpec S) MP
          (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw))
          (.inl (.inl ⟨o, h⟩))) R₀ :=
    ⟨Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono hMono _
        ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC
          (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) _ R_orig.init).2 hNoH.1),
      Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono hMono _
        ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC
          (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) _ R_orig.handle).2 hNoH.2.1),
      Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono hMono _
        ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC
          (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) _ R_orig.finish).2 hNoH.2.2)⟩
  have hOrig : RedQueriesIn (fun _ => True) R₀ :=
    ⟨Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true _,
      Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true _,
      Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true _⟩
  have hInl := Computational.Proofs.WordRAM.Compile.LiftOpsOn.redQueriesIn_inlRed _
    (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (keyIndSpec S)) _
    (Computational.Proofs.WordRAM.Compile.LiftOpsOn.redQueriesIn_liftRed
      (I := Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (Emb := Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
      (tbl := Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (stbl := Computational.Proofs.ReductionDsl.OpQuerySess.noStbl
        (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw))
      (fun _ hs => nomatch hs) R₀ hRe hOrig)
  unfold Computational.Proofs.WordRAM.Form1.Composition.Inst1.pureKindRedOf
  have hP := Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.queriesIn_pureifyRed _
    (Computational.Proofs.WordRAM.Form1.Composition.Inst1.redOps_isPure_liftRestRed
      ℓ Pt (keyIndSpec S) MP R₀)
    hInl.init hInl.handle hInl.finish
  exact ⟨hP.1, hP.2.1, hP.2.2⟩

private theorem haltedPureKindRedSat_queriesIn_activeNoHkdf {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    RedQueriesIn e2eActiveTagNoHkdf
      (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst) := by
  rw [haltedPureKindRedSat,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.redQueriesIn_withCodecSat_iff]
  exact pureKindRedOf_queriesIn_activeNoHkdf S ℓ Pt MP w (hwPos hw)
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).kindRed
    (redsHalted_kindRed_noHkdf S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst)

private theorem compKindIso_toQ_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    (g : (compKindIface S ℓ Pt MP w hw0).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw0).dom g).denote)
    (hAct : e2eActiveTag g) (hNoH : e2eActiveTagNoHkdf g)
    (mp : (MPrimGA ℓ Pt).Domain)
    (hq : (compKindIso S ℓ Pt MP w hw0).toQ ⟨g, x⟩ = .inl mp) :
    isSharedRoNoHkdfSafeMPrimQuery mp = true := by
  dsimp only [compKindIso, compKindBij,
    Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eWireBij,
    Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2ePrimBij,
    Computational.Proofs.WordRAM.Session.WireBijIso.WireIso.ofBij,
    Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift] at hq
  rcases g with (⟨o, ho⟩ | ⟨_, hs⟩ | tg) | r
  · rcases o with (o | o) | (o | o) | (o | o | o)
    · cases ho
    · cases o <;> cases hq <;> rfl
    · cases o; cases hq; rfl
    · cases o; cases hq; rfl
    · cases o with
      | hmacSha256Op _ => cases hAct
      | _ => cases hq; rfl
    · cases o <;> cases hq <;> rfl
    · cases o with
      | hkdfDerive96 => cases hNoH
      | _ => cases hq; rfl
  · exact False.elim hAct
  · cases hq
  · exact False.elim hAct

private theorem noMPrimHkdfFree_simulateQ_of_allWireQueriesIn
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (compKindIface S ℓ Pt MP w hw0)) α)
    (hW1 : AllWireQueriesIn e2eActiveTag oa)
    (hW2 : AllWireQueriesIn e2eActiveTagNoHkdf oa) :
    NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ
        (compKindIso S ℓ Pt MP w hw0).impl) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure]
    exact noMPrimHkdfFree_pure a
  | query_bind t mx ih =>
    simp only [AllWireQueriesIn, construct_query_bind] at hW1 hW2
    rw [simulateQ_query_bind, noMPrimHkdfFree_bind_iff]
    refine ⟨?_, fun y _ => ih y
      (by rcases t with u | gx; exact hW1 y; exact hW1.2 y)
      (by rcases t with u | gx; exact hW2 y; exact hW2.2 y)⟩
    simp only [OracleQuery.input_query, monadLift_self, QueryImpl.apply_compose]
    rcases t with u | ⟨g, x⟩
    · rw [WireIso.impl_inl]
      change NoMPrimHkdfFree
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u))))
      rw [simulateQ_query]
      simp only [OracleQuery.input_query, restrictAnsAt]
      change NoMPrimHkdfFree
        ((query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inl u)) >>= pure)
      rw [noMPrimHkdfFree_query_bind_iff]
      exact fun _ => noMPrimHkdfFree_pure _
    · rw [WireIso.impl_inr, simulateQ_map, noMPrimHkdfFree_map_iff]
      change NoMPrimHkdfFree
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
            (.inr ((compKindIso S ℓ Pt MP w hw0).toQ ⟨g, x⟩)))))
      rw [simulateQ_query]
      simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
      dsimp only [restrictAnsAt]
      rw [noMPrimHkdfFree_map_iff]
      change NoMPrimHkdfFree
        (((query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inr ((compKindIso S ℓ Pt MP w hw0).toQ ⟨g, x⟩)) :
            OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) _) >>=
          pure))
      rw [noMPrimHkdfFree_query_bind_iff]
      cases hq : (compKindIso S ℓ Pt MP w hw0).toQ ⟨g, x⟩ with
      | inr kq => exact fun _ => noMPrimHkdfFree_pure _
      | inl mp =>
        exact ⟨compKindIso_toQ_safe g x hW1.1 hW2.1 mp hq, fun _ => noMPrimHkdfFree_pure _⟩

private theorem noMPrimHkdfFree_of_coup {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {α β : Type} {Rel : α → β → Prop}
    {x : OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) α}
    {y : OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) β}
    (hC : Coup Rel (OptionT.lift x) (OptionT.lift y))
    (hy : NoMPrimHkdfFree y) :
    NoMPrimHkdfFree x := by
  obtain ⟨J, h1, h2, _⟩ := hC
  have h1' : Option.map Prod.fst <$> J.run = Option.some <$> x := by
    have := congrArg OptionT.run h1
    simpa [OptionT.run_map, OptionT.lift] using this
  have h2' : Option.map Prod.snd <$> J.run = Option.some <$> y := by
    have := congrArg OptionT.run h2
    simpa [OptionT.run_map, OptionT.lift] using this
  have hJ : NoMPrimHkdfFree J.run :=
    (noMPrimHkdfFree_map_iff _ _).1 (h2'.symm ▸ (noMPrimHkdfFree_map_iff _ _).2 hy)
  exact (noMPrimHkdfFree_map_iff _ _).1 (h1' ▸ (noMPrimHkdfFree_map_iff _ _).2 hJ)

private theorem noMPrimHkdfFree_of_phaseOK {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {A : AnsPred (compKindIface S ℓ Pt MP w hw0)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw0) Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A p fuel snap bs cm ρ m Rel)
    (hQ1 : QueriesIn e2eActiveTag cm) (hQ2 : QueriesIn e2eActiveTagNoHkdf cm)
    (hAns : AnswersIn (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ
      (compKindIso S ℓ Pt MP w hw0).impl) A) :
    NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
      (MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
        p fuel snap bs)) := by
  let eW := compKindIso S ℓ Pt MP w hw0
  let impl := restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ eW.impl
  have hC := Computational.Proofs.WordRAM.Compile.Transducer.phaseOK_coup
    w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A p fuel snap bs cm ρ m Rel hOK impl hAns
  rw [Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl] at hC
  have hWire : NoMPrimHkdfFree (simulateQ impl (m <$> wireEval cm ρ)) := by
    rw [simulateQ_map, noMPrimHkdfFree_map_iff]
    exact noMPrimHkdfFree_simulateQ_of_allWireQueriesIn ansB _
      (wireEval_allWireQueriesIn cm ρ hQ1) (wireEval_allWireQueriesIn cm ρ hQ2)
  have hPhase := noMPrimHkdfFree_of_coup hC hWire
  rwa [Computational.Proofs.WordRAM.Session.WireTransport.evalRAMPhase_transport eW,
    ← QueryImpl.simulateQ_compose]

private theorem noMPrimHkdfFree_of_phaseOKG {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {A : AnsPred (compKindIface S ℓ Pt MP w hw0)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw0) Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hOK : PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A p fuel snap bs cm ρ m Rel)
    (hQ1 : QueriesIn e2eActiveTag cm) (hQ2 : QueriesIn e2eActiveTagNoHkdf cm)
    (hAns : AnswersIn (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ
      (compKindIso S ℓ Pt MP w hw0).impl) A) :
    NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
      (MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
        p fuel snap bs)) := by
  let eW := compKindIso S ℓ Pt MP w hw0
  let impl := restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ eW.impl
  have hC := Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_coup
    w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A p fuel snap bs cm ρ m Rel hOK impl hAns
  rw [Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl] at hC
  have hWire : NoMPrimHkdfFree (simulateQ impl (m <$> wireEval cm ρ)) := by
    rw [simulateQ_map, noMPrimHkdfFree_map_iff]
    exact noMPrimHkdfFree_simulateQ_of_allWireQueriesIn ansB _
      (wireEval_allWireQueriesIn cm ρ hQ1) (wireEval_allWireQueriesIn cm ρ hQ2)
  have hPhase := noMPrimHkdfFree_of_coup hC hWire
  rwa [Computational.Proofs.WordRAM.Session.WireTransport.evalRAMPhase_transport eW,
    ← QueryImpl.simulateQ_compose]

private theorem kindRedCode_noHkdf_of_red1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (w nIO qTot cnt0 cnt1 : ℕ) (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (Rk : CostedReduction (atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0) (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (hOps : RedOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk)
    (hU : RedQueriesIn e2eActiveTag Rk)
    (hUNoH : RedQueriesIn e2eActiveTagNoHkdf Rk)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (extraTbl_ok : ExtraPureMFTblOK ℓ w extraTbl)
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _) A 35 e2eActiveTag qc)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (hAns : AnswersIn (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ
      (compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw0).impl) A)
    (rc : RedCode) (f0 f1 : ℕ)
    (InvN : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop)
    (Reach : ℕ → Rk.σ.denote → Prop)
    (fS : (BhG S ℓ).Domain → ℕ)
    (XS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (xb_step : CompXB A (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc) Rk.handle XS)
    (hReach :
      let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      (∀ v ∈ gsupp J A (wireEval Rk.init (.cons () .nil)), Reach qTot v.2) ∧
      (∀ m s, m < qTot → Reach (m + 1) s → ∀ t, Q_in t →
        ∀ v ∈ gsupp J A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach m v.2))
    (hSim :
      let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc
      let ws := kindWire S ℓ Pt
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      (∃ XI, CompXB A E EC Rk.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax) ∧
      (∃ XF0, CompXB A E EC Rk.finish XF0 ∧
        ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
          XF0 (.cons s (.cons bOut .nil)) ≤ rc.fin.xMax) ∧
      (compReq E EC Rk.init ≤ rc.init.room ∧
        compReq E EC Rk.handle ≤ rc.step.room ∧
        compReq E EC Rk.finish ≤ rc.fin.room) ∧
      (compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.init (.cons () .nil) ∧
        (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
          compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.finish (.cons s (.cons bOut .nil)))) ∧
      (∀ t, Q_in t → fS t ≤ stepFuel w (phaseFuel 35 rc.step Rk.handle) [f0, f1] ws.game t) ∧
      DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init
        (compilePhase w E EC rc.init Rk.init) (compLen E EC Rk.init)
        (35 * Rk.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode ())
        (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
        (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) ∧
      (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
        rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
            XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ fS t ∧
          DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.step
            (compilePhase w E EC rc.step Rk.handle) (compLen E EC Rk.handle)
            (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
              XS (.cons s (.cons (Cd.qenc t) .nil)))
            snap (ws.game.encQ t) Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) id
            (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w hw0 Rk t (InvN m))) ∧
      (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A rc.fin
          (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish)
          (35 * Rk.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut) Rk.finish
          (.cons s (.cons bOut .nil)) id
          (fun p o => ws.cOut.decodeOut p.1 = o))) :
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    let R_kind := zeroStepAtZero qTot R_base
    KindNoHkdfChain (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 ansB R_kind := by
  intro E EC R_base R_kind
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0
  let eW := compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw0
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let implB := restrictAnsAt (spec := W_chal) ansB
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
    extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) A hw64 rfl
  have hGen := gen_of_concreteOn_ops E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0)
    qc e2eActiveTag Rk hExtOn hSampOK qc_ok hOps hU (le_refl 35) hwB
  have genStepL := concreteCompileComp_okAtL_on E
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc e2eActiveTag hExtOn hSampOK qc_ok
    (le_refl 35) hwB xb_step hOps.2.1 hU.handle
  obtain ⟨hRinit, hRstep⟩ := hReach
  obtain ⟨⟨XI, hXI, bXI⟩, ⟨XF0, hXF0, bXF0⟩, ⟨reqI, reqS, reqF⟩,
    ⟨fitsI, fitsS, fitsF⟩, hfS, dsInit, dsStep, dsFin⟩ := hSim
  have hInitOK : PhaseOK w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R_base.initP R_base.tInit
      (RAMSnapshot.empty numRegs) ((kindWire S ℓ Pt).cIn.encode ()) Rk.init (.cons () .nil) id
      (fun p q => (kindWire S ℓ Pt).cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) :=
    phaseOK_of_genOKC (hGen.init hXI) rc.init reqI _ _ _ bXI _ _ dsInit fitsI
  have hStepOK_canon : ∀ m t snap s, m < qTot → (BitCodec.encode t).length ≤ nIO →
      InvN (m + 1) snap s → Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R_base.handleP (fS t)
        snap ((kindWire S ℓ Pt).game.encQ t) Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w hw0 Rk t (InvN m)) := by
    intro m t snap s hm ht hI hR
    obtain ⟨hfle, hds⟩ := dsStep m t snap s ht hm hI hR
    exact phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A _ hfle _ _ _ _ _ _
      (phaseOKG_of_genOKCF genStepL rc.step reqS snap ((kindWire S ℓ Pt).game.encQ t) _ _ le_rfl
        id _ hds (fitsS m t snap s ht hm hI hR))
  have hFinOK : ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R_base.finishP R_base.tFin snap
        ((kindWire S ℓ Pt).cAOut.encode bOut) Rk.finish (.cons s (.cons bOut .nil)) id
        (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o) :=
    fun m snap s bOut hm hI hR =>
      phaseOKG_of_genOKC (hGen.finish hXF0) rc.fin reqF _ _ _ (bXF0 m snap s bOut hm hI hR) _ _
        (dsFin m snap s bOut hm hI hR) (fitsF m snap s bOut hm hI hR)
  have hLoop : ∀ (fuel k0 k1 : ℕ) (snap : RAMSnapshot numRegs) (s : Rk.σ.denote),
      fuel ≤ qTot → InvN fuel snap s → Reach fuel s →
      KindNoHkdfLoop S ℓ w nIO ansB R_base fuel k0 k1 snap := by
    intro fuel
    induction fuel with
    | zero =>
      intro k0 k1 snap s hle hI hR bOut
      exact noMPrimHkdfFree_of_phaseOKG (hFinOK 0 snap s bOut hle hI hR) hU.finish hUNoH.finish hAns
    | succ m ih =>
      intro k0 k1 snap s hle hI hR
      refine ⟨fun bOut =>
        noMPrimHkdfFree_of_phaseOKG (hFinOK (m + 1) snap s bOut hle hI hR) hU.finish hUNoH.finish hAns,
        fun gq hlen _ => ?_⟩
      have hStepM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
        R_base.handleP (hfS gq hlen) snap ((kindWire S ℓ Pt).game.encQ gq) Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) id
        (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w hw0 Rk gq (InvN m))
        (hStepOK_canon m gq snap s (by omega) hlen hI hR)
      refine ⟨noMPrimHkdfFree_of_phaseOKG hStepM hU.handle hUNoH.handle hAns, fun pair hpair => ?_⟩
      obtain ⟨v, hvG, _, hRel⟩ := phaseOKG_support_of_answersIn eW w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) A R_base.handleP _ snap (BitCodec.encode gq) Rk.handle _
        id _ hStepM implB hAns pair hpair
      have hRm : Reach m v.2 := hRstep m s (by omega) hR gq hlen v hvG
      exact ih _ _ pair.2 v.2 (by omega) hRel.2.2.2.2.2 hRm
  have hBaseChain : KindNoHkdfChain S ℓ w nIO qTot cnt0 cnt1 ansB R_base := by
    refine ⟨noMPrimHkdfFree_of_phaseOK hInitOK hU.init hUNoH.init hAns, fun p₀ hp₀ => ?_⟩
    obtain ⟨v₀, hv₀G, _, _, hI₀⟩ := phaseOK_support_of_answersIn eW w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _) A R_base.initP R_base.tInit (RAMSnapshot.empty numRegs)
      (BitCodec.encode ()) Rk.init (.cons () .nil) id _ hInitOK implB hAns p₀ hp₀
    exact hLoop qTot cnt0 cnt1 p₀.2 v₀.2 le_rfl hI₀ (hRinit v₀ hv₀G)
  rcases Nat.eq_zero_or_pos qTot with hq0 | hqPos
  · subst hq0
    dsimp only [R_kind, zeroStepAtZero, ↓reduceIte, KindNoHkdfChain, KindNoHkdfLoop]
    exact hBaseChain
  · have hRkEq : R_kind = R_base := by
      simp [R_kind, zeroStepAtZero, Nat.ne_of_gt hqPos]
    rwa [hRkEq]

/-- **`KindNoHkdfChain` for `haltedKindWideTransducer` (`haltedKindWideTransducer_noHkdf`):**
every phase (`initP`, `handleP`, `finishP`) of `R_kind := haltedKindWideTransducer ... res`
along reachable short-answer executions under `kindNoHkdfAnsBudget S ℓ` emits zero
`PrimQuery.hkdfDerive96` queries. -/
theorem haltedKindWideTransducer_noHkdf {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin) qcs) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin) qcs res
    KindNoHkdfChain (Pt := Pt) S ℓ w nIO qTot (cnt 0) (cnt 1)
      (kindNoHkdfAnsBudget S ℓ) R_kind := by
  intro nIO qDR qTot cnt R_kind
  let qInst := Finset.sup (Finset.range qStart) qs
  let hw0 : 0 < w := hwPos hWin
  let MP_args := mpArgsOfBundle MP
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  let eW := compKindIso S ℓ Pt MP_args w hw0
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansB := kindNoHkdfAnsBudget (Pt := Pt) S ℓ
  have hAns : AnswersIn (restrictAnsAt (spec := W_chal) ansB ∘ₛ eW.impl) qcs.A := by
    intro g x y hy
    rw [QueryImpl.apply_compose] at hy
    simp only [WireIso.impl_inr, simulateQ_map, support_map, Set.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    change u ∈ support (simulateQ (restrictAnsAt (spec := W_chal) ansB)
      (liftM (OracleSpec.query (spec := unifSpec + W_chal) (.inr (eW.toQ ⟨g, x⟩))))) at hu
    rw [simulateQ_query] at hu
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map, restrictAnsAt,
      support_map, Set.mem_image] at hu
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := hu
    let a' : (MPrimG ℓ Pt + keyIndSpec S) ((compKindBij S ℓ Pt MP_args w hw0).toQ g x) := a
    have hShortTight : ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S)
        (ansBudgetSum (W₂ := keyIndSpec S)
          (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprimTightBudget ℓ)
          (keyIndAnsBudget S))
        ((compKindBij S ℓ Pt MP_args w hw0).toQ g x)
        ((compKindBij S ℓ Pt MP_args w hw0).ansFwd g x
          ((compKindBij S ℓ Pt MP_args w hw0).ansBack g x a')) := by
      rw [(compKindBij S ℓ Pt MP_args w hw0).fwd_back g x a']
      exact Nat.le_trans ha (Nat.add_le_add_left (kindNoHkdfAnsBudget_le_tight _) _)
    exact qcs.A_of_shortAnsAt (nine_ell_add_23_le_sessionIOBound ℓ qep n) g x _ hShortTight
  exact kindRedCode_noHkdf_of_red1 S ℓ MP w nIO qTot (cnt 0) (cnt 1) hw0 hWin.1 hWin.2 Rk
    (haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hW)
    (haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst)
    (haltedPureKindRedSat_queriesIn_activeNoHkdf S ℓ MP_args qep w hWin b qStart qDR qInst)
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A qcs.qc_ok ansB hAns
    res.rc res.f0 res.f1 res.InvN res.Reach res.fS res.XS res.xb_step res.reach_ok res.phases_sim

end KindNoHkdf

end Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
