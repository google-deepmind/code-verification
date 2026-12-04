/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations  -- proof-setup: allow-public-import (statements mention KindP6Obligations)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base  -- proof-setup: allow-public-import (statements mention compKindQueryCodecSpec17 / ModelAdvKLink leaf)
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts  -- proof-setup: allow-public-import (statements mention KindStepAnsReachSem)
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindQFit

/-!
# #66 P6 Assembly Skeleton (`HaltedKindP6Close`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only, no option raises).
Assembles `HaltedKindRedCodeResidualWide` at `rc := kindNatRC` from the landed providers
(`HaltedKindCostInst`, `HaltedKindReachInst`, `HaltedKindNatRCCaps`, `HaltedKindPhaseSimIF`)
plus the open obligations bundled in `HaltedKindP6Obligations.KindP6Obligations`, then closes
the ledger leaf `ModelAdvKLink.CompiledHaltedKindForNative S ℓ` through
`AutoCompHaltedKindP6Base.compiledHaltedKindForNative_of_holes17_modelAdvKLink`.

Landed instance: `cP := kindNatCP`, `B_orig := 60500`, `cXF := 250`, `cX_unif := 60750`,
`cW_unif := 535`, `c0_unif := 0`, `f0/f1 := kindF0/kindF1`, `XF := kindXFw`, `Xa/Xb := kindXa/kindXb`,
`kF := 2`, `kF0 := 0`, `kA := 533`, `kB := 450`, `cInit… := cInitK/wInitK/cFinK/wFinK/cStepKK/wStepKK`,
`InvN := kindInvN`, `Reach := kindReach`, `fS := kindFS`, `XS := exactX qcs.A E EC Rk.handle`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer
  OracleRangeCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer ansBudgetSum ramRunHaltsAt
  ramTime restrictAnsAt runnerIOK specAnsAt stepFuel)
open _root_.MainSecurity.RAMBound (RAMKindBudget RAMKindBudget2 ramKindIO ramQueryIOK ramTime0
  ramTimeK)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp CostedReduction Env Expr GameCodec Iface Ops
  Sig TwoStageCostedReduction Ty atomicPureOps atomicSig bits consumeFirstML e2eKeyIndTargetIface
  findML anyML foldML iterM mapML prefixCtxT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup
  keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhClassifyTarget bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit
  bhE2ECostBudgetByKindN bhKindCounts bhQueryKind e2eTargetGameCodec)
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
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK RedCode compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries DesSerOKG PhaseOKG compileRedB
  compileRedB_tFin compileRedB_tInit phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (answersInOpt_liftImpl compileRed2B
  compileRed2B_tCD compileRed2B_tFin compileRed2B_tInit compileRed2B_tRes)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX exactX_le_dynX_size)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW SampL SampR SampW
  concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (atomicEncodeSessionRecordTbl
  atomicEncodeSessionRecordTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl atomicLitTbl_tblBnd)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_bnd0 spqrStateSplitOp spqrStateSplitOp_OK spqrStateSplitOp_genW_193
  spqrStateSplitOp_len_le spqrStateSplitOp_req_le)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard gsupp numRegs
  opFitsK wireCoins wireEval wireSpec)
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
open Computational.Proofs.WordRAM.Form1.BlobLenLe (CallLe bigW dynX_le_compSum_opCharge
  ioW_le_opCapL opCapL)
open Computational.Proofs.WordRAM.Form1.ByteRange (RX aExpr_calls)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpGuardCap
  prefixLiftAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
  (CompiledHaltedKindForNative)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn compCostAtL
  compFullEMF_extBounds_193 concreteCompileComp_okAtL_on gen2_of_concreteOn_ops
  gen_of_concreteOn_ops haltedPureKindRedCd_perKind_cost_le haltedPureKindRedCd_size_and_nodes_le
  haltedPureKindRedCd_time_le_modelRAMTime_sessionIO haltedPurePrefixRed2Cd_perKind_cost_le
  haltedPurePrefixRed2Cd_size_and_nodes_le haltedPurePrefixRed2Cd_time_le_modelRAMTime_sessionIO
  five12_le_sessionIOBound nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindChainWithin
  KindLoopWithin KindObsChain KindObsLoop KindStepRelCanon PreRelCanon PreRelPaused
  RAMPhaseMPrimCountAt answersIn_restrictHonest_comp haltedPureKindRedSat_eq_cd
  haltedPurePrefixRed2Sat_eq_cd mpArgsOfBundle phaseOKG_mono_rel phaseOKG_support_of_answersIn
  phaseOK_support_of_answersIn ramPhaseHaltsAt_mono ramPhaseHaltsAt_of_stepAt
  ramPhaseHaltsStepAt_mono redsHalted_kindRed_unlifted_costs_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (haltedKindKernel_eqOnAnsAt
  haltedKindResamp_spec haltedPrefixKernel_qb_and_joint haltedPurePrefixRed2Sat_stateDflt
  simMPrimAdv_eq_sim)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active
  haltedPurePrefixRed2Sat haltedPurePrefixRed2Sat_opSize_le_cap
  haltedPurePrefixRed2Sat_queriesIn_active haltedPurePrefixRed2Sat_totalCost_le
  nInst_succ_le_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  PrefixLiftQueryCodecSpec SpqrSplitInlineOp TwoUncoveredInlineOps
  eight_ell_add_1024_le_sessionIOBound extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_ok
  extraTblOfTwoOps_req extraTblOfTwoOps_w fits_and_succ_le_193_of_ramWidthOK
  nine_ell_add_23_le_sessionIOBound queryLOn_of_queryL twoUncoveredOfSpqrSplit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain (MidRelQPausedT
  eval1Kernel_coup_phases_kind_pausedT eval2Kernel_eq_phases_kind_pausedT
  pccaps1_descBits_le_two_pow_50 pccaps2_descBits_le_two_pow_50)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (compKindQueryCodecSpecInst prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  compKindSampCode e2eActiveTag hwPos isNonHmacE2EOp zeroStepAtZero zeroStepAtZero_kindBudget
  zeroStepAtZero_total)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK prefixLiftIface
  prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (CompiledHaltedPrefixForNative
  MPrimSessHonest RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred
  RAMStage1LoopHaltsOrAbortByKind RAMStage1LoopHonestRespPred RAMStage2PostLoopHaltsOrAbortByKind
  RAMStage2PostLoopHonestRespPred)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compBaseMFTbl compFullEMF
  compFullEMF_extOKOn_cap compFullTbl compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_sigma
  lawful_prefixWire_sigma)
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
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC kindF0 kindF1
  kindXFw kindXa kindXb cInitK wInitK cFinK wFinK cStepKK wStepKK kind_params_kindNatRC
  over_unif_kindNatRC cw_caps_le_inst xb_step_kindNatRC active_finite_of_le_compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS kindFS_le_stepFuel
  kindInvN kindQTot kindReach kindReach_base kindReach_gsInv kindReach_init)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (compiledHaltedKindForNative_of_holes17_modelAdvKLink
  hQki_e2eTargetGameCodecSat haltedPureKindRedSat_handle_gsupp_of_KSuppNF kindNatCP kindNatCP_le
  kindNatRC_caps_dst kindNatRC_compReq_room kindNatRC_xb_finish kindNatRC_xb_init
  kindStepShp_of_parts)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFinSem KindFinShp
  KindP6Obligations KindPhasesHaltFin KindPhasesHaltInit KindPhasesHaltStep KindStepAnsSem
  KindStepDesSerOKG KindStepSem KindStepShp p6SmStep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (HaltedKindRedCodeResidualWide
  compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach
  compKindQueryCodecSpec17)

open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post (kindHandleShpNF
  kindStepDS_closed p6Handle_gsInvNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem (kindHandleSemNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore (kindReach_mirror_holds)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartShp
  (finishStart_shp_le_closed)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF
  (finishStart_sem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts
  (KindStepAnsReachSem kindStepSem_of_ansReach kindStepAnsSem_of_ansReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed (drReceiveSemNF_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (kindStepAnsReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose (kindPhasesHaltInit
  kindPhasesHaltFin)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindQFit
  (kindPhasesHaltStep_of_p6Fields_closed)

section Helpers

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

/-- `XS` field value, with the field's exact type. -/
@[expose] noncomputable def kindXS :
    Env [(haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ,
    (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ :=
  exactX qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle

private def KindReachStepGsInv : Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin) qcs.A
    (fun ρ => True ∧ KindGsInv S ℓ (ρ.get _root_.ReductionDsl.Var.zero) ∧ True)
    (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
      (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
      b qStart qDR qInst).kindRed.handle
    (fun _ y => KindGsInv S ℓ y.2)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `reach_ok` step: Shp + Sem NF halves (Route P) + `KindGsInv` preservation (`#67` option B′)
combined into full `kindReach`. -/
private theorem p6_reachStep
    (hShp : HaltedKindP6Obligations.KindReachStepShp S ℓ MP qep w n hWin b qStart qs qcs)
    (hSem : HaltedKindP6Obligations.KindReachStepSem S ℓ MP qep w n hWin b qStart qs qcs)
    (hGs : KindReachStepGsInv S ℓ MP qep w n hWin b qStart qs qcs) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    ∀ m s, m < qTot → kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
        kindReach S ℓ MP qep w n hWin b qStart qs m v.2 := by
  intro nIO qDR qInst qTot J Rk Cd Q_in m s hm hR t ht v hv
  have hR' : KindReach S ℓ nIO b qStart (kindQTot b qStart qs) (m + 1) s :=
    kindReach_base S ℓ MP qep w n hWin b qStart qs hR
  have hRgs := kindReach_gsInv S ℓ MP qep w n hWin b qStart qs hR
  have hRsem := ((HaltedKindReachSplit.kindReach_iff S ℓ nIO b qStart (kindQTot b qStart qs)
    (m + 1) s).1 hR').2
  have h1 := haltedPureKindRedSat_handle_gsupp_of_KSuppNF S ℓ (mpArgsOfBundle MP) qep w hWin b
    qStart qDR qInst (hShp m) (.cons s (.cons (Cd.qenc t) .nil)) ⟨hm, hR', t, ht, rfl⟩ v hv
  have h2 := haltedPureKindRedSat_handle_gsupp_of_KSuppNF S ℓ (mpArgsOfBundle MP) qep w hWin b
    qStart qDR qInst (hSem m) (.cons s (.cons (Cd.qenc t) .nil)) ⟨hm, hRsem, t, ht, rfl⟩ v hv
  have h3 := haltedPureKindRedSat_handle_gsupp_of_KSuppNF S ℓ (mpArgsOfBundle MP) qep w hWin b
    qStart qDR qInst hGs (.cons s (.cons (Cd.qenc t) .nil)) ⟨trivial, hRgs, trivial⟩ v hv
  exact ⟨(HaltedKindReachSplit.kindReach_iff S ℓ nIO b qStart (kindQTot b qStart qs) m v.2).2
    ⟨h1, h2.2⟩, h3⟩

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem p6_reachStepGsInv
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17)) :
    KindReachStepGsInv S ℓ MP qep w n hWin b qStart qs qcs := by
  dsimp only [KindReachStepGsInv]
  rw [hA17]
  exact p6Handle_gsInvNF S ℓ MP hWin (2 ^ 17) qep b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **H2-shp wired**: `KindReachStepShp` from `kindHandleShpNF` at `smStep := p6SmStep`,
`bOn = bH := onlineClampedBudget b`, `qDR := qInst`, `cap := 2 ^ 17` (`hcap := le_rfl`),
`Qh := kindQh` (`hQki := hQki_e2eTargetGameCodecSat`), `hMir := kindReach_mirror_holds hS`;
`hFinShp := finishStart_shp_le_closed hWin hS` (P3b-1); residual `hStepShp` is the `KindStepShp`
obligation. -/
theorem p6_reachStepShp (hS : SetupFits32 S)
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
    (hStep : KindStepShp S ℓ MP qep w n hWin b qStart qs) :
    HaltedKindP6Obligations.KindReachStepShp S ℓ MP qep w n hWin b qStart qs qcs := by
  dsimp only [HaltedKindP6Obligations.KindReachStepShp]
  rw [hA17]
  intro m
  exact kindHandleShpNF (cap := 2 ^ 17) (p6SmStep S ℓ MP) (sessionIOBound ℓ qep n) b
    (onlineClampedBudget b) (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs)
    qep (kindQTot b qStart qs) m (HaltedKindP6Obligations.kindQh S ℓ qep w n) le_rfl
    (hQki_e2eTargetGameCodecSat (S := S) (ℓ := ℓ) (Pt := Pt) (w := w) (sessionIOBound ℓ qep n))
    (fun ρ hm hR hq hr =>
      kindReach_mirror_holds hS (mpArgsOfBundle MP) b qStart (kindQTot b qStart qs) m ρ hm hR hq hr)
    (fun Γ' => finishStart_shp_le_closed (cap := 2 ^ 17) (MP := mpArgsOfBundle MP) hWin hS
      (sessionIOBound ℓ qep n) b (onlineClampedBudget b) qStart (kindQTot b qStart qs) m Γ')
    (hStep m)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **H2-sem wired**: `KindReachStepSem` from `kindHandleSemNF` at the same instance, with
`hbOn := le_rfl` (`bOn := onlineClampedBudget b`); `hFin := finishStart_sem hWin hq144` (P3a);
residuals `hStep`/`hStepAns` are the `KindStepSem`/`KindStepAnsSem` obligations. -/
theorem p6_reachStepSem
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
    (hq144 : kindQTot b qStart qs ≤ 2 ^ 144)
    (hStep : KindStepSem S ℓ MP qep w n hWin b qStart qs)
    (hStepAns : KindStepAnsSem S ℓ MP qep w n hWin b qStart qs) :
    HaltedKindP6Obligations.KindReachStepSem S ℓ MP qep w n hWin b qStart qs qcs := by
  dsimp only [HaltedKindP6Obligations.KindReachStepSem]
  rw [hA17]
  intro m
  exact kindHandleSemNF (cap := 2 ^ 17) (p6SmStep S ℓ MP) b (onlineClampedBudget b)
    (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep
    (kindQTot b qStart qs) m (HaltedKindP6Obligations.kindQh S ℓ qep w n) le_rfl
    (finishStart_sem (cap := 2 ^ 17) (MP := mpArgsOfBundle MP) hWin hq144)
    (hStep m) (hStepAns m)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- `reach_ok` field at the P6 instance. -/
theorem p6_reach_ok (hS : SetupFits32 S) (hq144 : kindQTot b qStart qs ≤ 2 ^ 144)
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
    (hAR : KindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∀ v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)),
        kindReach S ℓ MP qep w n hWin b qStart qs qTot v.2) ∧
    (∀ m s, m < qTot → kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
        kindReach S ℓ MP qep w n hWin b qStart qs m v.2) :=
  ⟨kindReach_init S ℓ MP qep w n hWin b qStart qs qcs,
    p6_reachStep S ℓ MP qep w n hWin b qStart qs qcs
      (p6_reachStepShp S ℓ MP qep w n hWin b qStart qs qcs hS hA17
        (kindStepShp_of_parts S ℓ MP qep w n hWin b qStart qs hq144
          (kindStepSem_of_ansReach S ℓ MP qep w n hWin b qStart qs hAR)))
      (p6_reachStepSem S ℓ MP qep w n hWin b qStart qs qcs hA17 hq144
        (kindStepSem_of_ansReach S ℓ MP qep w n hWin b qStart qs hAR)
        (kindStepAnsSem_of_ansReach S ℓ MP qep w n hWin b qStart qs hAR))
      (p6_reachStepGsInv S ℓ MP qep w n hWin b qStart qs qcs hA17)⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem p6_ps_fitsI (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.init (.cons () .nil) :=
  hObl.fitsInit

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem p6_ps_fitsS (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
    ∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) :=
  fun m t snap s ht hm hI hR => hObl.fitsStep m t snap s ht hm hI hR

/-- Inductive wrapper around `KindFitsFin`. `elabApp` runs `forallTelescopeReducing` on the
expected type, which unfolds the folded `KindFitsFin …` and times out reducing `Rk.finish`'s
context; a structure stops that telescope immediately. -/
private structure KindFitsFinW : Prop where
  run : HaltedKindP6Obligations.KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem kindFitsFinW_of_obl :
    KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs → KindFitsFinW S ℓ MP qep w n hWin b qStart qs twoOps qcs :=
  KindFitsFinW.mk ∘ KindP6Obligations.fitsFin

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem p6_ps_initDS (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let ws := kindWire S ℓ Pt
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init
      (compilePhase w E EC rc.init Rk.init) (compLen E EC Rk.init)
      (35 * Rk.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode ())
      (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) := by
  dsimp only
  have h := hObl.initDS
  dsimp only [HaltedKindP6Obligations.KindInitDesSerOK, kindQTot] at h
  exact h

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem p6_ps_step (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (hStepDS : KindStepDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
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
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
    let fS := kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let XS := kindXS S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
      rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
          XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ fS t ∧
        DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.step
          (compilePhase w E EC rc.step Rk.handle) (compLen E EC Rk.handle)
          (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
            XS (.cons s (.cons (Cd.qenc t) .nil)))
          snap (ws.game.encQ t) Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) id
          (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w (hwPos hWin) Rk t (InvN m))) := by
  dsimp only
  have h1 := hObl.stepFuel
  have h2 := hStepDS
  dsimp only [HaltedKindP6Obligations.KindStepFuel, kindQTot] at h1
  dsimp only [HaltedKindP6Obligations.KindStepDesSerOKG, kindQTot] at h2
  dsimp only [kindXS]
  exact fun m t snap s ht hm hI hR => ⟨h1 m t snap s ht hm hI hR, h2 m t snap s ht hm hI hR⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem p6_ps_finDS (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let ws := kindWire S ℓ Pt
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
    (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.fin
        (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish)
        (35 * Rk.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut) Rk.finish
        (.cons s (.cons bOut .nil)) id
        (fun p o => ws.cOut.decodeOut p.1 = o)) := by
  dsimp only
  have h := hObl.finDS
  dsimp only [HaltedKindP6Obligations.KindFinDesSerOKG, kindQTot] at h
  exact h

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `phases_sim` field at the P6 instance. The fits-finish conjunct is stated folded as
`KindFitsFin`: re-elaborating its `Rk.finish` environment in a header costs most of the
heartbeat budget, while the folded form unifies with the residual field by one delta step. -/
theorem p6_phases_sim (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (hStepDS : KindStepDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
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
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
    let fS := kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let XS := kindXS S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let f0 := kindF0 S ℓ MP qep w n hWin b qStart qs
    let f1 := kindF1 ℓ qep n b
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
      HaltedKindP6Obligations.KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs) ∧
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
        (fun p o => ws.cOut.decodeOut p.1 = o)) := by
  have hF : KindFitsFinW S ℓ MP qep w n hWin b qStart qs twoOps qcs := kindFitsFinW_of_obl S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl
  cases hF
  dsimp only
  exact ⟨kindNatRC_xb_init S ℓ MP qep w n hWin b qStart qs twoOps qcs,
    kindNatRC_xb_finish S ℓ MP qep w n hWin b qStart qs twoOps qcs
      (kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs) (kindReach S ℓ MP qep w n hWin b qStart qs),
    kindNatRC_compReq_room S ℓ MP qep w n hWin b qStart qs twoOps qcs,
    ⟨p6_ps_fitsI S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl,
      p6_ps_fitsS S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl,
      by assumption⟩,
    fun t _ => kindFS_le_stepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs t,
    p6_ps_initDS S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl,
    p6_ps_step S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl hStepDS,
    p6_ps_finDS S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl⟩

end Helpers

/-! ## Width premise for GENERIC-KOK's shape walks (from the outer `hW`/`hWin` only) -/

/-- From `RAMWordWindow w` and `RAMWidthOK w T nIO` with `2048 * (nIO + 1) ≤ T`:
`Fits w (65536 * (nIO + 1))`. -/
theorem fits65536_of_ramWidthOK {w T nIO : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w T nIO) (hT : 2048 * (nIO + 1) ≤ T) :
    Fits w (65536 * (nIO + 1)) := by
  have hw64 : 64 ≤ w := hWin.1
  have hlog : Nat.log 2 ((T + nIO + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
  have hne : (T + nIO + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  have h1 : 2048 * (nIO + 1) * 65 ≤ (T + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold Fits
  omega

/-- `2048 * (nIO + 1) ≤ T` for the frozen headline `T = 2 * (modelRAMTime + modelRAMTimeByKind)`
(`ramTime … q nIO ≥ ramQueryIOK * ((q + 1) * (nIO + 1))`, `ramQueryIOK = 1024`). -/
theorem two048_le_headlineT (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (nIO : ℕ) :
    2048 * (nIO + 1) ≤
      2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) := by
  have h : 1024 * (nIO + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    simp only [modelRAMTime, ramTime, ramQueryIOK]
    have : nIO + 1 ≤ (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k + 1) * (nIO + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  omega

/-- **P6 width lemma** (`p6_fitsW_K`): GENERIC-KOK's numeric premise `Fits w (65536 * (nIO + 1))`
from the outer premises `hWin`, `hW` only (frozen `T`, no new hypotheses). -/
theorem p6_fitsW_K (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    Fits w (65536 * (sessionIOBound ℓ qep n + 1)) :=
  fits65536_of_ramWidthOK hWin hW (two048_le_headlineT S ℓ qep b qStart qs _)

/-- Arithmetic core of `p6_qTot_lt144` (all numerals explicit). -/
theorem qTot_arith144 {Q N C M K s w : ℕ} (hN : 2 ^ 28 ≤ N) (hC : 2 ^ 10 * Q * 25001 ≤ C)
    (hM : 2 ^ 16 * C + 1024 * (Q * N) ≤ M) (hK : 1024 * (Q * N) ≤ K)
    (hlt : (2 * (M + K) + s + 1) * (w + 1) < 2 ^ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    Q < 2 ^ 144 := by
  have e28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have e10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have e16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
  have e192 : (2 : ℕ) ^ 192 =
      6277101735386680763835789423207666416102355444464034512896 := by norm_num
  have hQN : Q * 2 ^ 28 ≤ Q * N := Nat.mul_le_mul_left _ hN
  have h65 : (2 * (M + K)) * 65 ≤ (2 * (M + K) + s + 1) * (w + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hp : 2 ^ w ≤ (2 : ℕ) ^ 192 := Nat.pow_le_pow_right (by norm_num) hw192
  rw [e28] at hQN
  rw [e10] at hC
  rw [e16] at hM
  rw [e192] at hp
  rw [e144]
  omega

/-- **P6 `hq144`**: `qTot < 2 ^ 144` from the outer `hWin`, `hW` only. With `Q := qTot + 1`,
`N := nIO + 1 ≥ 2 ^ 28` (`Session/HeadlineAbstract.lean` `sessionIOBound`), `bhE2ECostBudget ≥
2 ^ 10 * Q * (maxForwardJumps + 1)` (`maxForwardJumps = 25000`): `T ≥ 2 ^ 42 * Q`, and `RAMWidthOK`
gives `T * 65 < 2 ^ w ≤ 2 ^ 192`. -/
theorem p6_qTot_lt144 (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i < 2 ^ 144 := by
  have hN28 : 2 ^ 28 ≤ sessionIOBound ℓ qep n + 1 := by
    simp only [sessionIOBound, sessionGameAnsBound, CryptoVerification.E2E.Abstract.sessionAnsSlack]
    omega
  have hcost : 2 ^ 10 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * 25001 ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ := by
    have hmfj : CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · simp only [bhE2ECostBudget]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
    · simp only [bhE2ECostBudgetSplit]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega))
        (Nat.le_add_right _ _)
  have hM : 2 ^ 16 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ +
      1024 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
        (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]
    exact Nat.le_add_right _ _
  have hK : 1024 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
        (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTimeByKind, ramTime, ramQueryIOK]
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hlog := Nat.lt_of_succ_le hW
  have hne : (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
        sessionIOBound ℓ qep n + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  have := qTot_arith144 hN28 hcost hM hK hlt hWin.1 hWin.2
  omega

/-- **P6 residual assembly** (any `qcs` with finite active answer fibers): the landed providers
plus `KindP6Obligations` give `HaltedKindRedCodeResidualWide` at `rc := kindNatRC`. -/
noncomputable def haltedKindResidualWide_of_obligations {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hA : ∀ g, e2eActiveTag g → ∀ x, { y | qcs.A g x y }.Finite)
    (hS : SetupFits32 S)
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
    (hStepDS : KindStepDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (hHaltInit : KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (hHaltFin : KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (hHaltStep : KindPhasesHaltStep S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps qcs where
  rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  cP := kindNatCP
  cP_le := kindNatCP_le
  rc_caps := (kindNatRC_caps_dst S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).1
  rc_dst := (kindNatRC_caps_dst S ℓ MP qep w n hWin b qStart qs twoOps qcs hW).2
  f0 := kindF0 S ℓ MP qep w n hWin b qStart qs
  f1 := kindF1 ℓ qep n b
  B_orig := 60500
  cXF := 250
  cX_unif := 60750
  cW_unif := 535
  c0_unif := 0
  XF := kindXFw ℓ qep n b qStart qs
  Xa := kindXa ℓ qep n
  Xb := kindXb ℓ qep n
  kF := 2
  kF0 := 0
  kA := 533
  kB := 450
  over_unif := over_unif_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  kind_params := kind_params_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  cInit := cInitK S ℓ MP qep b qStart qs
  wInit := wInitK S ℓ MP qep b qStart qs
  cFin := cFinK S ℓ MP qep b qStart qs
  wFin := wFinK S ℓ MP qep b qStart qs
  cStepK := cStepKK S ℓ MP qep b qStart qs
  wStepK := wStepKK S ℓ MP qep n b qStart qs
  cw_caps_le := cw_caps_le_inst S ℓ MP qep n b qStart qs
  InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
  Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  fS := kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs
  XS := kindXS S ℓ MP qep w n hWin b qStart qs twoOps qcs
  xb_step := xb_step_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs hA
  reach_ok := p6_reach_ok S ℓ MP qep w n hWin b qStart qs qcs hS
    (p6_qTot_lt144 S ℓ qep w n b qStart qs hWin hW).le hA17
    (kindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs hW
      (drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := mpArgsOfBundle MP)))
  phases_sim := p6_phases_sim S ℓ MP qep w n hWin b qStart qs twoOps qcs hObl hStepDS
  phases_halt := ⟨hHaltInit, hHaltStep, hHaltFin⟩

/-- H9a at Spec17 / `compTwoOpsInst`: SC5's `kindPhasesHaltInit` fed from the obligations (the
premises are bound by `have` so no expected-type telescope unfolds the folded obligations). -/
theorem p6_haltInit17 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  have hR := kindReach_init S ℓ MP qep w n hWin b qStart qs
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)
  have hF := hObl.fitsInit
  have hD := hObl.initDS
  have h := kindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hPtW hW
  exact h hR hF hD

/-- H9c at Spec17 / `compTwoOpsInst`: SC5's `kindPhasesHaltFin` fed from the obligations (`fitsFin`
via the `KindFitsFinW` wrapper, as in `p6_phases_sim`). -/
theorem p6_haltFin17 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  have hFW : KindFitsFinW S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
    kindFitsFinW_of_obl S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hObl
  cases hFW
  exact kindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) hPtW hW (by assumption) hObl.finDS

/-- H9b at Spec17 / `compTwoOpsInst`: SC5's `kindPhasesHaltStep_of_p6Fields_and_drStages` fed from
the obligations' `fitsStep` / `stepFuel` (bound by `have`), with the DR-arm stage hypotheses from
`drArmStageQFitHyps_closed` and the start-arm leaf residual from `startArmLeafResidual_closed`. -/
private theorem p6_haltStep17 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    KindPhasesHaltStep S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  have hF := hObl.fitsStep
  have hU := hObl.stepFuel
  exact kindPhasesHaltStep_of_p6Fields_closed S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hF hU

/-- **P6 residual at Spec17** at the canonical `twoOps` (`hTwo`, discharged by `rfl` at the
headline): `hA` is discharged from `qcs.A = compKindAnsPred … (2 ^ 17)`, `stepDS` by M4's
`kindStepDS_closed`, and the `init` / `finish` phase-halt obligations by SC5's H9 closers
`kindPhasesHaltInit` / `kindPhasesHaltFin`. -/
noncomputable def haltedKindResidualWide17_of_obligations {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hTwo : twoOps = compTwoOpsInst ℓ Pt w hWin := by rfl) :
    HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  have hHI : KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
    Eq.mpr (congrArg (fun t => KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs t
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) hTwo)
      (p6_haltInit17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW
        (Eq.mp (congrArg (fun t => KindP6Obligations S ℓ MP qep w n hWin b qStart qs t
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) hTwo) hObl))
  have hHF : KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
    Eq.mpr (congrArg (fun t => KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs t
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) hTwo)
      (p6_haltFin17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW
        (Eq.mp (congrArg (fun t => KindP6Obligations S ℓ MP qep w n hWin b qStart qs t
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) hTwo) hObl))
  have hHS : KindPhasesHaltStep S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
    Eq.mpr (congrArg (fun t => KindPhasesHaltStep S ℓ MP qep w n hWin b qStart qs t
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) hTwo)
      (p6_haltStep17 S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW
        (Eq.mp (congrArg (fun t => KindP6Obligations S ℓ MP qep w n hWin b qStart qs t
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) hTwo) hObl))
  haltedKindResidualWide_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps _ hW
    (active_finite_of_le_compKindAnsPred S ℓ MP w hWin hLaw (2 ^ 17) _ fun _ _ _ h => h) hS rfl
    (kindStepDS_closed S ℓ MP qep w n hWin b qStart qs twoOps hLaw hPtW hW
      (drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := mpArgsOfBundle MP)) hObl.stepFuel)
    hHI hHF hHS hObl

/-- The `rc` field of `haltedKindResidualWide17_of_obligations` is `kindNatRC`. -/
theorem haltedKindResidualWide17_of_obligations_rc {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hObl : KindP6Obligations S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hTwo : twoOps = compTwoOpsInst ℓ Pt w hWin := by rfl) :
    (haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
      hLaw hPtW hS hW hObl hTwo).rc =
      kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  unfold haltedKindResidualWide17_of_obligations haltedKindResidualWide_of_obligations
  rfl

/-- **P6 close**: `ModelAdvKLink.CompiledHaltedKindForNative S ℓ` from the P6 obligations at the
canonical instance (`compTwoOpsInst`, `compKindQueryCodecSpec17`), under exactly the
`hKindHoles` antecedents of `compiledHaltedKindForNative_of_holes17_modelAdvKLink`. -/
theorem compiledHaltedKindForNative_of_p6Obligations {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (hObl :
      ∀ (hLaw : LawfulBitCodec Pt)
        (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k),
        SetupFits32 S →
      ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
        (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
        CryptoWellFormedPrimitivesδ P →
        SpqrOutBounded P →
        SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
      ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
        (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      ∀ (w n : ℕ) (hWin : RAMWordWindow w),
        modelWireMin ≤ n →
        RAMWidthOK w
          (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
            modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
          (sessionIOBound ℓ qep n) →
        KindP6Obligations S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin
          b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (compKindQueryCodecSpec17 S ℓ qep w n ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ hWin
            hLaw hPtW)) :
    ModelAdvKLink.CompiledHaltedKindForNative (Pt := Pt) S ℓ :=
  compiledHaltedKindForNative_of_holes17_modelAdvKLink S ℓ
    fun hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs w n hWin
        hn hW =>
      haltedKindResidualWide17_of_obligations S ℓ _ qep w n hWin b qStart qs _ hLaw hPtW hS hW
        (hObl hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSp hSess b qStart qs hqs w n
          hWin hn hW)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
