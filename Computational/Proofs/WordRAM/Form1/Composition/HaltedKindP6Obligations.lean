/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import (statements mention the residual's phase predicates)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst  -- proof-setup: allow-public-import (statements mention kindNatRC / kindInvN / kindReach / cInitK ...)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import (redsHalted)
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind  -- proof-setup: allow-public-import (onlineClampedBudget)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem  -- proof-setup: allow-public-import (KindAnsSemH)

/-!
# #66 P6 Obligations (`HaltedKindP6Obligations`)

Untrusted, proofs only. Named standalone `Prop`s for the `HaltedKindRedCodeResidualWide`
conjuncts that the P6 skeleton (`HaltedKindP6Close`) takes as hypotheses and that the
owners target. Each `Prop` is the verbatim residual conjunct at the P6 instance
`rc := kindNatRC`, `InvN := kindInvN`, `Reach := kindReach`, `f0/f1 := kindF0/kindF1`,
`cInit/wInit/cFin/wFin/cStepK/wStepK := cInitK/wInitK/cFinK/wFinK/cStepKK/wStepKK`,
generic in the query codec spec `qcs` (P6 uses `compKindQueryCodecSpec17`).

* H8 (`phases_sim`): `KindInitDesSerOK`, `KindFinDesSerOKG`.
* H9 (`phases_halt`): `KindPhasesHaltInit` (closed at Spec17), `KindPhasesHaltStep`,
  `KindPhasesHaltFin` (closed at Spec17).
* H1/H2 (`reach_ok`): `KindReachInitOK`, `KindReachStepOK`. H2 splits along
  `HaltedKindReachSplit.kindReach_iff` into `KindReachStepShp` (shape half, NF) and
  `KindReachStepSem` (semantic half, = `kindHandleSemNF`'s conclusion at `Qh := kindQh`).
* H3/H4 (`compFitsW`): `KindFitsInit`, `KindFitsStep`, `KindFitsFin`.
* H6 (handle `DesSerOKG`): `KindStepDesSerOKG` (closed at Spec17); H7 (handle fuel): `KindStepFuel`.
* H2 residuals (wired in `HaltedKindP6Close` via `kindHandleShpNF`/`kindHandleSemNF` at
  `smStep := p6SmStep`, `cap := 2 ^ 17`): `KindFinShp` (closed), `KindStepShp` (closed),
  `KindFinSem` (closed), `KindStepSem` (closed), `KindStepAnsSem` (closed).
* `KindP6Obligations`: the bundle of the open obligations above.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations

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
  findML anyML foldML iterM mapML prefixCtxT keyIndRdec)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup
  keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhClassifyTarget bhE2ECostBudget bhE2ECostBudgetByKindN
  bhKindCounts bhQueryKind e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelAdviceBudget modelStepCostMin mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame kindWire modelRAMTime
  modelRAMTimeByKind modelWireMin prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps redsHalted
  redsHalted_familyBounded)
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
  cInitK wInitK cFinK wFinK cStepKK wStepKK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot kindReach kindInvN
  kindFS)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindAnsSemSm KindReachSem
  kindReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem (KindAnsSemH fsCtx stCtx)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE finishStartSpkHaltedClampedE)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC
  haltedStepLocalSmGenC_cost haltedStepLocalSmGenC_eval haltedStepLocalSmGenC_queries
  haltedStepLocalSmGenC_size haltedStepLocalSmCost haltedStepLocalSmCost_le haltedStepLocalSmSize
  haltedStepLocalSmSize_le)

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

/-- **H8a** (`phases_sim` init `DesSerOK` conjunct) at the P6 instance. -/
@[expose] def KindInitDesSerOK : Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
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
    (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN (kindQTot b qStart qs) p.2 q.2)

/-- **H8b** (`phases_sim` finish `DesSerOKG` conjunct) at the P6 instance. -/
@[expose] def KindFinDesSerOKG : Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  let ws := kindWire S ℓ Pt
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  ∀ m snap s bOut, m ≤ kindQTot b qStart qs → InvN m snap s → Reach m s →
    DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.fin
      (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish)
      (35 * Rk.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut) Rk.finish
      (.cons s (.cons bOut .nil)) id
      (fun p o => ws.cOut.decodeOut p.1 = o)

/-- Common `phases_halt` context: the base transducer `R_base` at the P6 instance. -/
@[expose] def kindRBase : OracleRAMTransducer :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  withKindFuels (compileRedB 35 w E EC Rk (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs))
    [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b]

/-- `phases_halt` memory bound `S_R`. -/
@[expose] def kindSR : ℕ :=
  2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
    modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) + sessionIOBound ℓ qep n + 2

/-- `phases_halt` query-buffer canonicity predicate. -/
@[expose] def kindQBufOK : ℕ → List Bool → Prop := fun _ qbs =>
  match qbs with
  | false :: _ => True
  | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq

/-- **H9a** (`phases_halt` init conjunct) at the P6 instance. CLOSED at Spec17 / `compTwoOpsInst`
in `HaltedKindP6Close` by SC5's `kindPhasesHaltInit` (not a field of `KindP6Obligations`). -/
@[expose] def KindPhasesHaltInit : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
  let R_base := kindRBase S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let S_R := kindSR S ℓ qep n b qStart qs
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  let qTot := kindQTot b qStart qs
  RAMPhaseHaltsStepAt W_chal w R_base.initP R_base.tInit R_base.tInit S_R ansChal memOK
      (fun _ snap₀ => ∃ s₀, InvN qTot snap₀ s₀ ∧ Reach qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W_chal w (kindQBufOK S) R_base.initP R_base.tInit ansChal
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimCountAt W_chal w R_base.initP R_base.tInit (cInitK S ℓ MP qep b qStart qs) ansChal
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W_chal w R_base.initP R_base.tInit (wInitK S ℓ MP qep b qStart qs) ansChal
      (RAMSnapshot.empty numRegs) (BitCodec.encode ())

/-- **H9b** (`phases_halt` handle conjunct) at the P6 instance. -/
@[expose] def KindPhasesHaltStep : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
  let R_base := kindRBase S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let S_R := kindSR S ℓ qep n b qStart qs
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  let qTot := kindQTot b qStart qs
  ∀ m snap s (gq : (BhGA S ℓ).Domain),
    m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
    (BitCodec.encode gq).length ≤ nIO → memOK snap.touched →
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
          ∃ s', InvN m snap' s' ∧ Reach m s')
      snap (BitCodec.encode gq) ∧
    RAMPhaseCanonQueriesWhere W_chal w (kindQBufOK S) R_base.handleP tH ansChal
      snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimCountAt W_chal w R_base.handleP tH (cStepKK S ℓ MP qep b qStart qs ki) ansChal
      snap (BitCodec.encode gq) ∧
    RAMPhaseMPrimWordsAt W_chal w R_base.handleP tH (wStepKK S ℓ MP qep n b qStart qs ki) ansChal
      snap (BitCodec.encode gq)

/-- **H9c** (`phases_halt` finish conjunct) at the P6 instance. CLOSED at Spec17 / `compTwoOpsInst`
in `HaltedKindP6Close` by SC5's `kindPhasesHaltFin` (not a field of `KindP6Obligations`). -/
@[expose] def KindPhasesHaltFin : Prop :=
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
  let R_base := kindRBase S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let S_R := kindSR S ℓ qep n b qStart qs
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  let qTot := kindQTot b qStart qs
  ∀ m snap s (b_out : Bool),
    m ≤ qTot → InvN m snap s → Reach m s → memOK snap.touched →
    RAMPhaseHaltsStepAt W_chal w R_base.finishP R_base.tFin R_base.tFin S_R ansChal memOK
      (fun _ _ => True) snap (BitCodec.encode b_out) ∧
    RAMPhaseCanonQueriesWhere W_chal w (kindQBufOK S) R_base.finishP R_base.tFin ansChal
      snap (BitCodec.encode b_out) ∧
    RAMPhaseMPrimCountAt W_chal w R_base.finishP R_base.tFin (cFinK S ℓ MP qep b qStart qs) ansChal
      snap (BitCodec.encode b_out) ∧
    RAMPhaseMPrimWordsAt W_chal w R_base.finishP R_base.tFin (wFinK S ℓ MP qep b qStart qs) ansChal
      snap (BitCodec.encode b_out)

/-! ## Remaining `reach_ok` / `phases_sim` field obligations (H1, H2, H3/H4, H6/H7) -/

/-- **H1** (`reach_ok` init conjunct) at the P6 instance. CLOSED by D1's
`HaltedKindReachInst.kindReach_init` (not a field of `KindP6Obligations`). -/
@[expose] def KindReachInitOK : Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  ∀ v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)),
    kindReach S ℓ MP qep w n hWin b qStart qs (kindQTot b qStart qs) v.2

/-- **H2** (`reach_ok` handle conjunct) at the P6 instance. Derived in `HaltedKindP6Close` from
`KindReachStepShp` + `KindReachStepSem` (not a field of `KindP6Obligations`). -/
@[expose] def KindReachStepOK : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  ∀ m s, m < kindQTot b qStart qs → Reach (m + 1) s → ∀ t : (BhG S ℓ).Domain,
    (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach m v.2

/-- Canonical handle-query predicate `Qh` (the `Cd.qenc` image of `nIO`-bounded queries). -/
@[expose] def kindQh : ((e2eTargetGameCodec S ℓ Pt).Q).denote → Prop := fun q =>
  ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n ∧
    (e2eTargetGameCodecSat S ℓ Pt w).qenc t = q

/-- **H2-shp** (shape half of `reach_ok` handle): NF `kindReachShp` post on the source handle. -/
@[expose] def KindReachStepShp : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := kindQTot b qStart qs
  let MPa := mpArgsOfBundle MP
  ∀ m, KSuppNF S ℓ MPa w (hwPos hWin) qcs.A
    (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧
      kindQh S ℓ qep w n (ρ.get (.succ .zero)))
    (redsHalted (Pt := Pt) S ℓ MPa.P MPa.sp.C MPa.sp.K qep MPa.sp.decT MPa.sp.encT
      b qStart qDR qInst).kindRed.handle
    (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2)

/-- **H2-sem** (semantic half of `reach_ok` handle): exactly `kindHandleSemNF`'s conclusion
(`Qh := kindQh`, `qTot := kindQTot`) on the source handle. -/
@[expose] def KindReachStepSem : Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := kindQTot b qStart qs
  let MPa := mpArgsOfBundle MP
  ∀ m, KSuppNF S ℓ MPa w (hwPos hWin) qcs.A
    (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get .zero) ∧
      kindQh S ℓ qep w n (ρ.get (.succ .zero)))
    (redsHalted (Pt := Pt) S ℓ MPa.P MPa.sp.C MPa.sp.K qep MPa.sp.decT MPa.sp.encT
      b qStart qDR qInst).kindRed.handle
    (fun _ y => KindAnsSemH S ℓ qTot m y.1 ∧ KindReachSem S ℓ b qStart qTot m y.2)

/-- **H4a** (`phases_sim` init `compFitsW` conjunct). -/
@[expose] def KindFitsInit : Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.init (.cons () .nil)

/-- **H3** (`phases_sim` handle `compFitsW` conjunct). -/
@[expose] def KindFitsStep : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  ∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO →
    m < kindQTot b qStart qs → InvN (m + 1) snap s → Reach (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.handle (.cons s (.cons (Cd.qenc t) .nil))

/-- **H4b** (`phases_sim` finish `compFitsW` conjunct). -/
@[expose] def KindFitsFin : Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  ∀ m snap s bOut, m ≤ kindQTot b qStart qs → InvN m snap s → Reach m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.finish (.cons s (.cons bOut .nil))

/-- **H7** (`phases_sim` handle fuel conjunct) at the P6 instance, with
`fS := kindFS` and `XS := exactX qcs.A E EC Rk.handle`. -/
@[expose] def KindStepFuel : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  let XS := exactX qcs.A E EC Rk.handle
  ∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO →
    m < kindQTot b qStart qs → InvN (m + 1) snap s → Reach (m + 1) s →
    rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
        XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤
      kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs t

/-- **H6** (`phases_sim` handle `DesSerOKG` conjunct) at the P6 instance, with
`XS := exactX qcs.A E EC Rk.handle`. CLOSED at Spec17 in `HaltedKindP6Close` by M4's
`kindStepDS_closed` (not a field of `KindP6Obligations`). -/
@[expose] def KindStepDesSerOKG : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  let ws := kindWire S ℓ Pt
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
  let XS := exactX qcs.A E EC Rk.handle
  ∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO →
    m < kindQTot b qStart qs → InvN (m + 1) snap s → Reach (m + 1) s →
    DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.step
      (compilePhase w E EC rc.step Rk.handle) (compLen E EC Rk.handle)
      (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
        XS (.cons s (.cons (Cd.qenc t) .nil)))
      snap (ws.game.encQ t) Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) id
      (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w (hwPos hWin) Rk t (InvN m))

/-- The concrete `HaltedLocalSmKindStepInst` inlined in `redsHalted` (verbatim copy), so the source
handle `(redsHalted …).kindRed.handle` is `kindHandleHalted (mkKindSubprogramsHaltedClamped
(p6SmStep S ℓ MP) (onlineClampedBudget b)) (onlineClampedBudget b) qStart qInst qep` by `rfl`. -/
@[expose] def p6SmStep :
    HaltedLocalSmKindStepInst S ℓ Pt (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
      (mpArgsOfBundle MP).sp.K (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
      (Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst.KemBridgeTrackInvLocal
        (mpArgsOfBundle MP).sp.C.F (mpArgsOfBundle MP).sp.K) :=
  let MPa := mpArgsOfBundle MP
  { stepC := fun b qSt qI qep {_} σHE idxE sqE =>
      haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT
        MPa.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE
    stepCost := haltedStepLocalSmCost ℓ
    stepSize := haltedStepLocalSmSize
    stepC_cost := fun b qSt qI qep {_} σHE idxE sqE =>
      haltedStepLocalSmGenC_cost (haltedDrStepOps (Pt := Pt) ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT
        MPa.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE
    stepC_size := fun b qSt qI qep {_} σHE idxE sqE =>
      haltedStepLocalSmGenC_size (haltedDrStepOps (Pt := Pt) ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT
        MPa.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE
    stepC_queries := fun b qSt qI qep {_} σHE idxE sqE w =>
      haltedStepLocalSmGenC_queries (haltedDrStepOps (Pt := Pt) ℓ MPa.P MPa.sp.C MPa.sp.K
        MPa.sp.decT MPa.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE w
    stepCost_bound := fun b qSt qI qep => haltedStepLocalSmCost_le ℓ b qSt qI qep
    stepSize_bound := fun b qSt qDR qI qep => haltedStepLocalSmSize_le S ℓ b qSt qDR qI qep
    stepC_eval := fun b qSt qI qep {_} hInstLen hMeta hCorr hRev hPrin hSess hEp
        hTrLen hTrInv {_} σHE idxE sqE ρ i sq hσH hidx hsq =>
      haltedStepLocalSmGenC_eval (haltedDrStepOps (Pt := Pt) ℓ MPa.P MPa.sp.C MPa.sp.K
        MPa.sp.decT MPa.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep σHE idxE sqE ρ _ i sq
        hσH hidx hsq hInstLen hMeta hCorr hRev hPrin hSess hEp hTrLen
        (fun st hst =>
          ⟨(hTrInv st hst).1, (hTrInv st hst).2, (hTrInv st hst).3, (hTrInv st hst).4⟩) }

/-- **H2-shp-fs**: `kindHandleShpNF`'s `hFinShp` at the P6 instance
(`bOn := onlineClampedBudget b`, `cap := 2 ^ 17`, `qTot := kindQTot`), for every `m`. CLOSED in
`HaltedKindP6Close` by P3b-1's `finishStart_shp_le_closed` (not a field of `KindP6Obligations`). -/
@[expose] def KindFinShp : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let qTot := kindQTot b qStart qs
  let MPa := mpArgsOfBundle MP
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KESuppNF S ℓ MPa w (hwPos hWin) (compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17))
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1)
          (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤
          2 ^ 17 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
        (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b) qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2)

/-- **H2-shp-sm**: `kindHandleShpNF`'s `hStepShp` at the P6 instance
(`smStep := p6SmStep`, `bH := onlineClampedBudget b`, `qDR := qInst`, `Qh := kindQh`). CLOSED in
`HaltedKindP6Close` by P4a's `kindStepShp_of_parts` (not a field of `KindP6Obligations`). -/
@[expose] def KindStepShp : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := kindQTot b qStart qs
  let MPa := mpArgsOfBundle MP
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KSuppNF S ℓ MPa w (hwPos hWin) (compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17))
      (Γ := stCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        kindQh S ℓ qep w n (.inr (ρ.get .zero)))
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2)

/-- **H2-sem-fs**: `kindHandleSemNF`'s `hFin` at the P6 instance
(`bOn := onlineClampedBudget b`, `cap := 2 ^ 17`, `qTot := kindQTot`), for every `m`. CLOSED in
`HaltedKindP6Close` by P3a's `finishStart_sem` (not a field of `KindP6Obligations`). -/
@[expose] def KindFinSem : Prop :=
  let qTot := kindQTot b qStart qs
  let MPa := mpArgsOfBundle MP
  ∀ m, (onlineClampedBudget b).q_total ≤ min b.q_on b.q_total →
    ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
    KESuppNF S ℓ MPa w (hwPos hWin) (compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17))
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤
          2 ^ 17 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
        (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b) qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2)

/-- **H2-sem-sm**: `kindHandleSemNF`'s `hStep` at the P6 instance. CLOSED in `HaltedKindP6Close` via
D1's `kindStepAnsReachSem` (not a field of `KindP6Obligations`). -/
@[expose] def KindStepSem : Prop :=
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := kindQTot b qStart qs
  let MPa := mpArgsOfBundle MP
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KSuppNF S ℓ MPa w (hwPos hWin) (compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17))
      (Γ := stCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        kindQh S ℓ qep w n (.inr (ρ.get .zero)))
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2)

/-- **H2-sem-ans**: `kindHandleSemNF`'s `hStepAns` at the P6 instance. CLOSED in `HaltedKindP6Close`
via D1's `kindStepAnsReachSem` (not a field of `KindP6Obligations`). -/
@[expose] def KindStepAnsSem : Prop :=
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := kindQTot b qStart qs
  let MPa := mpArgsOfBundle MP
  ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
    KSuppNF S ℓ MPa w (hwPos hWin) (compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17))
      (Γ := stCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        kindQh S ℓ qep w n (.inr (ρ.get .zero)))
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindAnsSemSm ℓ qTot m y.1)

/-- **All open P6 obligations** at one instance. Each field is one named owner target.
`reach_ok`'s handle conjunct is wired through `kindHandleShpNF`/`kindHandleSemNF` in
`HaltedKindP6Close`; none of their premises remain as fields. -/
structure KindP6Obligations : Prop where
  fitsInit : KindFitsInit S ℓ MP qep w n hWin b qStart qs qcs
  fitsStep : KindFitsStep S ℓ MP qep w n hWin b qStart qs twoOps qcs
  fitsFin : KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs
  stepFuel : KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs
  initDS : KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs twoOps qcs
  finDS : KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
