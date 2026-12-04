/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.LiftModelCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.KindedQueries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt  -- proof-setup: allow-public-import
import Computational.Specifications.Composition.AbstractInSec
import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.WordRAM.Compile.CompileCodec2PW
import Computational.Proofs.WordRAM.Compile.CompileCodec3
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.KindHandle2
import Computational.Proofs.E2E.Dsl.CompositionHaltedRedsCost
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedInst
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineBeConvOps
import Computational.Proofs.WordRAM.Compile.InlineBv512Lit
import Computational.Proofs.WordRAM.Compile.InlineBytesAppend
import Computational.Proofs.WordRAM.Compile.InlineBytesLt
import Computational.Proofs.WordRAM.Compile.InlineBytesOps
import Computational.Proofs.WordRAM.Compile.InlineConvOps
import Computational.Proofs.WordRAM.Compile.InlineDeconvOps
import Computational.Proofs.WordRAM.Compile.InlineFinVal
import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineLitBnd
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.InlineParsePreKey
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.InlinePlainOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps
import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble
import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
import Computational.Proofs.WordRAM.Compile.InlineVarintOps
import Computational.Proofs.WordRAM.Compile.InlineWireInner
import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra
import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey
import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire
import Computational.Proofs.WordRAM.Compile.PqMFDescTight
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.BitCopy
import Computational.Proofs.WordRAM.Compile.Templates.BlobCopy
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.ConvLoop
import Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop
import Computational.Proofs.WordRAM.Compile.Templates.Lists
import Computational.Proofs.WordRAM.Compile.Templates.ListAppend
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Form1.T1Phases
import Computational.Proofs.WordRAM.Form1.T2Phases
import Computational.Proofs.ReductionDsl.KindedCost
import Computational.Proofs.ReductionDsl.MacroLift

/-!
# Concrete `MPrim` query-count and word bounds for `haltedPureKindRedSat`

Untrusted, proofs only. Sub-task 1B of `HaltedKindRedCodeResidual` (`HaltedPCCapsChain.lean`):
the tag weight `wtC` (`1` on the `MPrimG` tags of `compKindIface`, i.e. exactly the tags whose
`compKindIso` image is `.inl _` and thus encodes with leading bit `false`; `0` on `KeyInd` tags),
static/per-path count bounds of `Rk := haltedPureKindRedSat …` against `R_orig`'s DSL cost, the
words weight `wtW`, and the packaged `cw_caps_le` conjuncts.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount

open scoped BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr RAMCond RAMCfg RAMSnapshot
  OracleRAMTransducer TwoStageRAMTransducer TransducerWireSpec TwoStageWireSpec RAMWordWindow
  RAMWidthOK Fits wordsFor stepFuel ramBudget ramBudget2 ramTime ramProgramBits wordBits)
open _root_.MainSecurity.RAMBound (adviceBudget ramTimeK ramQueryIOK ramTime0 RAMTwoStageTotalTime
  RAMKindBudget RAMKindBudget2)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction bits reductionSizeBudget AtomicPureOp AtomicSort atomicSig atomicPureOps
  atomicE2EOps e2eKeyIndTargetIface e2eSessionTargetIface prefixCtxT keyIndQT keyIndRT keyIndQenc)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes bhTargetGameSpec e2eTargetGameCodec bhE2ECostBudget
  bhE2ECostBudgetByKind bhE2ECostBudgetByKindN bhKindCounts)
open _root_.CryptoVerification.E2E.Abstract (modelAdviceBudget sessionAnsSlack sessionGameAnsBound
  sessionIOBound)
open _root_.CryptoVerification.E2E.RAM (BhG MPrimG SessG ModelPrimArgs modelWireMin modelRAMTime
  modelRAMTimeByKind kindWire prefixWire)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted redsHalted_familyBounded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps (redsHalted_kindRed_nonHmac
  redsHalted_prefixRed_nonHmac)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr renComp)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQ OpQTbl SampQTbl RestQ withOpQ
  Iface.addRest qFree guardQ liftE liftC liftRed liftRed2 Comp.inlR inlRed inlRed2)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (pqxdhRawPost pqxdhRawEntry e2ePbTake
  e2eRawTbl modelRawTbl e2eRest e2eIface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.left BlockAt.right
  BlockAt.singleton)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regFp regHp Slots wireSpec wireEval
  AnsPred gsupp FrameRepr Repr exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_append
  wideSum_cons exprNodes compNodes compLitW compLitW_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP GenW FinW genW_un ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall CodecLayoutOK
  initPC_caps handlePC_caps finishPC_caps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps ExtWOp exprOpW
  compOpW dslCompSize compSize_le_two_dslCompSize compileComp_genW_op genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (CodecLayoutOK2 Red2Ops
  codecRC2_pre_and_frames)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode ExtOK loopX foldrX
  compileExpr exprLen exprReq exprExtra codeUn codeBin codeTern codeIte codeLet codeCaseOpt
  codeCaseSum blockAt_cast bits_pos)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC ExtCodeC CompXB compileComp compLen
  compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK SampW SampL SampR
  QueryCode QueryW QueryL QueryR CompMapCfmCode CompMapCfmOK asmExtCodeC concreteExtCodeC
  concreteCompMapCfmCode concreteCompMapCfmCode_ok concreteExtCodeC_extWC concreteExtCodeC_extLC
  concreteExtCodeC_extRC)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode phaseProg compilePhase
  compilePhase_length phaseFuel compileRed)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC compileCodec initPC
  handlePC finishPC desSerOK_init)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN codecRC2 compileCodec2
  desSerOKG_of_V desSerOK_cdVR desSerOK_resV desSerOK_fin2VR)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (CodecHoles2PWNYB codecRC2PW
  desSerOK_preVWR)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 SerOKP CodecHolesRB compileRedB
  phaseOverhead compileRedB_tInit compileRedB_tStep compileRedB_tFin dsl_phase_cost_le_totalCost
  phaseOKG_of_genOKC desSerOKG_of_desSerOK desSerOK_handle_gsupp desSerOK_finish_gsupp_rel)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn asmCompileComp_okOn_on
  gen_of_asmOn_ops)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2 gen2_of_asmOn_ops)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR reSampR2
  size_reSampR size_reSampR2 totalCost_reSampR totalCost_reSampR2 compOps_reSampC)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire (dslCompSize_le_size)
open Computational.Proofs.WordRAM.Compile.PqMFDescTight (ramProgramBits16_le_193 bits_capK_le_w)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2
  compileRed2B_totalTime_ramTime)
open Computational.Proofs.WordRAM.Form1.ChainHaltsWhere (ChainHaltsWithinWhere)
open Computational.Proofs.WordRAM.Form1.ChainHalts2Where (Chain2HaltsWithinWhere)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF GenOKC.toF GenOKCF.mono genCF_bind
  costAtS costAtS_le_cost eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2 phaseOKG_mono
  chainHaltsWhere_of_phasesR_kind)
open Computational.Proofs.WordRAM.Form1.KindFuel2 (chain2Where_of_phasesR_kind)
open Computational.Proofs.WordRAM.Form1.KindFuelSim2 (ramTwoStageTotalTime_withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF
  chainHaltsWhere_of_codecHolesRB_kind)
open Computational.Proofs.WordRAM.Form1.KindHandle2 (chain2HaltsWhere_of_codecHoles2PW_kind)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (ramKindBudget_two_ramTime
  ramKindBudget2_two_ramTime hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
  (withKindFuels_compileCodecB_descBits withKindFuels2_compileRed2B_PW_descBits
   stageTimes_of_totalTime handlerFuels_le_of_totalTime)
open Computational.Proofs.WordRAM.Form1.T1Phases (chainHaltsWhere_of_codecHolesRB)
open Computational.Proofs.WordRAM.Form1.T2Phases (chain2HaltsWhere_of_codecHoles2PW)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp exprUnInl
  compUnInl redUnInl red2UnInl pureifyRed pureifyRed2 compOpSizeCap
  size_le_compOpSizeCap_of_ramWidthOK compBaseMFTbl compFullTbl compFullEMF)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (PostLe60 liftRestRed_totalCost_le60
  atomicE2EOps_one_le_cost modelRawTbl_postLe60 zeroStepAtZero zeroStepAtZero_descBits
  zeroStepAtZero_total zeroStepAtZero_tStep_le zeroStepAtZero_kindBudget isNonHmacE2EOp
  e2eActiveTag hwPos compKindIface pureKindRedOf pureKindRedOf_totalCost_le
  pureKindRedOf_opSize_le_cap pureKindRedOf_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn prefixLiftIface
  liftPureRed liftPureRed2 redOps_liftPureRed_opSize_le red2Ops_liftPureRed2_opSize_le
  redQueriesIn_liftPureRed redQueriesIn2_liftPureRed2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (CompBoundL
  compCostAtL_liftC_reSampC_le_of_compBoundL liftE_noExecOpLoop comp_renameM_pureEval?
  noExecOpLoop)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat withCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIso compKindBij)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (wOp liftC_queries_wOp_le_cost)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eKeyIndTargetIfaceR)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC queries_reSampC pureEval?_reSampC)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR_queries)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl_queries)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
  (redsHalted_kindRed_roQuery_compBoundL)
open _root_.CryptoVerification.E2E (bhQueryKind)

/-! ## 1. The `MPrim` tag weight `wtC` -/

local instance instCompKindDomCodecC (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) :=
  (compKindBij S ℓ Pt MP w hw).domCodec

local instance instCompKindPairCodecC (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) :=
  (compKindBij S ℓ Pt MP w hw).pairCodec

section Weights

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w}

/-- `1` on `MPrimG` tags (tabled ops, samplers, `e2eRest` tags), `0` on `KeyInd` tags. -/
@[expose] def wtC : (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inr (.inr _)) => 0
  | .inl (.inl _) => 1
  | .inl (.inr (.inl _)) => 1
  | .inr _ => 1

theorem wtC_eq_toQ (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    wtC g = Sum.elim (fun _ => 1) (fun _ => 0) ((compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩) := by
  rcases g with ((o | s | g) | r) <;> rfl

theorem wtC_eq_head (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    wtC g = if (BitCodec.encode ((compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩)).head? = some false
      then 1 else 0 := by
  rw [wtC_eq_toQ g x]
  rcases (compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩ with q | q <;> rfl

end Weights

/-! ## 2. Static count bounds -/

section StaticCount

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w}

/-- On the lifted (`.inl`) side, `wtC` agrees with `wOp` (sampler tags are empty: `noStbl`). -/
theorem wtC_inl_eq_wOp :
    (fun g => wtC (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (.inl g)) =
      wOp (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
        (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
        (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) := by
  funext g
  rcases g with o | s | g
  · rfl
  · exact absurd s.2 (by simp [noStbl])
  · rfl

/-- Static `wtC`-count of the lifted image of any original computation. -/
theorem inlR_liftC_reSampC_queries_wtC_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    (Comp.inlR (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
        (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
        (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))) (e2eRest ℓ Pt (SignalPqxdh.keyIndSpec S))
      (liftC (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (SignalPqxdh.keyIndSpec S))
        (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
        (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (reSampC (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) c))).queries
      (wtC (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw)) (fun _ => 0) ≤ c.cost := by
  refine (Comp.inlR_queries _ _ _).trans_le ?_
  rw [wtC_inl_eq_wOp]
  refine (liftC_queries_wOp_le_cost
    (fun o _ _ => atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT o) _).trans ?_
  rw [cost_reSampC]

end StaticCount

/-! ## 3. `queriesAt` transfer lemmas (renaming, `inlR`, `compUnInl`) -/

section QueriesAtTransfer

private theorem get_liftRen_qa {S₀ : Sig} {Γ₁ Γ₂ : List (Ty S₀)} {a : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ₁) u),
      (Env.cons x ρ₂).get (_root_.ReductionDsl.liftRen ξ v) = (Env.cons x ρ₁).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

theorem queriesAt_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} (c : Comp O I Γ₁ t) {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) :
    (c.renameM ξ).queriesAt wt ws ρ₂ = c.queriesAt wt ws ρ₁ := by
  induction c generalizing Γ₂ with
  | ret e => rfl
  | bind c _ ihc ihk =>
    simp only [Comp.renameM, _root_.ReductionDsl.Comp.queriesAt, ihc hξ,
      comp_renameM_pureEval? c hξ, _root_.ReductionDsl.Comp.renameM_queries]
    cases c.pureEval? ρ₁ with
    | none => rfl
    | some x => simp [ihk (get_liftRen_qa hξ x)]
  | ite b _ _ ihc ihd =>
    simp [Comp.renameM, _root_.ReductionDsl.Comp.queriesAt,
      _root_.ReductionDsl.Expr.renameM_eval b hξ, ihc hξ, ihd hξ]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.renameM, _root_.ReductionDsl.Comp.queriesAt,
      _root_.ReductionDsl.Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | none => simp [ihn hξ]
    | some v => simp [ihs (get_liftRen_qa hξ v)]
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.renameM, _root_.ReductionDsl.Comp.queriesAt,
      _root_.ReductionDsl.Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | inl x => simp [ihl (get_liftRen_qa hξ x)]
    | inr y => simp [ihr (get_liftRen_qa hξ y)]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    simp [Comp.renameM, _root_.ReductionDsl.Comp.queriesAt,
      _root_.ReductionDsl.Comp.renameM_queries]

private theorem inlR_pureEval?_qa {S₀ : Sig} {O : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    {I' : Iface S₀ T'} (Rt : RestQ S₀ T') {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I' Γ t) (ρ : Env Γ) :
    (Comp.inlR I' Rt c).pureEval? ρ = c.pureEval? ρ := by
  induction c with
  | ret _ | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ => rfl
  | bind c _ ihc ihk =>
    simp only [Comp.inlR, Comp.pureEval?, ihc]
    cases c.pureEval? ρ with
    | none => rfl
    | some x => exact ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    simp only [Comp.inlR, Comp.pureEval?]
    split <;> simp [ihc, ihd]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.inlR, Comp.pureEval?]
    cases e.eval ρ with
    | none => exact ihn ρ
    | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.inlR, Comp.pureEval?]
    cases e.eval ρ with
    | inl x => exact ihl (.cons x ρ)
    | inr y => exact ihr (.cons y ρ)

theorem queriesAt_inlR {S₀ : Sig} {O : Ops S₀} {ι : Type} {T' : OracleSpec ι}
    {I' : Iface S₀ T'} (Rt : RestQ S₀ T') (wt : (Iface.addRest I' Rt).Tag → ℕ)
    (ws : I'.smp.Samp → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I' Γ t) (ρ : Env Γ) :
    (Comp.inlR I' Rt c).queriesAt wt ws ρ = c.queriesAt (fun g => wt (.inl g)) ws ρ := by
  induction c with
  | ret _ => rfl
  | bind c k ihc ihk =>
    simp only [Comp.inlR, _root_.ReductionDsl.Comp.queriesAt, ihc ρ, inlR_pureEval?_qa Rt c ρ,
      Comp.inlR_queries]
    cases c.pureEval? ρ with
    | none => rfl
    | some x => simp [ihk (.cons x ρ)]
  | ite b _ _ ihc ihd =>
    simp only [Comp.inlR, _root_.ReductionDsl.Comp.queriesAt]
    split <;> simp [ihc, ihd]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.inlR, _root_.ReductionDsl.Comp.queriesAt]
    cases e.eval ρ with
    | none => exact ihn ρ
    | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.inlR, _root_.ReductionDsl.Comp.queriesAt]
    cases e.eval ρ with
    | inl x => exact ihl (.cons x ρ)
    | inr y => exact ihr (.cons y ρ)
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    simp [Comp.inlR, _root_.ReductionDsl.Comp.queriesAt, Comp.inlR_queries]

private theorem compUnInl_pureEval?_qa {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c) (ρ : Env Γ) :
    (compUnInl c h).pureEval? ρ = c.pureEval? ρ := by
  induction c with
  | ret e =>
    simp only [compUnInl, Comp.pureEval?]
    exact congrArg some (PureifyOps.exprUnInl_eval e h ρ)
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ => rfl
  | bind c _ ihc ihk =>
    simp only [compUnInl, Comp.pureEval?, ihc h.1 ρ]
    cases c.pureEval? ρ with
    | none => rfl
    | some x => exact ihk h.2 (.cons x ρ)
  | ite b _ _ ihc ihd =>
    simp only [compUnInl, Comp.pureEval?, PureifyOps.exprUnInl_eval]
    split <;> simp [ihc h.2.1, ihd h.2.2]
  | caseOpt e _ _ ihn ihs =>
    simp only [compUnInl, Comp.pureEval?, PureifyOps.exprUnInl_eval]
    cases e.eval ρ with
    | none => exact ihn h.2.1 ρ
    | some v => exact ihs h.2.2 (.cons v ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [compUnInl, Comp.pureEval?, PureifyOps.exprUnInl_eval]
    cases e.eval ρ with
    | inl x => exact ihl h.2.1 (.cons x ρ)
    | inr y => exact ihr h.2.2 (.cons y ρ)

theorem queriesAt_compUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c) (ρ : Env Γ) :
    (compUnInl c h).queriesAt wt ws ρ = c.queriesAt wt ws ρ := by
  induction c with
  | ret _ => rfl
  | bind c k ihc ihk =>
    simp only [compUnInl, _root_.ReductionDsl.Comp.queriesAt, ihc h.1 ρ,
      compUnInl_pureEval?_qa c h.1 ρ, compUnInl_queries]
    cases c.pureEval? ρ with
    | none => rfl
    | some x => simp [ihk h.2 (.cons x ρ)]
  | ite b _ _ ihc ihd =>
    simp only [compUnInl, _root_.ReductionDsl.Comp.queriesAt, PureifyOps.exprUnInl_eval]
    split <;> simp [ihc h.2.1, ihd h.2.2]
  | caseOpt e _ _ ihn ihs =>
    simp only [compUnInl, _root_.ReductionDsl.Comp.queriesAt, PureifyOps.exprUnInl_eval]
    cases e.eval ρ with
    | none => exact ihn h.2.1 ρ
    | some v => exact ihs h.2.2 (.cons v ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [compUnInl, _root_.ReductionDsl.Comp.queriesAt, PureifyOps.exprUnInl_eval]
    cases e.eval ρ with
    | inl x => exact ihl h.2.1 (.cons x ρ)
    | inr y => exact ihr h.2.2 (.cons y ρ)
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    simp [compUnInl, _root_.ReductionDsl.Comp.queriesAt, compUnInl_queries]

end QueriesAtTransfer

/-! ## 4. `CompBoundL` soundness for `wOp`-weighted `queriesAt` -/

section QueriesAtSound

private theorem queriesAt_bind_of_pureEval_qa {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty S₀)} {t u : Ty S₀}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) {x : t.denote}
    (h : c.pureEval? ρ = some x) :
    (Comp.bind c k).queriesAt wt ws ρ = k.queriesAt wt ws (.cons x ρ) := by
  simp [_root_.ReductionDsl.Comp.queriesAt, h,
    _root_.ReductionDsl.Comp.queriesAt_eq_zero_of_pureEval? wt ws c ρ h]

/-- **Soundness of `CompBoundL` for op-query counts**: `CompBoundL c ρ D` bounds `122×` the
`wOp`-weighted `queriesAt` of the lifted/re-sampled `c` from `ρ`. -/
theorem queriesAt_liftC_reSampC_le_of_compBoundL {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (fn : SampFn I)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (reSampI I fn) T')
    (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    {Γ : List (Ty S₀)} {u : Ty S₀} {c : Comp O I Γ u} {ρ : Env Γ} {D : Nat}
    (h : CompBoundL c ρ D) :
    122 * (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c)).queriesAt
      (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) ρ ≤ D := by
  have hQ : ∀ {Δ : List (Ty S₀)} {v : Ty S₀} (d : Comp O I Δ v),
      (liftC (reSampI I fn) Emb tbl stbl (reSampC fn d)).queries
        (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) ≤ d.cost := fun d => by
    have := liftC_queries_wOp_le_cost (I := reSampI I fn) (Emb := Emb) (stbl := stbl) hcost
      (reSampC fn d)
    rwa [cost_reSampC] at this
  have hQA : ∀ {Δ : List (Ty S₀)} {v : Ty S₀} (d : Comp O I Δ v) (σ : Env Δ),
      (liftC (reSampI I fn) Emb tbl stbl (reSampC fn d)).queriesAt
        (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0) σ ≤ d.cost := fun d σ =>
    (_root_.ReductionDsl.Comp.queriesAt_le_queries _ _ _ σ).trans (hQ d)
  induction h with
  | static c ρ hD =>
    have := hQA c ρ; omega
  | bind_ret hno _ hD ihk =>
    rename_i Γ0 t0 u0 e0 k0 ρ0 Dk0 D0 _
    obtain ⟨pe, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl _ _ hno
    dsimp only [reSampC, liftC]
    rw [queriesAt_bind_of_pureEval_qa _ _ _ _ _ pe]
    omega
  | bind_cost _ hD ihc =>
    rename_i c0 k0 ρ0 Dc0 D0 _
    have hk := hQ k0
    simp only [reSampC, liftC, _root_.ReductionDsl.Comp.queriesAt]
    rcases (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c0)).pureEval? ρ0 with _ | x
    · dsimp only; omega
    · dsimp only
      have hle := hQA k0 (.cons x ρ0)
      omega
  | ite hno h₁ h₂ hD ih₁ ih₂ =>
    rename_i b0 c₁ c₂ ρ0 D₁ D₂ D0
    obtain ⟨pb, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl b0 ρ0 hno
    simp only [reSampC, liftC]
    split_ifs with hqf
    · simp only [_root_.ReductionDsl.Comp.queriesAt]
      cases hbv : b0.eval ρ0
      · have h2 := ih₂ hbv; simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hD ⊢; omega
      · have h1 := ih₁ hbv; simp only [hbv, ↓reduceIte] at hD ⊢; omega
    · rw [queriesAt_bind_of_pureEval_qa _ _ _ _ _ pb]
      cases hbv : b0.eval ρ0
      · have h2 := ih₂ hbv
        have hwk := queriesAt_renameM (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0)
          (ξ := fun ⦃_⦄ v => .succ v) (ρ₂ := Env.cons (t := .bool) false ρ0)
          (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c₂)) (fun _ _ => rfl)
        simp only [_root_.ReductionDsl.Comp.queriesAt, hbv, Bool.false_eq_true, ↓reduceIte,
          Expr.eval, Env.get] at hD ⊢
        rw [hwk]; omega
      · have h1 := ih₁ hbv
        have hwk := queriesAt_renameM (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0)
          (ξ := fun ⦃_⦄ v => .succ v) (ρ₂ := Env.cons (t := .bool) true ρ0)
          (liftC (reSampI I fn) Emb tbl stbl (reSampC fn c₁)) (fun _ _ => rfl)
        simp only [_root_.ReductionDsl.Comp.queriesAt, hbv, ↓reduceIte,
          Expr.eval, Env.get] at hD ⊢
        rw [hwk]; omega
  | caseSum_inl hno he _ hD ihl =>
    rename_i Γ0 t₁ t₂ u0 e0 l0 r0 ρ0 x0 Dl0 D0 _
    obtain ⟨pe, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno
    simp only [reSampC, liftC]
    split_ifs with hqf
    · simp only [_root_.ReductionDsl.Comp.queriesAt, he]; omega
    · have hren : ∀ ⦃w0⦄ (v : Var (t₁ :: Γ0) w0),
          (Env.cons (t := t₁) x0 (Env.cons (t := Ty.sum t₁ t₂) (Sum.inl x0) ρ0)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : Var Γ0 _) => Var.succ z) v) =
          (Env.cons x0 ρ0).get v := by
        intro w0 v; cases v <;> rfl
      have hwk := queriesAt_renameM (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0)
        (liftC (reSampI I fn) Emb tbl stbl (reSampC fn l0)) hren
      rw [queriesAt_bind_of_pureEval_qa _ _ _ _ _ pe]
      simp only [_root_.ReductionDsl.Comp.queriesAt, he, Expr.eval, Env.get, hwk]
      omega
  | caseSum_inr hno he _ hD ihr =>
    rename_i Γ0 t₁ t₂ u0 e0 l0 r0 ρ0 y0 Dr0 D0 _
    obtain ⟨pe, _⟩ := liftE_noExecOpLoop (reSampI I fn) Emb tbl stbl e0 ρ0 hno
    simp only [reSampC, liftC]
    split_ifs with hqf
    · simp only [_root_.ReductionDsl.Comp.queriesAt, he]; omega
    · have hren : ∀ ⦃w0⦄ (v : Var (t₂ :: Γ0) w0),
          (Env.cons (t := t₂) y0 (Env.cons (t := Ty.sum t₁ t₂) (Sum.inr y0) ρ0)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : Var Γ0 _) => Var.succ z) v) =
          (Env.cons y0 ρ0).get v := by
        intro w0 v; cases v <;> rfl
      have hwk := queriesAt_renameM (wOp (reSampI I fn) Emb tbl stbl) (fun _ => 0)
        (liftC (reSampI I fn) Emb tbl stbl (reSampC fn r0)) hren
      rw [queriesAt_bind_of_pureEval_qa _ _ _ _ _ pe]
      simp only [_root_.ReductionDsl.Comp.queriesAt, he, Expr.eval, Env.get, hwk]
      omega

end QueriesAtSound

/-! ## 5. Count bounds on `haltedPureKindRedSat` -/

section RkCount

variable {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
  (qep w : ℕ) (hw : RAMWordWindow w) (b : SignalPqxdh.QueryBudget) (qStart qDR qInst : ℕ)

/-- The original (unlifted) `KeyInd` reduction underlying `haltedPureKindRedSat`. -/
abbrev rOrig :=
  (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).kindRed

/-- Per-kind `MPrim`-query caps: kind `1` (`.roQuery`) gets the tighter RO bound. -/
@[expose] def cStepKC : Fin 2 → ℕ := fun k =>
  if k = 1 then min (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost
      (2 * bits (onlineClampedBudget b).q_total + 1610)
  else (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost

theorem Rk_init_queries_wtC_le :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).init.queries
      (wtC (hw := hwPos hw)) (fun _ => 0) ≤ (rOrig S ℓ MP qep b qStart qDR qInst).init.cost := by
  exact ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtC_le _)

attribute [local irreducible] Computational.Proofs.E2E.Dsl.CompositionHaltedReds.redsHalted in
theorem Rk_finish_queries_wtC_le :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).finish.queries
      (wtC (hw := hwPos hw)) (fun _ => 0) ≤ (rOrig S ℓ MP qep b qStart qDR qInst).finish.cost := by
  exact ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtC_le _)

theorem Rk_handle_queries_wtC_le :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).handle.queries
      (wtC (hw := hwPos hw)) (fun _ => 0) ≤ (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost := by
  exact ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans_le
    (inlR_liftC_reSampC_queries_wtC_le _)

/-- `.roQuery` handle: the `CompBoundL` derivation gives `≤ 2 * bits q_total + 1610`. -/
theorem Rk_handle_queriesAt_wtC_le_ro
    (s : (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).σ.denote)
    (sec : SignalPqxdh.Bytes) :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).handle.queriesAt
      (wtC (hw := hwPos hw)) (fun _ => 0)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
      2 * bits (onlineClampedBudget b).q_total + 1610 := by
  have hB := redsHalted_kindRed_roQuery_compBoundL S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT
    MP.sp.encT qep b qStart qDR qInst s sec
  have hS := queriesAt_liftC_reSampC_le_of_compBoundL (atomicSampFn ℓ Pt w (hwPos hw))
    (modelE ℓ Pt (SignalPqxdh.keyIndSpec S)) (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP)
    (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hw)))
    (fun o _ _ => atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT o) hB
  refine ((queriesAt_compUnInl _ _ _ _ _).trans ((queriesAt_compUnInl _ _ _ _ _).trans
    (queriesAt_inlR _ _ _ _ _))).trans_le ?_
  rw [wtC_inl_eq_wOp]
  exact Nat.le_of_mul_le_mul_left hS (by norm_num)

theorem Rk_handle_queriesAt_wtC_le
    (s : (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).σ.denote)
    (t : (bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).handle.queriesAt
      (wtC (hw := hwPos hw)) (fun _ => 0)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤
      cStepKC S ℓ MP qep b qStart qDR qInst (bhQueryKind t) := by
  have hst := (_root_.ReductionDsl.Comp.queriesAt_le_queries _ _ _
    (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))).trans
    (Rk_handle_queries_wtC_le S ℓ MP qep w hw b qStart qDR qInst)
  by_cases hk : bhQueryKind t = 1
  · obtain ⟨sec, rfl⟩ : ∃ sec, t = .inl (.inl (.roQuery sec)) := by
      rcases t with (q | q) | q
      · cases q <;> simp [bhQueryKind] at hk ⊢
      · simp [bhQueryKind] at hk
      · simp [bhQueryKind] at hk
    simp only [cStepKC, hk, ↓reduceIte]
    exact le_min hst (Rk_handle_queriesAt_wtC_le_ro S ℓ MP qep w hw b qStart qDR qInst s sec)
  · simp only [cStepKC, hk, ↓reduceIte]
    exact hst

/-- The four count conjuncts of `HaltedKindRedCodeResidual.cw_caps_le` for
`cInit := Rk.init.queries wtC 0`, `cFin := Rk.finish.queries wtC 0`, `cStepK := cStepKC`. -/
theorem Rk_count_caps :
    (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).init.queries
        (wtC (hw := hwPos hw)) (fun _ => 0) ≤ (rOrig S ℓ MP qep b qStart qDR qInst).init.cost ∧
      (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst).finish.queries
        (wtC (hw := hwPos hw)) (fun _ => 0) ≤ (rOrig S ℓ MP qep b qStart qDR qInst).finish.cost ∧
      cStepKC S ℓ MP qep b qStart qDR qInst 0 ≤ (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost ∧
      cStepKC S ℓ MP qep b qStart qDR qInst 1 ≤
        min (rOrig S ℓ MP qep b qStart qDR qInst).handle.cost
          (2 * bits (onlineClampedBudget b).q_total + 1610) :=
  ⟨Rk_init_queries_wtC_le S ℓ MP qep w hw b qStart qDR qInst,
    Rk_finish_queries_wtC_le S ℓ MP qep w hw b qStart qDR qInst,
    by simp [cStepKC], by simp [cStepKC]⟩

end RkCount

/-! ## 6. Packaging: `queriesAt wtC` bounds ⇒ `RAMPhaseMPrimCountAt` -/

section Package

open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
  (ramPhaseMPrimCountAt_queriesAt_of_phaseOKG ramPhaseMPrimCountAt_queriesAt_of_phaseOK
   decode_sum_head_false_isLeft)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (ramMPrimCountAt
  RAMPhaseMPrimCountAt)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open _root_.MainSecurity (ShortAnsAt)

/-- `ramMPrimCountAt` is monotone in the remaining count. -/
theorem ramMPrimCountAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime : ℕ) (ansBudget : spec.Domain → ℕ) :
    ∀ (fuel : ℕ) {m n : ℕ} {c : RAMCfg r}, m ≤ n →
      ramMPrimCountAt spec w p maxTime ansBudget fuel m c →
      ramMPrimCountAt spec w p maxTime ansBudget fuel n c
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, m, n, c, hmn, h => by
    intro st hst
    have h1 := h st hst
    revert h1
    split
    · split
      · split
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, ramMPrimCountAt_mono w p maxTime ansBudget fuel (by omega) h2⟩
        · exact ramMPrimCountAt_mono w p maxTime ansBudget fuel hmn
      · exact ramMPrimCountAt_mono w p maxTime ansBudget fuel hmn
    · intro _; trivial

/-- `RAMPhaseMPrimCountAt` is monotone in the count budget. -/
theorem ramPhaseMPrimCountAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w : ℕ} {p : RAMProgram r} {T m n : ℕ} {ansBudget : spec.Domain → ℕ}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseMPrimCountAt spec w p T m ansBudget snap bs) (hmn : m ≤ n) :
    RAMPhaseMPrimCountAt spec w p T n ansBudget snap bs :=
  fun c₀ hc₀ => ramMPrimCountAt_mono w p T ansBudget T hmn (h c₀ hc₀)

/-- Left-indicator weight on a sum spec domain (`1` on `.inl`, i.e. head bit `false`). -/
@[expose] def wtInl {α β : Type} : α ⊕ β → ℕ
  | .inl _ => 1
  | .inr _ => 0

theorem wtInl_head {α β : Type} [BitCodec α] [BitCodec β] (bs : List Bool) (q : α ⊕ β)
    (rest : List Bool) (h : BitCodec.decode (α := α ⊕ β) bs = some (q, rest))
    (hh : bs.head? = some false) : 1 ≤ wtInl q := by
  have := decode_sum_head_false_isLeft bs q rest h hh
  rcases q with q | q
  · exact le_rfl
  · simp at this

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w}

theorem wtInl_toQ_le_wtC (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    wtInl ((compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩) ≤ wtC g := by
  rw [wtC_eq_toQ g x]
  rcases (compKindIso S ℓ Pt MP w hw).toQ ⟨g, x⟩ with q | q <;> exact le_rfl

/-- **Packaging (`PhaseOKG`).** A `ρ`-specialized `wtC` count bound gives the phase's
`RAMPhaseMPrimCountAt` on `W_chal = MPrimG ℓ Pt + keyIndSpec S`. -/
theorem compKind_ramPhaseMPrimCountAt_of_phaseOKG {O : Ops (atomicSig ℓ Pt)}
    (ansW : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain → ℕ)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (Ans : AnsPred (compKindIface S ℓ Pt MP w hw))
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp O (compKindIface S ℓ Pt MP w hw) Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw))
      (ansW ∘ (compKindIso S ℓ Pt MP w hw).toQ) ⟨g, x⟩ y → Ans g x y)
    {cX : ℕ} (hc : cm.queriesAt wtC (fun _ => 0) ρ ≤ cX) :
    RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S) w p fuel cX ansW snap bs :=
  ramPhaseMPrimCountAt_mono
    (ramPhaseMPrimCountAt_queriesAt_of_phaseOKG (compKindIso S ℓ Pt MP w hw) ansW wtInl
      wtInl_head w enc Ans p fuel snap bs cm ρ m Rel h hPA wtC wtInl_toQ_le_wtC) hc

/-- **Packaging (`PhaseOK`).** -/
theorem compKind_ramPhaseMPrimCountAt_of_phaseOK {O : Ops (atomicSig ℓ Pt)}
    (ansW : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain → ℕ)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (Ans : AnsPred (compKindIface S ℓ Pt MP w hw))
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp O (compKindIface S ℓ Pt MP w hw) Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w RAMMacros.none enc Ans p fuel snap bs cm ρ m Rel)
    (hPA : ∀ g x y, ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw))
      (ansW ∘ (compKindIso S ℓ Pt MP w hw).toQ) ⟨g, x⟩ y → Ans g x y)
    {cX : ℕ} (hc : cm.queriesAt wtC (fun _ => 0) ρ ≤ cX) :
    RAMPhaseMPrimCountAt (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S) w p fuel cX ansW snap bs :=
  ramPhaseMPrimCountAt_mono
    (ramPhaseMPrimCountAt_queriesAt_of_phaseOK (compKindIso S ℓ Pt MP w hw) ansW wtInl
      wtInl_head w enc Ans p fuel snap bs cm ρ m Rel h hPA wtC wtInl_toQ_le_wtC) hc

end Package

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount
