/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations -- proof-setup: allow-public-import (statements mention KindPhasesHaltInit / KindPhasesHaltStep / KindPhasesHaltFin and sibling obligations)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import (statements mention compTwoOpsInst)
public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt -- proof-setup: allow-public-import (statements mention GenOKCFHT / ExtOKCHaltOn)
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Lists
import Computational.Proofs.WordRAM.Compile.Templates.ListAppend
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Templates.Tables
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Samplers
import Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp
import Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseWords
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWordsPerTag
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec

/-!
# `#66` Gap H9 Closers: `KindPhasesHaltInit`, `KindPhasesHaltStep`, `KindPhasesHaltFin` (`HaltedKindPhasesHaltClose`, SC5)

Untrusted, proofs only (`Computational/Proofs/`), `0` `sorry`, `0` heartbeat/recursion-depth raises,
`std3` axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Closes all three `phases_halt` obligations (`H9a`, `H9b`, `H9c`) from
`HaltedKindP6Obligations` at `rc := kindNatRC`, `InvN := kindInvN`, `Reach := kindReach`,
`f0/f1 := kindF0/kindF1`, `cInit/wInit/cFin/wFin/cStepK/wStepK := cInitK/wInitK/cFinK/wFinK/cStepKK/wStepKK`:

1. **§1. Unconditional `< kindSR` & `NatWidthOK` / `Fits` Closers at `kindΔ`:**
   From `hWin : RAMWordWindow w` and `hW : RAMWidthOK w (2 * (modelRAMTime + modelRAMTimeByKind)) nIO`
   alone (zero extra premises), proves:
   * `kindΔ_le_orig`: `kindΔ ≤ 55270 * R_orig.handle.cost + 532 * (nIO + 1)`
   * `kindNatRC_hmax_step_lt_sR` & `kindNatRC_hmax_init_lt_sR`:
     `Hmax (compNatHB nIO) kindΔ qTot + compNatTSS ℓ < kindSR` and
     `Hmax (compNatHB nIO) kindΔ qTot + compNatTSI < kindSR`
   * `kindNatRC_fin_lt_sR`:
     `compNatHB nIO + 2 * max ((qTot + 1) * kindΔ) (compNatTDF w + (35 * Rk.finish.cost + rc.fin.xMax)) + compNatTSF < kindSR`
   * `kindNatWidthOK_init`, `kindNatWidthOK_step`, and `kindFits_fin`.

2. **§2. Branch-Dynamic Halt-Touched Compiler (`compileExpr_okAtLT`, `compileComp_okAtL_onOHT`):**
   Upgrades `HaltedCompBounds.compileExpr_okAtL` / `concreteCompileComp_okAtL_on` to `GenOKFT` and
   `GenOKCFHT P` at `B * compCostAtL cm ρ + X ρ`, so `KindStepFuel` (`H7`) directly discharges the
   `compHandlePC_touched_where` time headroom `time ρ ≤ 35 * Rk.handle.cost + rc.step.xMax` without
   any separate `XS ≤ rc.step.xMax` premise.

3. **§3. Generic-`qcs` Closers for `KindPhasesHaltInit` (`H9a`) and `KindPhasesHaltFin` (`H9c`):**
   * `kindPhasesHaltInit`: proves `KindPhasesHaltInit` for **every** `qcs` at `twoOps := compTwoOpsInst`
     from `hPtW`, `hW`, `KindReachInitOK`, `KindFitsInit`, `KindInitDesSerOK` (zero `hLaw` needed).
   * `kindPhasesHaltFin`: proves `KindPhasesHaltFin` for **every** `qcs` at `twoOps := compTwoOpsInst`
     from `hPtW`, `hW`, `KindFitsFin`, `KindFinDesSerOKG` (zero `hLaw` needed).

4. **§4. `KindQFitStep` & `KindPhasesHaltStep` (`H9b`) + Bundled All-3-Phases Closer:**
   * `KindQFitStep`: the `.qfit` projection of P3's `KindOK` walk on `Rk.handle` (same binders as
     `KindFitsStep`).
   * `kindPhasesHaltStep_spec17` & `kindPhasesHalt_all_spec17`: proves `KindPhasesHaltStep` (and all
     3 H9 obligations together) at `twoOps := compTwoOpsInst` and `qcs := compKindQueryCodecSpec17`.

5. **§5. Machine-Checked Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`, `ℓ = 1` & `ℓ = 999999`) Witnesses:**
   Verifies `RAMWordWindow`, `modelWireMin ≤ n`, `RAMWidthOK`, `4 * B_step < kindSR`,
   `4 * B_fin < kindSR`, and instantiates `kindPhasesHalt_all_spec17` on `X25519Pt` + `adapterBaseMP`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt
  ansBudgetSum ramRunPhase ramTime stepFuel)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty Var atomicE2EOps
  atomicPureOps atomicSig bits e2eKeyIndTargetIface)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup keyIndSpec)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit bhQueryKind e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget
  sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs bhGame kindWire modelRAMTime
  modelRAMTimeByKind modelWireMin)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (bhE2ECostBudget_eq_factors
  e2eFreshScanInnerFactor e2ePerStepWeightedFactor)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy emptyDrvStateAtomicE
  finishKindClampedE initKindC sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (kindHandleHalted_cost_le)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (mkKindSubprogramsHaltedClamped_stepCost_le)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget
  onlineClampedBudget_q_total_le)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_eq
  shortAnsAt_singleOracleSigma_iff)
open Computational.Proofs.WordRAM.Compile.CanonQueries (LoopCanonOK QueryCodeCanonOn
  compQFit_of_queriesIn ramPhaseCanonQueriesWhere_mono
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso
  wireQDom_of_compQFit wireQDom_of_queriesIn wireQDom_true)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseFuel
  phaseOK_of_genOKC phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit compileRedB wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen blockAt_cast bits_pos
  codeBin codeCaseOpt codeCaseSum codeIte codeLet codeTern codeUn compileExpr exprExtra exprLen
  exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  CompMapCfmCode concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Slots exprFitsW gsupp numRegs regFp
  regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (ExprOK.arm ExprOK_caseOpt ExprOK_caseSum
  ExprOK_letE caseOptArm caseSumArm fits_ite iteHead iteHead_facts iteHead_length payloadCopy
  payloadCopy_length sumHead sumHead_length vacuous)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (consTail lenTail takeTail)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (appendLTail appendLTail_length)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (addOp andOp binFin boxFin copyFin
  copyFin_length divKOp eqOp fits_one ltOp modKOp mulKOp notOp pre_fits projFin r2 r3 subOp unFin)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tconstTail tgetTail tgetTail_length
  tsetTail tsetTail_length)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockTouched ExprOKT ExprTouched ExtOKOnT
  GenOKT InlineTbl.OKT framePre_win_lt_hp)
open Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase (compHandlePC_touched_where
  compInitPC_touched_where)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (CompMapCfmOKHT CompOKGHT_caseOpt
  CompOKGHT_caseSum CompOKGHT_ite SampCodeOKHT concreteCompMapCfmCode_okHT genCFHT_bind)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn compileComp_okOnHT
  compileExpr_okOnT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT CompOKGHT_ret ExtOKCHaltOn
  GenOKCFHT GenOKCHT QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp (ExprOKT_caseOpt
  ExprOKT_caseSum ExprOKT_letE caseGen_exprTouched iteHead_instrsTouchedBelow iteHead_isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables (ExprOKT_add
  ExprOKT_and ExprOKT_appendL ExprOKT_cons ExprOKT_divK ExprOKT_eqN ExprOKT_fst ExprOKT_inl
  ExprOKT_inr ExprOKT_len ExprOKT_lt ExprOKT_modK ExprOKT_mulK ExprOKT_not ExprOKT_pair ExprOKT_snd
  ExprOKT_some ExprOKT_sub ExprOKT_take ExprOKT_tconst ExprOKT_tget ExprOKT_tset)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD bhQueryTD_mono
  compNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (compKindExactBuf
  compKindExactBuf_imp_keyInd compKindExactBuf_imp_qBufWD concreteCompileComp_canonAtL_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  compCostAtL_le_cost exprCostAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindStepRelCanon
  RAMPhaseMPrimCountAt mpArgsOfBundle ramPhaseHaltsAt_mono redsHalted_kindRed_unlifted_costs_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (activeAnsPred compTwoOpsInst
  gsupp_eq_activeAnsPred wireEval_allWireQueriesIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (active_finite_of_le_compKindAnsPred
  cFinK cInitK cStepKK handle_words_le_wStepKK kindF0 kindF1 kindNatRC kindXF kindXI kindXS
  wFinK wInitK wStepKK xb_step_exactX)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt (QueryCodeCleanOn
  concreteCompileComp_cleanAtL_on concreteCompileComp_cleanOn_on phase_clean_wCost
  ramPhaseHaltsAt_of_clean_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFinDesSerOKG
  KindFitsFin KindFitsInit KindFitsStep KindInitDesSerOK KindPhasesHaltFin KindPhasesHaltInit
  KindPhasesHaltStep KindReachInitOK KindReachStepOK KindStepDesSerOKG KindStepFuel kindQBufOK
  kindRBase kindSR)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount (Rk_finish_queries_wtC_le
  Rk_handle_queriesAt_wtC_le Rk_init_queries_wtC_le compKind_ramPhaseMPrimCountAt_of_phaseOK
  ramPhaseMPrimCountAt_mono wtC wtInl wtInl_head wtInl_toQ_le_wtC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (ramMPrimCountAt_of_wCost
  wCost_mono wCost_simulateQ_wireIso wireEval_queriesWithinAt)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (Rk_finish_queries_wtW_le
  Rk_init_queries_wtW_le eighteen_ell_add_28_le_sessionIOBound kindNatRC_compReq_room
  kindNatRC_xb_finish_all kindNatRC_xb_init)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (finishKindClampedE_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS kindInvN kindQTot
  kindReach kindΔ kindΔ_init_le kindΔ_step_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD (rkQueryArgOK
  rk_finish_queries_wtIO_zero rk_init_queries_wtIO_zero wtIO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (haltedPureKindRedSat_phases_eq_lowerKindC
  lowerKindC_bind lowerKindC_ret lowerKindC_sample_pure lowerKindE_pure queriesAt_wtIOScaled_zero
  queries_wtIOScaled_le rkTagWord_le wtConst wtConst_keyInd_eq_zero wtConst_op_le
  wtIOScaled)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (
  compKindExtCodeC17_extOKCHaltOn compKindQueryCode17_canonOn_exact
  compKindQueryCode17_cleanOn_wire compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWordsPerTag (compKindWireWt
  compKindWireWt_toQ ramPhaseMPrimWordsAt_of_split_phaseOK_wireIso
  ramPhaseMPrimWordsAt_of_split_wCost_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNatTDF compNatTDI compNatTDS compNatTSF compNatTSI compNatTSS compNat_inOK
  compNat_layoutOK_kind compNat_sR_fits_w two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
  (compFinishPC_touched_where_flex compFullEMF_twoOps_extOKOnT_cap_aEnc compKindWireShortAns
  compilePhase_compOKGHT_of_genOKCHT extraTblOfTwoOps_twoUncoveredInlineOps97_OKT
  hResp_pair_of_shortAnsAt ramPhaseHaltsStepAt_mono_post touched_wireIso twoUncoveredInlineOps97)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (atomicE2EOps_one_le_cost compKindBij
  compKindIface compKindIso compKindSampCode e2eActiveTag hwPos liftC_cost_le60
  modelRawTbl_postLe60 pureKindRedOf)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compFullEMF
  compFullEMF_extOKOn_cap compOpSizeCap compUnInl compUnInl_cost)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (compQFit_true shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec blockAt_append)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)

local instance instCompKindDomCodecH9 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) :=
  (compKindBij S ℓ Pt MP w hw).domCodec

local instance instCompKindPairCodecH9 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) :=
  (compKindBij S ℓ Pt MP w hw).pairCodec

private theorem hw_35 {w : ℕ} (hWin : RAMWordWindow w) : 23 * w + 30 ≤ 128 * 35 := by
  have := hWin.2; omega

/-! ## §1. Unconditional `< kindSR` & `NatWidthOK` / `Fits` Closers at `kindΔ` -/

section KindSRBounds

private theorem inlR_cost_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ S₀ T) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      (Comp.inlR I Rt c).cost = c.cost
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt c, inlR_cost_eq Rt k]
  | _, _, .ite _ c d => by simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt c, inlR_cost_eq Rt d]
  | _, _, .caseOpt _ n s => by
      simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt n, inlR_cost_eq Rt s]
  | _, _, .caseSum _ l r => by
      simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt l, inlR_cost_eq Rt r]
  | _, _, .iter _ _ body => by simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt body]
  | _, _, .findM _ _ p => by simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt p]
  | _, _, .anyM _ _ p => by simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt p]
  | _, _, .mapM _ _ f => by simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt f]
  | _, _, .consumeFirstM _ _ p _ => by simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt p]
  | _, _, .foldM _ _ _ f => by simp only [Comp.inlR, Comp.cost, inlR_cost_eq Rt f]

private theorem pureifyRed_costs_eq {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicE2EOps ℓ P C K decT encT) I G Cd rIn aIn aOut out)
    (h : CompOps IsPureE2EOp R.init ∧ CompOps IsPureE2EOp R.handle ∧ CompOps IsPureE2EOp R.finish) :
    (PureifyOps.pureifyRed R h).init.cost = R.init.cost ∧
    (PureifyOps.pureifyRed R h).handle.cost = R.handle.cost ∧
    (PureifyOps.pureifyRed R h).finish.cost = R.finish.cost :=
  ⟨(compUnInl_cost _ _).trans (compUnInl_cost R.init _),
   (compUnInl_cost _ _).trans (compUnInl_cost R.handle _),
   (compUnInl_cost _ _).trans (compUnInl_cost R.finish _)⟩

private theorem pureKindRedOf_phase_costs_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (R_orig : CostedReduction (atomicE2EOps ℓ MP.P MP.sP.C MP.sP.K MP.sP.decT MP.sP.encT)
      (e2eKeyIndTargetIface S ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool) :
    let Rk := HaltedInst.withCodecSat w
      (pureKindRedOf S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) R_orig)
    Rk.init.cost ≤ 122 * R_orig.init.cost ∧
    Rk.handle.cost ≤ 122 * R_orig.handle.cost ∧
    Rk.finish.cost ≤ 122 * R_orig.finish.cost := by
  intro Rk
  have hc1 := atomicE2EOps_one_le_cost ℓ MP.P MP.sP.C MP.sP.K MP.sP.decT MP.sP.encT
  have hP := modelRawTbl_postLe60 ℓ Pt (keyIndSpec S) (mpArgsOfBundle MP)
  let IR := Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)
  let Emb := Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S)
  let R₀ := Computational.Proofs.WordRAM.Compile.ReSamp.reSampR
    (I := e2eKeyIndTargetIface S ℓ Pt)
    (Computational.Proofs.WordRAM.Form1.ReSampModelLink.atomicSampFn ℓ Pt w (hwPos hWin)) R_orig
  have hI := (liftC_cost_le60 (I := IR) (Emb := Emb)
    (stbl := Computational.Proofs.ReductionDsl.OpQuerySess.noStbl IR) hc1 hP R₀.init).2
  have hH := (liftC_cost_le60 (I := IR) (Emb := Emb)
    (stbl := Computational.Proofs.ReductionDsl.OpQuerySess.noStbl IR) hc1 hP R₀.handle).2
  have hF := (liftC_cost_le60 (I := IR) (Emb := Emb)
    (stbl := Computational.Proofs.ReductionDsl.OpQuerySess.noStbl IR) hc1 hP R₀.finish).2
  change _ ≤ 122 * (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC _ R_orig.init).cost at hI
  change _ ≤ 122 * (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC _ R_orig.handle).cost at hH
  change _ ≤ 122 * (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC _ R_orig.finish).cost at hF
  rw [cost_reSampC] at hI hH hF
  obtain ⟨eI, eH, eF⟩ := pureifyRed_costs_eq _
    (Inst1.redOps_isPure_liftRestRed ℓ Pt (keyIndSpec S) (mpArgsOfBundle MP) R₀)
  exact ⟨(eI.trans (inlR_cost_eq _ _)).trans_le hI,
    (eH.trans (inlR_cost_eq _ _)).trans_le hH,
    (eF.trans (inlR_cost_eq _ _)).trans_le hF⟩

private theorem rk_phase_costs_le {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    Rk.init.cost ≤ 122 * R_orig.init.cost ∧
    Rk.handle.cost ≤ 122 * R_orig.handle.cost ∧
    Rk.finish.cost ≤ 122 * R_orig.finish.cost :=
  pureKindRedOf_phase_costs_le S ℓ MP w hWin _

private theorem kindRedHalted_clamped_init_cost_le {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (C : CryptoGames.LibsignalSession.Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    {TrackInv : ℕ →
      Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack C.F
        CryptoVerification.E2E.Bytes → Prop}
    (smStep : Computational.Proofs.E2E.Dsl.KindRedHaltedInst.HaltedLocalSmKindStepInst
      S ℓ Pt P C K decT encT TrackInv)
    (b_on : QueryBudget) (qStart qInst qep : ℕ) :
    (Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted
      (Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped smStep b_on)
      b_on qStart qInst qep).init.cost ≤ 60 := by
  have h := Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC_cost
    (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
    (Γ := [.unit])
  dsimp only [Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted,
    Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped,
    Comp.cost, Expr.cost, Expr.v0,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindCost] at h ⊢
  omega

private theorem rOrig_init_cost_le {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (C : CryptoGames.LibsignalSession.Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (qep : ℕ) (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed.init.cost ≤ 60 := by
  dsimp only [redsHalted]
  exact kindRedHalted_clamped_init_cost_le S ℓ P C K decT encT _ _ qStart qInst qep

private theorem e2ePerStepWeightedFactor_mono_qTotal (S : Setup)
    {b₁ b₂ : QueryBudget} (hb : b₁.q_total ≤ b₂.q_total) (qStart qInst qep ℓ : ℕ) :
    e2ePerStepWeightedFactor S b₁ qStart qInst qep ℓ ≤
      e2ePerStepWeightedFactor S b₂ qStart qInst qep ℓ := by
  have hId : min b₁.q_total S.N_id ≤ min b₂.q_total S.N_id :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hSpk : min b₁.q_total S.N_spk_tot ≤ min b₂.q_total S.N_spk_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hOpk : min b₁.q_total S.N_opk_tot ≤ min b₂.q_total S.N_opk_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hSend : min b₁.q_total S.N_send_tot ≤ min b₂.q_total S.N_send_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hRecv : min b₁.q_total S.N_recv_tot ≤ min b₂.q_total S.N_recv_tot :=
    Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans hb, Nat.min_le_right _ _⟩
  have hInst : min qStart (min b₁.q_total S.N_send_tot) ≤
      min qStart (min b₂.q_total S.N_send_tot) :=
    Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans hSend⟩
  dsimp only [e2ePerStepWeightedFactor]
  omega

private theorem kindRedHalted_clamped_handle_cost_le {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (C : CryptoGames.LibsignalSession.Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    {TrackInv : ℕ →
      Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack C.F
        CryptoVerification.E2E.Bytes → Prop}
    (smStep : Computational.Proofs.E2E.Dsl.KindRedHaltedInst.HaltedLocalSmKindStepInst
      S ℓ Pt P C K decT encT TrackInv)
    (b : QueryBudget) (qStart qDR qInst qep : ℕ) :
    let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
    (b.q_total + qStart + qDR + 1) *
      (Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted
        (Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped smStep b_on)
        b_on qStart qInst qep).handle.cost ≤
      bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  dsimp only [Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted]
  have h1 := kindHandleHalted_cost_le
    (Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped
      smStep (onlineClampedBudget b))
    (onlineClampedBudget b) qStart qInst qep
  have h2 := mkKindSubprogramsHaltedClamped_stepCost_le
    smStep (onlineClampedBudget b) qStart qInst qep
  have hHand :
      (Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted
        (Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped
          smStep (onlineClampedBudget b))
        (onlineClampedBudget b) qStart qInst qep).cost ≤
      2 ^ 10 * e2ePerStepWeightedFactor S (onlineClampedBudget b) qStart qInst qep ℓ :=
    (Nat.le_add_right _ 64).trans (h1.trans h2)
  change (b.q_total + qStart + qDR + 1) *
      (Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted
        (Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped
          smStep (onlineClampedBudget b))
        (onlineClampedBudget b) qStart qInst qep).cost ≤
      bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  generalize (Computational.Proofs.E2E.Dsl.KindRedHalted.kindHandleHalted
    (Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped
      smStep (onlineClampedBudget b))
    (onlineClampedBudget b) qStart qInst qep).cost = cH at hHand ⊢
  have hmul := Nat.mul_le_mul_left (b.q_total + qStart + qDR + 1) hHand
  refine Nat.le_min.mpr ⟨?_, ?_⟩
  · have hW := e2ePerStepWeightedFactor_mono_qTotal S (onlineClampedBudget_q_total_le b)
      qStart qInst qep ℓ
    have hHandU : cH ≤ 2 ^ 10 * e2ePerStepWeightedFactor S b qStart qInst qep ℓ :=
      hHand.trans (Nat.mul_le_mul_left (2 ^ 10) hW)
    have hmulU := Nat.mul_le_mul_left (b.q_total + qStart + qDR + 1) hHandU
    have heqU : (b.q_total + qStart + qDR + 1) *
        (2 ^ 10 * e2ePerStepWeightedFactor S b qStart qInst qep ℓ) =
        2 ^ 10 * (b.q_total + qStart + qDR + 1) *
          e2ePerStepWeightedFactor S b qStart qInst qep ℓ := by ring
    rw [heqU] at hmulU
    rw [bhE2ECostBudget_eq_factors]
    exact hmulU.trans (Nat.le_add_right _ _)
  · have hring : (b.q_total + qStart + qDR + 1) *
        (2 ^ 10 * e2ePerStepWeightedFactor S (onlineClampedBudget b) qStart qInst qep ℓ) ≤
        2 ^ 11 * (b.q_total + qStart + qDR + 1) *
          e2ePerStepWeightedFactor S (onlineClampedBudget b) qStart qInst qep ℓ := by
      have heq : (b.q_total + qStart + qDR + 1) *
          (2 ^ 10 * e2ePerStepWeightedFactor S (onlineClampedBudget b) qStart qInst qep ℓ) =
          2 ^ 10 * (b.q_total + qStart + qDR + 1) *
            e2ePerStepWeightedFactor S (onlineClampedBudget b) qStart qInst qep ℓ := by ring
      rw [heq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have hSplit : 2 ^ 11 * (b.q_total + qStart + qDR + 1) *
        e2ePerStepWeightedFactor S (onlineClampedBudget b) qStart qInst qep ℓ ≤
        bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ := by
      dsimp only [bhE2ECostBudgetSplit, e2ePerStepWeightedFactor, onlineClampedBudget]
      exact Nat.le_add_right _ _
    exact le_trans hmul (le_trans hring hSplit)

private theorem qTot_succ_mul_rOrig_handle_le {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (C : CryptoGames.LibsignalSession.Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (qep : ℕ) (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    (qTot + 1) * R_orig.handle.cost ≤ bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
  dsimp only [redsHalted]
  exact kindRedHalted_clamped_handle_cost_le S ℓ P C K decT encT _ b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) qep

private theorem nIO_ge_276M (ℓ qep n : ℕ) : 276824064 ≤ sessionIOBound ℓ qep n := by
  have h := two_pow_28_le_sessionIOBound ℓ qep n
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [h28] at h
  exact h

private theorem ramTime_ge_arith (B_cost qTot nIO : ℕ) :
    65536 * B_cost + 1024 * ((qTot + 1) * (nIO + 1)) ≤ ramTime B_cost qTot nIO := by
  unfold ramTime ramTimeK ramQueryIOK ramTime0
  linarith

private theorem delta_arith {w nIO cIk cHk cIo cHo xI xS : ℕ}
    (hw192 : w ≤ 192) (hn28 : 276824064 ≤ nIO)
    (hxI : xI = kindXI) (hxS : xS = kindXS cHo nIO)
    (hI122 : cIk ≤ 122 * cIo) (hH122 : cHk ≤ 122 * cHo) (hIOrig : cIo ≤ 60) :
    compNatTDI w + compNatTDS w nIO + 35 * (cIk + cHk) + xI + xS ≤
      55270 * cHo + 533 * (nIO + 1) := by
  subst hxI; subst hxS
  unfold compNatTDI compNatTDS bhQueryTD kindXI kindXS
  linarith

private theorem step_lt_sR_arith {ℓ nIO Δ qTot cHo B_cost T_u T_k : ℕ}
    (hn18 : 18 * ℓ + 2 ^ 28 ≤ nIO)
    (hΔ : Δ ≤ 55270 * cHo + 533 * (nIO + 1))
    (hStepB : (qTot + 1) * cHo ≤ B_cost)
    (hRamGe : 65536 * B_cost + 1024 * ((qTot + 1) * (nIO + 1)) ≤ T_u) :
    Hmax (compNatHB nIO) Δ qTot + compNatTSS ℓ < 2 * (T_u + T_k) + nIO + 2 := by
  have hq2 : qTot + 2 ≤ 2 * (qTot + 1) := by linarith
  have hMulΔ : (qTot + 2) * Δ ≤ 110540 * B_cost + 1066 * ((qTot + 1) * (nIO + 1)) := by
    calc (qTot + 2) * Δ
        ≤ (2 * (qTot + 1)) * (55270 * cHo + 533 * (nIO + 1)) := Nat.mul_le_mul hq2 hΔ
      _ = 110540 * ((qTot + 1) * cHo) + 1066 * ((qTot + 1) * (nIO + 1)) := by ring
      _ ≤ 110540 * B_cost + 1066 * ((qTot + 1) * (nIO + 1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 110540 hStepB) _
  have hHBTSS : compNatHB nIO + compNatTSS ℓ ≤ 85 * ((qTot + 1) * (nIO + 1)) := by
    have h1 : compNatHB nIO + compNatTSS ℓ ≤ 85 * (nIO + 1) := by
      unfold compNatHB compNatTSS
      linarith
    exact h1.trans (Nat.mul_le_mul_left 85 (Nat.le_mul_of_pos_left _ (Nat.succ_pos qTot)))
  unfold Hmax
  linarith

private theorem fin_lt_sR_arith {w nIO Δ qTot cIo cHo cFo cFk xF B_cost T_u T_k : ℕ}
    (hw192 : w ≤ 192) (hn28 : 276824064 ≤ nIO)
    (hxF : xF = kindXF cFo)
    (hΔ : Δ ≤ 55270 * cHo + 533 * (nIO + 1))
    (hStepB : (qTot + 1) * cHo ≤ B_cost)
    (hF122 : cFk ≤ 122 * cFo)
    (hUnCost : cIo + qTot * cHo + cFo ≤ B_cost)
    (hRamGe : 65536 * B_cost + 1024 * ((qTot + 1) * (nIO + 1)) ≤ T_u) :
    compNatHB nIO + 2 * max ((qTot + 1) * Δ) (compNatTDF w + (35 * cFk + xF)) + compNatTSF <
      2 * (T_u + T_k) + nIO + 2 := by
  subst hxF
  have hFoLe : cFo ≤ B_cost := (Nat.le_add_left cFo (cIo + qTot * cHo)).trans hUnCost
  have hBr1 : (qTot + 1) * Δ ≤ 55270 * B_cost + 533 * ((qTot + 1) * (nIO + 1)) := by
    calc (qTot + 1) * Δ
        ≤ (qTot + 1) * (55270 * cHo + 533 * (nIO + 1)) := Nat.mul_le_mul_left (qTot + 1) hΔ
      _ = 55270 * ((qTot + 1) * cHo) + 533 * ((qTot + 1) * (nIO + 1)) := by ring
      _ ≤ 55270 * B_cost + 533 * ((qTot + 1) * (nIO + 1)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 55270 hStepB) _
  have hBr2 : compNatTDF w + (35 * cFk + kindXF cFo) ≤
      55270 * B_cost + 533 * ((qTot + 1) * (nIO + 1)) := by
    have h1 : compNatTDF w + (35 * cFk + kindXF cFo) ≤ 4520 * B_cost + (nIO + 1) := by
      unfold compNatTDF kindXF
      linarith
    have h2 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos qTot)
    linarith
  have hMax : 2 * max ((qTot + 1) * Δ) (compNatTDF w + (35 * cFk + kindXF cFo)) ≤
      110540 * B_cost + 1066 * ((qTot + 1) * (nIO + 1)) := by
    have hm := Nat.mul_le_mul_left 2 (max_le hBr1 hBr2)
    linarith
  have hHB : compNatHB nIO + compNatTSF ≤ 5 * ((qTot + 1) * (nIO + 1)) := by
    have h1 : compNatHB nIO + compNatTSF ≤ 5 * (nIO + 1) := by
      unfold compNatHB compNatTSF
      linarith
    exact h1.trans (Nat.mul_le_mul_left 5 (Nat.le_mul_of_pos_left _ (Nat.succ_pos qTot)))
  linarith

section PerInstanceBounds

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

/-- **Unconditional linear bound on `kindΔ`:**
`kindΔ ≤ 55270 * R_orig.handle.cost + 533 * (nIO + 1)`. -/
theorem kindΔ_le_orig :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs ≤
      55270 * R_orig.handle.cost + 533 * (nIO + 1) := by
  obtain ⟨hI122, hH122, -⟩ := rk_phase_costs_le S ℓ MP qep w hWin b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  have hxI : (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).init.xMax = kindXI := rfl
  have hxS : (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.xMax =
      kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost
        (sessionIOBound ℓ qep n) := rfl
  unfold kindΔ
  exact delta_arith hWin.2 (nIO_ge_276M ℓ qep n) hxI hxS hI122 hH122
    (rOrig_init_cost_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))

/-- **Unconditional `< kindSR` bound for `handle` (`compHandlePC`):**
`Hmax (compNatHB nIO) kindΔ qTot + compNatTSS ℓ < kindSR`. -/
theorem kindNatRC_hmax_step_lt_sR :
    Hmax (compNatHB (sessionIOBound ℓ qep n))
        (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs) (kindQTot b qStart qs) +
      compNatTSS ℓ <
      kindSR S ℓ qep n b qStart qs :=
  step_lt_sR_arith (eighteen_ell_add_28_le_sessionIOBound ℓ qep n)
    (kindΔ_le_orig S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (qTot_succ_mul_rOrig_handle_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT
      MP.sP.encT b qStart qs)
    (ramTime_ge_arith _ (kindQTot b qStart qs) (sessionIOBound ℓ qep n))

/-- **Unconditional `< kindSR` bound for `init` (`compInitPC`):**
`Hmax (compNatHB nIO) kindΔ qTot + compNatTSI < kindSR`. -/
theorem kindNatRC_hmax_init_lt_sR :
    Hmax (compNatHB (sessionIOBound ℓ qep n))
        (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs) (kindQTot b qStart qs) +
      compNatTSI <
      kindSR S ℓ qep n b qStart qs := by
  refine lt_of_le_of_lt (Nat.add_le_add_left ?_ _)
    (kindNatRC_hmax_step_lt_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs)
  unfold compNatTSI compNatTSS; linarith

/-- **Unconditional `< kindSR` bound for `finish` (`compFinishPC`, flexible-`Δ`):**
`compNatHB nIO + 2 * max ((qTot + 1) * kindΔ) (compNatTDF w + (35 * Rk.finish.cost + rc.fin.xMax)) + compNatTSF < kindSR`. -/
theorem kindNatRC_fin_lt_sR :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    compNatHB nIO +
      2 * max ((qTot + 1) * kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
        (compNatTDF w + (35 * Rk.finish.cost + rc.fin.xMax)) + compNatTSF <
      kindSR S ℓ qep n b qStart qs := by
  obtain ⟨-, -, hF122⟩ := rk_phase_costs_le S ℓ MP qep w hWin b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  exact fin_lt_sR_arith hWin.2 (nIO_ge_276M ℓ qep n) rfl
    (kindΔ_le_orig S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (qTot_succ_mul_rOrig_handle_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT
      MP.sP.encT b qStart qs)
    hF122
    (redsHalted_kindRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT
      MP.sP.encT b qStart qs).1
    (ramTime_ge_arith _ (kindQTot b qStart qs) (sessionIOBound ℓ qep n))

/-- **Unconditional `NatWidthOK` for `init` at `kindΔ`** from `hWin` + `hW`. -/
theorem kindNatWidthOK_init
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    NatWidthOK w (compNatHB (sessionIOBound ℓ qep n))
      (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs) (kindQTot b qStart qs) compNatTSI := by
  have hFitsSR : Fits w (kindSR S ℓ qep n b qStart qs) :=
    (compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW).2.1
  have hlt := kindNatRC_hmax_init_lt_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs
  exact ⟨by have := hWin.1; omega, fits_mono hlt.le hFitsSR⟩

/-- **Unconditional `NatWidthOK` for `step` at `kindΔ`** from `hWin` + `hW`. -/
theorem kindNatWidthOK_step
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    NatWidthOK w (compNatHB (sessionIOBound ℓ qep n))
      (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs) (kindQTot b qStart qs) (compNatTSS ℓ) := by
  have hFitsSR : Fits w (kindSR S ℓ qep n b qStart qs) :=
    (compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW).2.1
  have hlt := kindNatRC_hmax_step_lt_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs
  exact ⟨by have := hWin.1; omega, fits_mono hlt.le hFitsSR⟩

end PerInstanceBounds
end KindSRBounds

/-! ## §2. Branch-Dynamic Halt-Touched Compiler (`GenOKFT`, `compileExpr_okAtLT`, `compileComp_okAtL_onOHT`) -/

section BranchDynamicTouched

variable {S₀ : Sig} {O : Ops S₀} {w : ℕ} {M : RAMMacros}
  {enc : (b : S₀.Base) → S₀.den b → List Bool} {B : ℕ}

/-- Bundled `ExprOKT` generator contract at an arbitrary environment-indexed time bound `F`. -/
@[expose] def GenOKFT {Γ : List (Ty S₀)} {t : Ty S₀}
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (g : Gen) (len req : ℕ) (F : Env Γ → ℕ) (e : Expr O Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : ℕ), req ≤ room →
      BlockAt p o (g offs dst o) → ExprOKT w M enc p o len e offs dst room time

private theorem GenOKT.toFT {Γ : List (Ty S₀)} {t : Ty S₀} {g : Gen} {len req : ℕ}
    {X : Env Γ → ℕ} {e : Expr O Γ t}
    (h : GenOKT w M enc B g len req X e) :
    GenOKFT w M enc g len req (fun ρ => B * e.cost + X ρ) e := h

private theorem gen_unFT {Γ : List (Ty S₀)} {t ta : Ty S₀} (e : Expr O Γ t) (a : Expr O Γ ta)
    {ga : Gen} {la ra : ℕ} {Fa F : Env Γ → ℕ}
    (fin : Slots → ℕ → ℕ → List (RAMInstr numRegs)) (k tk : ℕ)
    (hA : GenOKFT w M enc ga la ra Fa a)
    (hlen : ∀ offs dst o, (fin offs dst o).length = k)
    (hcost : ∀ ρ, Fa ρ + tk ≤ F ρ)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o tA, 2 ≤ room →
      ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA →
      BlockAt p (o + la) (fin offs dst (o + la)) →
      ExprOKT w M enc p o (la + k) e offs dst room (fun ρ => tA ρ + tk)) :
    GenOKFT w M enc (codeUn ga la fin) (la + k) (max 2 (ra + 1)) F e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst o => by simp [codeUn, hlA, hlen], fun ρ => tA ρ + tk,
    fun ρ => by have := hbA ρ; have := hcost ρ; dsimp only at *; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeUn] at hblk
  exact hok p offs dst room o tA (by omega)
    (okA p offs (dst + 1) (room - 1) o (by omega) hblk.left)
    (blockAt_cast (o + la) hblk.right (by rw [hlA]))

private theorem gen_binFT {Γ : List (Ty S₀)} {t ta tb : Ty S₀} (e : Expr O Γ t)
    (a : Expr O Γ ta) (b : Expr O Γ tb)
    {ga gb : Gen} {la lb ra rb : ℕ} {Fa Fb F : Env Γ → ℕ}
    (fin : Slots → ℕ → ℕ → List (RAMInstr numRegs)) (k tk : ℕ)
    (hA : GenOKFT w M enc ga la ra Fa a) (hB : GenOKFT w M enc gb lb rb Fb b)
    (hlen : ∀ offs dst o, (fin offs dst o).length = k)
    (hcost : ∀ ρ, Fa ρ + Fb ρ + tk ≤ F ρ)
    (hok : ∀ (p : RAMProgram numRegs) offs dst room o tA tB, 3 ≤ room →
      ExprOKT w M enc p o la a offs (dst + 1) (room - 1) tA →
      ExprOKT w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB →
      BlockAt p (o + la + lb) (fin offs dst (o + la + lb)) →
      ExprOKT w M enc p o (la + lb + k) e offs dst room (fun ρ => tA ρ + tB ρ + tk)) :
    GenOKFT w M enc (codeBin ga gb la lb fin) (la + lb + k) (max 3 (max (ra + 1) (rb + 2))) F e := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeBin, hlA, hlB, hlen]; try omega,
    fun ρ => tA ρ + tB ρ + tk,
    fun ρ => by have := hbA ρ; have := hbB ρ; have := hcost ρ; dsimp only at *; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeBin] at hblk
  exact hok p offs dst room o tA tB (by omega)
    (okA p offs (dst + 1) (room - 1) o (by omega) hblk.left.left)
    (okB p offs (dst + 2) (room - 2) (o + la) (by omega)
      (blockAt_cast (o + la) hblk.left.right (by rw [hlA])))
    (blockAt_cast (o + la + lb) hblk.right (by simp only [List.length_append, hlA, hlB]; omega))

private theorem gen_tsetFT {Γ : List (Ty S₀)} {t : Ty S₀}
    (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat) (a : Expr O Γ t)
    {gm gi ga : Gen} {lm li la rm ri ra : ℕ} {Fm Fi Fa F : Env Γ → ℕ}
    (hM : GenOKFT w M enc gm lm rm Fm m) (hI : GenOKFT w M enc gi li ri Fi i)
    (hA : GenOKFT w M enc ga la ra Fa a)
    (hcost : ∀ ρ, Fm ρ + Fi ρ + Fa ρ + (23 * w + 30) ≤ F ρ) :
    GenOKFT w M enc (codeTern gm gi ga lm li la (fun _ dst o => tsetTail w dst o))
      (lm + li + la + 52) (max 4 (max (rm + 1) (max (ri + 2) (ra + 3)))) F (Expr.tset m i a) := by
  obtain ⟨hlM, tM, hbM, okM⟩ := hM
  obtain ⟨hlI, tI, hbI, okI⟩ := hI
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst o => by simp [codeTern, hlM, hlI, hlA, tsetTail_length]; try omega,
    fun ρ => tM ρ + tI ρ + tA ρ + (23 * w + 30),
    fun ρ => by have := hbM ρ; have := hbI ρ; have := hbA ρ; have := hcost ρ; dsimp only at *; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeTern] at hblk
  exact ExprOKT_tset (by omega)
    (okM p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left)
    (okI p offs (dst + 2) (room - 2) (o + lm) (by omega)
      (blockAt_cast (o + lm) hblk.left.left.right (by rw [hlM])))
    (okA p offs (dst + 3) (room - 3) (o + lm + li) (by omega)
      (blockAt_cast (o + lm + li) hblk.left.right
        (by simp only [List.length_append, hlM, hlI]; try omega)))
    (blockAt_cast (o + lm + li + la) hblk.right
      (by simp only [List.length_append, hlM, hlI, hlA]; try omega))

private theorem gen_lenFT {Γ : List (Ty S₀)} {t : Ty S₀} (l : Expr O Γ (.list t))
    {gl : Gen} {ll rl : ℕ} {Fl F : Env Γ → ℕ}
    (hL : GenOKFT w M enc gl ll rl Fl l) (hcost : ∀ ρ, Fl ρ + 5 ≤ F ρ) :
    GenOKFT w M enc (fun offs dst o => gl offs dst o ++ lenTail dst) (ll + 5)
      (max 1 rl) F (Expr.len l) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  refine ⟨fun offs dst o => by simp only [List.length_append, hlL]; rfl,
    fun ρ => tL ρ + 5, fun ρ => by have := hbL ρ; have := hcost ρ; dsimp only at *; omega, ?_⟩
  intro p offs dst room o hr hblk
  exact ExprOKT_len (by omega) (okL p offs dst room o (by omega) hblk.left)
    (blockAt_cast (o + ll) hblk.right (by rw [hlL]))

private theorem gen_takeFT {Γ : List (Ty S₀)} {t : Ty S₀}
    (n : Expr O Γ .nat) (l : Expr O Γ (.list t))
    {gn gl : Gen} {ln ll rn rl : ℕ} {Fn Fl F : Env Γ → ℕ}
    (hN : GenOKFT w M enc gn ln rn Fn n) (hL : GenOKFT w M enc gl ll rl Fl l)
    (hcost : ∀ ρ, Fn ρ + Fl ρ + 19 ≤ F ρ) :
    GenOKFT w M enc (fun offs dst o => gn offs dst o ++ gl offs (dst + 1) (o + ln) ++
      takeTail dst) (ln + ll + 19) (max 2 (max rn (rl + 1))) F (Expr.take n l) := by
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  refine ⟨fun offs dst o => by simp only [List.length_append, hlN, hlL]; rfl,
    fun ρ => tN ρ + tL ρ + 19,
    fun ρ => by have := hbN ρ; have := hbL ρ; have := hcost ρ; dsimp only at *; omega, ?_⟩
  intro p offs dst room o hr hblk
  exact ExprOKT_take (by omega)
    (okN p offs dst room o (by omega) hblk.left.left)
    (okL p offs (dst + 1) (room - 1) (o + ln) (by omega)
      (blockAt_cast (o + ln) hblk.left.right (by rw [hlN])))
    (blockAt_cast (o + ln + ll) hblk.right (by simp only [List.length_append, hlN, hlL]; omega))

private theorem ExprOKT_ite_at {p : RAMProgram numRegs} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : Expr O Γ .bool) (a b : Expr O Γ t)
    (offs : Slots) (dst room o lc la lb : ℕ) (tC tA tB : Env Γ → ℕ) (hroom : 2 ≤ room)
    (hC : ExprOKT w M enc p o lc x offs (dst + 1) (room - 1) tC)
    (hhead : BlockAt p (o + lc) (iteHead dst))
    (hbr : p[o + (lc + 4)]? = some (.branch (.lt r3 r2) (o + (lc + 4) + lb + 2)))
    (hB : ExprOKT w M enc p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hj : p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))))
    (hA : ExprOKT w M enc p (o + (lc + 4) + lb + 2) la a offs dst room tA) :
    ExprOKT w M enc p o (lc + 4 + (lb + 2 + la)) (Expr.ite x a b) offs dst room
      (fun ρ => tC ρ + (if x.eval ρ then tA ρ else tB ρ) + 6) := by
  refine ⟨HaltedCompBounds.ExprOK_ite_at x a b offs dst room o lc la lb tC tA tB hroom
      hC.1 hhead hbr hB.1 hj hA.1, ?_⟩
  have hG := caseGen_exprTouched (Expr.ite x a b) x (iteHead dst)
    (fun mem fp => mem (fp + (dst + 1))) offs dst room o lc 4 lb la tC
    (fun ρ => if x.eval ρ then tA ρ else tB ρ) hroom (fun _ h => (fits_ite h).1) hC.1 hC.2 hhead
    (iteHead_length dst) (iteHead_isSimpleAll dst)
    (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
    (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
    (fun c => (iteHead_facts dst c).2.2.2.1)
    (fun _ _ c hF _ => by
      have hpf := pre_fits hF
      exact Compile.Templates.Branch.iteHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega))
    (fun _ _ c hF _ => iteHead_instrsTouchedBelow dst
      (by have := framePre_win_lt_hp hF (j := 1) (by omega); omega))
    hbr ?_ hj ?_
  · exact ExprTouched.mono_time hG (fun _ => by omega)
  · intro ρ hb ι spec _ _
    by_cases hv : x.eval ρ = true
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_),
        BlockTouched.vacuous (fun c _ ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      · have hmem : c.data.mem (c.data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := hr
        rw [hv] at hmem; simp at hmem; omega
      · have hmem : c.data.mem (c.data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := hr
        rw [hv] at hmem; simp at hmem; omega
    · have hv' : x.eval ρ = false := Bool.eq_false_iff.mpr hv
      obtain ⟨g, hg⟩ := ExprOK.arm hB.1 ρ hb (spec := spec)
      have hhlB : tB ρ ≤ if x.eval ρ then tA ρ else tB ρ := by simp [hv']
      refine ⟨g, hg.mono (fun c ⟨hpc, hF, hfit, _, _, _⟩ => ⟨hpc, FramePre.mono_head hF hhlB, ?_⟩)
        (fun _ _ _ ⟨hpc, h1, _⟩ => ⟨hpc, h1, trivial⟩) hhlB,
        (hB.2 ρ hb (spec := spec)).mono
          (fun c _ ⟨hF, hfit, _, _, _⟩ => ⟨FramePre.mono_head hF hhlB, ?_⟩)
          (fun _ _ _ => by simp [hv'])⟩
      · have := (fits_ite hfit).2; simpa [hv'] using this
      · have := (fits_ite hfit).2; simpa [hv'] using this
  · intro ρ hb ι spec _ _
    by_cases hv : x.eval ρ = true
    · obtain ⟨g, hg⟩ := ExprOK.arm hA.1 ρ hb (spec := spec)
      have hhlA : tA ρ ≤ if x.eval ρ then tA ρ else tB ρ := by simp [hv]
      refine ⟨g, hg.mono (fun c ⟨hpc, hF, hfit, _, _, _⟩ => ⟨hpc, FramePre.mono_head hF hhlA, ?_⟩)
        (fun _ _ _ ⟨hpc, h1, _⟩ => ⟨hpc, h1, trivial⟩) hhlA,
        (hA.2 ρ hb (spec := spec)).mono
          (fun c _ ⟨hF, hfit, _, _, _⟩ => ⟨FramePre.mono_head hF hhlA, ?_⟩)
          (fun _ _ _ => by simp [hv])⟩
      · have := (fits_ite hfit).2; simpa [hv] using this
      · have := (fits_ite hfit).2; simpa [hv] using this
    · have hv' : x.eval ρ = false := Bool.eq_false_iff.mpr hv
      refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_),
        BlockTouched.vacuous (fun c _ ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      · have hmem : c.data.mem (c.data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := hr
        rw [hv'] at hmem; simp at hmem; omega
      · have hmem : c.data.mem (c.data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := hr
        rw [hv'] at hmem; simp at hmem; omega

private theorem gen_iteFT {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Expr O Γ .bool) (a b : Expr O Γ t)
    {gc ga gb : Gen} {lc la lb rc ra rb : ℕ} {Fc Fa Fb F : Env Γ → ℕ}
    (hC : GenOKFT w M enc gc lc rc Fc c)
    (hA : GenOKFT w M enc ga la ra Fa a) (hB : GenOKFT w M enc gb lb rb Fb b)
    (hcost : ∀ ρ, Fc ρ + (if c.eval ρ then Fa ρ else Fb ρ) + 6 ≤ F ρ) :
    GenOKFT w M enc (codeIte gc ga gb lc la lb) (lc + 4 + (lb + 2 + la))
      (max 2 (max (rc + 1) (max ra rb))) F (Expr.ite c a b) := by
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIte, hlC, hlA, hlB, iteHead_length]; try omega,
    fun ρ => tC ρ + (if c.eval ρ then tA ρ else tB ρ) + 6,
    fun ρ => by
      have := hbC ρ; have := hbA ρ; have := hbB ρ; have := hcost ρ
      dsimp only at *; split_ifs at * <;> omega,
    ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeIte] at hblk
  have hC' := hblk.left.left.left.left.left
  have hH := blockAt_cast (o + lc) hblk.left.left.left.left.right (by rw [hlC])
  have hbr := BlockAt.singleton (blockAt_cast (o + (lc + 4)) hblk.left.left.left.right
    (by simp only [List.length_append, hlC, iteHead_length]))
  have hB' := blockAt_cast (o + (lc + 4) + 1) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlC, iteHead_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (lc + 4) + 1 + lb) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlC, hlB,
      iteHead_length]; omega))
  have hA' := blockAt_cast (o + (lc + 4) + lb + 2) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlC, hlB,
      iteHead_length]; omega)
  exact ExprOKT_ite_at c a b offs dst room o lc la lb tC tA tB (by omega)
    (okC p offs (dst + 1) (room - 1) o (by omega) hC') hH hbr
    (okB p offs dst room _ (by omega) hB') hj (okA p offs dst room _ (by omega) hA')

private theorem gen_letEFT {Γ : List (Ty S₀)} {t u : Ty S₀}
    (x : Expr O Γ t) (b : Expr O (t :: Γ) u)
    {gx gb : Gen} {lx lb rx rb : ℕ} {Fx : Env Γ → ℕ} {Fb : Env (t :: Γ) → ℕ} {F : Env Γ → ℕ}
    (hX : GenOKFT w M enc gx lx rx Fx x) (hB : GenOKFT w M enc gb lb rb Fb b)
    (hcost : ∀ ρ, Fx ρ + Fb (.cons (x.eval ρ) ρ) + 6 ≤ F ρ) :
    GenOKFT w M enc (codeLet gx gb lx lb) (lx + lb + 6) (max 3 (max (rx + 1) (rb + 2)))
      F (Expr.letE x b) := by
  obtain ⟨hlX, tX, hbX, okX⟩ := hX
  obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeLet, hlX, hlB, copyFin_length]; try omega,
    fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6,
    fun ρ => by have := hbX ρ; have := hbB (.cons (x.eval ρ) ρ); have := hcost ρ; dsimp only at *; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeLet] at hblk
  exact ExprOKT_letE x b offs dst room o lx lb tX tB (by omega)
    (okX p offs (dst + 1) (room - 1) o (by omega) hblk.left.left)
    (okB p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lx) (by omega)
      (blockAt_cast (o + lx) hblk.left.right (by rw [hlX])))
    (blockAt_cast (o + lx + lb) hblk.right (by simp only [List.length_append, hlX, hlB]; omega))

private theorem gen_caseOptFT {Γ : List (Ty S₀)} {t u : Ty S₀}
    (e : Expr O Γ (.opt t)) (n : Expr O Γ u) (s : Expr O (t :: Γ) u)
    {ge gn gs : Gen} {le ln ls re rn rs : ℕ} {Fe Fn : Env Γ → ℕ}
    {Fs : Env (t :: Γ) → ℕ} {F : Env Γ → ℕ}
    (hE : GenOKFT w M enc ge le re Fe e) (hN : GenOKFT w M enc gn ln rn Fn n)
    (hS : GenOKFT w M enc gs ls rs Fs s)
    (hcost : ∀ ρ, Fe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 21 ≤ F ρ) :
    GenOKFT w M enc (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3)))) F (Expr.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by
      simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)),
    fun ρ => ?_, ?_⟩
  · have harm : caseOptArm e tN tS ρ ≤
        Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
      unfold caseOptArm
      cases e.eval ρ with
      | none => have := hbN ρ; simp only [Option.elim]; omega
      | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega
    have := hbE ρ; have := hcost ρ
    dsimp only at *; omega
  intro p offs dst room o hr hblk
  simp only [codeCaseOpt] at hblk
  have hE' := hblk.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 4)) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, iteHead_length]))
  have hN' := blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, iteHead_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega))
  have hpc := blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega)
  have hS' := blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length, payloadCopy_length]; omega)
  have hfin := blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS,
      iteHead_length, payloadCopy_length]; omega)
  exact ExprOKT_caseOpt e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr
    (okN p offs dst room _ (by omega) hN') hj hpc
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS') hfin

private theorem gen_caseSumFT {Γ : List (Ty S₀)} {t u v : Ty S₀}
    (e : Expr O Γ (.sum t u)) (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v)
    {ge gl gr : Gen} {le ll lr re rl rr : ℕ} {Fe : Env Γ → ℕ}
    {Fl : Env (t :: Γ) → ℕ} {Fr : Env (u :: Γ) → ℕ} {F : Env Γ → ℕ}
    (hE : GenOKFT w M enc ge le re Fe e) (hL : GenOKFT w M enc gl ll rl Fl l)
    (hR : GenOKFT w M enc gr lr rr Fr r)
    (hcost : ∀ ρ, Fe ρ +
      Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 24 ≤ F ρ) :
    GenOKFT w M enc (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3)))) F (Expr.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by
      simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)),
    fun ρ => ?_, ?_⟩
  · have harm : caseSumArm e tL tR ρ ≤
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
      unfold caseSumArm
      cases e.eval ρ with
      | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
      | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega
    have := hbE ρ; have := hcost ρ
    dsimp only at *; omega
  intro p offs dst room o hr hblk
  simp only [codeCaseSum] at hblk
  have hE' := hblk.left.left.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 7))
    hblk.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, sumHead_length]))
  have hpcL := blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE,
      sumHead_length]; omega)
  have hL' := blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE,
      sumHead_length, payloadCopy_length]; omega)
  have hfinL := blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6))
    hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega))
  have hpcR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hR' := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hfinR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  exact ExprOKT_caseSum e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr hpcL
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL') hfinL hj hpcR
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR') hfinR

/-- **Op-relativized, branch-dynamic expression compiler touched correctness (`exprCostAtL`):**
`compileExpr w E e` satisfies `GenOKFT` within `B * exprCostAtL e ρ + exprExtra E e ρ`. -/
theorem compileExpr_okAtLT {Uo : O.Op → Prop} (E : ExtCode O) (hE : ExtOKOnT Uo w M enc B E)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t), ExprOps Uo e →
      GenOKFT w M enc (compileExpr w E e) (exprLen E e) (exprReq E e)
        (fun ρ => B * exprCostAtL e ρ + exprExtra E e ρ) e
  | _, _, .var v, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw (.var v) h)
  | _, _, .unit, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw .unit h)
  | _, _, .bool b, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw (.bool b) h)
  | _, _, .nat n, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw (.nat n) h)
  | _, _, .none, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw .none h)
  | _, _, .nil, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw .nil h)
  | _, _, .op o a, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw (.op o a) h)
  | _, _, .findB K l q, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw (.findB K l q) h)
  | _, _, .anyB K l q, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw (.anyB K l q) h)
  | _, _, .mapB K l f, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw (.mapB K l f) h)
  | _, _, .foldrB K l z f, h => GenOKT.toFT (compileExpr_okOnT E hE hB hw (.foldrB K l z f) h)
  | _, _, .add a b, h => gen_binFT _ a b (fun _ dst _ => binFin (addOp w) dst) 10 10
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOKT_add a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .sub a b, h => gen_binFT _ a b (fun _ dst _ => binFin (subOp w) dst) 10 10
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOKT_sub a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .lt a b, h => gen_binFT _ a b (fun _ dst _ => binFin (ltOp w) dst) 11 11
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOKT_lt a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .eqN a b, h => gen_binFT _ a b (fun _ dst _ => binFin (eqOp w) dst) 15 15
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOKT_eqN a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .and a b, h => gen_binFT _ a b (fun _ dst _ => binFin (andOp w) dst) 10 10
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOKT_and a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .pair a b, h => gen_binFT _ a b
      (fun _ dst _ => boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst) 18 18
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA tB hr hA hB' hf => ExprOKT_pair a b offs dst room o _ _ tA tB hr hA hB' hf)
  | _, _, .cons x l, h => gen_binFT _ x l (fun _ dst _ => consTail dst) 28 28
      (compileExpr_okAtLT E hE hB hw x h.1) (compileExpr_okAtLT E hE hB hw l h.2)
      (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ _ _ _ _ _ _ hr hA hB' hf => ExprOKT_cons hr hA hB' hf)
  | _, _, .tget m i, h => gen_binFT _ m i (fun _ dst o => tgetTail w dst o) 26 (9 * w + 18)
      (compileExpr_okAtLT E hE hB hw m h.1) (compileExpr_okAtLT E hE hB hw i h.2)
      (fun _ dst o => tgetTail_length w dst o)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega)
      (fun _ _ _ _ _ _ _ hr hA hB' hf => ExprOKT_tget hr hA hB' hf)
  | _, _, .appendL K a b, h => gen_binFT _ a b
      (fun _ dst o => appendLTail K dst o) 37 (10 * K + 28)
      (compileExpr_okAtLT E hE hB hw a h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun _ dst o => appendLTail_length K dst o)
      (fun ρ => by
        have hK : 28 * K ≤ B * K := Nat.mul_le_mul_right K hB
        simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ _ _ _ _ _ _ hr hA hB' hf => ExprOKT_appendL hr hA hB' hf)
  | _, _, .mulK k a, h => gen_unFT _ a (fun _ dst _ => unFin (mulKOp w k) dst) 8 8
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by
        have := Nat.mul_le_mul_left B (bits_pos k)
        simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOKT_mulK k a offs dst room o _ tA hr hA hf)
  | _, _, .divK k a, h => gen_unFT _ a (fun _ dst _ => unFin (divKOp w k) dst) 8 8
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by
        have := Nat.mul_le_mul_left B (bits_pos k)
        simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOKT_divK k a offs dst room o _ tA hr hA hf)
  | _, _, .modK k a, h => gen_unFT _ a (fun _ dst _ => unFin (modKOp w k) dst) 8 8
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by
        have := Nat.mul_le_mul_left B (bits_pos k)
        simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOKT_modK k a offs dst room o _ tA hr hA hf)
  | _, _, .not a, h => gen_unFT _ a (fun _ dst _ => unFin (notOp w) dst) 8 8
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOKT_not a offs dst room o _ tA hr hA hf)
  | _, _, .fst a, h => gen_unFT _ a (fun _ dst _ => projFin 0 dst) 9 9
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOKT_fst a offs dst room o _ tA hr hA hf)
  | _, _, .snd a, h => gen_unFT _ a (fun _ dst _ => projFin 1 dst) 9 9
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOKT_snd a offs dst room o _ tA hr hA hf)
  | _, _, .inl a, h => gen_unFT _ a
      (fun _ dst _ => boxFin (.const 0) (.slot (dst + 1)) dst) 16 16
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOKT_inl a offs dst room o _ tA hr hA hf)
  | _, _, .inr a, h => gen_unFT _ a
      (fun _ dst _ => boxFin (.const 1) (.slot (dst + 1)) dst) 16 16
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOKT_inr a offs dst room o _ tA hr hA hf)
  | _, _, .some a, h => gen_unFT _ a
      (fun _ dst _ => boxFin (.slot (dst + 1)) (.const 0) dst) 16 16
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ offs dst room o tA hr hA hf => ExprOKT_some a offs dst room o _ tA hr hA hf)
  | _, _, .tconst a, h => gen_unFT _ a (fun _ dst _ => tconstTail dst) 13 13
      (compileExpr_okAtLT E hE hB hw a h) (fun _ _ _ => rfl)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ _ _ _ _ _ hr hA hf => ExprOKT_tconst hr hA hf)
  | _, _, .len l, h => gen_lenFT l (compileExpr_okAtLT E hE hB hw l h)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
  | _, _, .take n l, h => gen_takeFT n l
      (compileExpr_okAtLT E hE hB hw n h.1) (compileExpr_okAtLT E hE hB hw l h.2)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
  | _, _, .tset m i a, h => gen_tsetFT m i a
      (compileExpr_okAtLT E hE hB hw m h.1) (compileExpr_okAtLT E hE hB hw i h.2.1)
      (compileExpr_okAtLT E hE hB hw a h.2.2)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add]; omega)
  | _, _, .letE x b, h => gen_letEFT x b
      (compileExpr_okAtLT E hE hB hw x h.1) (compileExpr_okAtLT E hE hB hw b h.2)
      (fun ρ => by simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]; omega)
  | _, _, .ite c a b, h => gen_iteFT c a b
      (compileExpr_okAtLT E hE hB hw c h.1) (compileExpr_okAtLT E hE hB hw a h.2.1)
      (compileExpr_okAtLT E hE hB hw b h.2.2)
      (fun ρ => by
        have := le_max_left (exprExtra E a ρ) (exprExtra E b ρ)
        have := le_max_right (exprExtra E a ρ) (exprExtra E b ρ)
        simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]
        split_ifs <;> omega)
  | _, _, .caseOpt e n s, h => gen_caseOptFT e n s
      (compileExpr_okAtLT E hE hB hw e h.1) (compileExpr_okAtLT E hE hB hw n h.2.1)
      (compileExpr_okAtLT E hE hB hw s h.2.2)
      (fun ρ => by
        simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]
        rcases e.eval ρ with _ | v <;> simp only [Option.elim] <;> omega)
  | _, _, .caseSum e l r, h => gen_caseSumFT e l r
      (compileExpr_okAtLT E hE hB hw e h.1) (compileExpr_okAtLT E hE hB hw l h.2.1)
      (compileExpr_okAtLT E hE hB hw r h.2.2)
      (fun ρ => by
        simp only [exprCostAtL, exprExtra, Nat.mul_add, Nat.mul_one]
        rcases e.eval ρ with x | y <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega)

section CompAtLT

variable {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem genCFHT_ite_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb rb lc rc ld rd : ℕ} {Fb Fc Fd : Env Γ → ℕ}
    (hBc : GenOKFT w M enc gb lb rb Fb b)
    (hC : GenOKCFHT P w M enc A gc lc rc Fc c)
    (hD : GenOKCFHT P w M enc A gd ld rd Fd d) (hB6 : 6 ≤ B) :
    GenOKCFHT P w M enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => Fb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; try omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeIte] at hblk
  have hB' := hblk.left.left.left.left.left
  have hH := blockAt_cast (o + lb) hblk.left.left.left.left.right (by rw [hlB])
  have hbr := BlockAt.singleton (blockAt_cast (o + (lb + 4)) hblk.left.left.left.right
    (by simp only [List.length_append, hlB, iteHead_length]))
  have hD' := blockAt_cast (o + (lb + 4) + 1) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, iteHead_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (lb + 4) + 1 + ld) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD,
      iteHead_length]; omega))
  have hC' := blockAt_cast (o + (lb + 4) + ld + 2) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD,
      iteHead_length]; omega)
  exact CompOKGHT_ite P b c d offs dst room o lb lc ld tB tC tD (by omega)
    (okB p offs (dst + 1) (room - 1) o (by omega) hB') hH hbr
    (okD p offs dst room _ (by omega) hD') hj (okC p offs dst room _ (by omega) hC')

private theorem genCFHT_caseOpt_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {A : AnsPred I} {Γ : List (Ty S₀)} {t u : Ty S₀}
    (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    {ge gn gs : Gen} {le ln ls re rn rs : ℕ} {Fe Fn : Env Γ → ℕ} {Fs : Env (t :: Γ) → ℕ}
    (hE : GenOKFT w M enc ge le re Fe e)
    (hN : GenOKCFHT P w M enc A gn ln rn Fn n)
    (hS : GenOKCFHT P w M enc A gs ls rs Fs s) (hB21 : 21 ≤ B) :
    GenOKCFHT P w M enc A (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Fe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
      (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by
      simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => ?_, ?_⟩
  · have harm : caseOptArm e tN tS ρ ≤
        Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
      unfold caseOptArm
      cases e.eval ρ with
      | none => have := hbN ρ; simp only [Option.elim]; omega
      | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega
    have := hbE ρ; dsimp only; omega
  intro p offs dst room o hr hblk
  simp only [codeCaseOpt] at hblk
  have hE' := hblk.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 4)) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, iteHead_length]))
  have hN' := blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, iteHead_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega))
  have hpc := blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega)
  have hS' := blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length, payloadCopy_length]; omega)
  have hfin := blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS,
      iteHead_length, payloadCopy_length]; omega)
  exact CompOKGHT_caseOpt P e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr
    (okN p offs dst room _ (by omega) hN') hj hpc
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS') hfin

private theorem genCFHT_caseSum_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {A : AnsPred I} {Γ : List (Ty S₀)} {t u v : Ty S₀}
    (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    {ge gl gr : Gen} {le ll lr re rl rr : ℕ} {Fe : Env Γ → ℕ}
    {Fl : Env (t :: Γ) → ℕ} {Fr : Env (u :: Γ) → ℕ}
    (hE : GenOKFT w M enc ge le re Fe e)
    (hL : GenOKCFHT P w M enc A gl ll rl Fl l)
    (hR : GenOKCFHT P w M enc A gr lr rr Fr r) (hB24 : 24 ≤ B) :
    GenOKCFHT P w M enc A (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Fe ρ +
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by
      simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => ?_, ?_⟩
  · have harm : caseSumArm e tL tR ρ ≤
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
      unfold caseSumArm
      cases e.eval ρ with
      | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
      | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega
    have := hbE ρ; dsimp only; omega
  intro p offs dst room o hr hblk
  simp only [codeCaseSum] at hblk
  have hE' := hblk.left.left.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 7))
    hblk.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, sumHead_length]))
  have hpcL := blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE,
      sumHead_length]; omega)
  have hL' := blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE,
      sumHead_length, payloadCopy_length]; omega)
  have hfinL := blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6))
    hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega))
  have hpcR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hR' := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hfinR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  exact CompOKGHT_caseSum P e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr hpcL
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL') hfinL hj hpcR
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR') hfinR

/-- **Op- and tag-relativized `compCostAtL` halt-aware touched correctness (`GenOKCFHT P`)
for `asmExtCodeC sc qc mc` (`28 ≤ B`).** -/
theorem asmCompileComp_okAtL_onHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {A : AnsPred I} {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hE : ExtOKOnT Uo w M enc B E)
    (hEC : ExtOKCHaltOn P Uq w M enc A B E (asmExtCodeC sc qc mc))
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCFHT P w M enc A (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S₀)} {t' : Ty S₀} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okAtLT (M := M) (enc := enc) E hE hB hw e he
  have hStatic := fun {Γ' : List (Ty S₀)} {t' : Ty S₀} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E (asmExtCodeC sc qc mc) cm' X') (ho : CompOps Uo cm')
      (hq : QueriesIn Uq cm') =>
    compileComp_okOnHT P E (asmExtCodeC sc qc mc) hE hEC hB hw hx ho hq
  revert hO hQ
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    dsimp only at *
    simp only [compCostAtL, Nat.mul_add, Nat.mul_one]
    omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hQ
    refine (genCFHT_bind P c k (fun ρ => B * (match c.pureEval? ρ with
        | Option.some x => compCostAtL k (.cons x ρ)
        | Option.none => k.cost) + (X ρ - Xc ρ)) (ihc hO.1 hQ.1) (ihk hO.2 hQ.2) ?_).mono ?_
    · intro ρ x hx
      have h2 := (h ρ).2 x hx
      rcases hp : c.pureEval? ρ with _ | x0
      · have := Nat.mul_le_mul_left B (compCostAtL_le_cost k (.cons x ρ)); dsimp only; omega
      · have hxx := eq_of_mem_gsupp_of_pureEval? A hp hx
        subst hxx; dsimp only; omega
    · intro ρ
      have h1 := (h ρ).1
      rcases hp : c.pureEval? ρ with _ | x0 <;>
        simp only [compCostAtL, hp, Nat.mul_add, Nat.mul_one] <;> omega
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hQ
    refine (genCFHT_ite_at (B := B) P b c d (hExpr b hO.1) (ihc hO.2.1 hQ.1)
      (ihd hO.2.2 hQ.2) (by omega)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [compCostAtL]
    split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hQ
    refine (genCFHT_caseOpt_at (B := B) P e n s (hExpr e hO.1) (ihn hO.2.1 hQ.1)
      (ihs hO.2.2 hQ.2) (by omega)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [compCostAtL]
    rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hQ
    refine (genCFHT_caseSum_at (B := B) P e l r (hExpr e hO.1) (ihl hO.2.1 hQ.1)
      (ihr hO.2.2 hQ.2) (by omega)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [compCostAtL]
    rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | sample s e X h => intro hO hQ; exact GenOKCFHT.mono (hStatic (CompXB.sample s e X h) hO hQ) (fun _ => le_rfl)
  | query g e X h => intro hO hQ; exact GenOKCFHT.mono (hStatic (CompXB.query g e X h) hO hQ) (fun _ => le_rfl)
  | iter n e body Xb Y X hb hY h _ =>
    intro hO hQ; exact GenOKCFHT.mono (hStatic (CompXB.iter n e body Xb Y X hb hY h) hO hQ) (fun _ => le_rfl)
  | findM K l p Xp X hp h _ =>
    intro hO hQ; exact GenOKCFHT.mono (hStatic (CompXB.findM K l p Xp X hp h) hO hQ) (fun _ => le_rfl)
  | anyM K l p Xp X hp h _ =>
    intro hO hQ; exact GenOKCFHT.mono (hStatic (CompXB.anyM K l p Xp X hp h) hO hQ) (fun _ => le_rfl)
  | mapM K l f Xf X hf h _ =>
    intro hO hQ; exact GenOKCFHT.mono (hStatic (CompXB.mapM K l f Xf X hf h) hO hQ) (fun _ => le_rfl)
  | consumeFirstM K l p mk Xp X hp h _ =>
    intro hO hQ; exact GenOKCFHT.mono (hStatic (CompXB.consumeFirstM K l p mk Xp X hp h) hO hQ) (fun _ => le_rfl)
  | foldM K l z f Xf Y X hf hY h _ =>
    intro hO hQ; exact GenOKCFHT.mono (hStatic (CompXB.foldM K l z f Xf Y X hf hY h) hO hQ) (fun _ => le_rfl)

/-- **`concreteExtCodeC sc qc` specialization of `asmCompileComp_okAtL_onHT`** (`35 ≤ B`). -/
theorem concreteCompileComp_okAtL_onHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {A : AnsPred I} {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOnT Uo w M enc B E)
    (hEC : ExtOKCHaltOn P Uq w M enc A B E (concreteExtCodeC sc qc))
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCFHT P w M enc A (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm :=
  asmCompileComp_okAtL_onHT P E sc qc concreteCompMapCfmCode hE hEC (by omega) hw hX hO hQ

end CompAtLT
end BranchDynamicTouched

/-! ## §3. Zero-Query Helpers & Generic-`qcs` Closers (`KindPhasesHaltInit`, `KindPhasesHaltFin`) -/

section InitAndFin

/-- Transport a wire-level `WCost` bound across `compKindIso` into `RAMPhaseMPrimCountAt`
without needing `PhaseOKG` or `hPA`. -/
private theorem compKind_ramPhaseMPrimCountAt_of_wCost {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (ansW : (MPrimG ℓ Pt + keyIndSpec S).Domain → ℕ)
    (p : RAMProgram numRegs) (fuel cX : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (hW : HaltedKindPhaseHalt.WCost
      (ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw))
        (ansW ∘ (compKindIso S ℓ Pt MP w hw).toQ))
      (fun q => wtC (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) q.1)
      (ramRunPhase (spec := wireSpec (compKindIface S ℓ Pt MP w hw)) w RAMMacros.none p fuel
        snap bs) cX) :
    RAMPhaseMPrimCountAt (MPrimG ℓ Pt + keyIndSpec S) w p fuel cX ansW snap bs := by
  let e := compKindIso S ℓ Pt MP w hw
  intro c₀ hload
  have h1 : HaltedKindPhaseHalt.WCost
      (ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw)) (ansW ∘ e.toQ))
      (fun q => wtC q.1)
      (_root_.MainSecurity.ramRunWithin (spec := wireSpec (compKindIface S ℓ Pt MP w hw)) w
        RAMMacros.none p fuel fuel c₀) cX := by
    simpa [ramRunPhase, hload] using hW
  have h2 := wCost_simulateQ_wireIso e
    (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).1 ha)
    (fun q => wtInl_toQ_le_wtC q.1 q.2) _ cX h1
  rw [← Computational.Proofs.WordRAM.Session.WireTransport.ramRunWithin_transport e] at h2
  exact ramMPrimCountAt_of_wCost ansW wtInl wtInl_head w p fuel fuel cX c₀ h2

/-- Unconditional `ShortAnsNonemptyAt` on `MPrimGA ℓ Pt + keyIndSpec S` from `[Inhabited Pt]` +
`hPtW` alone (zero `CryptoWellFormedPrimitivesδ` or `SpqrOutBounded` needed!). -/
theorem shortAnsNonemptyAt_compKind_any {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimBundle ℓ Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := (ptWidth_eq_and_le hPtW).2.2
  have hSess := @Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.sessPrimImpl_shortAnsAt
    ℓ Pt _ _ _ _ hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam
  have hSessNE : ShortAnsNonemptyAt (_root_.SessionPrim.sessPrimSpec ℓ Pt)
      (CryptoVerification.E2E.Abstract.sessPrimAnsBudget ℓ) := by
    intro sq
    obtain ⟨a, ha⟩ := OracleComp.support_nonempty
      (@_root_.SessionPrim.sessPrimImpl ℓ Pt _ _ _ MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
        MP.sP.encT MP.sP.decT MP.sP.lam sq)
    exact ⟨a, hSess sq a ha⟩
  have hMp : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) :=
    Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_sum
      Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_primSpec hSessNE
  have hKi : ShortAnsNonemptyAt (keyIndSpec S) (fun _ : KeyIndQuery S => 2 ^ 20) := by
    intro kq
    refine ⟨.noneResp, ?_⟩
    change ShortAnsAt (keyIndSpec S) (fun _ : KeyIndQuery S => 2 ^ 20) kq .noneResp
    rw [shortAnsAt_singleOracleSigma_iff]
    have h2 : (BitCodec.encode SignalPqxdh.KeyIndResponse.noneResp).length = 2 := by
      change (BitCodec.encode (0 : Nat)).length = 2
      rw [encode_nat_len_eq]
      simp [MainSecurity.natToBits]
    omega
  exact Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.shortAnsNonemptyAt_sum hMp hKi

/-- On a query-free computation (`QueriesIn (fun _ => False) cm`), `gsupp` is independent of
`Ans`. -/
theorem gsupp_eq_of_noQueries {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A₁ A₂ : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (ρ : Env Γ) (h0 : QueriesIn (fun _ => False) cm) :
    gsupp I A₁ (wireEval cm ρ) = gsupp I A₂ (wireEval cm ρ) := by
  have hoa := wireEval_allWireQueriesIn cm ρ h0
  have hact : activeAnsPred (fun _ : I.Tag => False) A₁ =
      activeAnsPred (fun _ : I.Tag => False) A₂ := by
    funext g x y; simp [activeAnsPred]
  rw [gsupp_eq_activeAnsPred A₁ (wireEval cm ρ) hoa,
    gsupp_eq_activeAnsPred A₂ (wireEval cm ρ) hoa, hact]

/-- Simple straight-line query-free predicate (`.ret`, `.sample`, `.bind`) covering `Rk.init`. -/
@[expose] def NoQueriesSimple {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .sample _ _ => True
  | _, _, .bind c k => NoQueriesSimple c ∧ NoQueriesSimple k
  | _, _, _ => False

theorem noQueriesSimple_imp_queriesIn {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t),
      NoQueriesSimple cm → QueriesIn (fun _ => False) cm
  | _, _, .ret _, _ => trivial
  | _, _, .sample _ _, _ => trivial
  | _, _, .bind c k, h => ⟨noQueriesSimple_imp_queriesIn c h.1, noQueriesSimple_imp_queriesIn k h.2⟩
  | _, _, .query _ _, h | _, _, .ite _ _ _, h | _, _, .caseOpt _ _ _, h
  | _, _, .caseSum _ _ _, h | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h
  | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h | _, _, .consumeFirstM _ _ _ _, h
  | _, _, .foldM _ _ _ _, h => h.elim

/-- On a straight-line query-free computation (`NoQueriesSimple cm`), `compFitsW` transfers across
arbitrary answer predicates `A₁`, `A₂`. -/
theorem compFitsW_of_noQueries {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (A₁ A₂ : AnsPred I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      NoQueriesSimple cm → compFitsW w enc A₁ cm ρ → compFitsW w enc A₂ cm ρ
  | _, _, .ret _, _, _, hf => hf
  | _, _, .sample _ _, _, _, hf => hf
  | _, _, .bind c k, ρ, h0, hf =>
      ⟨compFitsW_of_noQueries A₁ A₂ c ρ h0.1 hf.1, fun x hx =>
        have hfx := hf.2 x
          (by rwa [gsupp_eq_of_noQueries A₁ A₂ c ρ (noQueriesSimple_imp_queriesIn c h0.1)])
        ⟨hfx.1, compFitsW_of_noQueries A₁ A₂ k (.cons x ρ) h0.2 hfx.2⟩⟩
  | _, _, .query _ _, _, h0, _ | _, _, .ite _ _ _, _, h0, _ | _, _, .caseOpt _ _ _, _, h0, _
  | _, _, .caseSum _ _ _, _, h0, _ | _, _, .iter _ _ _, _, h0, _ | _, _, .findM _ _ _, _, h0, _
  | _, _, .anyM _ _ _, _, h0, _ | _, _, .mapM _ _ _, _, h0, _ | _, _, .consumeFirstM _ _ _ _, _, h0, _
  | _, _, .foldM _ _ _ _, _, h0, _ => h0.elim

/-- Transfer `CompXB` across arbitrary answer predicates on `NoQueriesSimple` computations. -/
private theorem compXB_of_noQueriesSimple {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {E : ExtCode O} {EC : ExtCodeC O I} (A₁ A₂ : AnsPred I)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (h0 : NoQueriesSimple cm) (hxb : CompXB A₁ E EC cm X) : CompXB A₂ E EC cm X := by
  induction hxb with
  | ret e X h => exact .ret e X h
  | sample s e X h => exact .sample s e X h
  | bind c k Xc Xk X _ _ h ihc ihk =>
    exact .bind c k Xc Xk X (ihc h0.1) (ihk h0.2) (fun ρ => ⟨(h ρ).1, fun x hx =>
      (h ρ).2 x (by rwa [gsupp_eq_of_noQueries A₁ A₂ c ρ
        (noQueriesSimple_imp_queriesIn c h0.1)])⟩)
  | _ => exact h0.elim

private theorem compFitsW_cast_enc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc₁ enc₂ : (b : S₀.Base) → S₀.den b → List Bool}
    (heq : enc₁ = enc₂) {A : AnsPred I} {Γ : List (Ty S₀)} {t : Ty S₀}
    {cm : Comp O I Γ t} {ρ : Env Γ} (h : compFitsW w enc₁ A cm ρ) :
    compFitsW w enc₂ A cm ρ :=
  heq ▸ h

/-- Inductive wrapper around `QueriesIn (fun _ => False)` so `forallTelescopeReducing` never
reduces `Rk.finish` in theorem headers. -/
private structure NoQueriesW {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) : Prop where
  run : QueriesIn (fun _ => False) cm

/-- Inductive wrapper around `CompOps` so `elabAppArgs` never calls `whnf` on `CompOps P Rk.finish`. -/
private structure CompOpsW {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (P : O.Op → Prop) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) : Prop where
  run : CompOps P cm

private theorem compOpsW_of_and3 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {P : O.Op → Prop} {A B : Prop} {Γ : List (Ty S₀)} {t : Ty S₀}
    {cm : Comp O I Γ t} (h : A ∧ B ∧ CompOps P cm) : CompOpsW P cm :=
  ⟨h.2.2⟩

private theorem noQueriesW_of_lowerKindC_ret_noOps {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP' : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP' w hw) Γ t}
    {c_orig : Comp (atomicE2EOps ℓ MP'.P MP'.sp.C MP'.sp.K MP'.sp.decT MP'.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {e : Expr (atomicE2EOps ℓ MP'.P MP'.sp.C MP'.sp.K MP'.sp.decT MP'.sp.encT) Γ t}
    (hc : c = Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.lowerKindC
      S ℓ MP' w hw c_orig)
    (horig : c_orig = .ret e)
    (h0 : ExprOps (fun _ => False) e) : NoQueriesW c := by
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) _ h0
  have heq : c = .ret (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr
      e hpure) := by
    rw [hc, horig, lowerKindC_ret, lowerKindE_pure S ℓ MP' w hw e hpure]
  exact ⟨heq ▸ trivial⟩

private theorem kindRedHalted_clamped_finish_eq {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (C : CryptoGames.LibsignalSession.Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (qep : ℕ) (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    {TrackInv : ℕ →
      Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack C.F
        CryptoVerification.E2E.Bytes → Prop}
    (smStep : Computational.Proofs.E2E.Dsl.KindRedHaltedInst.HaltedLocalSmKindStepInst
      S ℓ Pt P C K decT encT TrackInv)
    (b_on : QueryBudget) (qStart qInst : ℕ) :
    (Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted
      (Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped smStep b_on)
      b_on qStart qInst qep).finish =
      .ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) b_on qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) := rfl

section PerInstanceIF

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem rk_init_noQueriesSimple :
    NoQueriesSimple
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).init := by
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  rw [hI]
  change NoQueriesSimple
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.lowerKindC
      S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil)))))
  rw [lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ _ w _ _ .unit (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps])]
  exact ⟨⟨trivial, trivial⟩, trivial⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem rk_finish_noQueriesW :
    NoQueriesW
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish :=
  noQueriesW_of_lowerKindC_ret_noOps S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
    (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).2.2
    (by
      dsimp only [redsHalted]
      exact kindRedHalted_clamped_finish_eq S ℓ _ _ _ qep _ _ _
        (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs))
    (finishKindClampedE_noOps (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
      (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
      (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT) S
      (onlineClampedBudget b) qStart)

/-- Generic `init` phase halt closer parameterized over abstract `Rk` so `whnf` never unfolds
`haltedPureKindRedSat.init` inside `compFitsW`. -/
private theorem kindPhasesHaltInit_gen
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hTwoOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) 35 (extraTblOfTwoOps twoOps))
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (Rk : CostedReduction (atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (xI xS xF f0 f1 Δ cInit wInit : ℕ)
    (Reach : ℕ → Rk.σ.denote → Prop)
    (hNoQS : NoQueriesSimple Rk.init)
    (hOpsI : CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk.init)
    (hXB_init : ∃ XI, CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      Rk.init XI ∧ XI (.cons () .nil) ≤ xI)
    (hLayI : LayoutOK (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) 3
      (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
        (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
        Rk.init))
    (hNatWI : NatWidthOK w (compNatHB (sessionIOBound ℓ qep n)) Δ (kindQTot b qStart qs)
      compNatTSI)
    (hB_init : Hmax (compNatHB (sessionIOBound ℓ qep n)) Δ (kindQTot b qStart qs) + compNatTSI ≤
      kindSR S ℓ qep n b qStart qs)
    (hΔI : compNatTDI w + (35 * Rk.init.cost + xI) ≤ Δ)
    (hCntI : Rk.init.queries wtC (fun _ => 0) ≤ cInit)
    (hWConstI : Rk.init.queries wtConst (fun _ => 0) ≤ wInit)
    (hWIOI : Rk.init.queries (wtIO (S := S)) (fun _ => 0) ≤ 0) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := kindQTot b qStart qs
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let ws := kindWire S ℓ Pt
    let rc := compNatRC (hwFour hWin) E EC Rk (compNatFB nIO) (compNatHB nIO) xI xS xF
      (compNatTDI w) compNatTSI (compNatTDS w nIO) (compNatTSS ℓ) (compNatTDF w) compNatTSF
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    let S_R := kindSR S ℓ qep n b qStart qs
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let InvSim := InvN w (@sEnc (atomicSig ℓ Pt) _) (compNatHB nIO) Δ qTot Rk.σ
    (∀ v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)), Reach qTot v.2) →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.init (.cons () .nil) →
    Computational.Proofs.WordRAM.Compile.CompileRed.DesSerOK J w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _) rc.init
      (compilePhase w E EC rc.init Rk.init) (compLen E EC Rk.init)
      (35 * Rk.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode ())
      (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvSim qTot p.2 q.2) →
    RAMPhaseHaltsStepAt W_chal w R_base.initP R_base.tInit R_base.tInit S_R ansChal memOK
      (fun _ snap₀ => ∃ s₀, InvSim qTot snap₀ s₀ ∧ Reach qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere W_chal w (kindQBufOK S) R_base.initP R_base.tInit ansChal
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimCountAt W_chal w R_base.initP R_base.tInit cInit ansChal
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt W_chal w R_base.initP R_base.tInit wInit ansChal
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
  intro nIO qTot J E EC ws rc R_base S_R W_chal ansChal memOK InvSim hReachI hFitsI hDSI
  let eW := compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let ATrue : AnsPred J := fun _ _ _ => True
  have hNoQ := noQueriesSimple_imp_queriesIn Rk.init hNoQS
  obtain ⟨XI, hXBI_qcs, hXI_le⟩ := hXB_init
  have hXBT : CompXB ATrue E EC Rk.init XI :=
    compXB_of_noQueriesSimple qcs.A ATrue hNoQS hXBI_qcs
  have hRoom : compReq E EC Rk.init ≤ rc.init.room := le_rfl
  -- 1. `GenOKC` at `ATrue` -> `PhaseOK ... ATrue`
  have hET : ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    compFullEMF_twoOps_extOKOnT_cap_aEnc ℓ Pt hWin.1 (by decide) RAMMacros.none twoOps hTwoOKT
  have hECT_true : ExtOKCHaltOn (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) ATrue 35 E EC := by
    refine asmExtOKCHaltOn (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (fun _ => False) (E := E) (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      qcs.qc concreteCompMapCfmCode (by decide) ?_ (fun _ h => h.elim)
      (concreteCompMapCfmCode_okHT _ le_rfl)
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35HT' (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) _ _ hWin.1 rfl
  have hgI_true := (compileComp_okOnHT
    (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    E EC hET hECT_true (by decide) (hw_35 hWin) hXBT hOpsI hNoQ).toGenOKC
  have hFitsI_true : compFitsW w (@sEnc (atomicSig ℓ Pt) _) ATrue Rk.init (.cons () .nil) :=
    compFitsW_of_noQueries qcs.A ATrue Rk.init (.cons () .nil) hNoQS hFitsI
  have hPhaseI : Computational.Proofs.WordRAM.Compile.Transducer.PhaseOK w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _) ATrue R_base.initP R_base.tInit
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) Rk.init (.cons () .nil) id
      (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvSim qTot p.2 q.2) := by
    have hFitsA := compFitsW_cast_enc (sEnc_eq_aEnc ℓ Pt) hFitsI_true
    have hDSA : Computational.Proofs.WordRAM.Compile.CompileRed.DesSerOK J w RAMMacros.none
        (aEnc ℓ Pt) rc.init (compilePhase w E EC rc.init Rk.init) (compLen E EC Rk.init)
        (35 * Rk.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (BitCodec.encode ())
        (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
        (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧
          InvN w (aEnc ℓ Pt) (compNatHB nIO) Δ qTot Rk.σ qTot p.2 q.2) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hDSI
    rw [sEnc_eq_aEnc ℓ Pt]
    exact phaseOK_of_genOKC hgI_true rc.init hRoom _ _ _ hXI_le _ _ hDSA hFitsA
  -- 2. `< S_R` touched bound on `W_chal`
  have hECT_qcs : ExtOKCHaltOn (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) qcs.A 35 E EC := by
    refine asmExtOKCHaltOn (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (fun _ => False) (E := E) (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      qcs.qc concreteCompMapCfmCode (by decide) ?_ (fun _ h => h.elim)
      (concreteCompMapCfmCode_okHT _ le_rfl)
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35HT' (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) _ _ hWin.1 rfl
  have hgI_ht := compileComp_okOnHT
    (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    E EC hET hECT_qcs (by decide) (hw_35 hWin) hXBI_qcs hOpsI hNoQ
  obtain ⟨hlBI, timeI, htimeI, hokI⟩ := compilePhase_compOKGHT_of_genOKCHT rc.init hgI_ht hRoom
  have hFitsIA := compFitsW_cast_enc (sEnc_eq_aEnc ℓ Pt) hFitsI
  have hTchWire : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec J) (ansChal ∘ eW.toQ))
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none R_base.initP R_base.tInit
          (RAMSnapshot.empty numRegs) (BitCodec.encode ())) →
      ∀ a ∈ c_end.touched, a < S_R := by
    intro out c_end ho
    exact compInitPC_touched_where
      (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (hwPos hWin) RAMMacros.none qcs.A (compNatFB nIO) (compNatHB nIO) 3
      (compReq E EC Rk.init) Δ qTot xI
      (compLen E EC Rk.init) (35 * Rk.init.cost + xI) (compNatTDI w) compNatTSI hB_init
      (compileComp w E EC Rk.init rc.init.offs rc.init.dst rc.init.pre.length) hlBI Rk.init
      hNatWI hLayI hΔI le_rfl le_rfl (BitCodec.encode ()) rfl
      (le_trans (htimeI (.cons () .nil)) (Nat.add_le_add_left hXI_le _))
      hFitsIA hokI R_base.tInit ho
  have hTchChal : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W_chal ansChal)
        (ramRunPhase (spec := W_chal) w RAMMacros.none R_base.initP R_base.tInit
          (RAMSnapshot.empty numRegs) (BitCodec.encode ())) →
      ∀ a ∈ c_end.touched, a < S_R :=
    fun hmem => touched_wireIso eW ansChal (fun {out} {c_end} => hTchWire) hmem
  -- 3. `RAMPhaseCanonQueriesWhere` at `qBufOK := fun _ _ => False` (vacuous since `NoQueries`)
  have hE_ok : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E :=
    compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none (extraTblOfTwoOps twoOps)
      (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2
  have hsc_ok := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs.A hWin.1 rfl
  have hGenCanI := concreteCompileComp_canonAtL_on
    (P := ShortAnsAt (wireSpec J) (ansChal ∘ eW.toQ))
    (Q := fun _ _ => False) (qBufOK := fun _ _ => False)
    E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    hE_ok hsc_ok (fun _ h => h.elim) (by decide) (hw_35 hWin) hXBI_qcs hOpsI hNoQ
  have hFB_I : 35 * compCostAtL Rk.init (.cons () .nil) + XI (.cons () .nil) ≤
      35 * Rk.init.cost + rc.init.xMax :=
    Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rk.init _)) hXI_le
  have hCanFalse : RAMPhaseCanonQueriesWhere W_chal w (fun _ _ => False)
      R_base.initP R_base.tInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ()) :=
    ramPhaseCanonQueriesWhere_of_desSerOK_wireIso eW ansChal w (@sEnc (atomicSig ℓ Pt) _)
      qcs.A (fun _ _ => False) (fun _ _ => False) rc.init Rk.init hGenCanI hRoom
      (35 * Rk.init.cost + rc.init.xMax) R_base.tInit (RAMSnapshot.empty numRegs)
      (BitCodec.encode ()) (.cons () .nil) hFB_I id _ hFitsI
      (wireQDom_of_queriesIn J Rk.init (.cons () .nil) hNoQ) hDSI
  -- 4. Assemble all 4 conjuncts of `KindPhasesHaltInit`
  have hZeroQ1 : Rk.init.queries (fun _ => 1) (fun _ => 0) ≤ R_base.tInit := by
    have h0 : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
        (c : Comp (atomicPureOps ℓ Pt) J Γ' t'),
        QueriesIn (fun _ => False) c → c.queries (fun _ => 1) (fun _ => 0) = 0 := by
      intro Γ' t' c hc
      induction c <;> simp_all [QueriesIn, Comp.queries]
    rw [h0 Rk.init hNoQ]; exact Nat.zero_le _
  have hHaltsAt : RAMPhaseHaltsAt W_chal w RAMMacros.none R_base.initP R_base.tInit R_base.tInit
      S_R ansChal
      (fun _ snap₀ => ∃ s₀, InvSim qTot snap₀ s₀ ∧ Reach qTot s₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
    refine Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.ramPhaseHaltsAt_of_phaseOK_wireIso
      eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) ATrue R_base.initP R_base.tInit R_base.tInit
      S_R ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ()) Rk.init (.cons () .nil) id _ _
      hPhaseI (fun _ _ _ _ => trivial) hZeroQ1
      (fun o ho out c hsome => by subst hsome; exact hTchWire ho)
      (fun _ snap₀ v _ hv ⟨_, hInv⟩ => ?_)
    have hv_true : v ∈ gsupp J ATrue (wireEval Rk.init (.cons () .nil)) :=
      supportWhere_subset_gsupp ATrue _ (fun _ _ _ _ => trivial) _ hv
    have hv_qcs : v ∈ gsupp J qcs.A (wireEval Rk.init (.cons () .nil)) := by
      rwa [gsupp_eq_of_noQueries qcs.A ATrue Rk.init (.cons () .nil) hNoQ]
    exact ⟨v.2, hInv, hReachI v hv_qcs⟩
  have hNE := shortAnsNonemptyAt_compKind_any S ℓ MP hPtW
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ramPhaseHaltsStepAt_mono_post W_chal (fun _ _ h => h.1)
      (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt W_chal (hwPos hWin) hNE le_rfl hHaltsAt hTchChal)
  · exact ramPhaseCanonQueriesWhere_mono W_chal (fun _ _ h => h.elim) hCanFalse
  · exact compKind_ramPhaseMPrimCountAt_of_phaseOK ansChal (@sEnc (atomicSig ℓ Pt) _) ATrue
      R_base.initP R_base.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode ()) Rk.init
      (.cons () .nil) id _ hPhaseI (fun _ _ _ _ => trivial)
      ((Rk.init.queriesAt_le_queries _ _ _).trans hCntI)
  · let wtW := compKindWireWt S (mpArgsOfBundle MP) (hwPos hWin) wtConst (wtIOScaled nIO)
    have hBufWD : RAMPhaseCanonQueriesWhere W_chal w (HaltedKindPhaseWords.qBufWD W_chal w ansChal wtW)
        R_base.initP R_base.tInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ()) :=
      ramPhaseCanonQueriesWhere_mono W_chal (fun _ _ h => h.elim) hCanFalse
    have hrC : Rk.init.queriesAt wtConst (fun _ => 0) (.cons () .nil) ≤ wInit :=
      (Rk.init.queriesAt_le_queries wtConst (fun _ => 0) _).trans hWConstI
    have hrIO : Rk.init.queriesAt (wtIOScaled nIO) (fun _ => 0) (.cons () .nil) ≤ 0 := by
      rw [queriesAt_wtIOScaled_zero Rk.init (.cons () .nil) nIO
        (Nat.eq_zero_of_le_zero ((Rk.init.queriesAt_le_queries _ _ _).trans hWIOI))]
    rw [← Nat.add_zero wInit]
    exact ramPhaseMPrimWordsAt_of_split_phaseOK_wireIso eW ansChal wtW w
      (@sEnc (atomicSig ℓ Pt) _) ATrue (fun _ _ => True) R_base.initP R_base.tInit
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) Rk.init (.cons () .nil) id _
      hPhaseI (fun _ _ _ _ _ => trivial) wtConst (wtIOScaled nIO)
      (fun g x => by
        show compKindWireWt S (mpArgsOfBundle MP) (hwPos hWin) wtConst (wtIOScaled nIO)
          ((compKindBij S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ g x) ≤
          wtConst g + wtIOScaled nIO g
        rw [compKindWireWt_toQ])
      hBufWD (compQFit_true ATrue Rk.init (.cons () .nil))
      wInit 0 hrC hrIO

/-- **`KindPhasesHaltInit` (`H9a`)** for arbitrary `twoOps` (given `OKT`) and **arbitrary `qcs`**
(zero `LawfulBitCodec Pt` needed!). -/
theorem kindPhasesHaltInit_of_twoOps
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hTwoOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) 35 (extraTblOfTwoOps twoOps))
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindReachInitOK S ℓ MP qep w n hWin b qStart qs qcs →
    KindFitsInit S ℓ MP qep w n hWin b qStart qs qcs →
    KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs twoOps qcs →
    KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs twoOps qcs :=
  kindPhasesHaltInit_gen S ℓ MP qep w n hWin b qStart qs twoOps hTwoOKT qcs hPtW
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    kindXI
    (kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i)
      (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost (sessionIOBound ℓ qep n))
    (kindXF (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i)
      (Finset.sup (Finset.range qStart) qs)).kindRed.finish.cost)
    (kindF0 S ℓ MP qep w n hWin b qStart qs) (kindF1 ℓ qep n b)
    (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (cInitK S ℓ MP qep b qStart qs) (wInitK S ℓ MP qep b qStart qs)
    (kindReach S ℓ MP qep w n hWin b qStart qs)
    (rk_init_noQueriesSimple S ℓ MP qep w hWin b qStart qs)
    (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w (sessionIOBound ℓ qep n)
      hWin b qStart qs hW).1
    (kindNatRC_xb_init S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW twoOps qcs).1
    (kindNatWidthOK_init S ℓ MP qep w n hWin b qStart qs twoOps qcs hW)
    (kindNatRC_hmax_init_lt_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs).le
    (kindΔ_init_le S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (Rk_init_queries_wtC_le S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    (Rk_init_queries_wtW_le S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) wtConst 21800
      wtConst_op_le wtConst_keyInd_eq_zero)
    (rk_init_queries_wtIO_zero S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).le

/-- **`KindPhasesHaltInit` (`H9a`)** at `twoOps := compTwoOpsInst` and **arbitrary `qcs`**. -/
theorem kindPhasesHaltInit
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindReachInitOK S ℓ MP qep w n hWin b qStart qs qcs →
    KindFitsInit S ℓ MP qep w n hWin b qStart qs qcs →
    KindInitDesSerOK S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs →
    KindPhasesHaltInit S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs :=
  kindPhasesHaltInit_of_twoOps S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35) qcs hPtW hW

/-- Generic `finish` phase halt closer parameterized over abstract `Rk` and `rc` so `whnf` never
unfolds `haltedPureKindRedSat.finish` or `compNatRC` during proof elaboration. -/
private theorem kindPhasesHaltFin_gen
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hTwoOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) 35 (extraTblOfTwoOps twoOps))
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (Rk : CostedReduction (atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode)
    (xF f0 f1 Δ cFin wFin : ℕ)
    (InvSim : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop)
    (Reach : ℕ → Rk.σ.denote → Prop)
    (hInvEq : InvSim = InvN w (@sEnc (atomicSig ℓ Pt) _) (compNatHB (sessionIOBound ℓ qep n)) Δ
      (kindQTot b qStart qs) Rk.σ)
    (hxF : rc.fin.xMax = xF)
    (hFinPC : rc.fin = Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer.compFinishPC
      ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
      (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
        (concreteExtCodeC (O := atomicPureOps ℓ Pt)
          (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
        Rk.finish)
      xF
      (compLen (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
        (concreteExtCodeC (O := atomicPureOps ℓ Pt)
          (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
        Rk.finish)
      (compNatTDF w) compNatTSF 3)
    (hRoom : compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (O := atomicPureOps ℓ Pt)
        (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      Rk.finish ≤ rc.fin.room)
    (hNoQ_box : NoQueriesW Rk.finish)
    (hOpsF_box : CompOpsW (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk.finish)
    (hXB_fin : ∃ XF0, CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (O := atomicPureOps ℓ Pt)
        (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      Rk.finish XF0 ∧ ∀ ρ, XF0 ρ ≤ rc.fin.xMax)
    (hLayF : LayoutOK (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) 3
      (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
        (concreteExtCodeC (O := atomicPureOps ℓ Pt)
          (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
        Rk.finish))
    (hB_fin : compNatHB (sessionIOBound ℓ qep n) +
      2 * max ((kindQTot b qStart qs + 1) * Δ)
        (compNatTDF w + (35 * Rk.finish.cost + rc.fin.xMax)) + compNatTSF ≤
      kindSR S ℓ qep n b qStart qs)
    (hCntF : Rk.finish.queries wtC (fun _ => 0) ≤ cFin)
    (hWConstF : Rk.finish.queries wtConst (fun _ => 0) ≤ wFin)
    (hWIOF : Rk.finish.queries (wtIO (S := S)) (fun _ => 0) ≤ 0) :
    let qTot := kindQTot b qStart qs
    let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
      (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let ws := kindWire S ℓ Pt
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    let S_R := kindSR S ℓ qep n b qStart qs
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    (∀ m snap s bOut, m ≤ qTot → InvSim m snap s → Reach m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rk.finish (.cons s (.cons bOut .nil))) →
    (∀ m snap s bOut, m ≤ qTot → InvSim m snap s → Reach m s →
      Computational.Proofs.WordRAM.Compile.CompileSim.DesSerOKG J w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.fin
        (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish)
        (35 * Rk.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut) Rk.finish
        (.cons s (.cons bOut .nil)) id
        (fun p o => ws.cOut.decodeOut p.1 = o)) →
    ∀ m snap s (b_out : Bool),
      m ≤ qTot → InvSim m snap s → Reach m s → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R_base.finishP R_base.tFin R_base.tFin S_R ansChal memOK
        (fun _ _ => True) snap (BitCodec.encode b_out) ∧
      RAMPhaseCanonQueriesWhere W_chal w (kindQBufOK S) R_base.finishP R_base.tFin ansChal
        snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.finishP R_base.tFin cFin ansChal
        snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.finishP R_base.tFin wFin ansChal
        snap (BitCodec.encode b_out) := by
  dsimp only
  intro hFitsF hDSF m snap s b_out hm hInv hReach hMem
  have hNoQ := hNoQ_box.run
  have hOpsF := hOpsF_box.run
  let nIO := sessionIOBound ℓ qep n
  let qTot := kindQTot b qStart qs
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  let ws := kindWire S ℓ Pt
  let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
  let S_R := kindSR S ℓ qep n b qStart qs
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansChal : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
  let eW := compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let ρF : Env [Rk.σ, .bool] := .cons s (.cons b_out .nil)
  obtain ⟨XF0, hXBF, hXF_le⟩ := hXB_fin
  have hfits_here := hFitsF m snap s b_out hm hInv hReach
  have hds_here := hDSF m snap s b_out hm hInv hReach
  -- 1. `GenOKCFClean` on `Rk.finish` (`Uq := fun _ => False`)
  have hE_ok : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E :=
    compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none (extraTblOfTwoOps twoOps)
      (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2
  have hsc_ok := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs.A hWin.1 rfl
  have hgF_clean := concreteCompileComp_cleanOn_on
    (ShortAnsAt (wireSpec J) (ansChal ∘ eW.toQ))
    E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    hE_ok hsc_ok (fun _ h => h.elim) (by decide) (hw_35 hWin) hXBF hOpsF hNoQ
  have htB_F : 35 * Rk.finish.cost + XF0 ρF ≤ 35 * Rk.finish.cost + rc.fin.xMax :=
    Nat.add_le_add_left (hXF_le ρF) _
  have hfuel_F : rc.fin.tPre + (35 * Rk.finish.cost + rc.fin.xMax) + rc.fin.tSuf + 1 ≤
      R_base.tFin := le_rfl
  -- 2. `< S_R` touched bound via `compFinishPC_touched_where_flex`
  have hET : ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w RAMMacros.none (aEnc ℓ Pt) 35 E :=
    compFullEMF_twoOps_extOKOnT_cap_aEnc ℓ Pt hWin.1 (by decide) RAMMacros.none twoOps hTwoOKT
  have hECT_qcs : ExtOKCHaltOn (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) qcs.A 35 E EC := by
    refine asmExtOKCHaltOn (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (fun _ => False) (E := E) (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      qcs.qc concreteCompMapCfmCode (by decide) ?_ (fun _ h => h.elim)
      (concreteCompMapCfmCode_okHT _ le_rfl)
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35HT' (O := atomicPureOps ℓ Pt) (M := RAMMacros.none) _ _ hWin.1 rfl
  have hgF_ht := compileComp_okOnHT
    (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    E EC hET hECT_qcs (by decide) (hw_35 hWin) hXBF hOpsF hNoQ
  obtain ⟨hlBF, timeF, htimeF, hokF⟩ := compilePhase_compOKGHT_of_genOKCHT rc.fin hgF_ht hRoom
  obtain ⟨hFitsIO, hFitsSR, -⟩ := compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW
  have hlen1 : (BitCodec.encode b_out).length ≤ nIO :=
    le_trans (by cases b_out <;> decide : (BitCodec.encode b_out).length ≤ 1)
      (le_trans (by decide : 1 ≤ 512) (HaltedCompBounds.five12_le_sessionIOBound ℓ qep n))
  have hInvA : InvN w (aEnc ℓ Pt) (compNatHB nIO) Δ qTot Rk.σ m snap s := by
    rw [← sEnc_eq_aEnc ℓ Pt, ← hInvEq]; exact hInv
  have hFitsFA := compFitsW_cast_enc (sEnc_eq_aEnc ℓ Pt) hfits_here
  have hTchChal : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W_chal ansChal)
        (ramRunPhase (spec := W_chal) w RAMMacros.none R_base.finishP R_base.tFin snap
          (ws.cAOut.encode b_out)) →
      ∀ a ∈ c_end.touched, a < S_R := by
    intro out c_end hmem
    refine touched_wireIso eW ansChal (fun {out} {c_end} hmemW => ?_) hmem
    change some (out, c_end) ∈ supportWhere _
      (ramRunPhase (spec := wireSpec J) w RAMMacros.none
        (compilePhase w E EC rc.fin Rk.finish) R_base.tFin snap (ws.cAOut.encode b_out)) at hmemW
    unfold compilePhase at hmemW hokF
    have hB_fin' : compNatHB nIO +
        2 * max ((qTot + 1) * Δ) (compNatTDF w + (35 * Rk.finish.cost + xF)) + compNatTSF ≤ S_R := by
      rw [← hxF]; exact hB_fin
    have htime' : timeF ρF ≤ 35 * Rk.finish.cost + xF := by
      rw [← hxF]; exact le_trans (htimeF ρF) htB_F
    rw [hFinPC] at hmemW hokF hlBF
    exact compFinishPC_touched_where_flex
      (compKindWireShortAns S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (hwPos hWin) RAMMacros.none qcs.A (compNatFB nIO) (compNatHB nIO) 3
      (compReq E EC Rk.finish) Δ
      qTot xF (compLen E EC Rk.finish) (35 * Rk.finish.cost + xF)
      (compNatTDF w) compNatTSF hB_fin'
      _ hlBF Rk.finish
      hm (fits_mono hB_fin' hFitsSR) hLayF (by unfold compNatTDF; linarith) le_rfl snap hMem hInvA
      (ws.cAOut.encode b_out) rfl (compNat_inOK (hwPos hWin) hFitsIO hlen1)
      htime' hFitsFA hokF R_base.tFin hmemW
  -- 3. `RAMPhaseCanonQueriesWhere` at `qBufOK := fun _ _ => False`
  have hGenCanF := concreteCompileComp_canonAtL_on
    (P := ShortAnsAt (wireSpec J) (ansChal ∘ eW.toQ))
    (Q := fun _ _ => False) (qBufOK := fun _ _ => False)
    E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    hE_ok hsc_ok (fun _ h => h.elim) (by decide) (hw_35 hWin) hXBF hOpsF hNoQ
  have hFB_F : 35 * compCostAtL Rk.finish ρF + XF0 ρF ≤ 35 * Rk.finish.cost + rc.fin.xMax :=
    Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost Rk.finish ρF)) (hXF_le ρF)
  have hCanFalse : RAMPhaseCanonQueriesWhere W_chal w (fun _ _ => False)
      R_base.finishP R_base.tFin ansChal snap (ws.cAOut.encode b_out) :=
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso eW ansChal w (@sEnc (atomicSig ℓ Pt) _)
      qcs.A (fun _ _ => False) (fun _ _ => False) rc.fin Rk.finish hGenCanF hRoom
      (35 * Rk.finish.cost + rc.fin.xMax) R_base.tFin snap (ws.cAOut.encode b_out) ρF hFB_F
      id _ hfits_here (wireQDom_of_queriesIn J Rk.finish ρF hNoQ) hds_here
  -- 4. Assemble all 4 conjuncts of `KindPhasesHaltFin`
  have hHaltsGuard := ramPhaseHaltsAt_of_clean_wireIso eW ansChal (fun _ _ h => h) hgF_clean
    rc.fin hRoom R_base.tFin S_R snap (ws.cAOut.encode b_out) ρF htB_F hfuel_F hds_here
    hfits_here hTchChal (post := fun _ _ => True) (fun _ _ _ _ _ => trivial)
  have hHaltsAt : RAMPhaseHaltsAt W_chal w RAMMacros.none R_base.finishP R_base.tFin R_base.tFin
      S_R ansChal (fun _ _ => True) snap (ws.cAOut.encode b_out) :=
    ramPhaseHaltsAt_mono le_rfl le_rfl (fun _ _ _ => trivial) hHaltsGuard
  have hNE := shortAnsNonemptyAt_compKind_any S ℓ MP hPtW
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ramPhaseHaltsStepAt_mono_post W_chal (fun _ _ _ => trivial)
      (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt W_chal (hwPos hWin) hNE le_rfl hHaltsAt hTchChal)
  · exact ramPhaseCanonQueriesWhere_mono W_chal (fun _ _ h => h.elim) hCanFalse
  · have hWC_cnt := wCost_mono
      (phase_clean_wCost (ShortAnsAt (wireSpec J) (ansChal ∘ eW.toQ)) hgF_clean rc.fin hRoom
        R_base.tFin snap (ws.cAOut.encode b_out) ρF htB_F hfuel_F hds_here hfits_here
        (wireEval_queriesWithin qcs.A (fun _ _ => True) wtC (fun _ => 0) Rk.finish ρF
          (compQFit_true qcs.A Rk.finish ρF)))
      hCntF
    exact compKind_ramPhaseMPrimCountAt_of_wCost ansChal R_base.finishP R_base.tFin
      cFin snap (BitCodec.encode b_out) hWC_cnt
  · let wtW := compKindWireWt S (mpArgsOfBundle MP) (hwPos hWin) wtConst (wtIOScaled nIO)
    have hBufWD : RAMPhaseCanonQueriesWhere W_chal w (HaltedKindPhaseWords.qBufWD W_chal w ansChal wtW)
        R_base.finishP R_base.tFin ansChal snap (BitCodec.encode b_out) :=
      ramPhaseCanonQueriesWhere_mono W_chal (fun _ _ h => h.elim) hCanFalse
    have hWC := wCost_mono
      (phase_clean_wCost (ShortAnsAt (wireSpec J) (ansChal ∘ eW.toQ)) hgF_clean rc.fin hRoom
        R_base.tFin snap (ws.cAOut.encode b_out) ρF htB_F hfuel_F hds_here hfits_here
        (wireEval_queriesWithin qcs.A (fun _ _ => True) wtConst (fun _ => 0) Rk.finish ρF
          (compQFit_true qcs.A Rk.finish ρF)))
      hWConstF
    have hWIO := wCost_mono
      (phase_clean_wCost (ShortAnsAt (wireSpec J) (ansChal ∘ eW.toQ)) hgF_clean rc.fin hRoom
        R_base.tFin snap (ws.cAOut.encode b_out) ρF htB_F hfuel_F hds_here hfits_here
        (wireEval_queriesWithin qcs.A (fun _ _ => True) (wtIOScaled nIO) (fun _ => 0) Rk.finish ρF
          (compQFit_true qcs.A Rk.finish ρF)))
      ((queries_wtIOScaled_le Rk.finish nIO 0 hWIOF).trans (Nat.mul_zero (3 * (nIO + 1))).le)
    rw [← Nat.add_zero wFin]
    exact ramPhaseMPrimWordsAt_of_split_wCost_wireIso eW ansChal wtW w R_base.finishP
      R_base.tFin snap (BitCodec.encode b_out) wtConst (wtIOScaled nIO)
      (fun g x => by
        show compKindWireWt S (mpArgsOfBundle MP) (hwPos hWin) wtConst (wtIOScaled nIO)
          ((compKindBij S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ g x) ≤
          wtConst g + wtIOScaled nIO g
        rw [compKindWireWt_toQ])
      hBufWD wFin 0 hWC hWIO

/-- **`KindPhasesHaltFin` (`H9c`)** for arbitrary `twoOps` (given `OKT`) and **arbitrary `qcs`**
(zero `LawfulBitCodec Pt` needed!). -/
theorem kindPhasesHaltFin_of_twoOps
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hTwoOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) 35 (extraTblOfTwoOps twoOps))
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs →
    KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs →
    KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs twoOps qcs :=
  kindPhasesHaltFin_gen S ℓ MP qep w n hWin b qStart qs twoOps hTwoOKT qcs hPtW hW
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindXF (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i)
      (Finset.sup (Finset.range qStart) qs)).kindRed.finish.cost)
    (kindF0 S ℓ MP qep w n hWin b qStart qs) (kindF1 ℓ qep n b)
    (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (cFinK S ℓ MP qep b qStart qs) (wFinK S ℓ MP qep b qStart qs)
    (kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindReach S ℓ MP qep w n hWin b qStart qs)
    rfl rfl rfl
    (kindNatRC_compReq_room S ℓ MP qep w n hWin b qStart qs twoOps qcs).2.2
    (rk_finish_noQueriesW S ℓ MP qep w hWin b qStart qs)
    (compOpsW_of_and3 (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w
      (sessionIOBound ℓ qep n) hWin b qStart qs hW))
    (kindNatRC_xb_finish_all S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW twoOps qcs).2.2
    (kindNatRC_fin_lt_sR S ℓ MP qep w n hWin b qStart qs twoOps qcs).le
    (Rk_finish_queries_wtC_le S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    (Rk_finish_queries_wtW_le S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) wtConst 21800
      wtConst_op_le wtConst_keyInd_eq_zero)
    (rk_finish_queries_wtIO_zero S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).le

/-- **`KindPhasesHaltFin` (`H9c`)** at `twoOps := compTwoOpsInst` and **arbitrary `qcs`**. -/
theorem kindPhasesHaltFin
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindFitsFin S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs →
    KindFinDesSerOKG S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs →
    KindPhasesHaltFin S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs :=
  kindPhasesHaltFin_of_twoOps S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (extraTblOfTwoOps_twoUncoveredInlineOps97_OKT ℓ Pt hWin 35) qcs hPtW hW

end PerInstanceIF
end InitAndFin


end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose
