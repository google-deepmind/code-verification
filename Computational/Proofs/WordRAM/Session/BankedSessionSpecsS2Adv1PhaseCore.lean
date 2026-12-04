/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz appears in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import PhaseQSpec, StagePhaseQBound, GenClampOKC appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base -- proof-setup: allow-public-import fsPadSmallTag appears in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon -- proof-setup: allow-public-import stageQBufOKWhereLocal appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds, dynFsCompileCodeInst, dynFsPubCC, dynFsSlotCC appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs -- proof-setup: allow-public-import DesOKT, SerNatOKPT, GenOKCHT appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices -- proof-setup: allow-public-import ShortAnsNonemptyAt, RAMPhaseRawHaltsAt appear in public signatures
import Computational.Proofs.ReductionDsl.Spec.SortCodec
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.IntermediateSpecs.Session.BoundsNative
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Tight-Fuel Codecs, `1536`-Divisor `CompXBSum → WCost`, & 3-Phase Closers for Slice `s2` 1-Stage Adapters (`BankedSessionSpecsS2Adv1PhaseCore`)

**Not trusted; `0` `BankedSessionSpecs` imports.** Provides the reusable phase-closing core for all
5 dynamic 1-stage `Fs` transducers (`pubRed`, `slotSaltRed`, `lSaltRed`, `slotWireRed`, `lWireRed`):

1. **Tight `CodecCode` / `(xI, xS, xF)`, Program Equality (`rfl`), & `< bankSz w` Headroom (`§1`)**:
   * `dynFsPubCCTight` (`fsPubTightTD = 140 * n + …`, `fsPubTightTS = 200 * n + …`) and
     `(fsPubActualXI, fsPubActualXS, fsPubActualXF)` (`820 * n ≤ 830 * n`), with closed `DesOKT` and
     `SerNatOKPT` instances.
   * `(fsSlotActualXI, fsSlotActualXS, fsSlotActualXF)` (`280 * n + 720 * n = 1000 * n ≤ 1030 * n`).
   * `compileRedB_nativeRC_tight` (`initP`, `handleP`, `finishP`, `r`, `tStepK` identical by `rfl`;
     `tInit ≤ R.tInit`, `tStep ≤ R.tStep`, `tFin ≤ R.tFin`) and `< bankSz w` / `Fits w` bounds.
2. **`WCost` Algebra, `1536`-Divisor `wtStageExtra ≤ qc.XQ`, `CompXBSum → WCost`, & Canon Support
   Subset Bridge (`§2`)**:
   * `wCost_wireEval_le_comp_queries`, `comp_queries_le_add`, `desSerOKG_clamped_rawHalts_wireIso`,
     and `genClampOKC_of_genOKC_id`.
   * `mul_1536_wtStageExtra_le_fsCovPrimCode` across `fsaeadPubQC`, `slotOtccaQC`, `saltPrfQC`, and
     `wireOtccaQC`, plus `wCost_of_compXBSum_div` (`CompXBSum → WCost` at divisor `D = 1536`) and
     `fsPub_wPrimExtra_sum_le` / `fsSlot_wPrimExtra_sum_le` against `ratchetFsAdapterBudgetN`.
   * `supportWhere_ramRunPhase_subset_of_canonQueriesWhere`, transferring `< B` touched-memory
     bounds from `fsWireAnsCap ℓ n` directly to `wireAnsBudget ℓ` along `RAMPhaseCanonQueriesWhere`.
3. **Reduction-Agnostic 3-Phase Closers (`§3`)**:
   * `dynFsPubRed_phases_closed` (clamped `FsPubG`) and `dynFsSlot1_phases_closed` (unified across
     `slotSaltRed`, `slotWireRed`, `lSaltRed`, and `lWireRed`), discharging `RAMPhaseHaltsStepAt`,
     `RAMPhaseCanonQueriesWhere`, and `StagePhaseQBound` simultaneously across `init`, `handle`, and
     `finish`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (ratchetFsAdapterBudgetN)
open CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SlotG WireG fsQ sessionRAMTimeMax)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec
  RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot
  RAMStep RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum evalRAMPhase natToBits packBits
  ramCanonQueriesWhere ramInstrPreCost ramLoad ramRunPhase ramRunWithin ramStep ramStepWithin
  supportAnsAt unpackWords wordsFor)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (Comp CostedReduction Env Expr FSAEADTag GameCodec Iface OTCCATag Ops PK
  PtT Sig SigCodec Ty anyML atomicFsOps atomicPureOps atomicSig consumeFirstML derivedMsgKeysT
  findML foldML fsaeadPubCodec fsaeadPubTargetIface iterM mapML saltPrfTargetIface slotOtccaCodec
  slotOtccaTargetIface wireOtccaTargetIface)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padPrimBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl symIn)
open Computational.Proofs.WordRAM.Compile.CanonLoops (concreteLoopCanonOK)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC GenCanonCF compQFit_of_queriesIn
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso
  wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extOKOn_opB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG GuardedQueriesWithin
  compileRedB compileRedB_tFin compileRedB_tInit compileRedB_tStep compQFit desSerOKG_of_desSerOK
  run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr simulateQ_ansGuard_run_q)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK compileExpr exprExtra
  exprLen exprReq loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr ValFitsW
  ansGuard guardRun gsupp numRegs regFp regHp wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navSteps)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK regC regLen regOut
  regSt regT regX)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc ramLoad_time
  support_simulateQ_subset)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT SerNatOKPT.toSerNatOKP)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCHT GenOKCHT.toGenOKC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_map_iff
  wCost_pure wCost_where_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  answersInQ_implWhere ramRunPhase_where_queries_le shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset wireQueriesWithin_map_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere mem_supportWhere_bind
  specWhere supportWhere supportWhere_eq_support_simulateQ supportWhere_pure)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fsG_domain lawful_fsPubG_domain
  lawful_primAdd_domain lawful_saltPrfG_domain lawful_slotG_domain lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound primCallWords)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserNat nserOpt nserPrefixed
  nserProd nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm saltPrfCod_adm
  sessCodTy slotOtccaCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPtDesCode
  sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_time_le flatTimeConst
  layNoNatTag prefixedFlatSer ptEncDomSer_bits regQ_ge13 sEnc_eq_aEnc sessDomSer sessDomTy
  sessDom_tyFlat sessOpFlat sessOpTagBits sessOpTagBits_eq symOpDomSer_bits tyFlat
  valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (GenClampOKC GenClampOKC.mono_X
  NoChalInLoops QueryCodeClampOKOn clampImplWhere clampWire compClampOKG_of_compOKG_noChal
  concreteCompileComp_clampOKOn desSerOKG_clamped_wCost_ramRunPhase_q genClamp_bind
  genClamp_caseOpt genClamp_caseSum genClamp_ite genClamp_queryAt
  guardedQueriesWithin_clampWire_of_wireQDom phase3_sim_eq primCallWords_le_div
  sessAllPrimCap splitQWithin_restrictAnsAt_iff_wCost3 simulateQ_implWhere_clampWire_eq
  wCost_evalRAMPhase_iff wCost_evalRAMPhase_wireIso wtStageExtra wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (wCost_mono_rem wCost_bind_add
  wCost_wireCoins_zero wCost_wireEval_le_comp_queries comp_queries_le_add
  rightQueriesWithin_of_wCost_one desSerOKG_clamped_rawHalts_wireIso)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (wCost_wireEval_le_comp_queries_on
  wCost_zero_of_queriesIn genClampOKC_of_genOKC_id wCost_of_compXBSum_div compXBSum_of_compXB
  supportWhere_ramRunPhase_subset_of_canonQueriesWhere ramPhaseCanonQueriesWhere_mono_qBuf)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage (fsFB_add_dst_lt)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsPubRed_fsPreSmall
  fsLiftRest1_reSampR_small_and_ops fsPadSmallTag fsPadSmallTag_isLeft)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonOn_at
  asmCompileComp_canonSum_on fsPubPadClamp fsPubPadClamp_mem_fsPubPadA fsPubPadRawA
  fsaeadPubQC_clamp_and_canonOn saltPrfQC_canonOn sessAllPrimCap_le_fsPrimAnsCap
  shortAnsAt_fsPad_prim shortAnsAt_to_fsPubPadRawA shortAnsAt_to_fsSlotPadA shortAnsAt_to_fsWirePadA
  slotOtccaQC_canonOn stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad wireOtccaQC_canonAt)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedR_ops
  dynFsLWireRed dynFsLWireRedR_ops0 dynFsLWireRedR_safeAt dynFsSlotSaltRed dynFsSlotSaltRedR_ops
  dynFsSlotWireRed dynFsSlotWireRedR_ops)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds
  dynFsPubCC dynFsPubRedR_ops dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampNat)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (sessSmallOp)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsLiftRest1 fsPadIface fsPadSurj
  fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCovPrimCode fsDst fsFB fsHB fsOtherTD
  fsOtherTS fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubTD fsPubTS fsPubXMax fsSlotAnsCap fsSlotCC
  fsWireAnsCap fsaeadPubQC saltPrfQC slotOtccaQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (CompSafeAt compileExpr_sumInl_okOn
  fsAdvSampCode fsAdvSampCode_ok35 fsEMF fsEMF0 fsOpB fsOpB0 lWireAd66 sumInl_gen_of_asmOn_ops)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum iterSum)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assoc6Val assoc6Val_fsPubQLOfQ
  assocSumCode_length assocSumVal flatNSer fsPubQL fsPubQLOfQ fsPubQL_adm fsPubQL_layEnc fsPubRTSer
  ofNSerI oneStageGameCodecCode phaseDesAssoc6Code phaseDesAssoc6Len phaseDesCode phaseDesLen
  slotQ_adm slotQ_layEnc slotRTSer sumL6 sumR6)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn fsaeadPubTargetIfaceR
  fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR
  slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (flatDesConst fsPure_extOK35 fsPubPadA
  fsSaltPadA fsSlotPadA fsWirePadA fsaeadPubQC_ok padDomCodec padPairCodec padWireAnsA
  redQueriesIn_liftRestRed_isLeft)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsPubAnsCap
  fits_fsSlotAnsCap fits_fsWireAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fsaeadPubWireBij saltPrfWireBij
  slotOtccaWireBij wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length
  encode_pair_length)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (nativeRC_finish_touched_lt
  nativeRC_handle_touched_lt nativeRC_init_touched_lt ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWire (RedGenOK1HTSum dynLSaltRed_genHTSum
  dynSlotWireRed_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (RedGenOK1HT dynFsSlotCC_desOKT_rIn
  dynLWireRed_genHT dynPubRed_genHT dynSlotSaltRed_genHT flatNSer_nserIT fsPubRTSer_t
  fsSlotCC_desOKT_bool fsSlotCC_serNatOKPT_R fsSlotCC_serNatOKPT_bool fsSlotCC_serNatOKPT_unit
  keep_fp_st_ok ofNSerI_t phaseDesCode_desOKT sLayPt_desFOKNT_flat serNatOKPT_of_nwTSerCode)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (RAMPhaseRawHaltsAt
  desFOKT_assocSum desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT
  nativeRC_phases_haltStep_of_raw_halts ramPhaseRawHaltsAt_wireIso)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_finN_des blockAt_finN_ser
  blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser desSerOKG_finishN
  desSerOKG_handleN desSerOK_initN finishPCN handlePCN initPCN nativeRC
  sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore

/-! ## §1. Tight `CodecCode` / `(xI, xS, xF)`, Program Equality (`rfl`), & `< bankSz w` Headroom -/

section TightCodecsAndBudgets

/-- Tight `pubRed` phase deserializer time cap (`140 * n + 2 ^ 16 * ℓ + 2 ^ 32 ≤ fsPubTD ℓ n`). -/
@[expose] def fsPubTightTD (ℓ n : ℕ) : ℕ :=
  140 * n + 2 ^ 16 * ℓ + 2 ^ 32

/-- Tight `pubRed` phase serializer time cap (`200 * n + 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1) ≤ fsPubTS ℓ n q`). -/
@[expose] def fsPubTightTS (ℓ n q : ℕ) : ℕ :=
  200 * n + 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1)

/-- Tight `pubRed` `init` extra-time cap (`2 ^ 20 ≤ fsPubXMax ℓ n q`). -/
@[expose] def fsPubActualXI : ℕ := 2 ^ 20

/-- Tight `pubRed` `handle` extra-time cap (`= fsPubXMax ℓ n q = 480 * n + 2 ^ 20 * ℓ + 2 ^ 37 * (fsQ q + 1)`). -/
@[expose] def fsPubActualXS (ℓ n q : ℕ) : ℕ :=
  fsPubXMax ℓ n q

/-- Tight `pubRed` `finish` extra-time cap (`2 ^ 20 ≤ fsPubXMax ℓ n q`). -/
@[expose] def fsPubActualXF : ℕ := 2 ^ 20

/-- Tight per-phase heap-growth step `Δ` for dynamic `pubRed`. -/
@[expose] def fsPubTightDelta (ℓ n q C_max : ℕ) : ℕ :=
  fsPubTightTD ℓ n + (35 * C_max + fsPubActualXS ℓ n q)

/-- Override `(tD, tS)` on any `CodecCode` without unfolding its `des`/`ser` fields. -/
@[expose] def CodecCode.withTimes {S : Sig} (c : CodecCode S) (tD' tS' : ℕ) : CodecCode S :=
  CodecCode.mk c.des c.ser c.desLen c.serLen tD' tS' c.des_length c.ser_length

theorem CodecCode.withTimes_eqs {S : Sig} (c : CodecCode S) (tD' tS' : ℕ) :
    (CodecCode.withTimes c tD' tS').des = c.des ∧
    (CodecCode.withTimes c tD' tS').desLen = c.desLen ∧
    (CodecCode.withTimes c tD' tS').ser = c.ser ∧
    (CodecCode.withTimes c tD' tS').serLen = c.serLen :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Tight `CodecCode` for dynamic `pubRed`, sharing `des`, `desLen`, `ser`, `serLen`
with `dynFsPubCC` via `CodecCode.withTimes` while tightening `(tD, tS)` so
`140 + 480 + 200 = 820 ≤ 830`. -/
@[expose] def dynFsPubCCTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw : 0 < w) (n q : ℕ) : CodecCode (atomicSig ℓ Pt) :=
  CodecCode.withTimes (dynFsPubCC ℓ Pt w hw n q) (fsPubTightTD ℓ n) (fsPubTightTS ℓ n q)

/-- Tight `init` extra-time cap for `slotSaltRed`, `slotWireRed`, `lSaltRed`, and `lWireRed`. -/
@[expose] def fsSlotActualXI (q : ℕ) : ℕ :=
  2 ^ 20 + fsQ q * 2 ^ 16

/-- Tight `handle` extra-time cap (`720 * n + 1400000 * ℓ + 2 ^ 17 * fsQ q + 2 ^ 34 ≤ fsOtherXMax ℓ n q`)
for `slotSaltRed`, `slotWireRed`, `lSaltRed`, and `lWireRed` (`280 + 720 = 1000 ≤ 1030`). -/
@[expose] def fsSlotActualXS (ℓ n q : ℕ) : ℕ :=
  720 * n + 1400000 * ℓ + 2 ^ 17 * fsQ q + 2 ^ 34

/-- Tight `finish` extra-time cap for `slotSaltRed`, `slotWireRed`, `lSaltRed`, and `lWireRed`. -/
@[expose] def fsSlotActualXF : ℕ := 2 ^ 20

/-- Tight per-phase heap-growth step `Δ` for `slotSaltRed`, `slotWireRed`, `lSaltRed`, and `lWireRed`. -/
@[expose] def fsSlotTightDelta (ℓ n q C_max : ℕ) : ℕ :=
  fsOtherTD ℓ n + (35 * C_max + fsSlotActualXS ℓ n q) + 2

theorem fsPubTight_le (ℓ n q : ℕ) :
    fsPubTightTD ℓ n ≤ fsPubTD ℓ n ∧
    fsPubTightTS ℓ n q ≤ fsPubTS ℓ n q ∧
    fsPubActualXI ≤ fsPubXMax ℓ n q ∧
    fsPubActualXS ℓ n q ≤ fsPubXMax ℓ n q ∧
    fsPubActualXF ≤ fsPubXMax ℓ n q := by
  dsimp only [fsPubTightTD, fsPubTD, fsPubTightTS, fsPubTS, fsPubActualXI, fsPubActualXS,
    fsPubActualXF, fsPubXMax]
  refine ⟨by omega, by omega, by omega, le_rfl, by omega⟩

theorem fsSlotActual_le (ℓ n q : ℕ) :
    fsSlotActualXI q ≤ fsOtherXMax ℓ n q ∧
    fsSlotActualXS ℓ n q ≤ fsOtherXMax ℓ n q ∧
    fsSlotActualXF ≤ fsOtherXMax ℓ n q := by
  dsimp only [fsSlotActualXI, fsSlotActualXS, fsSlotActualXF, fsOtherXMax]
  refine ⟨by omega, by omega, by omega⟩

/-- Tightening `(tD, tS)` in `CodecCode` and `(xI, xS, xF)` in `nativeRC` leaves `r`, `initP`,
`handleP`, `finishP`, and `tStepK = []` identical (`rfl`) while bounding `(tInit, tStep, tFin)`
below the untightened transducer's fuels. -/
theorem compileRedB_nativeRC_tight {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc₁ cc₀ : CodecCode S) (FB HB dst xI₁ xS₁ xF₁ xI₀ xS₀ xF₀ : ℕ)
    (hdes : cc₁.des = cc₀.des) (hdesL : cc₁.desLen = cc₀.desLen)
    (hser : cc₁.ser = cc₀.ser) (_hserL : cc₁.serLen = cc₀.serLen)
    (htD : cc₁.tD ≤ cc₀.tD) (htS : cc₁.tS ≤ cc₀.tS)
    (hxI : xI₁ ≤ xI₀) (hxS : xS₁ ≤ xS₀) (hxF : xF₁ ≤ xF₀) :
    let rc₁ := nativeRC E EC R cc₁ FB HB dst xI₁ xS₁ xF₁
    let T₀ := compileRedB B w E EC R (nativeRC E EC R cc₀ FB HB dst xI₀ xS₀ xF₀)
    T₀.r = numRegs ∧
    compilePhase w E EC rc₁.init R.init = T₀.initP ∧
    compilePhase w E EC rc₁.step R.handle = T₀.handleP ∧
    compilePhase w E EC rc₁.fin R.finish = T₀.finishP ∧
    T₀.tStepK = [] ∧
    rc₁.init.tPre + (B * R.init.cost + rc₁.init.xMax) + rc₁.init.tSuf + 1 ≤ T₀.tInit ∧
    rc₁.step.tPre + (B * R.handle.cost + rc₁.step.xMax) + rc₁.step.tSuf + 1 ≤ T₀.tStep ∧
    rc₁.fin.tPre + (B * R.finish.cost + rc₁.fin.xMax) + rc₁.fin.tSuf + 1 ≤ T₀.tFin := by
  intro rc₁ T₀
  refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · dsimp only [rc₁, T₀, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer,
      compilePhase, phaseProg, nativeRC, initPCN]
    rw [hdes, hdesL, hser]
  · dsimp only [rc₁, T₀, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer,
      compilePhase, phaseProg, nativeRC, handlePCN]
    rw [hdes, hdesL, hser]
  · dsimp only [rc₁, T₀, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer,
      compilePhase, phaseProg, nativeRC, finishPCN]
    rw [hdes, hdesL, hser]
  · simp only [T₀, compileRedB_tInit, rc₁, nativeRC, initPCN]; omega
  · simp only [T₀, compileRedB_tStep, rc₁, nativeRC, handlePCN]; omega
  · simp only [T₀, compileRedB_tFin, rc₁, nativeRC, finishPCN]; omega

/-- Closed `DesOKT` for `(dynFsPubCCTight ℓ Pt w hw n q).des (dynInTy .unit)`. -/
theorem dynFsPubCCTight_desOKT_rIn {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) v ∧
      ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) v ∧
      4 + ndesTD (sLayPt ℓ Pt (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) w bs.length ≤
        fsPubTightTD ℓ n)
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).des (dynInTy .unit) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((dynFsPubCCTight ℓ Pt w hw n q).desLen (dynInTy .unit)) hb
      (dynFsPubCCTight ℓ Pt w hw n q).tD (dynInTy .unit) In := by
  have hT3 : 3 ≤ fsPubTightTD ℓ n := by unfold fsPubTightTD; omega
  have h0 := phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt (dynInTy .unit) rfl
    M p o hb (fsPubTightTD ℓ n - 3) In
    (fun bs v hv => ⟨(hIn bs v hv).1, (hIn bs v hv).2.1, by have := (hIn bs v hv).2.2; omega⟩) hc
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode, dynInTy,
    show 3 + (fsPubTightTD ℓ n - 3) = fsPubTightTD ℓ n by omega] using h0

/-- Flat `DesOKT` for `phaseDesCode` on any `adm` + `tyFlat` type `t` (`66 * bs.length` slope). -/
private theorem phaseDesCode_desOKT_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true) (hfl : tyFlat t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      ValFitsW w (aEnc ℓ Pt) t v ∧
      1 + (66 * bs.length + flatDesConst t + w + 16) ≤ T)
    (hc : BlockAt p o (phaseDesCode w hw t (adm_noTbl t ha) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (phaseDesLen w hw t (adm_noTbl t ha)) hb (3 + T) t
      In := by
  obtain ⟨hpro, hrest⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hdes
  have hN : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4)
      (sLayPtDesLen w hw t (adm_noTbl t ha)) hb regC regQ regT regX (· = regSt) t
      (fun m => 66 * m + flatDesConst t + w + 16) In :=
    sLayPt_desFOKNT_flat hw hPt t ha hfl M p (o + 4) hb (· = regSt)
      (fun i hi => keep_fp_st_ok i (Or.inr hi))
      (fun m => 66 * m + flatDesConst t + w + 16) In
      (fun bs v hv => ⟨(hIn bs v hv).1, (hIn bs v hv).2.1, le_rfl⟩) hdes
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hN (by decide)
  simpa only [phaseDesLen, show 3 + (1 + sLayPtDesLen w hw t (adm_noTbl t ha)) =
      4 + sLayPtDesLen w hw t (adm_noTbl t ha) by omega] using
    desOKT_of_desFOKT (spec := spec) (T := 3 + T) hpro hF0 rfl (by omega)
      (fun bs v hv => by have := (hIn bs v hv).2.2; omega)

/-- Flat `DesOKT` for `phaseDesAssoc6Code` on any `adm` + `tyFlat` 6-way sum (`66 * bs.length` slope). -/
private theorem phaseDesAssoc6Code_desOKT_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (ha : adm ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    (hfl : tyFlat (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : ℕ) (In : List Bool → (sumR6 Q0 Q1 Q2 Q3 Q4 Q5).denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ vL : (sumL6 Q0 Q1 Q2 Q3 Q4 Q5).denote,
      assoc6Val vL = vR ∧
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) (adm_noTbl _ ha)) vL ∧
      ValFitsW w (aEnc ℓ Pt) (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) vL ∧
      1 + (66 * bs.length + flatDesConst (sumL6 Q0 Q1 Q2 Q3 Q4 Q5) + w + 16) + 104 ≤ T)
    (hc : BlockAt p o (phaseDesAssoc6Code w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 (adm_noTbl _ ha)) hb (3 + T)
      (sumR6 Q0 Q1 Q2 Q3 Q4 Q5) In := by
  let tL := sumL6 Q0 Q1 Q2 Q3 Q4 Q5
  let hnt := adm_noTbl tL ha
  let lD := sLayPtDesLen w hw tL hnt
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2 (sLayPtDesCode_length w hw tL hnt (o + 4))
  obtain ⟨ha1, ha234⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha34⟩ := blockAt_app ha234 (assocSumCode_length _)
  obtain ⟨ha3, ha4⟩ := blockAt_app ha34 (assocSumCode_length _)
  let In0 : List Bool → tL.denote → Prop := fun bs vL =>
    bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tL hnt) vL ∧ ValFitsW w (aEnc ℓ Pt) tL vL
  have hN : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4) lD hb regC regQ regT regX
      (· = regSt) tL (fun m => 66 * m + flatDesConst tL + w + 16) In0 :=
    sLayPt_desFOKNT_flat hw hPt tL ha hfl M p (o + 4) hb (· = regSt)
      (fun i hi => keep_fp_st_ok i (Or.inr hi))
      (fun m => 66 * m + flatDesConst tL + w + 16) In0
      (fun _ _ ⟨hbs, hvf⟩ => ⟨hbs, hvf, le_rfl⟩) hdes
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hN (by decide)
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  let In3 : List Bool → _ → Prop := fun bs v3 => ∃ v2, In2 bs v2 ∧ assocSumVal v2 = v3
  have hF1 := desFOKT_assocSum (spec := spec) hw (In' := In1)
    (by simp only [desPrologue, List.length_cons, List.length_nil, lD]; omega) rfl hF0 ha1
    (fun _ _ h => h)
  have hF2 := desFOKT_assocSum (spec := spec) hw (In' := In2)
    (by simp only [desPrologue, List.length_cons, List.length_nil, lD]; omega) rfl hF1 ha2
    (fun _ _ h => h)
  have hF3 := desFOKT_assocSum (spec := spec) hw (In' := In3)
    (by simp only [desPrologue, List.length_cons, List.length_nil, lD]; omega) rfl hF2 ha3
    (fun _ _ h => h)
  have hF4 := desFOKT_assocSum (spec := spec) hw (len' := 1 + lD + 104) (In' := In)
    (by simp only [desPrologue, List.length_cons, List.length_nil, lD]; omega) (by omega) hF3 ha4
    (fun bs vR hvR => by
      obtain ⟨vL, hEq, hbs, hvf, -⟩ := hIn bs vR hvR
      refine ⟨assocSumVal (assocSumVal (assocSumVal vL)),
        ⟨assocSumVal (assocSumVal vL), ⟨assocSumVal vL, ⟨vL, ⟨hbs, hvf⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rcases vL with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> exact hEq)
  have hOut := desOKT_of_desFOKT (spec := spec) (T := 3 + T) hpro hF4 rfl (by omega)
    (fun bs vR hvR => by
      obtain ⟨_, -, -, -, hT⟩ := hIn bs vR hvR
      dsimp only [tL] at hT ⊢
      omega)
  have heqL : 3 + (1 + lD + 104) = phaseDesAssoc6Len w hw Q0 Q1 Q2 Q3 Q4 Q5 hnt := by
    dsimp only [phaseDesAssoc6Len, lD, tL]; omega
  rwa [heqL] at hOut

/-- Closed flat `DesOKT` for `(dynFsPubCCTight ℓ Pt w hw n q).des (fsaeadPubCodec ℓ Pt).Q`. -/
theorem dynFsPubCCTight_desOKT_Q {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → (fsaeadPubCodec ℓ Pt).Q.denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ t : (FsG Pt ℓ).Domain,
      vR = (fsaeadPubCodec ℓ Pt).qenc t ∧ bs = BitCodec.encode t ∧
      ValFitsW w (aEnc ℓ Pt) (fsPubQL ℓ Pt) (fsPubQLOfQ t) ∧
      66 * bs.length + w + 4220 ≤ fsPubTightTD ℓ n)
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).des (fsaeadPubCodec ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((dynFsPubCCTight ℓ Pt w hw n q).desLen (fsaeadPubCodec ℓ Pt).Q) hb
      (dynFsPubCCTight ℓ Pt w hw n q).tD (fsaeadPubCodec ℓ Pt).Q In := by
  have hT3 : 3 ≤ fsPubTightTD ℓ n := by unfold fsPubTightTD; omega
  have hfc : flatDesConst (fsPubQL ℓ Pt) ≤ 4096 := by simp [flatDesConst]
  have hfl : tyFlat (fsPubQL ℓ Pt) = true := by simp only [tyFlat, Bool.and_self]
  have h0 := phaseDesAssoc6Code_desOKT_flat (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt _ _ _ _ _ _
    fsPubQL_adm hfl M p o hb (fsPubTightTD ℓ n - 3) In
    (fun bs vR hvR => by
      obtain ⟨t, rfl, hbs, hvf, hT⟩ := hIn bs vR hvR
      exact ⟨fsPubQLOfQ t, assoc6Val_fsPubQLOfQ t, hbs.trans (fsPubQL_layEnc t).symm, hvf,
        by dsimp only [fsPubQL] at hfc ⊢; omega⟩)
    hc
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode,
    show 3 + (fsPubTightTD ℓ n - 3) = fsPubTightTD ℓ n by omega] using h0

/-- Closed flat `DesOKT` for `(fsSlotCC ℓ Pt w hw n q).des (slotOtccaCodec ℓ Pt).Q` (and `dynFsSlotCC`). -/
theorem fsSlotCC_desOKT_Q_flat {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → (slotOtccaCodec ℓ Pt).Q.denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ t : (SlotG Pt ℓ).Domain,
      vR = (slotOtccaCodec ℓ Pt).qenc t ∧ bs = BitCodec.encode t ∧
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q vR ∧
      66 * bs.length + w + 4120 ≤ fsOtherTD ℓ n)
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).des (slotOtccaCodec ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      ((fsSlotCC ℓ Pt w hw n q).desLen (slotOtccaCodec ℓ Pt).Q) hb
      (fsSlotCC ℓ Pt w hw n q).tD (slotOtccaCodec ℓ Pt).Q In := by
  have hT3 : 3 ≤ fsOtherTD ℓ n := by unfold fsOtherTD; omega
  have hfc : flatDesConst (slotOtccaCodec ℓ Pt).Q ≤ 4096 := by simp [flatDesConst]
  have hfl : tyFlat (slotOtccaCodec ℓ Pt).Q = true := by simp only [tyFlat, Bool.and_self]
  have h0 := phaseDesCode_desOKT_flat (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt
    (slotOtccaCodec ℓ Pt).Q slotQ_adm hfl M p o hb (fsOtherTD ℓ n - 3) In
    (fun bs vR hvR => by
      obtain ⟨t, rfl, hbs, hvf, hT⟩ := hIn bs vR hvR
      exact ⟨hbs.trans (slotQ_layEnc t).symm, hvf, by omega⟩)
    hc
  simpa [fsSlotCC, oneStageGameCodecCode, show 3 + (fsOtherTD ℓ n - 3) = fsOtherTD ℓ n by omega]
    using h0

/-- Closed `DesOKT` for `(dynFsPubCCTight ℓ Pt w hw n q).des .bool`. -/
theorem dynFsPubCCTight_desOKT_bool {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (In : List Bool → Bool → Prop)
    (hIn : ∀ bs b, In bs b → bs = BitCodec.encode b ∧
      4 + ndesTD (sLayPt ℓ Pt .bool trivial) w bs.length ≤ fsPubTightTD ℓ n)
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).des .bool o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsPubCCTight ℓ Pt w hw n q).desLen .bool) hb
      (dynFsPubCCTight ℓ Pt w hw n q).tD .bool In := by
  have hT3 : 3 ≤ fsPubTightTD ℓ n := by unfold fsPubTightTD; omega
  have h0 := phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt .bool rfl M p o hb
    (fsPubTightTD ℓ n - 3) In
    (fun bs b hb' => ⟨(hIn bs b hb').1.trans (by
        rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]), trivial,
      by have := (hIn bs b hb').2; omega⟩) hc
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode,
    show 3 + (fsPubTightTD ℓ n - 3) = fsPubTightTD ℓ n by omega] using h0

/-- Closed `SerNatOKPT` for `(dynFsPubCCTight ℓ Pt w hw n q).ser .unit`. -/
theorem dynFsPubCCTight_serNatOKPT_unit {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).ser .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsPubCCTight ℓ Pt w hw n q).serLen .unit)
      HB Hmax (dynFsPubCCTight ℓ Pt w hw n q).tS .unit (fun _ => True) Extra
      (fun bs _ => bs = []) := by
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M) sUnit
    (ofNSerI_t (flatNSer_nserIT w .unit rfl [])) (HB := HB) (Hmax := Hmax)
    (tS := fsPubTightTS ℓ n q) (P := fun _ => True) (Extra := Extra)
    (fun v _ => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [] v
      dsimp only [flatTimeConst] at ht
      change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).time v + 5) ≤
        fsPubTightTS ℓ n q
      have hb0 : (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits v = [] := rfl
      rw [hb0] at ht
      simp only [List.length_nil] at ht
      unfold fsPubTightTS; omega)
    hc
  have hbits : ∀ u : Unit,
      (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits u = [] := fun _ => rfl
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode, sUnit,
    ofNSerI, flatNSer, hbits] using h

/-- Closed `SerNatOKPT` for `(dynFsPubCCTight ℓ Pt w hw n q).ser .bool`. -/
theorem dynFsPubCCTight_serNatOKPT_bool {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).ser .bool o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsPubCCTight ℓ Pt w hw n q).serLen .bool)
      HB Hmax (dynFsPubCCTight ℓ Pt w hw n q).tS .bool (fun _ => True) Extra
      (fun bs b => bs = BitCodec.encode b) := by
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M) sBool
    (ofNSerI_t (flatNSer_nserIT w .bool rfl [])) (HB := HB) (Hmax := Hmax)
    (tS := fsPubTightTS ℓ n q) (P := fun _ => True) (Extra := Extra)
    (fun v _ => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl [] v
      dsimp only [flatTimeConst] at ht
      change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).time v + 5) ≤
        fsPubTightTS ℓ n q
      have hb1 : ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).bits v).length =
          1 := by cases v <;> rfl
      rw [hb1] at ht
      simp only [navCode, navSteps, List.flatMap_nil, List.length_cons, List.length_nil] at ht
      unfold fsPubTightTS; omega)
    hc
  have hbits : ∀ b : Bool, (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl []).bits b =
      BitCodec.encode b := fun b => by cases b <;> rfl
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode, sBool,
    ofNSerI, hbits] using h

/-- Closed `SerNatOKPT` for `(dynFsPubCCTight ℓ Pt w hw n q).ser (fsaeadPubCodec ℓ Pt).R`. -/
theorem dynFsPubCCTight_serNatOKPT_R {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB Hmax : ℕ) {P : (fsaeadPubCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤
      fsPubTightTS ℓ n q)
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).ser (fsaeadPubCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      ((dynFsPubCCTight ℓ Pt w hw n q).serLen (fsaeadPubCodec ℓ Pt).R) HB Hmax
      (dynFsPubCCTight ℓ Pt w hw n q).tS (fsaeadPubCodec ℓ Pt).R P Extra
      (fun bs v => bs = (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (fsPubRTSer w []) (fsPubRTSer_t w []) htS hc

private theorem mul_16_lt_pow_imp_bank_and_fits {w B : ℕ} (hw64 : 64 ≤ w) (h16 : 16 * B < 2 ^ w) :
    Fits w B ∧ B ≤ bankSz w := by
  have hpow : 2 ^ w = 16 * bankSz w := by
    have hw4 : w = 4 + (w - 4) := by omega
    calc
      2 ^ w = 2 ^ (4 + (w - 4)) := congrArg (2 ^ ·) hw4
      _ = 2 ^ 4 * 2 ^ (w - 4) := Nat.pow_add 2 4 (w - 4)
      _ = 16 * bankSz w := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [Fits]; omega
  · rw [hpow] at h16; omega

private theorem fs_headroom_combined {ℓ w n qep q : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    2 ^ 57 + 2 ^ 42 * (q + 3) ^ 2 + 65536 * (q + 3) * (n + 1) < 2 ^ w := by
  have h58_le : 58 ≤ w := by omega
  have h1 : 2 ^ 58 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) h58_le
  have h2 := sessionRAMTimeMax_fits_headroom hW
  have hw_mul : 131072 * (q + 3) * (n + 1) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
    have h65 : 131072 ≤ 2048 * (w + 1) := by omega
    have := Nat.mul_le_mul_right ((q + 3) * (n + 1)) h65
    linarith
  set P := 2 ^ w
  have h258 : (2 : ℕ) ^ 58 = 2 * 2 ^ 57 := by norm_num
  have h243 : (2 : ℕ) ^ 43 = 2 * 2 ^ 42 := by norm_num
  rw [h258] at h1
  rw [h243] at h2
  clear_value P
  linarith

private theorem fsPubTight_B_le {ℓ n q C_max : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hC : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) :
    Hmax (fsHB ℓ n) (fsPubTightDelta ℓ n q C_max) (fsQ q) + fsPubTightTS ℓ n q ≤
      (4 * n + 268435456) +
        (q + 4) * (620 * n + 137506062336 * (q + 3) + 2199023255552) +
        (200 * n + 549755813888 * (q + 3)) := by
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hHB : fsHB ℓ n ≤ 4 * n + 268435456 := by
    dsimp only [fsHB, fsFB, sessQueryMaxSlot]; omega
  have hΔ : fsPubTightDelta ℓ n q C_max ≤
      620 * n + 137506062336 * (q + 3) + 2199023255552 := by
    dsimp only [fsPubTightDelta, fsPubTightTD, fsPubActualXS, fsPubXMax]; omega
  have hTS : fsPubTightTS ℓ n q ≤ 200 * n + 549755813888 * (q + 3) := by
    dsimp only [fsPubTightTS]; omega
  have hq4 : fsQ q + 2 ≤ q + 4 := by omega
  exact Nat.add_le_add (Nat.add_le_add hHB (Nat.mul_le_mul hq4 hΔ)) hTS

/-- `< bankSz w` and `Fits w` headroom for `dynFsPubCCTight` across all `(ℓ < 10^6, q, n)`. -/
theorem fsPubTight_bank_and_fits {ℓ w n qep q C_max : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hC : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) :
    let B := Hmax (fsHB ℓ n) (fsPubTightDelta ℓ n q C_max) (fsQ q) + fsPubTightTS ℓ n q
    Fits w B ∧ B ≤ bankSz w := by
  intro B
  have hHm : B ≤ (4 * n + 268435456) +
      (q + 4) * (620 * n + 137506062336 * (q + 3) + 2199023255552) +
      (200 * n + 549755813888 * (q + 3)) :=
    fsPubTight_B_le hℓ hC
  have hHead := fs_headroom_combined hWin.1 hW
  have hAssoc : 65536 * (q + 3) * (n + 1) = 65536 * ((q + 3) * (n + 1)) := Nat.mul_assoc _ _ _
  rw [hAssoc] at hHead
  have h_qn1 : n ≤ (q + 3) * (n + 1) := by nlinarith
  have h_qn2 : (q + 4) * n ≤ 2 * ((q + 3) * (n + 1)) := by nlinarith
  have h_qq : (q + 4) * (q + 3) = (q + 3) ^ 2 + (q + 3) := by ring
  have h_qlin : 128 * (q + 3) ≤ (q + 3) ^ 2 + 4096 := by
    by_cases hq : q + 3 ≤ 64 <;> nlinarith
  have hDist : (q + 4) * (620 * n + 137506062336 * (q + 3) + 2199023255552) =
      620 * ((q + 4) * n) + 137506062336 * ((q + 4) * (q + 3)) +
      2199023255552 * (q + 3) + 2199023255552 := by ring
  rw [hDist, h_qq] at hHm
  refine mul_16_lt_pow_imp_bank_and_fits hWin.1 ?_
  norm_num at hHead ⊢
  set P := 2 ^ w
  set Q := (q + 3) ^ 2
  set A := (q + 3) * (n + 1)
  clear_value P Q A
  linarith

private theorem fsSlotTight_B_le {ℓ n q C_max : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hC : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) :
    Hmax (fsHB ℓ n) (fsSlotTightDelta ℓ n q C_max) (fsQ q) + fsOtherTS ℓ q ≤
      (4 * n + 268435456) + (q + 4) * (1000 * n + 67108864 * (q + 3) + 2199023255552) +
        549755813888 * (q + 3) := by
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hHB : fsHB ℓ n ≤ 4 * n + 268435456 := by
    dsimp only [fsHB, fsFB, sessQueryMaxSlot]; omega
  have hΔ : fsSlotTightDelta ℓ n q C_max ≤ 1000 * n + 67108864 * (q + 3) + 2199023255552 := by
    dsimp only [fsSlotTightDelta, fsOtherTD, fsSlotActualXS]; omega
  have hTS : fsOtherTS ℓ q ≤ 549755813888 * (q + 3) := by
    dsimp only [fsOtherTS]; omega
  have hq4 : fsQ q + 2 ≤ q + 4 := by omega
  exact Nat.add_le_add (Nat.add_le_add hHB (Nat.mul_le_mul hq4 hΔ)) hTS

/-- `< bankSz w` and `Fits w` headroom for `dynFsSlotCC` + `fsSlotTightDelta` across all
`(ℓ < 10^6, q, n)`. -/
theorem fsSlotTight_bank_and_fits {ℓ w n qep q C_max : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hC : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) :
    let B := Hmax (fsHB ℓ n) (fsSlotTightDelta ℓ n q C_max) (fsQ q) + fsOtherTS ℓ q
    Fits w B ∧ B ≤ bankSz w := by
  intro B
  have hHm : B ≤ (4 * n + 268435456) + (q + 4) * (1000 * n + 67108864 * (q + 3) + 2199023255552) +
      549755813888 * (q + 3) :=
    fsSlotTight_B_le hℓ hC
  have hHead := fs_headroom_combined hWin.1 hW
  have hAssoc : 65536 * (q + 3) * (n + 1) = 65536 * ((q + 3) * (n + 1)) := Nat.mul_assoc _ _ _
  rw [hAssoc] at hHead
  have h_qn1 : n ≤ (q + 3) * (n + 1) := by nlinarith
  have h_qn2 : (q + 4) * n ≤ 2 * ((q + 3) * (n + 1)) := by nlinarith
  have h_qq : (q + 4) * (q + 3) = (q + 3) ^ 2 + (q + 3) := by ring
  have h_qlin : 128 * (q + 3) ≤ (q + 3) ^ 2 + 4096 := by
    by_cases hq : q + 3 ≤ 64 <;> nlinarith
  have hDist : (q + 4) * (1000 * n + 67108864 * (q + 3) + 2199023255552) =
      1000 * ((q + 4) * n) + 67108864 * ((q + 4) * (q + 3)) +
      2199023255552 * (q + 3) + 2199023255552 := by ring
  rw [hDist, h_qq] at hHm
  refine mul_16_lt_pow_imp_bank_and_fits hWin.1 ?_
  norm_num at hHead ⊢
  set P := 2 ^ w
  set Q := (q + 3) ^ 2
  set A := (q + 3) * (n + 1)
  clear_value P Q A
  linarith

end TightCodecsAndBudgets

/-! ## §2. `WCost`, `1024`-Divisor `wtStageExtra ≤ qc.XQ`, `CompXBSum → WCost`, & Canon Support Subset -/

section WCostAndCanonSubset

private def boolLeafSlack48 {S : Sig} : Ty S → ℕ
  | .unit | .nat | .base _ | .list _ | .tbl _ => 0
  | .bool => 24
  | .opt t => 16 + boolLeafSlack48 t
  | .prod t u => boolLeafSlack48 t + boolLeafSlack48 u
  | .sum t u => 16 + max (boolLeafSlack48 t) (boolLeafSlack48 u)

private theorem flatSer_bits_48_le {S : Sig} [SigCodec S]
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      48 * ((flatSer (w := w) h13 t h π).bits v).length ≤
        2 * (flatSer (w := w) h13 t h π).time v +
          ((flatSer (w := w) h13 t h π).bits v).length + boolLeafSlack48 t
  | .unit, _, _, _ => by simp [flatSer, nserUnit, boolLeafSlack48]
  | .bool, _, π, _ => by simp [flatSer, nserBool, boolLeafSlack48]; omega
  | .nat, _, π, _ => by simp [flatSer, nserNat, boolLeafSlack48]; omega
  | .base _, _, π, _ => by simp [flatSer, nserBase, boolLeafSlack48]; omega
  | .opt _, _, π, none => by simp [flatSer, nserOpt, boolLeafSlack48]; omega
  | .opt t, h, π, some a => by
      have ih := flatSer_bits_48_le (w := w) h13 t h (π ++ [false]) a
      simp only [flatSer, nserOpt, boolLeafSlack48, List.length_cons]; omega
  | .prod t u, h, π, v => by
      have ih1 := flatSer_bits_48_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1
      have ih2 := flatSer_bits_48_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2
      simp only [flatSer, nserProd, boolLeafSlack48, List.length_append]; omega
  | .sum t u, h, π, .inl a => by
      have ih := flatSer_bits_48_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a
      have hm : boolLeafSlack48 t ≤ max (boolLeafSlack48 t) (boolLeafSlack48 u) :=
        Nat.le_max_left _ _
      simp only [flatSer, nserSum, boolLeafSlack48, List.length_cons]; omega
  | .sum t u, h, π, .inr b => by
      have ih := flatSer_bits_48_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b
      have hm : boolLeafSlack48 u ≤ max (boolLeafSlack48 t) (boolLeafSlack48 u) :=
        Nat.le_max_right _ _
      simp only [flatSer, nserSum, boolLeafSlack48, List.length_cons]; omega
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

private theorem boolLeafSlack48_sessDom_le (ℓ : ℕ) (Pt : Type) (o : SessOp) :
    boolLeafSlack48 (sessDomTy ℓ Pt o) ≤ 256 := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> dsimp [sessDomTy, ReductionDsl.AtomicSymOp.dom, boolLeafSlack48] <;> omega
  · cases o <;> dsimp [sessDomTy, ReductionDsl.AtomicGroupOp.dom, boolLeafSlack48] <;> omega
  · cases o <;> dsimp [sessDomTy, ReductionDsl.AtomicSpqrKemOp.dom, boolLeafSlack48] <;> omega
  · dsimp [sessDomTy, boolLeafSlack48]; omega
  · dsimp [sessDomTy, boolLeafSlack48]; omega
  · cases o <;> dsimp [sessDomTy, boolLeafSlack48] <;> omega
  · dsimp [sessDomTy, boolLeafSlack48]; omega

private theorem flatMap_two_length_local : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
        flatMap_two_length_local bs]
      omega

private theorem natToBits_len_le_local : ∀ k n : ℕ, n < 2 ^ k → (natToBits n).length ≤ k
  | _, 0, _ => by simp [natToBits]
  | 0, _ + 1, h => by omega
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      exact Nat.succ_le_succ (natToBits_len_le_local k ((n + 1) / 2) hdiv)

private theorem encode_nat_len_le_local {n k : ℕ} (h : n < 2 ^ k) :
    (BitCodec.encode n).length ≤ 2 * k + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
  rw [List.length_append, flatMap_two_length_local]
  have := natToBits_len_le_local k n h
  simp only [List.length_cons, List.length_nil]
  omega

private theorem findIdx_go_le_local {α : Type} (p : α → Bool) :
    ∀ (l : List α) (acc : ℕ), List.findIdx.go p l acc ≤ acc + l.length
  | [], acc => by simp [List.findIdx.go]
  | _ :: l, acc => by
      simp only [List.findIdx.go, List.length_cons]
      split
      · omega
      · have := findIdx_go_le_local p l (acc + 1); omega

private theorem idxOf_le_length_local {α : Type} [BEq α] (a : α) (l : List α) :
    l.idxOf a ≤ l.length := by
  simpa [List.idxOf, List.findIdx] using findIdx_go_le_local (· == a) l 0

private theorem sessOpTagBits_length_le_of_small (o : SessOp) (hs : sessSmallOp o = true) :
    (sessOpTagBits o).length ≤ 76 := by
  rw [sessOpTagBits_eq]
  rcases o with o | o | o | _ | _ | o | _
  · have h0 : (BitCodec.encode (0 : Nat)).length ≤ 8 := encode_nat_len_le_local (k := 3) (by decide)
    have hidx : symOpList.idxOf o + 1 < 2 ^ 4 := by
      have := idxOf_le_length_local o symOpList
      have hL : symOpList.length = 10 := rfl
      omega
    have hi : (BitCodec.encode (symOpList.idxOf o + 1)).length ≤ 10 :=
      encode_nat_len_le_local (k := 4) hidx
    cases o with
    | hmacSha256Op w =>
        have hw : w.1 < 2 ^ 32 := of_decide_eq_true hs
        have hz : (BitCodec.encode (0 : Nat)).length ≤ 2 :=
          encode_nat_len_le_local (k := 0) (by decide)
        have hwB : (BitCodec.encode (w : Nat)).length ≤ 66 := encode_nat_len_le_local (k := 32) hw
        change (BitCodec.encode (0 : Nat) ++
          (BitCodec.encode (0 : Nat) ++ BitCodec.encode (w : Nat))).length ≤ 76
        rw [List.length_append, List.length_append]
        omega
    | _ =>
        change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (_ + 1)).length ≤ 76
        rw [List.length_append]
        omega
  · have h1 : (BitCodec.encode (1 : Nat)).length ≤ 8 := encode_nat_len_le_local (k := 3) (by decide)
    have hidx : grpOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length_local o grpOpList
      have hL : grpOpList.length = 8 := rfl
      omega
    have hi : (BitCodec.encode (grpOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le_local (k := 4) hidx
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (grpOpList.idxOf o)).length ≤ 76
    rw [List.length_append]; omega
  · have h2 : (BitCodec.encode (2 : Nat)).length ≤ 8 := encode_nat_len_le_local (k := 3) (by decide)
    have hidx : spqrOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length_local o spqrOpList
      have hL : spqrOpList.length = 12 := rfl
      omega
    have hi : (BitCodec.encode (spqrOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le_local (k := 4) hidx
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (spqrOpList.idxOf o)).length ≤ 76
    rw [List.length_append]; omega
  · have h3 : (BitCodec.encode (3 : Nat)).length ≤ 8 := encode_nat_len_le_local (n := 3) (k := 3) (by decide)
    change (BitCodec.encode (3 : Nat)).length ≤ 76; omega
  · have h4 : (BitCodec.encode (4 : Nat)).length ≤ 8 := encode_nat_len_le_local (n := 4) (k := 3) (by decide)
    change (BitCodec.encode (4 : Nat)).length ≤ 76; omega
  · have h5 : (BitCodec.encode (5 : Nat)).length ≤ 8 := encode_nat_len_le_local (n := 5) (k := 3) (by decide)
    have hidx : curveOpList.idxOf o < 2 ^ 4 := by
      have := idxOf_le_length_local o curveOpList
      have hL : curveOpList.length = 2 := rfl
      omega
    have hi : (BitCodec.encode (curveOpList.idxOf o)).length ≤ 10 :=
      encode_nat_len_le_local (k := 4) hidx
    change (BitCodec.encode (5 : Nat) ++ BitCodec.encode (curveOpList.idxOf o)).length ≤ 76
    rw [List.length_append]; omega
  · have h6 : (BitCodec.encode (6 : Nat)).length ≤ 8 := encode_nat_len_le_local (n := 6) (k := 3) (by decide)
    change (BitCodec.encode (6 : Nat)).length ≤ 76; omega

private theorem sessDomSer_bits_48_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : SessOp) (ho : sessOpFlat o = true) (hs : sessSmallOp o = true)
    (x : (sessDomTy ℓ Pt o).denote) :
    48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x).length ≤
      2 * (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).time x +
        ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x).length + 2048 := by
  have h1 := flatSer_bits_48_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
    (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) [] x
  have h2 := boolLeafSlack48_sessDom_le ℓ Pt o
  have h3 := sessOpTagBits_length_le_of_small o hs
  dsimp only [sessDomSer, prefixedFlatSer, nserPrefixed]
  rw [List.length_append]
  simp only [List.length_append, List.length_singleton]
  omega

private theorem wtStageExtra_1536_le_fsCov_XQ_aux {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hw64 : 64 ≤ w) (o : SessOp) (ho : sessOpFlat o = true) (hf : fsCov o = true)
    (hs : sessSmallOp o = true)
    (x : (sessDomTy ℓ Pt o).denote) (pq : (sessPrimSpec ℓ Pt).Domain)
    (hbPrim : bPrim pq ≤ sessAllPrimCap ℓ o)
    (hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x =
      BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain)) :
    let S0 := sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho
    let cap := fsPrimAnsCap ℓ n o
    1536 * wtStageExtra (G := W) w bPrim 512 (.inl pq) ≤
      2 * (5 + S0.time x + 5) + ((S0.bits x).length + cap) + 4 + (66 * cap + 2 ^ 16) + 12 := by
  intro S0 cap
  dsimp only [wtStageExtra]
  by_cases hle : primCallWords w bPrim pq ≤ 512
  · have hz : primCallWords w bPrim pq - 512 = 0 := by omega
    rw [hz]; omega
  · have hdiv := primCallWords_le_div hw64 bPrim pq
    have hser := sessDomSer_bits_48_le (ℓ := ℓ) (Pt := Pt) (w := w) o ho hs x
    have hcap := hbPrim.trans (sessAllPrimCap_le_fsPrimAnsCap (n := n) hf)
    have hlenInl : (BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain)).length =
        (BitCodec.encode pq).length + 1 := rfl
    have hbits_len : (S0.bits x).length = (BitCodec.encode pq).length + 1 := by
      dsimp only [S0]; rw [hbits, hlenInl]
    have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
      Nat.mul_div_le _ 32
    have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
    dsimp only [S0, cap] at hser hcap hbits_len ⊢
    omega

/-- **Universal `1536`-divisor bound on `wtStageExtra` against `fsCovPrimCode.XQ`**:
holds across all `fsPadSmallTag` `.inl (.inl o)` primitive tags of any `fsPadIface`. -/
theorem mul_1536_wtStageExtra_le_fsCovPrimCode {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let B := fsPadSurj ℓ Pt C encT W I hI
    ∀ (o : { o : (atomicFsOps ℓ Pt C encT).Op //
        (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true }),
      fsPadSmallTag (I := I) (.inl (.inl o)) = true →
      ∀ (x : ((atomicFsOps ℓ Pt C encT).dom o.1).denote),
        1536 * wtStageExtra (G := W) w bPrim 512 (B.toQ (.inl (.inl o)) x) ≤
          (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x := by
  intro B o hs x
  rcases o with ⟨_ | (⟨⟩ | symOp), ho⟩
  · exact nomatch ho
  · exact wtStageExtra_1536_le_fsCov_XQ_aux (W := W) hw64 .ptEnc rfl rfl rfl x ⟨.ptEnc, x⟩ (hbPrim _)
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x)
  · have hsm : sessSmallOp (.sym symOp) = true := by
      cases symOp <;> simp [sessSmallOp, fsPadSmallTag] at hs ⊢; exact hs
    exact wtStageExtra_1536_le_fsCov_XQ_aux (W := W) hw64 (.sym symOp) rfl rfl hsm x
      ⟨.sym symOp, symIn ℓ Pt symOp x⟩ (hbPrim _)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp x)

theorem mul_1536_wtStageExtra_le_fsaeadPubQC_XQ {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
      (fsaeadPubWireSurjR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag), fsPadSmallTag g = true → ∀ (x : (I_pad.dom g).denote),
      1536 * wtStageExtra (G := FsPubG Pt ℓ) w bPrim 512 (B.toQ g x) ≤
        (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ g x := by
  intro I_pad B g hs x
  rcases g with ((o | ⟨_, hs0⟩ | g₀) | _)
  · exact mul_1536_wtStageExtra_le_fsCovPrimCode hw64 hw0 (FsPubG Pt ℓ)
      (fsaeadPubWireSurjR ℓ Pt w hw0) hbPrim o hs x
  · exact nomatch hs0
  · change 1536 * 0 ≤ _; exact Nat.zero_le _
  · exact Bool.noConfusion hs

theorem mul_1536_wtStageExtra_le_slotOtccaQC_XQ {ℓ w n : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag), fsPadSmallTag g = true → ∀ (x : (I_pad.dom g).denote),
      1536 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (B.toQ g x) ≤
        (slotOtccaQC ℓ Pt C encT w hw0 n).XQ g x := by
  intro I_pad B g hs x
  rcases g with ((o | ⟨_, hs0⟩ | g₀) | _)
  · exact mul_1536_wtStageExtra_le_fsCovPrimCode hw64 hw0 (SlotG Pt ℓ)
      (slotOtccaWireSurjR ℓ Pt w hw0) hbPrim o hs x
  · exact nomatch hs0
  · change 1536 * 0 ≤ _; exact Nat.zero_le _
  · exact Bool.noConfusion hs

theorem mul_1536_wtStageExtra_le_saltPrfQC_XQ {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag), fsPadSmallTag g = true → ∀ (x : (I_pad.dom g).denote),
      1536 * wtStageExtra (G := SaltPrfG) w bPrim 512 (B.toQ g x) ≤
        (saltPrfQC ℓ Pt C encT w hw0 n).XQ g x := by
  intro I_pad B g hs x
  rcases g with ((o | ⟨_, hs0⟩ | g₀) | _)
  · exact mul_1536_wtStageExtra_le_fsCovPrimCode hw64 hw0 SaltPrfG
      (saltPrfWireSurjR ℓ Pt w hw0) hbPrim o hs x
  · exact nomatch hs0
  · change 1536 * 0 ≤ _; exact Nat.zero_le _
  · exact Bool.noConfusion hs

theorem mul_1536_wtStageExtra_le_wireOtccaQC_XQ {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
      (wireOtccaSurjR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag), fsPadSmallTag g = true → ∀ (x : (I_pad.dom g).denote),
      1536 * wtStageExtra (G := WireG ℓ) w bPrim 512 (B.toQ g x) ≤
        (wireOtccaQC ℓ Pt C encT w hw0 n).XQ g x := by
  intro I_pad B g hs x
  rcases g with ((o | ⟨_, hs0⟩ | g₀) | _)
  · exact mul_1536_wtStageExtra_le_fsCovPrimCode hw64 hw0 (WireG ℓ)
      (wireOtccaSurjR ℓ Pt w hw0) hbPrim o hs x
  · exact nomatch hs0
  · change 1536 * 0 ≤ _; exact Nat.zero_le _
  · exact Bool.noConfusion hs

theorem fsSlot_wPrimExtra_sum_le {ℓ n_red qep q : ℕ} (hℓ : ℓ < 10 ^ 6) :
    fsSlotActualXI q / 1536 + fsQ q * (fsSlotActualXS ℓ n_red q / 1536) +
        fsSlotActualXF / 1536 ≤
      64 * ratchetFsAdapterBudgetN (fsQ q) (qep + 1) + 4 * (fsQ q + 1) * (n_red + 1) := by
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have hXI : fsSlotActualXI q / 1536 ≤ 683 + 43 * fsQ q := by
    apply Nat.div_le_of_le_mul
    dsimp only [fsSlotActualXI]; norm_num; linarith
  have hXS : fsSlotActualXS ℓ n_red q / 1536 ≤ n_red + 86 * fsQ q + 922643145 := by
    apply Nat.div_le_of_le_mul
    dsimp only [fsSlotActualXS]; norm_num; linarith
  have hXF : fsSlotActualXF / 1536 = 682 := by decide
  have hqXS : fsQ q * (fsSlotActualXS ℓ n_red q / 1536) ≤
      fsQ q * (n_red + 86 * fsQ q + 922643145) :=
    Nat.mul_le_mul_left (fsQ q) hXS
  unfold ratchetFsAdapterBudgetN
  norm_num at hqXS ⊢
  nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]

end WCostAndCanonSubset

/-! ## §3. Generic 3-Phase Closers (`dynFsPubRed` & Unified `dynFsSlot1`) -/

section GenericDynamicFsPhaseClosers

private theorem desSerOK_nativeRC_init_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (hw0 : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel tB : ℕ)
    (hlB : (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)).length = compLen E EC R.init)
    (InD : List Bool → rIn.denote → Prop) (dec : List Bool → aIn.denote)
    (Out : List Bool → aIn.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst (compReq E EC R.init))
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 1 (cc.desLen rIn)
      HB cc.tD rIn InD)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB (Hmax HB Δ qFuel)
      cc.tS aIn (fun _ => True) (fun _ => True) Out)
    (hgA : ∀ bs r, Out bs r → dec bs = r)
    (bs : List Bool) (x : rIn.denote) (hin : InOK w HB bs) (hx : InD bs x) :
    DesSerOK I w M enc (nativeRC E EC R cc FB HB dst xI xS xF).init
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (compLen E EC R.init) tB (RAMSnapshot.empty numRegs) bs (.prod aIn R.σ) (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : aIn.denote × R.σ.denote) =>
        dec p.1 = z.1 ∧ InvN w enc HB Δ qFuel R.σ qFuel p.2 z.2) := by
  have hPinit : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init =
      phaseProg (initPCN cc FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn)
        (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)) := by
    dsimp only [compilePhase, nativeRC, initPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] dst) ?_)
    simp [cc.des_length, Computational.Proofs.WordRAM.Compile.Phase.stStoreCode]; omega
  rw [hPinit] at hDes hser ⊢
  dsimp only [nativeRC]
  exact desSerOK_initN w hw0 M enc cc FB HB dst _ Δ qFuel xI _ tB (σ := R.σ) _ hlB InD dec Out
    hWH hL hΔ hDes hser hgA bs x hin hx

private theorem desSerOKG_nativeRC_handle_local {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel tB : ℕ)
    (hlB : (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)).length =
      compLen E EC R.handle)
    (InD : List Bool → Cd.Q.denote → Prop) {β : Type} (rd : Cd.R.denote → β) (dec : List Bool → β)
    (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst (compReq E EC R.handle))
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD)
    (n : ℕ) (hn : n < qFuel) (snap : RAMSnapshot numRegs) (s : R.σ.denote)
    (hinv : InvN w enc HB Δ qFuel R.σ (n + 1) snap s)
    (bs : List Bool) (q : Cd.Q.denote) (hin : InOK w HB bs) (hq : InD bs q)
    (hPout : ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons q .nil))), P_out v.1)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) HB (Hmax HB Δ qFuel)
      cc.tS Cd.R P_out
      (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q q (c.data.mem (FB + 1))) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval R.handle (.cons s (.cons q .nil))) →
      Out bs' v.1 → dec bs' = rd v.1) :
    DesSerOKG I w M enc A (nativeRC E EC R cc FB HB dst xI xS xF).step
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (compLen E EC R.handle) tB snap bs R.handle (.cons s (.cons q .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
        dec p.1 = rd v.1 ∧ InvN w enc HB Δ qFuel R.σ n p.2 v.2) := by
  have hPstep : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle =
      phaseProg (handlePCN cc FB dst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R)
        (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)) := by
    dsimp only [compilePhase, nativeRC, handlePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.handle [0, 1] dst) ?_)
    simp [cc.des_length, Computational.Proofs.WordRAM.Compile.Phase.stStoreCode]
  rw [hPstep] at hDes hser ⊢
  dsimp only [nativeRC]
  exact desSerOKG_handleN w M enc A cc FB HB dst _ Δ qFuel xS _ tB R.handle _ hlB InD rd dec P_out
    Out hWH hL hΔ hDes n hn snap s hinv bs q hin hq hPout hser hOut

private theorem desSerOKG_nativeRC_finish_local {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF Δ qFuel tB : ℕ)
    (hlB : (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)).length =
      compLen E EC R.finish)
    (InD : List Bool → aOut.denote → Prop) (dec : List Bool → out.denote)
    (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst (compReq E EC R.finish))
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.desLen aOut) HB cc.tD aOut InD)
    (n : ℕ) (hn : n ≤ qFuel) (snap : RAMSnapshot numRegs) (s : R.σ.denote)
    (hinv : InvN w enc HB Δ qFuel R.σ n snap s)
    (bs : List Bool) (b : aOut.denote) (hin : InOK w HB bs) (hb : InD bs b)
    (hPout : ∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), P_out v)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
      (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB (Hmax HB Δ qFuel)
      cc.tS out P_out (fun _ => True) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))) →
      Out bs' v → dec bs' = v) :
    DesSerOKG I w M enc A (nativeRC E EC R cc FB HB dst xI xS xF).fin
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
      (compLen E EC R.finish) tB snap bs R.finish (.cons s (.cons b .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => dec p.1 = o) := by
  have hPfin : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish =
      phaseProg (finishPCN cc FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut out)
        (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)) := by
    dsimp only [compilePhase, nativeRC, finishPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.finish [0, 1] dst) ?_)
    simp [cc.des_length, Computational.Proofs.WordRAM.Compile.Phase.stStoreCode]
  rw [hPfin] at hDes hser ⊢
  dsimp only [nativeRC]
  exact desSerOKG_finishN w M enc A cc FB HB dst _ Δ qFuel xF _ tB R.finish _ hlB InD dec P_out Out
    hWH hL hΔ hDes n hn snap s hinv bs b hin hb hPout hser hOut

/-- Helper converting the 3 `WCost` goals of `StagePhaseQBound` on `ramRunPhase` from a single
clamped/unclamped `GenClampOKC` + `DesSerOKG` phase witness. -/
theorem stagePhaseQBound_of_desSerOKG_clamped {S : Sig} {O : Ops S} {ι ιP ιG : Type}
    {T : OracleSpec ι} {I : Iface S T} {Prim : OracleSpec ιP} {G_out : OracleSpec ιG}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (e : WireIso (wireSpec I) (Prim + G_out))
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    {g : Gen} {lB req B : ℕ} {X : Env Γ → ℕ}
    (hClampGen : GenClampOKC A₀ clampTag w enc A B g lB req X cm)
    (hroom : req ≤ pc.room) (tB fuel : ℕ) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (bPrim : Prim.Domain → ℕ) (ansG_out : G_out.Domain → ℕ)
    (qs : PhaseQSpec)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : B * cm.cost + X ρ ≤ tB) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW w enc A cm ρ)
    (hDS : DesSerOKG I w RAMMacros.none enc A pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel)
    (hPA₀ : ∀ g' x a, Q_dom g' x →
      ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g', x⟩ a → A₀ g' x a)
    (hA_clamp : ∀ g' x a, Q_dom g' x → A₀ g' x a → A g' x (clampTag g' x a))
    (hQfit : compQFit A Q_dom cm ρ)
    (hWPrim : WCost (fun q y => A q.1 q.2 y) (fun q => wtStagePrim (G := G_out) (e.toQ q))
      (wireEval cm ρ) qs.qPrim)
    (hWExtra : WCost (fun q y => A q.1 q.2 y)
      (fun q => wtStageExtra (G := G_out) w bPrim qs.bPrimWords (e.toQ q))
      (wireEval cm ρ) qs.wPrimExtra)
    (hWGame : WCost (fun q y => A q.1 q.2 y) (fun q => wtStageGame (Prim := Prim) (e.toQ q))
      (wireEval cm ρ) qs.qGame) :
    StagePhaseQBound Prim G_out w bPrim ansG_out
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel qs snap bs := by
  unfold StagePhaseQBound
  rw [splitQWithin_restrictAnsAt_iff_wCost3]
  refine ⟨?_, ?_, ?_⟩
  · exact wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) _ w _ fuel snap bs
      (fun q => wtStagePrim (G := G_out) (e.toQ q)) (fun _ _ => le_rfl) qs.qPrim
      (desSerOKG_clamped_wCost_ramRunPhase_q w enc A A₀ clampTag Q_dom pc cm hClampGen hroom
        tB fuel hFuel snap bs ρ hFB m Rel hfits hDS
        (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ))
        hPA₀ hA_clamp hQfit _ qs.qPrim hWPrim)
  · exact wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) _ w _ fuel snap bs
      (fun q => wtStageExtra (G := G_out) w bPrim qs.bPrimWords (e.toQ q))
      (fun _ _ => le_rfl) qs.wPrimExtra
      (desSerOKG_clamped_wCost_ramRunPhase_q w enc A A₀ clampTag Q_dom pc cm hClampGen hroom
        tB fuel hFuel snap bs ρ hFB m Rel hfits hDS
        (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ))
        hPA₀ hA_clamp hQfit _ qs.wPrimExtra hWExtra)
  · exact wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) _ w _ fuel snap bs
      (fun q => wtStageGame (Prim := Prim) (e.toQ q)) (fun _ _ => le_rfl) qs.qGame
      (desSerOKG_clamped_wCost_ramRunPhase_q w enc A A₀ clampTag Q_dom pc cm hClampGen hroom
        tB fuel hFuel snap bs ρ hFB m Rel hfits hDS
        (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ))
        hPA₀ hA_clamp hQfit _ qs.qGame hWGame)

theorem phaseProg_compilePhase_init_eq {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀}
    (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF : ℕ) :
    let pc := (nativeRC E EC R cc FB HB dst xI xS xF).init
    compilePhase w E EC pc R.init =
      phaseProg pc (compileComp w E EC R.init pc.offs pc.dst pc.pre.length) := rfl

theorem phaseProg_compilePhase_step_eq {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀}
    (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF : ℕ) :
    let pc := (nativeRC E EC R cc FB HB dst xI xS xF).step
    compilePhase w E EC pc R.handle =
      phaseProg pc (compileComp w E EC R.handle pc.offs pc.dst pc.pre.length) := rfl

theorem phaseProg_compilePhase_fin_eq {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀}
    (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
    (FB HB dst xI xS xF : ℕ) :
    let pc := (nativeRC E EC R cc FB HB dst xI xS xF).fin
    compilePhase w E EC pc R.finish =
      phaseProg pc (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) := rfl

/-- `compileComp → GenClampOKC` parameterized directly by expression-generator `hExpr` and
unclamped `hBase` (applicable to `ExtCode.sumInl` without `ExtOKOn`). -/
theorem compileComp_clampOKOn_of_expr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Uo : O.Op → Prop} {Uq U_eq : I.Tag → Prop}
    {A A₀ : AnsPred I}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hEqAns : ∀ g x y, U_eq g → (A₀ g x y ↔ A g x y))
    (hId : ∀ g x a, U_eq g → clampTag g x a = a)
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'),
      ExprOps Uo e → GenOK w RAMMacros.none enc B (compileExpr w E e) (exprLen E e) (exprReq E e)
        (exprExtra E e) e)
    (hBase : ∀ {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ},
      CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm' X' →
      CompOps Uo cm' → QueriesIn Uq cm' →
      GenOKC w RAMMacros.none enc A B
        (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm')
        (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm')
        (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm') X' cm')
    (hqcClamp : QueryCodeClampOKOn (O := O) A₀ clampTag w enc A B Uq qc)
    (hB : 35 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) (hL : NoChalInLoops U_eq cm) :
    GenClampOKC A₀ clampTag w enc A B
      (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
      (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
      (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) X cm := by
  revert hO hU hL
  induction hX with
  | ret e X hXe =>
      intro hO hU _
      have hGen := hBase (CompXB.ret e X hXe) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) trivial⟩⟩
  | sample s e X hXs =>
      intro hO hU _
      have hGen := hBase (CompXB.sample s e X hXs) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) trivial⟩⟩
  | query g e X hXq =>
      intro hO hU _
      exact (genClamp_queryAt g e (hqcClamp g hU) (hExpr e hO)).mono_X hXq
  | bind c k Xc Xk X _ _ hXY ihc ihk =>
      intro hO hU hL
      refine (genClamp_bind c k (fun ρ => X ρ - Xc ρ)
        (ihc hO.1 hU.1 hL.1) (ihk hO.2 hU.2 hL.2) ?_ (by omega)).mono_X (fun ρ => by
          have := (hXY ρ).1; omega)
      intro ρ x hx
      have h := (hXY ρ).2 x hx
      omega
  | ite b c d Xc Xd X _ _ hXite ihc ihd =>
      intro hO hU hL
      exact (genClamp_ite b c d (hExpr b hO.1)
        (ihc hO.2.1 hU.1 hL.1) (ihd hO.2.2 hU.2 hL.2) (by omega)).mono_X hXite
  | caseOpt e n s Xn Xs X _ _ hXopt ihn ihs =>
      intro hO hU hL
      exact (genClamp_caseOpt e n s (hExpr e hO.1)
        (ihn hO.2.1 hU.1 hL.1) (ihs hO.2.2 hU.2 hL.2) (by omega)).mono_X hXopt
  | caseSum e l r Xl Xr X _ _ hXsum ihl ihr =>
      intro hO hU hL
      exact (genClamp_caseSum e l r (hExpr e hO.1)
        (ihl hO.2.1 hU.1 hL.1) (ihr hO.2.2 hU.2 hL.2) (by omega)).mono_X hXsum
  | iter n e body Xb Y X hb hY hXit _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.iter n e body Xb Y X hb hY hXit) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | findM K l pred Xp X hp hXfm _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.findM K l pred Xp X hp hXfm) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | anyM K l pred Xp X hp hXam _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.anyM K l pred Xp X hp hXam) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | mapM K l fn Xf X hf hXmm _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.mapM K l fn Xf X hf hXmm) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | consumeFirstM K l pred mk Xp X hp hXcf _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.consumeFirstM K l pred mk Xp X hp hXcf) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩
  | foldM K l z fn Xf Y X hf hY hXfd _ =>
      intro hO hU hL
      have hGen := hBase (CompXB.foldM K l z fn Xf Y X hf hY hXfd) hO hU
      exact ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk =>
        compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hL⟩⟩

/-- Shared `dynInTy .unit` (`((idA, idB), ())`) input encoding, `ValFitsW`, `InOK`, and deserializer
time bounds for all 5 dynamic 1-stage `Fs` transducers. -/
theorem dynInUnit_in_ok {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hWin : RAMWordWindow w)
    (xIn : (IdentityKey × IdentityKey) × Unit) :
    let hnt : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).NoTbl := ⟨⟨trivial, trivial⟩, trivial⟩
    BitCodec.encode xIn =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy .unit) hnt) xIn ∧
    ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn ∧
    InOK w (fsHB ℓ n) (BitCodec.encode xIn) ∧
    4 + ndesTD (sLayPt ℓ Pt (dynInTy .unit) hnt) w (BitCodec.encode xIn).length ≤
      fsPubTightTD ℓ n ∧
    4 + ndesTD (sLayPt ℓ Pt (dynInTy .unit) hnt) w (BitCodec.encode xIn).length ≤
      fsOtherTD ℓ n := by
  intro hnt
  have hw0 := pos_of_ramWordWindow hWin
  have hw64 := hWin.1
  have hw192 := hWin.2
  have hlen : (BitCodec.encode xIn).length = 512 := by
    rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]
    rfl
  have hlay : BitCodec.encode xIn =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy .unit) hnt) xIn := by
    rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  have hfit512 : Fits w 512 :=
    lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)
  have hvf : ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn :=
    valFitsW_of_layNoNatTag (sLayPt ℓ Pt (dynInTy .unit) hnt) rfl xIn
      (by rwa [← hlay, hlen])
  have hin : InOK w (fsHB ℓ n) (BitCodec.encode xIn) :=
    inOK_of_len_le (n := 512) hw0 (le_of_eq hlen) hfit512 (by unfold fsHB fsFB; omega)
  refine ⟨hlay, hvf, hin, ?_, ?_⟩
  · rw [hlen]
    unfold fsPubTightTD
    dsimp only [dynInTy, Computational.Proofs.WordRAM.Session.DynIdBase.IdsT, ReductionDsl.IdKey,
      sLayPt, Computational.Proofs.WordRAM.Native.SessLayPt.aFramePt, Option.getD,
      Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, ndesTD, layK]
    omega
  · rw [hlen]
    unfold fsOtherTD
    dsimp only [dynInTy, Computational.Proofs.WordRAM.Session.DynIdBase.IdsT, ReductionDsl.IdKey,
      sLayPt, Computational.Proofs.WordRAM.Native.SessLayPt.aFramePt, Option.getD,
      Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, ndesTD, layK]
    omega

/-- Unconditional `fsSaltPadA` on `.inl (.inr (.inr g₀))` (`DerivedMessageKeys` always encodes in
`640 ≤ 2048` bits). -/
theorem fsSaltPadA_game_uncond {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (g₀ : (saltPrfTargetIface ℓ Pt).Tag)
    (x : ((saltPrfTargetIface ℓ Pt).dom g₀).denote)
    (y : ((saltPrfTargetIface ℓ Pt).cod g₀).denote) :
    fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y := by
  cases g₀
  rcases y with ⟨⟨ck, iv⟩, macKey⟩
  change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt derivedMsgKeysT _) ((ck, iv), macKey)).length ≤ 2048
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  change (BitCodec.encode ((ck, iv), macKey)).length ≤ 2048
  rw [encode_pair_length, encode_pair_length,
    encode_bitVec_length, encode_bitVec_length, encode_bitVec_length]
  decide

/-- Closed `ShortAnsAt → fsSaltPadA` bridge for `lSaltRed`. -/
theorem shortAnsAt_to_fsSaltPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : SaltPrfG.Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj
      (fsPadSurj ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI)
    ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote) (y : (I_pad.cod g).denote),
      g.isLeft = true →
      ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g, x⟩ y →
      fsSaltPadA ℓ Pt C encT w hw0 n g x y := by
  intro hI _ _ I_pad e g x y hL hSA
  rcases g with ((o | ⟨_, hs⟩ | g₀) | _)
  · exact shortAnsAt_fsPad_prim
      Computational.Proofs.WordRAM.Session.FsSimBase.saltPrfG_sigma_split hI hbPrim o x y hSA
  · exact nomatch hs
  · exact fsSaltPadA_game_uncond C encT hw0 g₀ x y
  · exact Bool.noConfusion hL

private theorem bool_inOK_fsHB {ℓ w n : ℕ} (hw64 : 64 ≤ w) (hw0 : 0 < w) (b : Bool) :
    InOK w (fsHB ℓ n) (BitCodec.encode b) :=
  inOK_of_len_le (n := 1) hw0 (by rw [encode_bool_length])
    (lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64))
    (by unfold fsHB fsFB; omega)

private theorem bool_ndesTD_le_fsPubTightTD {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw192 : w ≤ 192) (bs : List Bool) (b : Bool) (hbs : bs = BitCodec.encode b) :
    4 + ndesTD (sLayPt ℓ Pt .bool trivial) w bs.length ≤ fsPubTightTD ℓ n := by
  have hl : bs.length = 1 := by rw [hbs, encode_bool_length]
  rw [hl]; dsimp only [fsPubTightTD, sLayPt, ndesTD, layK]; omega

private theorem bool_ndesTD_le_fsOtherTD {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw192 : w ≤ 192) (bs : List Bool) (b : Bool) (hbs : bs = BitCodec.encode b) :
    4 + ndesTD (sLayPt ℓ Pt .bool trivial) w bs.length ≤ fsOtherTD ℓ n := by
  have hl : bs.length = 1 := by rw [hbs, encode_bool_length]
  rw [hl]; dsimp only [fsOtherTD, sLayPt, ndesTD, layK]; omega

private theorem fsPubActual_le_XS (ℓ n q : ℕ) :
    fsPubActualXI ≤ fsPubActualXS ℓ n q ∧ fsPubActualXF ≤ fsPubActualXS ℓ n q := by
  dsimp only [fsPubActualXI, fsPubActualXF, fsPubActualXS, fsPubXMax]
  refine ⟨by omega, by omega⟩

private theorem fsSlotActual_le_XS (ℓ n q : ℕ) :
    fsSlotActualXI q ≤ fsSlotActualXS ℓ n q ∧ fsSlotActualXF ≤ fsSlotActualXS ℓ n q := by
  dsimp only [fsSlotActualXI, fsSlotActualXF, fsSlotActualXS]
  refine ⟨by omega, by omega⟩

private theorem phaseTriple_of_prog_eq {ιP ιG : Type} (Prim : OracleSpec ιP) (G_out : OracleSpec ιG)
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {w t qTot bSz : ℕ} {ansW : (Prim + G_out).Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot numRegs → Prop}
    {qBuf : ℕ → List Bool → Prop} {bPrim : Prim.Domain → ℕ} {ansG : G_out.Domain → ℕ}
    {Q : PhaseQSpec} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {p₁ p₂ : RAMProgram numRegs} (hp : p₁ = p₂)
    (h : RAMPhaseHaltsStepAt (Prim + G_out) w p₁ t qTot bSz ansW memOK post snap bs ∧
         RAMPhaseCanonQueriesWhere (Prim + G_out) w qBuf p₁ t ansW snap bs ∧
         StagePhaseQBound Prim G_out w bPrim ansG p₁ t Q snap bs) :
    RAMPhaseHaltsStepAt (Prim + G_out) w p₂ t qTot bSz ansW memOK post snap bs ∧
    RAMPhaseCanonQueriesWhere (Prim + G_out) w qBuf p₂ t ansW snap bs ∧
    StagePhaseQBound Prim G_out w bPrim ansG p₂ t Q snap bs :=
  hp ▸ h

/-- One-shot `GenClampOKC ∧ GenCanonC` builder for any `Comp` on `dynFsPubRed`'s
`(fsAdvSampCode, fsaeadPubQC)` code table, keeping `dynFsPubRed_phases_closed` opaque over `(sc, qc)`. -/
theorem dynFsPubRed_clamp_and_canon {ℓ w n q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj
      (fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI)
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let A₀ := fsPubPadRawA ℓ Pt C encT w hw0 n q
    let cl := fsPubPadClamp ℓ Pt C encT w hw0
    let sc := fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0
    let qc := fsaeadPubQC ℓ Pt C encT w hw0 n q
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    ∀ (E : ExtCode (atomicFsOps ℓ Pt C encT))
      (_hExprPub : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
        (ex : Expr (atomicFsOps ℓ Pt C encT) Γ' t'), ExprOps fsOpB ex →
        GenOK w RAMMacros.none (aEnc ℓ Pt) 35
          (compileExpr w E ex) (exprLen E ex) (exprReq E ex) (exprExtra E ex) ex)
      (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : (FsPubG Pt ℓ).Domain → ℕ)
      (n_out : ℕ) (qPredOut : (FsPubG Pt ℓ).Domain → Prop)
      {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {cm : Comp (atomicFsOps ℓ Pt C encT) I_pub Γ t} {X : Env Γ → ℕ}
      (_hX : CompXB A E EC cm X) (_hOps : CompOps fsOpB cm)
      (_hQLeft : QueriesIn (fun g : I_pub.Tag => g.isLeft = true) cm)
      (_hNoChalL : NoChalInLoops (fun g : I_pub.Tag =>
        match g with | .inl (.inl _) => True | _ => False) cm),
      let P := ShortAnsAt (wireSpec I_pub) (ansBudgetSum bPrim ansG_out ∘ e.toQ)
      let Q_dom : ∀ g : I_pub.Tag, (I_pub.dom g).denote → Prop := fun g x =>
        g.isLeft = true ∧
          match g, x with
          | .inl (.inr (.inr g₀)), x₀ =>
              qPredOut (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
          | _, _ => True
      let qBuf := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut
      GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35
        (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm ∧
      GenCanonC P Q_dom qBuf w (aEnc ℓ Pt) A 35
        (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  intro hw0 hI _ _ I_pub e A A₀ cl sc qc EC E hExprPub bPrim ansG_out n_out qPredOut
    Γ t cm X hX hOps hQLeft hNoChalL P Q_dom qBuf
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35 sc := by
    rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (FsPubG Pt ℓ) hWin.1 _ rfl
  obtain ⟨hqcClamp, hqcCanonFn⟩ := fsaeadPubQC_clamp_and_canonOn (n := n) (q := q) C encT
    hw0 hWin.1 hWin.2 hLaw hPtEq hcapP hcapPub
  have hqcCanon := hqcCanonFn P Q_dom qBuf
    (fun g x hL hQ =>
      stageQBufOKWhere_of_fsPad (C := C) (encT := encT) (n_out := n_out)
        (FsPubG Pt ℓ) hI qPredOut g x hL
        (by
          rcases g with ((_ | ⟨_, hs⟩ | _) | _)
          · exact trivial
          · exact nomatch hs
          · exact hQ.2
          · exact trivial))
  have hBaseComp := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      {cm' : Comp (atomicFsOps ℓ Pt C encT) I_pub Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E EC cm' X') (ho : CompOps fsOpB cm')
      (hu : QueriesIn (fun g : I_pub.Tag => g.isLeft = true) cm') =>
    (asmCompileComp_canonSum_on (P := P) (Q := Q_dom) (qBufOK := qBuf)
      E sc qc hExprPub hscOK hqcCanon le_rfl (compXBSum_of_compXB hx) ho hu).toGenOKCF
  let U_prim : I_pub.Tag → Prop := fun g => match g with | .inl (.inl _) => True | _ => False
  have hEqAns : ∀ (g : I_pub.Tag) x y, U_prim g → (A₀ g x y ↔ A g x y) := by
    rintro ((_ | ⟨_, hs⟩ | _) | _) _ _ h
    · exact Iff.rfl
    · exact nomatch hs
    · exact False.elim h
    · exact False.elim h
  have hIdCl : ∀ (g : I_pub.Tag) x y, U_prim g → cl g x y = y := by
    rintro ((_ | ⟨_, hs⟩ | _) | _) _ _ h
    · rfl
    · exact nomatch hs
    · exact False.elim h
    · exact False.elim h
  exact ⟨compileComp_clampOKOn_of_expr hEqAns hIdCl E sc qc hExprPub hBaseComp hqcClamp le_rfl
      hX hOps hQLeft hNoChalL,
    asmCompileComp_canonSum_on (P := P) (Q := Q_dom) (qBufOK := qBuf)
      E sc qc hExprPub hscOK hqcCanon le_rfl (compXBSum_of_compXB hX) hOps hQLeft⟩

/-- **Complete 3-phase (`init`, `handle`, `finish`) closer for dynamic `dynFsPubRed` (`D.fs.pubRed`)**:
delivers `RAMPhaseHaltsStepAt`, `RAMPhaseCanonQueriesWhere`, and `StagePhaseQBound` simultaneously
at tight fuels `(tInit, tStep, tFin) ≤ pubRed.{tInit, tStep, tFin}` using `dynFsPubCCTight` +
clamped `sLayPtDesCodeCap`. -/
theorem dynFsPubRed_phases_closed {ℓ w n q C_max B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (hB : Hmax (fsHB ℓ n) (fsPubTightDelta ℓ n q C_max) (fsQ q) + fsPubTightTS ℓ n q ≤ B)
    (hWH : Fits w (Hmax (fsHB ℓ n) (fsPubTightDelta ℓ n q C_max) (fsQ q) + fsPubTightTS ℓ n q))
    (hBank : B ≤ bankSz w)
    (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let B_surj := fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj B_surj
    let A := fsPubPadA ℓ Pt C encT w hw0 n q
    let A₀ := fsPubPadRawA ℓ Pt C encT w hw0 n q
    let cl := fsPubPadClamp ℓ Pt C encT w hw0
    let cc := dynFsPubCCTight ℓ Pt w hw0 n q
    let _Δ := fsPubTightDelta ℓ n q C_max
    let qFuel := fsQ q
    ∀ (E : ExtCode (atomicFsOps ℓ Pt C encT))
      (sc : SampCode I_pub) (qc : QueryCode I_pub)
      (R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt)
        (dynInTy .unit) .unit .bool .bool)
      (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : (FsPubG Pt ℓ).Domain → ℕ)
      (n_out : ℕ) (qPredOut : (FsPubG Pt ℓ).Domain → Prop)
      (PostStep : (FsG Pt ℓ).Domain → List Bool → Prop),
      let EC := asmExtCodeC sc qc concreteCompMapCfmCode
      let P := ShortAnsAt (wireSpec I_pub) (ansBudgetSum bPrim ansG_out ∘ e.toQ)
      let Q_dom : ∀ g : I_pub.Tag, (I_pub.dom g).denote → Prop := fun g x =>
        g.isLeft = true ∧
          match g, x with
          | .inl (.inr (.inr g₀)), x₀ =>
              qPredOut (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
          | _, _ => True
      let qBuf := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut
      ∀ (_hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) (ansBudgetSum bPrim ansG_out))
      (_hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
      (_hansOut : ∀ g₀ x₀, ansG_out (hI.toQ g₀ x₀) ≤ fsPubAnsCap ℓ q g₀)
      (_hXQ1536 : ∀ g : I_pub.Tag, fsPadSmallTag g = true → ∀ x,
        1536 * wtStageExtra (G := FsPubG Pt ℓ) w bPrim 512 (B_surj.toQ g x) ≤ qc.XQ g x)
      (_hQSmall : QueriesIn (fun g : I_pub.Tag => fsPadSmallTag g = true) R.init ∧
        QueriesIn (fun g : I_pub.Tag => fsPadSmallTag g = true) R.handle ∧
        QueriesIn (fun g : I_pub.Tag => fsPadSmallTag g = true) R.finish)
      (_hQLeft : QueriesIn (fun g : I_pub.Tag => g.isLeft = true) R.init ∧
        QueriesIn (fun g : I_pub.Tag => g.isLeft = true) R.handle ∧
        QueriesIn (fun g : I_pub.Tag => g.isLeft = true) R.finish)
      (_hcI : R.init.cost ≤ C_max) (_hcS : R.handle.cost ≤ C_max) (_hcF : R.finish.cost ≤ C_max)
      (_hLI : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.init))
      (_hLS : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.handle))
      (_hLF : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.finish))
      {Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R.σ.denote → Prop}
      {Q_ok : (FsG Pt ℓ).Domain → Prop}
      (_hQok : ∀ t, Q_ok t →
        InOK w (fsHB ℓ n) (BitCodec.encode t) ∧
        ValFitsW w (aEnc ℓ Pt) (fsPubQL ℓ Pt) (fsPubQLOfQ t) ∧
        66 * (BitCodec.encode t).length + w + 4220 ≤ fsPubTightTD ℓ n)
      (XI : Env [dynInTy .unit] → ℕ) (_hXI : CompXB A E EC R.init XI)
      (_hXI_le : ∀ xIn, XI (.cons xIn .nil) ≤ fsPubActualXI)
      (XS : Env [R.σ, (fsaeadPubCodec ℓ Pt).Q] → ℕ) (_hXS : CompXB A E EC R.handle XS)
      (_hXS_le : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s →
        XS (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤ fsPubActualXS ℓ n q)
      (XF : Env [R.σ, .bool] → ℕ) (_hXF : CompXB A E EC R.finish XF)
      (_hXF_le : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s →
        XF (.cons s (.cons b .nil)) ≤ fsPubActualXF)
      (_hGenHT_I : GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35
        (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hGenHT_S : GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35
        (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hGenHT_F : GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35
        (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hClampI : GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35
        (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hClampS : GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35
        (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hClampF : GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35
        (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hCanI : GenCanonC P Q_dom qBuf w (aEnc ℓ Pt) A 35
        (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hCanS : GenCanonC P Q_dom qBuf w (aEnc ℓ Pt) A 35
        (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hCanF : GenCanonC P Q_dom qBuf w (aEnc ℓ Pt) A 35
        (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hRtime : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s →
        ∀ v ∈ gsupp I_pub A (wireEval R.handle
            (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
          2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n q ∧
          PostStep t ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1) ∧
          Reach xIn k v.2)
      (_hInitReach : ∀ xIn v, v ∈ gsupp I_pub A (wireEval R.init (.cons xIn .nil)) →
        Reach xIn qFuel v.2)
      (_hFitsI : ∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
        compFitsW w (aEnc ℓ Pt) A R.init (.cons xIn .nil))
      (_hFitsS : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handle
          (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)))
      (_hFitsF : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s →
        compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b .nil)))
      (_hQOutI : ∀ xIn, compQFit A Q_dom R.init (.cons xIn .nil))
      (_hQOutS : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s →
        compQFit A Q_dom R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)))
      (_hQOutF : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s →
        compQFit A Q_dom R.finish (.cons s (.cons b .nil)))
      (Q_init Q_step Q_fin : PhaseQSpec)
      (_hQI : Q_init.bPrimWords = 512 ∧
        (fsPubActualXI / 1536 ≤ Q_init.wPrimExtra ∨
          QueriesIn (fun g : I_pub.Tag => match g with | .inl (.inl _) => False | _ => True) R.init) ∧
        R.init.queries (fun g : I_pub.Tag => match g with
          | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qPrim ∧
        R.init.queries (fun g : I_pub.Tag => match g with
          | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qGame)
      (_hQS : Q_step.bPrimWords = 512 ∧
        (fsPubActualXS ℓ n q / 1536 ≤ Q_step.wPrimExtra ∨
          QueriesIn (fun g : I_pub.Tag => match g with | .inl (.inl _) => False | _ => True) R.handle) ∧
        R.handle.queries (fun g : I_pub.Tag => match g with
          | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qPrim ∧
        R.handle.queries (fun g : I_pub.Tag => match g with
          | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qGame)
      (_hQF : Q_fin.bPrimWords = 512 ∧
        (fsPubActualXF / 1536 ≤ Q_fin.wPrimExtra ∨
          QueriesIn (fun g : I_pub.Tag => match g with | .inl (.inl _) => False | _ => True) R.finish) ∧
        R.finish.queries (fun g : I_pub.Tag => match g with
          | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qPrim ∧
        R.finish.queries (fun g : I_pub.Tag => match g with
          | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qGame),
      let rcTight := nativeRC E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF
      let tInitTight := rcTight.init.tPre + (35 * R.init.cost + rcTight.init.xMax) + rcTight.init.tSuf + 1
      let tStepTight := rcTight.step.tPre + (35 * R.handle.cost + rcTight.step.xMax) + rcTight.step.tSuf + 1
      let tFinTight := rcTight.fin.tPre + (35 * R.finish.cost + rcTight.fin.xMax) + rcTight.fin.tSuf + 1
      let T_orig := compileRedB 35 w E EC R
        (nativeRC E EC R (dynFsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst
          (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q))
      (T_orig.r = numRegs ∧ T_orig.tStepK = [] ∧
       tInitTight ≤ T_orig.tInit ∧ tStepTight ≤ T_orig.tStep ∧ tFinTight ≤ T_orig.tFin) ∧
      ∃ Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop,
        ∀ xIn : (IdentityKey × IdentityKey) × Unit,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w
             T_orig.initP tInitTight Q_init.qTotal (bankSz w)
             (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
             (fun _ snap₀ => Inv xIn qFuel snap₀)
             (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w
             (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut)
             T_orig.initP tInitTight (ansBudgetSum bPrim ansG_out)
             (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) w bPrim ansG_out
             T_orig.initP tInitTight Q_init
             (RAMSnapshot.empty numRegs) (BitCodec.encode xIn)) ∧
          (∀ k snap, Inv xIn (k + 1) snap →
            ∀ t : (FsG Pt ℓ).Domain, Q_ok t →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w
                T_orig.handleP tStepTight Q_step.qTotal (bankSz w)
                (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap')
                snap (BitCodec.encode t) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w
                (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut)
                T_orig.handleP tStepTight (ansBudgetSum bPrim ansG_out)
                snap (BitCodec.encode t) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) w bPrim ansG_out
                T_orig.handleP tStepTight Q_step snap (BitCodec.encode t)) ∧
          (∀ k snap, Inv xIn k snap →
            ∀ b : Bool,
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w
                T_orig.finishP tFinTight Q_fin.qTotal (bankSz w)
                (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
                (fun _ _ => True) snap (BitCodec.encode b) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w
                (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut)
                T_orig.finishP tFinTight (ansBudgetSum bPrim ansG_out)
                snap (BitCodec.encode b) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) w bPrim ansG_out
                T_orig.finishP tFinTight Q_fin snap (BitCodec.encode b)) := by
  intro hw0 hI _ _ I_pub B_surj e A A₀ cl cc Δ qFuel
    E sc qc R bPrim ansG_out n_out qPredOut PostStep EC P Q_dom qBuf
    hNE hbPrim hansOut hXQ1536 hQSmall hQLeft
    hcI hcS hcF hLI hLS hLF
    Reach Q_ok hQok XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
    hGenHT_I hGenHT_S hGenHT_F hClampI hClampS hClampF hCanI hCanS hCanF
    hRtime hInitReach hFitsI hFitsS hFitsF hQOutI hQOutS hQOutF
    Q_init Q_step Q_fin hQI hQS hQF
    rcTight tInitTight tStepTight tFinTight T_orig
  let pInit := compilePhase w E EC rcTight.init R.init
  let pStep := compilePhase w E EC rcTight.step R.handle
  let pFin := compilePhase w E EC rcTight.fin R.finish
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hw64 := hWin.1
  have hw192 := hWin.2
  have hTight := fsPubTight_le ℓ n q
  have hcc := CodecCode.withTimes_eqs (dynFsPubCC ℓ Pt w hw0 n q) (fsPubTightTD ℓ n) (fsPubTightTS ℓ n q)
  have hEqProg := compileRedB_nativeRC_tight 35 w E EC R cc (dynFsPubCC ℓ Pt w hw0 n q)
    (fsFB ℓ n) (fsHB ℓ n) fsDst
    fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF
    (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q)
    hcc.1 hcc.2.1 hcc.2.2.1 hcc.2.2.2 hTight.1 hTight.2.1 hTight.2.2.1 hTight.2.2.2.1 hTight.2.2.2.2
  refine ⟨⟨rfl, hEqProg.2.2.2.2.1, hEqProg.2.2.2.2.2.1, hEqProg.2.2.2.2.2.2.1,
    hEqProg.2.2.2.2.2.2.2⟩, ?_⟩
  let ansW := ansBudgetSum bPrim ansG_out
  have hPA₀_all : ∀ g x y, g.isLeft = true → P ⟨g, x⟩ y → A₀ g x y :=
    shortAnsAt_to_fsPubPadRawA C encT hw0 hbPrim hansOut
  have hPA₀ : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → A₀ g x y :=
    fun g x y hQ hP => hPA₀_all g x y hQ.1 hP
  have hAcl : ∀ g x y, Q_dom g x → A₀ g x y → A g x (cl g x y) :=
    fun g x y hQ hy => fsPubPadClamp_mem_fsPubPadA C encT hw0 hw64 hcapPub g x y hQ.1 hy
  let hXI' := hXI
  let hXS' := hXS
  let hXF' := hXF
  have hActLe := fsPubActual_le_XS ℓ n q
  have hΔI : cc.tD + (35 * R.init.cost + fsPubActualXI) ≤ Δ := by
    dsimp only [cc, dynFsPubCCTight, CodecCode.withTimes, Δ, fsPubTightDelta]
    exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcI) hActLe.1)
  have hΔS : cc.tD + (35 * R.handle.cost + fsPubActualXS ℓ n q) ≤ Δ := by
    dsimp only [cc, dynFsPubCCTight, CodecCode.withTimes, Δ, fsPubTightDelta]
    exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcS) le_rfl)
  have hΔF : cc.tD + (35 * R.finish.cost + fsPubActualXF) ≤ Δ := by
    dsimp only [cc, dynFsPubCCTight, CodecCode.withTimes, Δ, fsPubTightDelta]
    exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcF) hActLe.2)
  have hdstB : fsFB ℓ n + fsDst < B := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB)
  have hFit1 : Fits w 1 :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)
  let U_noPrim : I_pub.Tag → Prop := fun g => match g with | .inl (.inl _) => False | _ => True
  let wPrim : I_pub.Tag → ℕ := fun g => match g with | .inl (.inl _) => 1 | _ => 0
  let wGame : I_pub.Tag → ℕ := fun g => match g with | .inl (.inr (.inr _)) => 1 | _ => 0
  have hwtExtraZero : ∀ (g : I_pub.Tag) (x : (I_pub.dom g).denote),
      (g.isLeft = true ∧ U_noPrim g) →
      wtStageExtra (G := FsPubG Pt ℓ) w bPrim 512 (e.toQ ⟨g, x⟩) = 0 := by
    intro g x ⟨hL, hg⟩
    rcases g with ((_ | ⟨_, hs⟩ | _) | _)
    · exact False.elim hg
    · exact nomatch hs
    · rfl
    · exact Bool.noConfusion hL
  have hwtPrimLe : ∀ (g : I_pub.Tag) (x : (I_pub.dom g).denote),
      g.isLeft = true →
      wtStagePrim (G := FsPubG Pt ℓ) (e.toQ ⟨g, x⟩) ≤ wPrim g := by
    intro g x hL
    rcases g with ((_ | ⟨_, hs⟩ | _) | _)
    · exact le_rfl
    · exact nomatch hs
    · exact le_rfl
    · exact Bool.noConfusion hL
  have hwtGameLe : ∀ (g : I_pub.Tag) (x : (I_pub.dom g).denote),
      g.isLeft = true →
      wtStageGame (Prim := sessPrimSpec ℓ Pt) (e.toQ ⟨g, x⟩) ≤ wGame g := by
    intro g x hL
    rcases g with ((_ | ⟨_, hs⟩ | _) | _)
    · exact le_rfl
    · exact nomatch hs
    · exact le_rfl
    · exact Bool.noConfusion hL
  have hQInConj : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      {U₁ U₂ : I_pub.Tag → Prop} (c0 : Comp (atomicFsOps ℓ Pt C encT) I_pub Γ' t'),
      QueriesIn U₁ c0 → QueriesIn U₂ c0 → QueriesIn (fun g => U₁ g ∧ U₂ g) c0 := by
    intro Γ' t' U₁ U₂ c0 h1 h2
    induction c0 with
    | ret _ | sample _ _ => trivial
    | query _ _ => exact ⟨h1, h2⟩
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        exact ih h1 h2
  refine ⟨fun xIn k snap => k ≤ qFuel ∧ ∃ s,
    (InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s ∧ Reach xIn k s) ∧
    ∀ a ∈ snap.touched, a < B, ?_⟩
  intro xIn
  obtain ⟨hlayIn, hvfIn, hInI, htDI, _⟩ := dynInUnit_in_ok (ℓ := ℓ) (Pt := Pt) (n := n) hWin xIn
  -- Build DesSerOK / DesSerOKG for init, handle, finish on `rcTight`:
  have hDesI := dynFsPubCCTight_desOKT_rIn (spec := wireSpec I_pub) (n := n) (q := q) hw0 hPtEq
    RAMMacros.none pInit 1 (fsHB ℓ n)
    (fun bs v => bs = BitCodec.encode xIn ∧ v = xIn)
    (fun _ _ ⟨hbs, hv⟩ => by subst hbs hv; exact ⟨hlayIn, hvfIn, htDI⟩)
    (blockAt_initN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF)
  have hlI := hGenHT_I.1 [1] fsDst (1 + cc.desLen (dynInTy .unit) + 5)
  have hblkSI := blockAt_initN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
    fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF hlI
  have hSerI0 := dynFsPubCCTight_serNatOKPT_unit (spec := wireSpec I_pub) (n := n) (q := q) hw0
    RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) hblkSI
  have hSerIHB := dynFsPubCCTight_serNatOKPT_unit (spec := wireSpec I_pub) (n := n) (q := q) hw0
    RAMMacros.none _ _ (fsHB ℓ n) (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) hblkSI
  have hDSI := desSerOK_nativeRC_init_local w hw0 RAMMacros.none (aEnc ℓ Pt) E EC R cc
    (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF Δ qFuel
    (35 * R.init.cost + fsPubActualXI) hlI
    (fun bs v => bs = BitCodec.encode xIn ∧ v = xIn)
    (fun _ => ()) (fun bs _ => bs = []) hWH hLI hΔI hDesI.1 hSerIHB.toSerNatOKP
    (fun _ _ _ => rfl) (BitCodec.encode xIn) xIn hInI ⟨rfl, rfl⟩
  -- Need `Out` preserved directly in `DesSerOK` for `aBits = []`! Wait: let's use `dec := id`?
  -- Note `desSerOK_initN` takes `dec : List Bool → aIn.denote`; for `aIn = .unit`, `aBits = []`:
  -- wait: `desSerOK_initN` with `Out := fun bs _ => bs = []` only records `dec p.1 = z.1` unless
  -- we pass `Rel`! Actually in `SessAdv1Spec`, `init`'s post is
  -- `BitCodec.encode ((nativeWire ()).decodeOut aBits) = []`, which is `rfl` for ANY `aBits`!!
  -- Let's check: `(nativeWire ()).decodeOut aBits : Unit`, and `BitCodec.encode (() : Unit) = []`!
  -- Even stronger: let's check `aBits` in `dynFsPubRed_phases_closed` — `Unit` always encodes to `[]`!
  have hFuelI : rcTight.init.tPre + (35 * R.init.cost + fsPubActualXI) + rcTight.init.tSuf + 1 ≤
      tInitTight := le_rfl
  have hFuelS : rcTight.step.tPre + (35 * R.handle.cost + fsPubActualXS ℓ n q) +
      rcTight.step.tSuf + 1 ≤ tStepTight := le_rfl
  have hFuelF : rcTight.fin.tPre + (35 * R.finish.cost + fsPubActualXF) + rcTight.fin.tSuf + 1 ≤
      tFinTight := le_rfl
  have hQ1_le : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (cm' : Comp (atomicFsOps ℓ Pt C encT) I_pub Γ' t') (qp qg : ℕ),
      QueriesIn (fun g : I_pub.Tag => g.isLeft = true) cm' →
      cm'.queries (fun g : I_pub.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ qp →
      cm'.queries (fun g : I_pub.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ qg →
      cm'.queries (fun _ => 1) (fun _ => 0) ≤ qp + qg := by
    intro Γ' t' cm' qp qg hQL hqp hqg
    have hsub : ∀ {Γ'' : List (Ty (atomicSig ℓ Pt))} {t'' : Ty (atomicSig ℓ Pt)}
        (c0 : Comp (atomicFsOps ℓ Pt C encT) I_pub Γ'' t''),
        QueriesIn (fun g : I_pub.Tag => g.isLeft = true) c0 →
        c0.queries (fun _ => 1) (fun _ => 0) ≤
          c0.queries (fun g : I_pub.Tag => if g.isLeft then 1 else 0) (fun _ => 0) := by
      intro Γ'' t'' c0 hq0
      induction c0 with
      | ret _ | sample _ _ => simp [Comp.queries]
      | query g _ =>
          change 1 ≤ (if g.isLeft then 1 else 0) + 0
          have hg : g.isLeft = true := hq0
          rw [hg]; decide
      | bind _ _ ih1 ih2 => have := ih1 hq0.1; have := ih2 hq0.2; dsimp only [Comp.queries]; omega
      | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          have := ih1 hq0.1; have := ih2 hq0.2; dsimp only [Comp.queries]; omega
      | iter K _ _ ih | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih
      | consumeFirstM K _ _ _ ih | foldM K _ _ _ ih =>
          dsimp only [Comp.queries]; exact Nat.mul_le_mul_left K (ih hq0)
    have hsplit := comp_queries_le_add (I := I_pub)
      (w₀ := fun g => if g.isLeft then 1 else 0)
      (w₁ := fun g => match g with | .inl (.inl _) => 1 | _ => 0)
      (w₂ := fun g => match g with | .inl (.inr (.inr _)) => 1 | _ => 0)
      (by rintro ((_ | ⟨_, hs⟩ | _) | _)
          · exact le_rfl
          · exact nomatch hs
          · exact le_rfl
          · exact le_rfl) cm'
    have h1 := hsub cm' hQL
    omega
  -- Raw halts on init:
  have hRawI : RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w RAMMacros.none
      pInit tInitTight Q_init.qTotal ansW
      (fun _ snap => ∃ s, True ∧
        (InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ qFuel snap s ∧ Reach xIn qFuel s))
      (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) :=
    desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) A A₀ cl Q_dom rcTight.init R.init
      hClampI le_rfl (35 * R.init.cost + fsPubActualXI) tInitTight Q_init.qTotal hFuelI ansW
      (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) (.cons xIn .nil)
      (Nat.add_le_add_left (hXI_le xIn) _) id _ _ (hFitsI xIn hvfIn)
      (desSerOKG_of_desSerOK (Ans := A) hDSI) hPA₀ hAcl (hQOutI xIn)
      (hQ1_le R.init Q_init.qPrim Q_init.qGame hQLeft.1 hQI.2.2.1 hQI.2.2.2)
      (fun _ _ v hv hrel => ⟨v.2, trivial, hrel.2, hInitReach xIn v hv⟩)
  -- Helper building DesSerOKG on handle:
  have mkHandleDS : ∀ {k : ℕ} (_hk : k < qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
      (_hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ (k + 1) snap s)
      (_hR : Reach xIn (k + 1) s) {t : (FsG Pt ℓ).Domain} (_ht : Q_ok t),
      DesSerOKG I_pub w RAMMacros.none (aEnc ℓ Pt) A rcTight.step
        (compilePhase w E EC rcTight.step R.handle)
        (compLen E EC R.handle) (35 * R.handle.cost + fsPubActualXS ℓ n q)
        snap (BitCodec.encode t) R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) id
        (fun p v => p.1 = (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1 ∧
          InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k p.2 v.2) := by
    intro k hk snap s hinv hR t ht
    obtain ⟨hInS, _, _⟩ := hQok t ht
    have hDesS := dynFsPubCCTight_desOKT_Q (spec := wireSpec I_pub) (n := n) (q := q) hw0 hPtEq
      RAMMacros.none _ 0 (fsHB ℓ n)
      (fun bs' vR => ∃ t' : (FsG Pt ℓ).Domain, Q_ok t' ∧ bs' = BitCodec.encode t' ∧
        vR = (fsaeadPubCodec ℓ Pt).qenc t')
      (fun _ _ ⟨t', ht', hbs', hvR⟩ =>
        ⟨t', hvR, hbs', (hQok t' ht').2.1, hbs' ▸ (hQok t' ht').2.2⟩)
      (blockAt_stepN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF)
    have hlS := hGenHT_S.1 [0, 1] fsDst (cc.desLen (fsaeadPubCodec ℓ Pt).Q + 5)
    have hblkSS := blockAt_stepN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF hlS
    let P_out : (fsaeadPubCodec ℓ Pt).R.denote → Prop := fun v =>
      2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsPubTightTS ℓ n q
    have hSerSHB := dynFsPubCCTight_serNatOKPT_R (spec := wireSpec I_pub) (n := n) (q := q) hw0
      RAMMacros.none _ _ (fsHB ℓ n) (Hmax (fsHB ℓ n) Δ qFuel)
      (P := P_out) (Extra := fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs regHp)
        c.data.mem (fsaeadPubCodec ℓ Pt).Q ((fsaeadPubCodec ℓ Pt).qenc t)
        (c.data.mem (fsFB ℓ n + 1)))
      (fun _ hv => hv) hblkSS
    exact desSerOKG_nativeRC_handle_local w RAMMacros.none (aEnc ℓ Pt) A E EC R cc
      (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF Δ qFuel
      (35 * R.handle.cost + fsPubActualXS ℓ n q) hlS
      (fun bs' vR => ∃ t' : (FsG Pt ℓ).Domain, Q_ok t' ∧ bs' = BitCodec.encode t' ∧
        vR = (fsaeadPubCodec ℓ Pt).qenc t')
      (fun v => (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v) id P_out
      (fun bs' v => bs' = (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v)
      hWH hLS hΔS hDesS.1 k hk snap s hinv (BitCodec.encode t) ((fsaeadPubCodec ℓ Pt).qenc t)
      hInS ⟨t, ht, rfl, rfl⟩ (fun v hv => (hRtime xIn k t s hk ht hR v hv).1)
      hSerSHB.toSerNatOKP (fun _ _ _ hbs' => hbs')
  -- Helper building DesSerOKG on finish:
  have mkFinDS : ∀ {k : ℕ} (_hk : k ≤ qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
      (_hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s) (b : Bool),
      DesSerOKG I_pub w RAMMacros.none (aEnc ℓ Pt) A rcTight.fin
        (compilePhase w E EC rcTight.fin R.finish)
        (compLen E EC R.finish) (35 * R.finish.cost + fsPubActualXF)
        snap (BitCodec.encode b) R.finish (.cons s (.cons b .nil)) id
        (fun p o => (nativeWire false).decodeOut p.1 = o) := by
    intro k hk snap s hinv b
    have hInF : InOK w (fsHB ℓ n) (BitCodec.encode b) := bool_inOK_fsHB hw64 hw0 b
    have hDesF := dynFsPubCCTight_desOKT_bool (spec := wireSpec I_pub) (n := n) (q := q) hw0 hPtEq
      RAMMacros.none _ 0 (fsHB ℓ n) (fun bs' b' => bs' = BitCodec.encode b')
      (fun bs' b' hb' => ⟨hb', bool_ndesTD_le_fsPubTightTD hw192 bs' b' hb'⟩)
      (blockAt_finN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF)
    have hlF := hGenHT_F.1 [0, 1] fsDst (cc.desLen .bool + 5)
    have hblkSF := blockAt_finN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF hlF
    have hSerFHB := dynFsPubCCTight_serNatOKPT_bool (spec := wireSpec I_pub) (n := n) (q := q) hw0
      RAMMacros.none _ _ (fsHB ℓ n) (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) hblkSF
    exact desSerOKG_nativeRC_finish_local w RAMMacros.none (aEnc ℓ Pt) A E EC R cc
      (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF Δ qFuel
      (35 * R.finish.cost + fsPubActualXF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH hLF hΔF hDesF.1 k hk snap s hinv
      (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) hSerFHB.toSerNatOKP
      (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut lawfulBitCodec_bool false v)
  -- Upgrade raw halts + touched `< B` across all 3 phases:
  have hHaltsAll := nativeRC_phases_haltStep_of_raw_halts
    (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) (qFuel := qFuel) hw0 hNE hBank
    (pInit := pInit) (pHandle := pStep) (pFinish := pFin)
    (tInit := tInitTight) (tHandle := tStepTight) (tFinish := tFinTight)
    (Inv := fun k snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s ∧ Reach xIn k s)
    (PostInit := fun _ _ => True)
    (Q_in := fun bs => ∃ t : (FsG Pt ℓ).Domain, Q_ok t ∧ bs = BitCodec.encode t)
    (PostStep := fun bs out _ _ => ∃ t, Q_ok t ∧ bs = BitCodec.encode t ∧ PostStep t out)
    (InFin := fun bs => ∃ b : Bool, bs = BitCodec.encode b)
    (PostFin := fun _ _ _ => True)
    hRawI
    (fun ho => nativeRC_init_touched_lt e ansW E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF Δ qFuel hB hWH hLI hΔI hDSI hInI
      ⟨rfl, rfl⟩ hDesI (fun _ _ => trivial) hSerI0 (hXI_le xIn) hGenHT_I (hFitsI xIn hvfIn)
      tInitTight hdstB ho)
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ {bs} ⟨t, ht, hbs⟩ => by
      subst hbs
      exact desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) A A₀ cl Q_dom rcTight.step R.handle
        hClampS le_rfl (35 * R.handle.cost + fsPubActualXS ℓ n q) tStepTight Q_step.qTotal
        hFuelS ansW snap (BitCodec.encode t) (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))
        (Nat.add_le_add_left (hXS_le xIn k t s hk ht hR) _) id _ _ (hFitsS xIn k t s hk ht hR)
        (mkHandleDS hk hinv hR ht) hPA₀ hAcl (hQOutS xIn k t s hk ht hR)
        (hQ1_le R.handle Q_step.qPrim Q_step.qGame hQLeft.2.1 hQS.2.2.1 hQS.2.2.2)
        (fun out _ v hv ⟨(hout : out = _), hinv'⟩ =>
          ⟨v.2, ⟨t, ht, rfl, by rw [hout]; exact (hRtime xIn k t s hk ht hR v hv).2.1⟩,
           hinv', (hRtime xIn k t s hk ht hR v hv).2.2⟩))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ htch {bs} ⟨t, ht, hbs⟩ _ _ ho => by
      subst hbs
      have hDesS := dynFsPubCCTight_desOKT_Q (spec := wireSpec I_pub) (n := n) (q := q) hw0 hPtEq
        RAMMacros.none _ 0 (fsHB ℓ n)
        (fun bs' vR => ∃ t' : (FsG Pt ℓ).Domain, Q_ok t' ∧ bs' = BitCodec.encode t' ∧
          vR = (fsaeadPubCodec ℓ Pt).qenc t')
        (fun _ _ ⟨t', ht', hbs', hvR⟩ =>
          ⟨t', hvR, hbs', (hQok t' ht').2.1, hbs' ▸ (hQok t' ht').2.2⟩)
        (blockAt_stepN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
          fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF)
      have hlS := hGenHT_S.1 [0, 1] fsDst (cc.desLen (fsaeadPubCodec ℓ Pt).Q + 5)
      have hblkSS := blockAt_stepN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF hlS
      let P_out : (fsaeadPubCodec ℓ Pt).R.denote → Prop := fun v =>
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsPubTightTS ℓ n q
      have hSerS0 := dynFsPubCCTight_serNatOKPT_R (spec := wireSpec I_pub) (n := n) (q := q) hw0
        RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n) Δ qFuel)
        (P := P_out) (Extra := fun _ => True) (fun _ hv => hv) hblkSS
      exact nativeRC_handle_touched_lt e ansW E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF Δ qFuel hB hWH hLS hΔS hk
        ⟨hinv, htch⟩ (mkHandleDS hk hinv hR ht) (hQok t ht).1 ⟨t, ht, rfl, rfl⟩ hDesS
        (fun _ _ => trivial) (fun _ _ _ => trivial)
        (fun v hv => (hRtime xIn k t s hk ht hR v hv).1) hSerS0
        (hXS_le xIn k t s hk ht hR) hGenHT_S (hFitsS xIn k t s hk ht hR) tStepTight hdstB ho)
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ {bs} ⟨b, hbs⟩ => by
      subst hbs
      exact desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) A A₀ cl Q_dom rcTight.fin R.finish
        hClampF le_rfl (35 * R.finish.cost + fsPubActualXF) tFinTight Q_fin.qTotal hFuelF ansW
        snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le xIn k s b hk hR) _) id _ _ (hFitsF xIn k s b hk hR)
        (mkFinDS hk hinv b) hPA₀ hAcl (hQOutF xIn k s b hk hR)
        (hQ1_le R.finish Q_fin.qPrim Q_fin.qGame hQLeft.2.2 hQF.2.2.1 hQF.2.2.2)
        (fun _ _ _ _ _ => trivial))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ htch {bs} ⟨b, hbs⟩ _ _ ho => by
      subst hbs
      have hInF : InOK w (fsHB ℓ n) (BitCodec.encode b) := bool_inOK_fsHB hw64 hw0 b
      have hDesF := dynFsPubCCTight_desOKT_bool (spec := wireSpec I_pub) (n := n) (q := q) hw0 hPtEq
        RAMMacros.none _ 0 (fsHB ℓ n) (fun bs' b' => bs' = BitCodec.encode b')
        (fun bs' b' hb' => ⟨hb', bool_ndesTD_le_fsPubTightTD hw192 bs' b' hb'⟩)
        (blockAt_finN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
          fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF)
      have hlF := hGenHT_F.1 [0, 1] fsDst (cc.desLen .bool + 5)
      have hblkSF := blockAt_finN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF hlF
      have hSerF0 := dynFsPubCCTight_serNatOKPT_bool (spec := wireSpec I_pub) (n := n) (q := q) hw0
        RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) hblkSF
      exact nativeRC_finish_touched_lt e ansW E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF Δ qFuel hB hWH hLF hΔF hk
        ⟨hinv, htch⟩ (mkFinDS hk hinv b) hInF rfl hDesF (fun _ _ => trivial) hSerF0
        (hXF_le xIn k s b hk hR) hGenHT_F (hFitsF xIn k s b hk hR) tFinTight hdstB ho)
  -- Assemble the 3 phase triples (`HaltsStepAt ∧ CanonQueriesWhere ∧ StagePhaseQBound`):
  refine ⟨?_, ?_, ?_⟩
  · refine phaseTriple_of_prog_eq (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) hEqProg.2.1 ⟨?_, ?_, ?_⟩
    · exact ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + FsPubG Pt ℓ)
        (fun _ _ ⟨s, _, hi⟩ => ⟨le_rfl, s, hi⟩) hHaltsAll.1
    · exact ramPhaseCanonQueriesWhere_of_desSerOK_wireIso e ansW w (aEnc ℓ Pt) A Q_dom qBuf
        rcTight.init R.init hCanI le_rfl (35 * R.init.cost + fsPubActualXI) tInitTight
        (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) (.cons xIn .nil)
        (Nat.add_le_add_left (hXI_le xIn) _) id _ (hFitsI xIn hvfIn)
        (wireQDom_of_compQFit I_pub R.init _ (hQOutI xIn)) hDSI
    · refine stagePhaseQBound_of_desSerOKG_clamped e w (aEnc ℓ Pt) A A₀ cl Q_dom rcTight.init R.init
        hClampI le_rfl (35 * R.init.cost + fsPubActualXI) tInitTight hFuelI bPrim ansG_out
        Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) (.cons xIn .nil)
        (Nat.add_le_add_left (hXI_le xIn) _) id _ (hFitsI xIn hvfIn)
        (desSerOKG_of_desSerOK (Ans := A) hDSI) hPA₀ hAcl (hQOutI xIn) ?_ ?_ ?_
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtPrimLe R.init hQLeft.1 (.cons xIn .nil))
          hQI.2.2.1
      · rw [hQI.1]
        rcases hQI.2.1 with hdiv | hnoP
        · exact wCost_mono_rem
            (wCost_of_compXBSum_div (by decide : 0 < 1536) hXQ1536
              (compXBSum_of_compXB hXI') hQSmall.1 (.cons xIn .nil))
            ((Nat.div_le_div_right (hXI_le xIn)).trans hdiv)
        · exact wCost_mono_rem
            (wCost_zero_of_queriesIn A hwtExtraZero R.init
              (hQInConj R.init hQLeft.1 hnoP) (.cons xIn .nil))
            (Nat.zero_le _)
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtGameLe R.init hQLeft.1 (.cons xIn .nil))
          hQI.2.2.2
  · intro k snap ⟨hk1, s, ⟨hinv, hR⟩, htch⟩ t ht
    have hk : k < qFuel := Nat.lt_of_succ_le hk1
    have hLawFsG : LawfulBitCodec (FsG Pt ℓ).Domain := lawful_fsG_domain Pt ℓ hLaw
    have hInjFsG : ∀ t₁ t₂ : (FsG Pt ℓ).Domain,
        BitCodec.encode t₁ = BitCodec.encode t₂ → t₁ = t₂ := by
      intro t₁ t₂ heq
      have h1 := hLawFsG t₁ []
      have h2 := hLawFsG t₂ []
      simp only [List.append_nil] at h1 h2
      rw [heq, h2] at h1
      exact (Prod.mk.inj (Option.some.inj h1)).1.symm
    refine phaseTriple_of_prog_eq (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) hEqProg.2.2.1 ⟨?_, ?_, ?_⟩
    · exact ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + FsPubG Pt ℓ)
        (fun _ _ ⟨s', ⟨t', _, henc, hp⟩, hi⟩ => by
          have htEq := hInjFsG t' t henc.symm
          subst htEq
          exact ⟨hp, Nat.le_of_lt hk, s', hi⟩)
        (hHaltsAll.2.1 hk ⟨⟨hinv, hR⟩, htch⟩ ⟨t, ht, rfl⟩)
    · exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) A Q_dom qBuf
        rcTight.step R.handle hCanS le_rfl (35 * R.handle.cost + fsPubActualXS ℓ n q) tStepTight
        snap (BitCodec.encode t) (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))
        (Nat.add_le_add_left (hXS_le xIn k t s hk ht hR) _) id _ (hFitsS xIn k t s hk ht hR)
        (wireQDom_of_compQFit I_pub R.handle _ (hQOutS xIn k t s hk ht hR))
        (mkHandleDS hk hinv hR ht)
    · refine stagePhaseQBound_of_desSerOKG_clamped e w (aEnc ℓ Pt) A A₀ cl Q_dom rcTight.step R.handle
        hClampS le_rfl (35 * R.handle.cost + fsPubActualXS ℓ n q) tStepTight hFuelS bPrim ansG_out
        Q_step snap (BitCodec.encode t) (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))
        (Nat.add_le_add_left (hXS_le xIn k t s hk ht hR) _) id _ (hFitsS xIn k t s hk ht hR)
        (mkHandleDS hk hinv hR ht) hPA₀ hAcl (hQOutS xIn k t s hk ht hR) ?_ ?_ ?_
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtPrimLe R.handle hQLeft.2.1 _)
          hQS.2.2.1
      · rw [hQS.1]
        rcases hQS.2.1 with hdiv | hnoP
        · exact wCost_mono_rem
            (wCost_of_compXBSum_div (by decide : 0 < 1536) hXQ1536
              (compXBSum_of_compXB hXS') hQSmall.2.1 _)
            ((Nat.div_le_div_right (hXS_le xIn k t s hk ht hR)).trans hdiv)
        · exact wCost_mono_rem
            (wCost_zero_of_queriesIn A hwtExtraZero R.handle
              (hQInConj R.handle hQLeft.2.1 hnoP) _)
            (Nat.zero_le _)
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtGameLe R.handle hQLeft.2.1 _)
          hQS.2.2.2
  · intro k snap ⟨hk, s, ⟨hinv, hR⟩, htch⟩ b
    refine phaseTriple_of_prog_eq (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) hEqProg.2.2.2.1
      ⟨hHaltsAll.2.2 hk ⟨⟨hinv, hR⟩, htch⟩ ⟨b, rfl⟩, ?_, ?_⟩
    · exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) A Q_dom qBuf
        rcTight.fin R.finish hCanF le_rfl (35 * R.finish.cost + fsPubActualXF) tFinTight
        snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le xIn k s b hk hR) _) id _ (hFitsF xIn k s b hk hR)
        (wireQDom_of_compQFit I_pub R.finish _ (hQOutF xIn k s b hk hR))
        (mkFinDS hk hinv b)
    · refine stagePhaseQBound_of_desSerOKG_clamped e w (aEnc ℓ Pt) A A₀ cl Q_dom rcTight.fin R.finish
        hClampF le_rfl (35 * R.finish.cost + fsPubActualXF) tFinTight hFuelF bPrim ansG_out
        Q_fin snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le xIn k s b hk hR) _) id _ (hFitsF xIn k s b hk hR)
        (mkFinDS hk hinv b) hPA₀ hAcl (hQOutF xIn k s b hk hR) ?_ ?_ ?_
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtPrimLe R.finish hQLeft.2.2 _)
          hQF.2.2.1
      · rw [hQF.1]
        rcases hQF.2.1 with hdiv | hnoP
        · exact wCost_mono_rem
            (wCost_of_compXBSum_div (by decide : 0 < 1536) hXQ1536
              (compXBSum_of_compXB hXF') hQSmall.2.2 _)
            ((Nat.div_le_div_right (hXF_le xIn k s b hk hR)).trans hdiv)
        · exact wCost_mono_rem
            (wCost_zero_of_queriesIn A hwtExtraZero R.finish
              (hQInConj R.finish hQLeft.2.2 hnoP) _)
            (Nat.zero_le _)
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtGameLe R.finish hQLeft.2.2 _)
          hQF.2.2.2

/-- **Unified 3-phase (`init`, `handle`, `finish`) closer for `slotSaltRed`, `slotWireRed`,
`lSaltRed`, and `lWireRed`**:
discharges `RAMPhaseHaltsStepAt`, `RAMPhaseCanonQueriesWhere`, and `StagePhaseQBound` simultaneously
at tight fuels `(fsSlotActualXI q, fsSlotActualXS ℓ n q, fsSlotActualXF)`, automatically
transferring `< B` touched-memory bounds from `ansG_cap` to `ansG_out` via
`supportWhere_ramRunPhase_subset_of_canonQueriesWhere` whenever `qPredStrong` bounds
`ansG_out ≤ ansG_cap`. -/
theorem dynFsSlot1_phases_closed {ℓ w n q C_max B : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W_out : OracleSpec ιW)
    [BitCodec W_out.Domain] [BitCodec (Σ q' : W_out.Domain, W_out.Range q')]
    [OracleRangeCodec W_out]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hDomOutL : LawfulBitCodec W_out.Domain)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    {I_R : Iface (atomicSig ℓ Pt) (unifSpec + W_out)} (hI : WireSurj W_out I_R)
    (hB : Hmax (fsHB ℓ n) (fsSlotTightDelta ℓ n q C_max) (fsQ q) + fsOtherTS ℓ q ≤ B)
    (hWH : Fits w (Hmax (fsHB ℓ n) (fsSlotTightDelta ℓ n q C_max) (fsQ q) + fsOtherTS ℓ q))
    (hBank : B ≤ bankSz w) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W_out I_R hI
    let _ := padPairCodec ℓ Pt C encT W_out I_R hI
    let I_pad := fsPadIface ℓ Pt C encT W_out I_R
    let B_surj := fsPadSurj ℓ Pt C encT W_out I_R hI
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj B_surj
    let cc := dynFsSlotCC ℓ Pt w hw0 n q
    let _Δ := fsSlotTightDelta ℓ n q C_max
    let qFuel := fsQ q
    ∀ (A : AnsPred I_pad) (E : ExtCode (atomicFsOps ℓ Pt C encT))
      (qc : QueryCode I_pad)
      (R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt)
        (dynInTy .unit) .unit .bool .bool)
      (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
      (ansG_out ansG_cap : W_out.Domain → ℕ)
      (n_out : ℕ) (qPredStrong qPredOut : W_out.Domain → Prop)
      (PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop)
      (_hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + W_out) (ansBudgetSum bPrim ansG_out))
      (_hqPredImp : ∀ gq, qPredStrong gq → qPredOut gq)
      (_hansCap : ∀ gq, qPredStrong gq → ansG_out gq ≤ ansG_cap gq)
      (_hXQ1536 : ∀ g : I_pad.Tag, fsPadSmallTag g = true → ∀ x,
        1536 * wtStageExtra (G := W_out) w bPrim 512 (B_surj.toQ g x) ≤ qc.XQ g x)
      (_hQSmall : QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) R.init ∧
        QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) R.handle ∧
        QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) R.finish)
      (_hQLeft : QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R.init ∧
        QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R.handle ∧
        QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R.finish)
      (_hcI : R.init.cost ≤ C_max) (_hcS : R.handle.cost ≤ C_max) (_hcF : R.finish.cost ≤ C_max)
      (sc : SampCode I_pad),
      let EC := asmExtCodeC sc qc concreteCompMapCfmCode
      ∀ (_hLI : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.init))
      (_hLS : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.handle))
      (_hLF : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.finish))
      {Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R.σ.denote → Prop}
      {Q_ok : (SlotG Pt ℓ).Domain → Prop}
      (_hQok : ∀ t, Q_ok t →
        InOK w (fsHB ℓ n) (BitCodec.encode t) ∧
        ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) ∧
        66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n)
      (XI : Env [dynInTy .unit] → ℕ) (_hXISum : CompXBSum A E EC R.init XI)
      (_hXI_le : ∀ xIn, XI (.cons xIn .nil) ≤ fsSlotActualXI q)
      (XS : Env [R.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ) (_hXSSum : CompXBSum A E EC R.handle XS)
      (_hXS_le : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s →
        XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n q)
      (XF : Env [R.σ, .bool] → ℕ) (_hXFSum : CompXBSum A E EC R.finish XF)
      (_hXF_le : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s →
        XF (.cons s (.cons b .nil)) ≤ fsSlotActualXF)
      (_hGenHT_I : GenOKCHT
        (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_cap ∘ e.toQ))
        w RAMMacros.none (aEnc ℓ Pt) A 35
        (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hGenHT_S : GenOKCHT
        (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_cap ∘ e.toQ))
        w RAMMacros.none (aEnc ℓ Pt) A 35
        (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hGenHT_F : GenOKCHT
        (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_cap ∘ e.toQ))
        w RAMMacros.none (aEnc ℓ Pt) A 35
        (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hCan_I : GenCanonC
        (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ))
        (fun g x => g.isLeft = true ∧
          match g, x with
          | .inl (.inr (.inr g₀)), x₀ =>
              qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
          | _, _ => True)
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredStrong)
        w (aEnc ℓ Pt) A 35
        (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hCan_S : GenCanonC
        (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ))
        (fun g x => g.isLeft = true ∧
          match g, x with
          | .inl (.inr (.inr g₀)), x₀ =>
              qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
          | _, _ => True)
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredStrong)
        w (aEnc ℓ Pt) A 35
        (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hCan_F : GenCanonC
        (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ))
        (fun g x => g.isLeft = true ∧
          match g, x with
          | .inl (.inr (.inr g₀)), x₀ =>
              qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
          | _, _ => True)
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredStrong)
        w (aEnc ℓ Pt) A 35
        (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hPA_out : ∀ g x y,
        (g.isLeft = true ∧
          match g, x with
          | .inl (.inr (.inr g₀)), x₀ =>
              qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
          | _, _ => True) →
        ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g, x⟩ y → A g x y)
      (_hRtime : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s →
        ∀ v ∈ gsupp I_pad A (wireEval R.handle
            (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          PostStep t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧
          Reach xIn k v.2)
      (_hInitReach : ∀ xIn v, v ∈ gsupp I_pad A (wireEval R.init (.cons xIn .nil)) →
        Reach xIn qFuel v.2)
      (_hFitsI : ∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
        compFitsW w (aEnc ℓ Pt) A R.init (.cons xIn .nil))
      (_hFitsS : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handle
          (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
      (_hFitsF : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s →
        compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b .nil)))
      (_hQOutI : ∀ xIn, compQFit A (fun g x => g.isLeft = true ∧
          match g, x with
          | .inl (.inr (.inr g₀)), x₀ =>
              qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
          | _, _ => True) R.init (.cons xIn .nil))
      (_hQOutS : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s →
        compQFit A (fun g x => g.isLeft = true ∧
          match g, x with
          | .inl (.inr (.inr g₀)), x₀ =>
              qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
          | _, _ => True) R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
      (_hQOutF : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s →
        compQFit A (fun g x => g.isLeft = true ∧
          match g, x with
          | .inl (.inr (.inr g₀)), x₀ =>
              qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
          | _, _ => True) R.finish (.cons s (.cons b .nil)))
      (Q_init Q_step Q_fin : PhaseQSpec)
      (_hQI : Q_init.bPrimWords = 512 ∧
        (fsSlotActualXI q / 1536 ≤ Q_init.wPrimExtra ∨
          QueriesIn (fun g : I_pad.Tag => match g with | .inl (.inl _) => False | _ => True) R.init) ∧
        R.init.queries (fun g : I_pad.Tag => match g with
          | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qPrim ∧
        R.init.queries (fun g : I_pad.Tag => match g with
          | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qGame)
      (_hQS : Q_step.bPrimWords = 512 ∧
        (fsSlotActualXS ℓ n q / 1536 ≤ Q_step.wPrimExtra ∨
          QueriesIn (fun g : I_pad.Tag => match g with | .inl (.inl _) => False | _ => True) R.handle) ∧
        R.handle.queries (fun g : I_pad.Tag => match g with
          | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qPrim ∧
        R.handle.queries (fun g : I_pad.Tag => match g with
          | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qGame)
      (_hQF : Q_fin.bPrimWords = 512 ∧
        (fsSlotActualXF / 1536 ≤ Q_fin.wPrimExtra ∨
          QueriesIn (fun g : I_pad.Tag => match g with | .inl (.inl _) => False | _ => True) R.finish) ∧
        R.finish.queries (fun g : I_pad.Tag => match g with
          | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qPrim ∧
        R.finish.queries (fun g : I_pad.Tag => match g with
          | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qGame),
      let rcTight := nativeRC E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF
      let tInitTight := rcTight.init.tPre + (35 * R.init.cost + rcTight.init.xMax) + rcTight.init.tSuf + 1
      let tStepTight := rcTight.step.tPre + (35 * R.handle.cost + rcTight.step.xMax) + rcTight.step.tSuf + 1
      let tFinTight := rcTight.fin.tPre + (35 * R.finish.cost + rcTight.fin.xMax) + rcTight.fin.tSuf + 1
      let T_orig := compileRedB 35 w E EC R
        (nativeRC E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
          (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q))
      (T_orig.r = numRegs ∧ T_orig.tStepK = [] ∧
       tInitTight ≤ T_orig.tInit ∧ tStepTight ≤ T_orig.tStep ∧ tFinTight ≤ T_orig.tFin) ∧
      ∃ Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop,
        ∀ xIn : (IdentityKey × IdentityKey) × Unit,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W_out) w
             T_orig.initP tInitTight Q_init.qTotal (bankSz w)
             (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
             (fun _ snap₀ => Inv xIn qFuel snap₀)
             (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w
             (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredOut)
             T_orig.initP tInitTight (ansBudgetSum bPrim ansG_out)
             (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W_out w bPrim ansG_out
             T_orig.initP tInitTight Q_init
             (RAMSnapshot.empty numRegs) (BitCodec.encode xIn)) ∧
          (∀ k snap, Inv xIn (k + 1) snap →
            ∀ t : (SlotG Pt ℓ).Domain, Q_ok t →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W_out) w
                T_orig.handleP tStepTight Q_step.qTotal (bankSz w)
                (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap')
                snap (BitCodec.encode t) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w
                (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredOut)
                T_orig.handleP tStepTight (ansBudgetSum bPrim ansG_out)
                snap (BitCodec.encode t) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W_out w bPrim ansG_out
                T_orig.handleP tStepTight Q_step snap (BitCodec.encode t)) ∧
          (∀ k snap, Inv xIn k snap →
            ∀ b : Bool,
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W_out) w
                T_orig.finishP tFinTight Q_fin.qTotal (bankSz w)
                (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
                (fun _ _ => True) snap (BitCodec.encode b) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w
                (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredOut)
                T_orig.finishP tFinTight (ansBudgetSum bPrim ansG_out)
                snap (BitCodec.encode b) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W_out w bPrim ansG_out
                T_orig.finishP tFinTight Q_fin snap (BitCodec.encode b)) := by
  intro hw0 _ _ I_pad B_surj e cc Δ qFuel
    A E qc R bPrim ansG_out ansG_cap n_out qPredStrong qPredOut PostStep
    hNE hqPredImp hansCap hXQ1536 hQSmall hQLeft hcI hcS hcF sc EC hLI hLS hLF
    Reach Q_ok hQok XI hXISum hXI_le XS hXSSum hXS_le XF hXFSum hXF_le
    hGenHT_I hGenHT_S hGenHT_F hCan_I hCan_S hCan_F hPA_out
    hRtime hInitReach hFitsI hFitsS hFitsF hQOutI hQOutS hQOutF
    Q_init Q_step Q_fin hQI hQS hQF rcTight tInitTight tStepTight tFinTight T_orig
  let pInit := compilePhase w E EC rcTight.init R.init
  let pStep := compilePhase w E EC rcTight.step R.handle
  let pFin := compilePhase w E EC rcTight.fin R.finish
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hw64 := hWin.1
  have hw192 := hWin.2
  have hAct := fsSlotActual_le ℓ n q
  have hEqProg := compileRedB_nativeRC_tight 35 w E EC R cc cc
    (fsFB ℓ n) (fsHB ℓ n) fsDst
    (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF
    (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)
    rfl rfl rfl rfl le_rfl le_rfl hAct.1 hAct.2.1 hAct.2.2
  refine ⟨⟨rfl, hEqProg.2.2.2.2.1, hEqProg.2.2.2.2.2.1, hEqProg.2.2.2.2.2.2.1,
    hEqProg.2.2.2.2.2.2.2⟩, ?_⟩
  let ansW_out := ansBudgetSum bPrim ansG_out
  let ansW_cap := ansBudgetSum bPrim ansG_cap
  let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
    g.isLeft = true ∧
      match g, x with
      | .inl (.inr (.inr g₀)), x₀ =>
          qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out
      | _, _ => True
  have hPA_dom : ∀ g' x a, Q_dom g' x →
      ShortAnsAt (wireSpec I_pad) (ansW_out ∘ e.toQ) ⟨g', x⟩ a → A g' x a :=
    fun g' x a hQ hsa => hPA_out g' x a ⟨hQ.1, by
      rcases g' with ((_ | ⟨_, hs⟩ | _) | _)
      · exact trivial
      · exact nomatch hs
      · exact hQ.2
      · exact trivial⟩ hsa
  let qBufStrong := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredStrong
  let qBufOut := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredOut
  have hqBufImp : ∀ rawLen qbs, qBufStrong rawLen qbs → qBufOut rawLen qbs := by
    intro rawLen qbs hq
    rcases qbs with _ | ⟨hd, tl⟩
    · exact ⟨hq.1, let ⟨gq, hp, he⟩ := hq.2; ⟨gq, hqPredImp gq hp, he⟩⟩
    · cases hd
      · exact hq
      · exact ⟨hq.1, let ⟨gq, hp, he⟩ := hq.2; ⟨gq, hqPredImp gq hp, he⟩⟩
  have hAnsLeOfQBuf : ∀ rawLen qbs (qw : (sessPrimSpec ℓ Pt + W_out).Domain) rest,
      qBufStrong rawLen qbs → BitCodec.decode qbs = some (qw, rest) →
      ansW_out qw ≤ ansW_cap qw := by
    intro rawLen qbs qw rest hqb hdec
    rcases qbs with _ | ⟨hd, tl⟩
    · obtain ⟨_, gq', _, he⟩ := hqb
      cases he
    · cases hd
      · change (BitCodec.decode (α := (sessPrimSpec ℓ Pt).Domain) tl).map
            (fun p => (Sum.inl p.1, p.2)) = some (qw, rest) at hdec
        rcases hdtl : BitCodec.decode (α := (sessPrimSpec ℓ Pt).Domain) tl with _ | ⟨pq, r'⟩
        · simp [hdtl] at hdec
        · simp only [hdtl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec
          rcases hdec with ⟨rfl, rfl⟩
          exact le_rfl
      · obtain ⟨_, gq', hgp, he⟩ := hqb
        injection he with _ htl
        subst htl
        change (BitCodec.decode (α := W_out.Domain) (BitCodec.encode gq')).map
            (fun p => (Sum.inr p.1, p.2)) = some (qw, rest) at hdec
        have hdW := hDomOutL gq' []
        simp only [List.append_nil] at hdW
        rw [hdW] at hdec
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec
        rw [← hdec.1]
        exact hansCap gq' hgp
  have hClampI := genClampOKC_of_genOKC_id hGenHT_I.toGenOKC
  have hClampS := genClampOKC_of_genOKC_id hGenHT_S.toGenOKC
  have hClampF := genClampOKC_of_genOKC_id hGenHT_F.toGenOKC
  have hActLe := fsSlotActual_le_XS ℓ n q
  have hΔI : cc.tD + (35 * R.init.cost + fsSlotActualXI q) ≤ Δ := by
    dsimp only [cc, dynFsSlotCC, dynOneStageGameCodecCode, Δ, fsSlotTightDelta]
    exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcI) hActLe.1)).trans
      (Nat.le_add_right _ 2)
  have hΔS : cc.tD + (35 * R.handle.cost + fsSlotActualXS ℓ n q) ≤ Δ := by
    dsimp only [cc, dynFsSlotCC, dynOneStageGameCodecCode, Δ, fsSlotTightDelta]
    exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcS) le_rfl)).trans
      (Nat.le_add_right _ 2)
  have hΔF : cc.tD + (35 * R.finish.cost + fsSlotActualXF) ≤ Δ := by
    dsimp only [cc, dynFsSlotCC, dynOneStageGameCodecCode, Δ, fsSlotTightDelta]
    exact (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcF) hActLe.2)).trans
      (Nat.le_add_right _ 2)
  have hdstB : fsFB ℓ n + fsDst < B := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB)
  have hFit1 : Fits w 1 :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)
  have hFuelI : rcTight.init.tPre + (35 * R.init.cost + fsSlotActualXI q) + rcTight.init.tSuf + 1 ≤
      tInitTight := le_rfl
  have hFuelS : rcTight.step.tPre + (35 * R.handle.cost + fsSlotActualXS ℓ n q) +
      rcTight.step.tSuf + 1 ≤ tStepTight := le_rfl
  have hFuelF : rcTight.fin.tPre + (35 * R.finish.cost + fsSlotActualXF) + rcTight.fin.tSuf + 1 ≤
      tFinTight := le_rfl
  let U_noPrim : I_pad.Tag → Prop := fun g => match g with | .inl (.inl _) => False | _ => True
  let wPrim : I_pad.Tag → ℕ := fun g => match g with | .inl (.inl _) => 1 | _ => 0
  let wGame : I_pad.Tag → ℕ := fun g => match g with | .inl (.inr (.inr _)) => 1 | _ => 0
  have hwtExtraZero : ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote),
      (g.isLeft = true ∧ U_noPrim g) →
      wtStageExtra (G := W_out) w bPrim 512 (e.toQ ⟨g, x⟩) = 0 := by
    intro g x ⟨hL, hg⟩
    rcases g with ((_ | ⟨_, hs⟩ | _) | _)
    · exact False.elim hg
    · exact nomatch hs
    · rfl
    · exact Bool.noConfusion hL
  have hwtPrimLe : ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote),
      g.isLeft = true →
      wtStagePrim (G := W_out) (e.toQ ⟨g, x⟩) ≤ wPrim g := by
    intro g x hL
    rcases g with ((_ | ⟨_, hs⟩ | _) | _)
    · exact le_rfl
    · exact nomatch hs
    · exact le_rfl
    · exact Bool.noConfusion hL
  have hwtGameLe : ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote),
      g.isLeft = true →
      wtStageGame (Prim := sessPrimSpec ℓ Pt) (e.toQ ⟨g, x⟩) ≤ wGame g := by
    intro g x hL
    rcases g with ((_ | ⟨_, hs⟩ | _) | _)
    · exact le_rfl
    · exact nomatch hs
    · exact le_rfl
    · exact Bool.noConfusion hL
  have hQInConj : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      {U₁ U₂ : I_pad.Tag → Prop} (c0 : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'),
      QueriesIn U₁ c0 → QueriesIn U₂ c0 → QueriesIn (fun g => U₁ g ∧ U₂ g) c0 := by
    intro Γ' t' U₁ U₂ c0 h1 h2
    induction c0 with
    | ret _ | sample _ _ => trivial
    | query _ _ => exact ⟨h1, h2⟩
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        exact ih h1 h2
  have hQ1_le : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (cm' : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t') (qp qg : ℕ),
      QueriesIn (fun g : I_pad.Tag => g.isLeft = true) cm' →
      cm'.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ qp →
      cm'.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ qg →
      cm'.queries (fun _ => 1) (fun _ => 0) ≤ qp + qg := by
    intro Γ' t' cm' qp qg hQL hqp hqg
    have hsub : ∀ {Γ'' : List (Ty (atomicSig ℓ Pt))} {t'' : Ty (atomicSig ℓ Pt)}
        (c0 : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ'' t''),
        QueriesIn (fun g : I_pad.Tag => g.isLeft = true) c0 →
        c0.queries (fun _ => 1) (fun _ => 0) ≤
          c0.queries (fun g : I_pad.Tag => if g.isLeft then 1 else 0) (fun _ => 0) := by
      intro Γ'' t'' c0 hq0
      induction c0 with
      | ret _ | sample _ _ => simp [Comp.queries]
      | query g _ =>
          change 1 ≤ (if g.isLeft then 1 else 0) + 0
          have hg : g.isLeft = true := hq0
          rw [hg]; decide
      | bind _ _ ih1 ih2 => have := ih1 hq0.1; have := ih2 hq0.2; dsimp only [Comp.queries]; omega
      | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          have := ih1 hq0.1; have := ih2 hq0.2; dsimp only [Comp.queries]; omega
      | iter K _ _ ih | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih
      | consumeFirstM K _ _ _ ih | foldM K _ _ _ ih =>
          dsimp only [Comp.queries]; exact Nat.mul_le_mul_left K (ih hq0)
    have hsplit := comp_queries_le_add (I := I_pad)
      (w₀ := fun g => if g.isLeft then 1 else 0)
      (w₁ := fun g => match g with | .inl (.inl _) => 1 | _ => 0)
      (w₂ := fun g => match g with | .inl (.inr (.inr _)) => 1 | _ => 0)
      (by rintro ((_ | ⟨_, hs⟩ | _) | _)
          · exact le_rfl
          · exact nomatch hs
          · exact le_rfl
          · exact le_rfl) cm'
    have h1 := hsub cm' hQL
    omega
  have hLawSlotG : LawfulBitCodec (SlotG Pt ℓ).Domain := lawful_slotG_domain Pt ℓ hLaw
  have hInjSlotG : ∀ t₁ t₂ : (SlotG Pt ℓ).Domain,
      BitCodec.encode t₁ = BitCodec.encode t₂ → t₁ = t₂ := by
    intro t₁ t₂ heq
    have h1 := hLawSlotG t₁ []
    have h2 := hLawSlotG t₂ []
    simp only [List.append_nil] at h1 h2
    rw [heq, h2] at h1
    exact (Prod.mk.inj (Option.some.inj h1)).1.symm
  let hXISum' := hXISum
  let hXSSum' := hXSSum
  let hXFSum' := hXFSum
  refine ⟨fun xIn k snap => k ≤ qFuel ∧ ∃ s,
    (InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s ∧ Reach xIn k s) ∧
    ∀ a ∈ snap.touched, a < B, ?_⟩
  intro xIn
  obtain ⟨hlayIn, hvfIn, hInI, _, htDI⟩ := dynInUnit_in_ok (ℓ := ℓ) (Pt := Pt) (n := n) hWin xIn
  -- Init DesSerOK + Canon:
  have hDesI := dynFsSlotCC_desOKT_rIn (spec := wireSpec I_pad) (n := n) (q := q) hw0 hPtEq
    RAMMacros.none (compilePhase w E EC rcTight.init R.init) 1 (fsHB ℓ n)
    (fun bs v => bs = BitCodec.encode xIn ∧ v = xIn)
    (fun _ _ ⟨hbs, hv⟩ => by subst hbs hv; exact ⟨hlayIn, hvfIn, htDI⟩)
    (blockAt_initN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF)
  have hlI := hGenHT_I.1 [1] fsDst (1 + cc.desLen (dynInTy .unit) + 5)
  have hblkSI := blockAt_initN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
    (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF hlI
  have hSerI0 : SerNatOKPT (spec := wireSpec I_pad) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w E EC rcTight.init R.init)
      (1 + cc.desLen (dynInTy .unit) + 5 + compLen E EC R.init + 7 + 2)
      (cc.serLen .unit) 0 (Hmax (fsHB ℓ n) Δ qFuel) cc.tS .unit (fun _ => True)
      (fun _ => True) (fun bs _ => bs = []) :=
    fsSlotCC_serNatOKPT_unit (spec := wireSpec I_pad) (n := n) (q := q) hw0
      RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) hblkSI
  have hSerIHB : SerNatOKPT (spec := wireSpec I_pad) w RAMMacros.none (aEnc ℓ Pt)
      (compilePhase w E EC rcTight.init R.init)
      (1 + cc.desLen (dynInTy .unit) + 5 + compLen E EC R.init + 7 + 2)
      (cc.serLen .unit) (fsHB ℓ n) (Hmax (fsHB ℓ n) Δ qFuel) cc.tS .unit (fun _ => True)
      (fun _ => True) (fun bs _ => bs = []) :=
    fsSlotCC_serNatOKPT_unit (spec := wireSpec I_pad) (n := n) (q := q) hw0
      RAMMacros.none _ _ (fsHB ℓ n) (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) hblkSI
  have hDSI := desSerOK_nativeRC_init_local w hw0 RAMMacros.none (aEnc ℓ Pt) E EC R cc
    (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF Δ qFuel
    (35 * R.init.cost + fsSlotActualXI q) hlI
    (fun bs v => bs = BitCodec.encode xIn ∧ v = xIn)
    (fun _ => ()) (fun bs _ => bs = []) hWH hLI hΔI hDesI.1 hSerIHB.toSerNatOKP
    (fun _ _ _ => rfl) (BitCodec.encode xIn) xIn hInI ⟨rfl, rfl⟩
  have hCanStrongI : RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w qBufStrong
      pInit tInitTight ansW_out (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) :=
    ramPhaseCanonQueriesWhere_of_desSerOK_wireIso e ansW_out w (aEnc ℓ Pt) A Q_dom qBufStrong
      rcTight.init R.init hCan_I le_rfl (35 * R.init.cost + fsSlotActualXI q) tInitTight
      (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) (.cons xIn .nil)
      (Nat.add_le_add_left (hXI_le xIn) _) id _ (hFitsI xIn hvfIn)
      (wireQDom_of_compQFit I_pad R.init _ (hQOutI xIn)) hDSI
  have hRawI : RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + W_out) w RAMMacros.none
      pInit tInitTight Q_init.qTotal ansW_out
      (fun _ snap => ∃ s, True ∧
        (InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ qFuel snap s ∧ Reach xIn qFuel s))
      (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) :=
    desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) A A (fun _ _ a => a) Q_dom
      rcTight.init R.init hClampI le_rfl (35 * R.init.cost + fsSlotActualXI q) tInitTight
      Q_init.qTotal hFuelI ansW_out (RAMSnapshot.empty numRegs) (BitCodec.encode xIn)
      (.cons xIn .nil) (Nat.add_le_add_left (hXI_le xIn) _) id _ _ (hFitsI xIn hvfIn)
      (desSerOKG_of_desSerOK (Ans := A) hDSI) hPA_dom (fun _ _ _ _ ha => ha) (hQOutI xIn)
      (hQ1_le R.init Q_init.qPrim Q_init.qGame hQLeft.1 hQI.2.2.1 hQI.2.2.2)
      (fun _ _ v hv hrel => ⟨v.2, trivial, hrel.2, hInitReach xIn v hv⟩)
  -- Helper building DesSerOKG on handle:
  have mkHandleDS : ∀ {k : ℕ} (_hk : k < qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
      (_hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ (k + 1) snap s)
      (_hR : Reach xIn (k + 1) s) {t : (SlotG Pt ℓ).Domain} (_ht : Q_ok t),
      DesSerOKG I_pad w RAMMacros.none (aEnc ℓ Pt) A rcTight.step
        (compilePhase w E EC rcTight.step R.handle)
        (compLen E EC R.handle) (35 * R.handle.cost + fsSlotActualXS ℓ n q)
        snap (BitCodec.encode t) R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) id
        (fun p v => p.1 = (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1 ∧
          InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k p.2 v.2) := by
    intro k hk snap s hinv hR t ht
    obtain ⟨hInS, _, _⟩ := hQok t ht
    have hDesS := fsSlotCC_desOKT_Q_flat (spec := wireSpec I_pad) (n := n) (q := q) hw0 hPtEq
      RAMMacros.none _ 0 (fsHB ℓ n)
      (fun bs' vR => ∃ t' : (SlotG Pt ℓ).Domain, Q_ok t' ∧ bs' = BitCodec.encode t' ∧
        vR = (slotOtccaCodec ℓ Pt).qenc t')
      (fun _ _ ⟨t', ht', hbs', hvR⟩ =>
        ⟨t', hvR, hbs', hvR ▸ (hQok t' ht').2.1, hbs' ▸ (hQok t' ht').2.2⟩)
      (blockAt_stepN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF)
    have hlS := hGenHT_S.1 [0, 1] fsDst (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5)
    have hblkSS := blockAt_stepN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF hlS
    let P_out : (slotOtccaCodec ℓ Pt).R.denote → Prop := fun v =>
      2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q
    have hSerSHB := fsSlotCC_serNatOKPT_R (spec := wireSpec I_pad) (n := n) (q := q) hw0
      RAMMacros.none _ _ (fsHB ℓ n) (Hmax (fsHB ℓ n) Δ qFuel)
      (P := P_out) (Extra := fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs regHp)
        c.data.mem (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t)
        (c.data.mem (fsFB ℓ n + 1)))
      (fun _ hv => hv) hblkSS
    exact desSerOKG_nativeRC_handle_local w RAMMacros.none (aEnc ℓ Pt) A E EC R cc
      (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF Δ qFuel
      (35 * R.handle.cost + fsSlotActualXS ℓ n q) hlS
      (fun bs' vR => ∃ t' : (SlotG Pt ℓ).Domain, Q_ok t' ∧ bs' = BitCodec.encode t' ∧
        vR = (slotOtccaCodec ℓ Pt).qenc t')
      (fun v => (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v) id P_out
      (fun bs' v => bs' = (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v)
      hWH hLS hΔS hDesS.1 k hk snap s hinv (BitCodec.encode t) ((slotOtccaCodec ℓ Pt).qenc t)
      hInS ⟨t, ht, rfl, rfl⟩ (fun v hv => (hRtime xIn k t s hk ht hR v hv).1)
      hSerSHB.toSerNatOKP (fun _ _ _ hbs' => hbs')
  -- Helper building DesSerOKG on finish:
  have mkFinDS : ∀ {k : ℕ} (_hk : k ≤ qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
      (_hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s) (b : Bool),
      DesSerOKG I_pad w RAMMacros.none (aEnc ℓ Pt) A rcTight.fin
        (compilePhase w E EC rcTight.fin R.finish)
        (compLen E EC R.finish) (35 * R.finish.cost + fsSlotActualXF)
        snap (BitCodec.encode b) R.finish (.cons s (.cons b .nil)) id
        (fun p o => (nativeWire false).decodeOut p.1 = o) := by
    intro k hk snap s hinv b
    have hInF : InOK w (fsHB ℓ n) (BitCodec.encode b) := bool_inOK_fsHB hw64 hw0 b
    have hDesF := fsSlotCC_desOKT_bool (spec := wireSpec I_pad) (n := n) (q := q) hw0 hPtEq
      RAMMacros.none _ 0 (fsHB ℓ n) (fun bs' b' => bs' = BitCodec.encode b')
      (fun bs' b' hb' => ⟨hb', bool_ndesTD_le_fsOtherTD hw192 bs' b' hb'⟩)
      (blockAt_finN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF)
    have hlF := hGenHT_F.1 [0, 1] fsDst (cc.desLen .bool + 5)
    have hblkSF := blockAt_finN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
      (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF hlF
    have hSerFHB := fsSlotCC_serNatOKPT_bool (spec := wireSpec I_pad) (n := n) (q := q) hw0
      RAMMacros.none _ _ (fsHB ℓ n) (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) hblkSF
    exact desSerOKG_nativeRC_finish_local w RAMMacros.none (aEnc ℓ Pt) A E EC R cc
      (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF Δ qFuel
      (35 * R.finish.cost + fsSlotActualXF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH hLF hΔF hDesF.1 k hk snap s hinv
      (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) hSerFHB.toSerNatOKP
      (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut lawfulBitCodec_bool false v)
  have mkCanStrongS : ∀ {k : ℕ} (_hk : k < qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
      (_hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ (k + 1) snap s)
      (_hR : Reach xIn (k + 1) s) {t : (SlotG Pt ℓ).Domain} (_ht : Q_ok t),
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w qBufStrong
        pStep tStepTight ansW_out snap (BitCodec.encode t) :=
    fun {k} hk {snap} {s} hinv hR {t} ht =>
      ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW_out w (aEnc ℓ Pt) A Q_dom qBufStrong
        rcTight.step R.handle hCan_S le_rfl (35 * R.handle.cost + fsSlotActualXS ℓ n q)
        tStepTight snap (BitCodec.encode t)
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
        (Nat.add_le_add_left (hXS_le xIn k t s hk ht hR) _) id _ (hFitsS xIn k t s hk ht hR)
        (wireQDom_of_compQFit I_pad R.handle _ (hQOutS xIn k t s hk ht hR))
        (mkHandleDS hk hinv hR ht)
  have mkCanStrongF : ∀ {k : ℕ} (_hk : k ≤ qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
      (_hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s)
      (_hR : Reach xIn k s) (b : Bool),
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w qBufStrong
        pFin tFinTight ansW_out snap (BitCodec.encode b) :=
    fun {k} hk {snap} {s} hinv hR b =>
      ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW_out w (aEnc ℓ Pt) A Q_dom qBufStrong
        rcTight.fin R.finish hCan_F le_rfl (35 * R.finish.cost + fsSlotActualXF)
        tFinTight snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le xIn k s b hk hR) _) id _ (hFitsF xIn k s b hk hR)
        (wireQDom_of_compQFit I_pad R.finish _ (hQOutF xIn k s b hk hR))
        (mkFinDS hk hinv b)
  -- Upgrade raw halts + `< B` touched-memory bounds (transferring `ansW_out → ansW_cap` via canon):
  have hHaltsAll := nativeRC_phases_haltStep_of_raw_halts
    (sessPrimSpec ℓ Pt + W_out) (qFuel := qFuel) hw0 hNE hBank
    (pInit := pInit) (pHandle := pStep) (pFinish := pFin)
    (tInit := tInitTight) (tHandle := tStepTight) (tFinish := tFinTight)
    (Inv := fun k snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s ∧ Reach xIn k s)
    (PostInit := fun _ _ => True)
    (Q_in := fun bs => ∃ t : (SlotG Pt ℓ).Domain, Q_ok t ∧ bs = BitCodec.encode t)
    (PostStep := fun bs out _ _ => ∃ t, Q_ok t ∧ bs = BitCodec.encode t ∧ PostStep t out)
    (InFin := fun bs => ∃ b : Bool, bs = BitCodec.encode b)
    (PostFin := fun _ _ _ => True)
    hRawI
    (fun ho =>
      nativeRC_init_touched_lt e ansW_cap E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF Δ qFuel hB hWH hLI hΔI hDSI hInI
        ⟨rfl, rfl⟩ hDesI (fun _ _ => trivial) hSerI0 (hXI_le xIn) hGenHT_I (hFitsI xIn hvfIn)
        tInitTight hdstB
        (supportWhere_ramRunPhase_subset_of_canonQueriesWhere
          (sessPrimSpec ℓ Pt + W_out) w qBufStrong pInit tInitTight
          ansW_out ansW_cap hAnsLeOfQBuf hCanStrongI _ ho))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ {bs} ⟨t, ht, hbs⟩ => by
      subst hbs
      exact desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) A A (fun _ _ a => a) Q_dom
        rcTight.step R.handle hClampS le_rfl (35 * R.handle.cost + fsSlotActualXS ℓ n q)
        tStepTight Q_step.qTotal hFuelS ansW_out snap (BitCodec.encode t)
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
        (Nat.add_le_add_left (hXS_le xIn k t s hk ht hR) _) id _ _ (hFitsS xIn k t s hk ht hR)
        (mkHandleDS hk hinv hR ht) hPA_dom (fun _ _ _ _ ha => ha) (hQOutS xIn k t s hk ht hR)
        (hQ1_le R.handle Q_step.qPrim Q_step.qGame hQLeft.2.1 hQS.2.2.1 hQS.2.2.2)
        (fun out _ v hv ⟨(hout : out = _), hinv'⟩ =>
          ⟨v.2, ⟨t, ht, rfl, by rw [hout]; exact (hRtime xIn k t s hk ht hR v hv).2.1⟩,
           hinv', (hRtime xIn k t s hk ht hR v hv).2.2⟩))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ htch {bs} ⟨t, ht, hbs⟩ _ _ ho => by
      subst hbs
      have hDesS := fsSlotCC_desOKT_Q_flat (spec := wireSpec I_pad) (n := n) (q := q) hw0 hPtEq
        RAMMacros.none _ 0 (fsHB ℓ n)
        (fun bs' vR => ∃ t' : (SlotG Pt ℓ).Domain, Q_ok t' ∧ bs' = BitCodec.encode t' ∧
          vR = (slotOtccaCodec ℓ Pt).qenc t')
        (fun _ _ ⟨t', ht', hbs', hvR⟩ =>
          ⟨t', hvR, hbs', hvR ▸ (hQok t' ht').2.1, hbs' ▸ (hQok t' ht').2.2⟩)
        (blockAt_stepN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
          (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF)
      have hlS := hGenHT_S.1 [0, 1] fsDst (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5)
      have hblkSS := blockAt_stepN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF hlS
      let P_out : (slotOtccaCodec ℓ Pt).R.denote → Prop := fun v =>
        2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q
      have hSerS0 := fsSlotCC_serNatOKPT_R (spec := wireSpec I_pad) (n := n) (q := q) hw0
        RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n) Δ qFuel)
        (P := P_out) (Extra := fun _ => True) (fun _ hv => hv) hblkSS
      exact nativeRC_handle_touched_lt e ansW_cap E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF Δ qFuel hB hWH hLS hΔS hk
        ⟨hinv, htch⟩ (mkHandleDS hk hinv hR ht) (hQok t ht).1 ⟨t, ht, rfl, rfl⟩ hDesS
        (fun _ _ => trivial) (fun _ _ _ => trivial)
        (fun v hv => (hRtime xIn k t s hk ht hR v hv).1) hSerS0
        (hXS_le xIn k t s hk ht hR) hGenHT_S (hFitsS xIn k t s hk ht hR) tStepTight hdstB
        (supportWhere_ramRunPhase_subset_of_canonQueriesWhere
          (sessPrimSpec ℓ Pt + W_out) w qBufStrong pStep tStepTight
          ansW_out ansW_cap hAnsLeOfQBuf (mkCanStrongS hk hinv hR ht) _ ho))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ {bs} ⟨b, hbs⟩ => by
      subst hbs
      exact desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) A A (fun _ _ a => a) Q_dom
        rcTight.fin R.finish hClampF le_rfl (35 * R.finish.cost + fsSlotActualXF)
        tFinTight Q_fin.qTotal hFuelF ansW_out snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le xIn k s b hk hR) _) id _ _ (hFitsF xIn k s b hk hR)
        (mkFinDS hk hinv b) hPA_dom (fun _ _ _ _ ha => ha) (hQOutF xIn k s b hk hR)
        (hQ1_le R.finish Q_fin.qPrim Q_fin.qGame hQLeft.2.2 hQF.2.2.1 hQF.2.2.2)
        (fun _ _ _ _ _ => trivial))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ htch {bs} ⟨b, hbs⟩ _ _ ho => by
      subst hbs
      have hInF : InOK w (fsHB ℓ n) (BitCodec.encode b) := bool_inOK_fsHB hw64 hw0 b
      have hDesF := fsSlotCC_desOKT_bool (spec := wireSpec I_pad) (n := n) (q := q) hw0 hPtEq
        RAMMacros.none _ 0 (fsHB ℓ n) (fun bs' b' => bs' = BitCodec.encode b')
        (fun bs' b' hb' => ⟨hb', bool_ndesTD_le_fsOtherTD hw192 bs' b' hb'⟩)
        (blockAt_finN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
          (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF)
      have hlF := hGenHT_F.1 [0, 1] fsDst (cc.desLen .bool + 5)
      have hblkSF := blockAt_finN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF hlF
      have hSerF0 := fsSlotCC_serNatOKPT_bool (spec := wireSpec I_pad) (n := n) (q := q) hw0
        RAMMacros.none _ _ 0 (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) hblkSF
      exact nativeRC_finish_touched_lt e ansW_cap E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst
        (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF Δ qFuel hB hWH hLF hΔF hk
        ⟨hinv, htch⟩ (mkFinDS hk hinv b) hInF rfl hDesF (fun _ _ => trivial) hSerF0
        (hXF_le xIn k s b hk hR) hGenHT_F (hFitsF xIn k s b hk hR) tFinTight hdstB
        (supportWhere_ramRunPhase_subset_of_canonQueriesWhere
          (sessPrimSpec ℓ Pt + W_out) w qBufStrong pFin tFinTight
          ansW_out ansW_cap hAnsLeOfQBuf (mkCanStrongF hk hinv hR b) _ ho))
  refine ⟨?_, ?_, ?_⟩
  · refine phaseTriple_of_prog_eq (sessPrimSpec ℓ Pt) W_out hEqProg.2.1 ⟨?_, ?_, ?_⟩
    · exact ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + W_out)
        (fun _ _ ⟨s, _, hi⟩ => ⟨le_rfl, s, hi⟩) hHaltsAll.1
    · exact ramPhaseCanonQueriesWhere_mono_qBuf (sessPrimSpec ℓ Pt + W_out) w hqBufImp
        pInit tInitTight ansW_out hCanStrongI
    · refine stagePhaseQBound_of_desSerOKG_clamped e w (aEnc ℓ Pt) A A (fun _ _ a => a) Q_dom
        rcTight.init R.init hClampI le_rfl (35 * R.init.cost + fsSlotActualXI q) tInitTight
        hFuelI bPrim ansG_out Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode xIn)
        (.cons xIn .nil) (Nat.add_le_add_left (hXI_le xIn) _) id _ (hFitsI xIn hvfIn)
        (desSerOKG_of_desSerOK (Ans := A) hDSI) hPA_dom (fun _ _ _ _ ha => ha) (hQOutI xIn) ?_ ?_ ?_
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtPrimLe R.init hQLeft.1 (.cons xIn .nil))
          hQI.2.2.1
      · rw [hQI.1]
        rcases hQI.2.1 with hdiv | hnoP
        · exact wCost_mono_rem
            (wCost_of_compXBSum_div (by decide : 0 < 1536) hXQ1536 hXISum' hQSmall.1 (.cons xIn .nil))
            ((Nat.div_le_div_right (hXI_le xIn)).trans hdiv)
        · exact wCost_mono_rem
            (wCost_zero_of_queriesIn A hwtExtraZero R.init
              (hQInConj R.init hQLeft.1 hnoP) (.cons xIn .nil))
            (Nat.zero_le _)
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtGameLe R.init hQLeft.1 (.cons xIn .nil))
          hQI.2.2.2
  · intro k snap ⟨hk1, s, ⟨hinv, hR⟩, htch⟩ t ht
    have hk : k < qFuel := Nat.lt_of_succ_le hk1
    refine phaseTriple_of_prog_eq (sessPrimSpec ℓ Pt) W_out hEqProg.2.2.1 ⟨?_, ?_, ?_⟩
    · exact ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + W_out)
        (fun _ _ ⟨s', ⟨t', _, henc, hp⟩, hi⟩ => by
          have htEq := hInjSlotG t' t henc.symm
          subst htEq
          exact ⟨hp, Nat.le_of_lt hk, s', hi⟩)
        (hHaltsAll.2.1 hk ⟨⟨hinv, hR⟩, htch⟩ ⟨t, ht, rfl⟩)
    · exact ramPhaseCanonQueriesWhere_mono_qBuf (sessPrimSpec ℓ Pt + W_out) w hqBufImp
        pStep tStepTight ansW_out (mkCanStrongS hk hinv hR ht)
    · refine stagePhaseQBound_of_desSerOKG_clamped e w (aEnc ℓ Pt) A A (fun _ _ a => a) Q_dom
        rcTight.step R.handle hClampS le_rfl (35 * R.handle.cost + fsSlotActualXS ℓ n q)
        tStepTight hFuelS bPrim ansG_out Q_step snap (BitCodec.encode t)
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
        (Nat.add_le_add_left (hXS_le xIn k t s hk ht hR) _) id _ (hFitsS xIn k t s hk ht hR)
        (mkHandleDS hk hinv hR ht) hPA_dom (fun _ _ _ _ ha => ha) (hQOutS xIn k t s hk ht hR)
        ?_ ?_ ?_
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtPrimLe R.handle hQLeft.2.1 _)
          hQS.2.2.1
      · rw [hQS.1]
        rcases hQS.2.1 with hdiv | hnoP
        · exact wCost_mono_rem
            (wCost_of_compXBSum_div (by decide : 0 < 1536) hXQ1536 hXSSum' hQSmall.2.1 _)
            ((Nat.div_le_div_right (hXS_le xIn k t s hk ht hR)).trans hdiv)
        · exact wCost_mono_rem
            (wCost_zero_of_queriesIn A hwtExtraZero R.handle
              (hQInConj R.handle hQLeft.2.1 hnoP) _)
            (Nat.zero_le _)
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtGameLe R.handle hQLeft.2.1 _)
          hQS.2.2.2
  · intro k snap ⟨hk, s, ⟨hinv, hR⟩, htch⟩ b
    refine phaseTriple_of_prog_eq (sessPrimSpec ℓ Pt) W_out hEqProg.2.2.2.1
      ⟨hHaltsAll.2.2 hk ⟨⟨hinv, hR⟩, htch⟩ ⟨b, rfl⟩, ?_, ?_⟩
    · exact ramPhaseCanonQueriesWhere_mono_qBuf (sessPrimSpec ℓ Pt + W_out) w hqBufImp
        pFin tFinTight ansW_out (mkCanStrongF hk hinv hR b)
    · refine stagePhaseQBound_of_desSerOKG_clamped e w (aEnc ℓ Pt) A A (fun _ _ a => a) Q_dom
        rcTight.fin R.finish hClampF le_rfl (35 * R.finish.cost + fsSlotActualXF)
        tFinTight hFuelF bPrim ansG_out Q_fin snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le xIn k s b hk hR) _) id _ (hFitsF xIn k s b hk hR)
        (mkFinDS hk hinv b) hPA_dom (fun _ _ _ _ ha => ha) (hQOutF xIn k s b hk hR) ?_ ?_ ?_
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtPrimLe R.finish hQLeft.2.2 _)
          hQF.2.2.1
      · rw [hQF.1]
        rcases hQF.2.1 with hdiv | hnoP
        · exact wCost_mono_rem
            (wCost_of_compXBSum_div (by decide : 0 < 1536) hXQ1536 hXFSum' hQSmall.2.2 _)
            ((Nat.div_le_div_right (hXF_le xIn k s b hk hR)).trans hdiv)
        · exact wCost_mono_rem
            (wCost_zero_of_queriesIn A hwtExtraZero R.finish
              (hQInConj R.finish hQLeft.2.2 hnoP) _)
            (Nat.zero_le _)
      · exact wCost_mono_rem
          (wCost_wireEval_le_comp_queries_on A hwtGameLe R.finish hQLeft.2.2 _)
          hQF.2.2.2

end GenericDynamicFsPhaseClosers

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore
