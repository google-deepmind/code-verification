/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
public import Computational.Proofs.ReductionDsl.FsAtomicBundles -- proof-setup: allow-public-import hybOpMacro
public import Computational.Proofs.ReductionDsl.FsAtomicMacros -- proof-setup: allow-public-import PureMacroBundle, compilePureComp, compilePureExpr
public import Computational.Proofs.ReductionDsl.FsAtomicOps -- proof-setup: allow-public-import signalEncodeSerOnlyExpr
public import Computational.Proofs.ReductionDsl.MacroLift -- proof-setup: allow-public-import Comp.renameM, Expr.renameM, liftRen
public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import Comp.inlR, Iface.addRest, OpQTbl, RestQ, SampQTbl, TEmbed
public import Computational.Proofs.ReductionDsl.OpQuerySess -- proof-setup: allow-public-import fsTbl, noStbl
public import Computational.Proofs.WordRAM.Compile.CompCompile -- proof-setup: allow-public-import CompXB, ExtCodeC, GenOKC
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueriesIn
public import Computational.Proofs.WordRAM.Compile.ExprCompile -- proof-setup: allow-public-import ExtCode, Gen, exprExtra, loopX
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import CompMapCfmCode, QueryCode, SampCode, asmExtCodeC
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA -- proof-setup: allow-public-import GsuppFiniteAll
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import AnsPred, EnvFitsW, ValFitsW, exprFitsW, gsupp, opFitsK
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import SampFn, reSampC
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt -- proof-setup: allow-public-import WCost
public import Computational.Proofs.WordRAM.Form1.RestrictSupport -- proof-setup: allow-public-import supportWhere
public import Computational.Proofs.WordRAM.Native.PqLay -- proof-setup: allow-public-import aEnc
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import GenClampOKC
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim -- proof-setup: allow-public-import multiMacroBundleExt, swOpMacroExt
public import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
public import Computational.Proofs.WordRAM.Session.ElimDynTransferEval -- proof-setup: allow-public-import PureOpEmb
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK -- proof-setup: allow-public-import SessOK, envHd
public import Computational.Proofs.WordRAM.Session.FsAssembly -- proof-setup: allow-public-import fsPadIface, fsTblAdv
public import Computational.Proofs.WordRAM.Session.FsIterSum -- proof-setup: allow-public-import CompXBSum, iterSum, iterSum_const
public import Computational.Proofs.WordRAM.Session.FsReSamp -- proof-setup: allow-public-import slotOtccaTargetIfaceR
public import Computational.Proofs.WordRAM.Session.FsSim2Base
public import Computational.Proofs.WordRAM.Session.FsSimBase
public import Computational.Proofs.WordRAM.Session.FsSimSlotBase
public import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst -- proof-setup: allow-public-import exprNoOp, srcExprN, srcTightCN, srcTightEN, swOpB, tightCN
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import sessQueryMaxSlot, sessSendMaxSlot
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMCore
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.PubCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.Spec.SortCodec
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimLSaltInst
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
import Computational.Proofs.WordRAM.Session.FsSimSlotOps
import Computational.Proofs.WordRAM.Session.FsSimSlotStep
import Computational.Proofs.WordRAM.Session.FsSimW
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Computational.Proofs.WordRAM.Session.WireTransport
import Computational.Proofs.IntermediateSpecs.Session.BoundsNative
import Mathlib.Data.Nat.Log

/-!
# Shared Slice `s2` Core Algebra (`exactXSum`, `WCost / D`, `noLIds`, `tightEN`, Macro Bounds) (`AutoSessBankedS2Core`)

**Not trusted.** Shard-internal reusable core consolidating duplicated proof infrastructure across
`BankedSessionSpecsS2Adv1*` and `BankedSessionSpecsS2TwoStage*`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length encode_unit_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (chainGenExpr_size exprCostBoundUB exprWkTop1_size hybHandlePreC_cost_le hybOpCU hybOpMacro_cost_le hybOpMacro_size_le hybResumeC_cost_le lHeaderExpr_size multiQC multiQueryMacro_cost_le multiSC multiSampMacro_cost_le saltOfSlotAdExpr_size signalEncodeSerOnlyExpr_size)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsCostedRedsInst fsLSaltRedAtomic fsLWireRedAtomic fsMultiRedAtomic fsMultiRedAuthAtomic fsPubRedAtomic fsSlotSaltRedAtomic fsSlotWireRedAtomic hybBaseTy hybOpMacro lSaltMacroBundle lWireMacroBundle multiMacroBundle pubMacroBundle slotSwMacroBundle swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compCostBound compWkTop1 compilePureComp compilePureExpr compilePureRed compilePureTwoStageRed exprCostBound mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 fitPlainExpr idKeyLitExpr lHeaderExpr lIdsExpr lPubOfExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl TEmbed WireBij guardQ inlRed liftC liftC_cost_le_add liftE liftE_cost_le_add liftRed ovC ovE ovG postC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padPrimBij padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl ptEncTbl symIn symTbl)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC GenCanonCF WireQDom compQFit_of_queriesIn ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso wireQDom_bind_iff wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes fmax wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL SmallF SmallP smallP_append wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW compileComp_genW_op exprOpW redOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR bits_le_of_lt_two_pow compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPost desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueriesIn.mono queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompIter (codeIter fits_iter iterDec iterDec_length iterInit iterInit_length wireEval_iter)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compEMF_extL compEMF_extOKOn_opB compEMF_extR compEMF_extWOp_K compLitK compMFOpB compMFTbl compMFTbl_bnd_K compSz loopBase_extR')
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase compilePhase_length phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG GuardedQueriesWithin PhaseOKG compQFit compileRedB compileRedB_tFin compileRedB_tInit compileRedB_tStep desSerOKG_of_desSerOK phaseOKG_of_genOKC run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr simulateQ_ansGuard_run_q)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid pre_of_mid straight_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast codeLet compileExpr exprExtra exprLen exprReq foldrX gen_leaf loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode QueryL QueryR QueryW SampCode SampCodeOK asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok concreteExtCodeC concreteExtCodeC_extLC concreteExtCodeC_extRC concreteExtCodeC_extWC)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extL withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr Slots ValFitsW ansGuard exprFitsW gsupp guardRun numRegs opFitsK regFp regHp wireCoins wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_inlR compOps_liftC compOps_renameM exprOps_renameM queriesIn_liftC queriesIn_renameM redOps_inlRed redOps_liftRed redQueriesIn_inlRed redQueriesIn_liftRed)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navStep navSteps rC rD rI rN rONE rR rSB rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK Repr_valFitsW regC regLen regOut regSt regT regX stStoreCode)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc ramLoad_time support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.Prims (execs loadSlot storeSlot straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPre envHead envHead_cons framePre_head qEnc qSeg1 qSeg1_exec qSeg1_length qSeg1_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N queryTailN)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK CompOKG CompOKGAt CompOKG_ret JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC bind_keyK fits_bind)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT SerNatOKPT.toSerNatOKP)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCHT GenOKCHT.toGenOKC)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le encode_vector_const_length)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le packBits_spec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_map_iff wCost_mono wCost_pure wCost_where_iff)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin answersInQ_implWhere ramRunPhase_where_queries_le shortAnsAt_wireIso_iff supportWhere_wireIso_subset wireQueriesWithin_map_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere mem_supportWhere_bind specWhere supportWhere supportWhere_eq_support_simulateQ supportWhere_pure)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_fsG_domain lawful_fsPubG_domain lawful_primAdd_domain lawful_publicKey lawful_saltPrfG_domain lawful_slotG_domain lawful_wireG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound primCallWords stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.Code (blobLen loopC putBit putBit_length rdBit rdBit_length wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesI (NScratch)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nserBase nserBool nserNat nserOpt nserPrefixed nserProd nserSum nserUnit nwSerCode nwSerCode_length nwSerPost nwSerPre nwSer_serFOK serKeepN_regFp_regQ wrConstSeq wrConstSeq_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadPubCod_adm sLay_lct_layEnc saltPrfCod_adm sessCodIn sessCodLay sessCodLay_layEnc sessCodTy sessPrimAdd_encode_inl sessPrimAdd_encode_inr slotOtccaCod_adm wireOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf ptBitsOf_spec sLayPt sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_time_le flatTimeConst fsaeadPubChalSer fsaeadPubChalSer_bits_inr layNoNatTag prefixedFlatSer ptEncDomSer ptEncDomSer_bits regQ_ge13 sEnc_eq_aEnc saltPrfChalSer saltPrfChalSer_bits_inr sessDomIn sessDomSer sessDomSer_bits_add sessDomTy sessDom_tyFlat sessOpFlat sessOpTagBits sessOpTagBits_eq slotOtccaChalSer slotOtccaChalSer_bits_inr symOpDomSer symOpDomSer_bits tyFlat tyFlat_noTbl valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto queryCfg queryOK)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.singleton)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (div_add_div_le foldML_append_singleton iterM_add list_map_div_sum_le mem_gsupp_bind_of_mem mem_gsupp_pure_self mul_div_le_div_mul wCost_bind_add wCost_bind_gsupp wCost_mono_rem wCost_wireCoins_zero wCost_wireEval_le_comp_queries)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (GenClampOKC GenClampOKC.mono_X NoChalInLoops QueryCodeClampOKOn clampImplWhere clampWire compClampOKG_of_compOKG_noChal concreteCompileComp_clampOKOn desSerOKG_clamped_wCost_ramRunPhase_q genClamp_bind genClamp_caseOpt genClamp_caseSum genClamp_ite genClamp_queryAt guardedQueriesWithin_clampWire_of_wireQDom phase3_sim_eq phaseOKG_wCost_ramRunPhase_q primCallWords_le_div sessAllPrimCap simulateQ_implWhere_clampWire_eq splitQWithin_restrictAnsAt_iff_wCost3 wCost_evalRAMPhase_iff wCost_evalRAMPhase_wireIso wtStageExtra wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.DynIdBase (DynIdOp IdsT PureOpLift appendEnv botVar defaultIdKey defaultIdOf dynExtOps dynIdKeyE dynInTy dynLIdsExpr dynPartyIdKeyE elimDynComp elimDynExpr elimDynRed elimDynRed2 instDynComp instDynExpr instDynRed2 liftC_elimDynComp_queries_eq liftStaticC liftStaticE noLIdsC noLIdsE prependIdsRed pureOpLiftFs qFree_elimDynExpr_eq queriesIn_elimDynComp ren2 ren3 ren4 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed dynFsPubRed_redOps)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt aeadRDecExprExt aeadREncExprExt dynFsLSaltRed dynFsLSaltRedExt dynFsLSaltRedR_ops dynFsLWireRed dynFsLWireRedExt dynFsLWireRedR_ops0 dynFsLWireRedR_safeAt dynFsMultiRed dynFsMultiRedAuth dynFsMultiRedAuthExt dynFsMultiRedAuthExt_inst_fs dynFsMultiRedAuthR_ops dynFsMultiRedExt dynFsMultiRedExt_inst_fs dynFsMultiRedR_ops dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotSaltRedR_ops dynFsSlotWireRed dynFsSlotWireRedExt dynFsSlotWireRedR_ops fsLSaltRedAtomicExt fsLWireRedAtomicExt fsMultiRedAtomicExt fsMultiRedAuthAtomicExt fsSlotSaltRedAtomicExt fsSlotWireRedAtomicExt hybOpMacroExt lSaltMacroBundleExt lWireMacroBundleExt liftStaticRed multiMacroBundleExt slotSwMacroBundleExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp exactX_liftE_elimDynExpr_le exprExtra_elimDynExpr_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (bdd_fold_local compFitsW_inlR_iff compFitsW_renameM_iff cons_appendEnv cost_inlR env_get_succ env_get_zero exprExtra_renameM_eq gsupp_inlR_eq nat_sSup_le reSampC_elimDynComp reSampC_instDynComp reSampC_renameM reSampR2_elimDynRed2 reSampR2_instDynRed2 unpadEC wireEval_consume_mk_append wireEval_consume_p_append wireEval_lift1_wk1 wireEval_lift1_wk1_append wireEval_lift2_wk2_append wireEval_renameM_eq wireEval_wk1)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb cost_liftC_elimDynComp_le emb_qFree_pure liftE_of_qFree maxLIdsC_eq_zero_of_noLIds maxLIdsE_eq_zero_of_noLIds pureOpEmbFs wireEval_liftC_elimDynComp_eq wireEval_liftE_elimDynExpr_eq)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampNat clampNat_eq_self layEnc_clampNat_length_le natLeavesLt_clampNat sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_desFOKN_clamp valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode finishPCN_caps flatSerLen flatSer_len_eq handlePCN_caps initPCN_caps nativeRC_pcCaps navCode_length navLen navStepsLen prefixedFlatSer_len_eq primW_codeQueryN sLayPtCapLen sLayPtDesLenCap_eq sLayPtDesLen_eq sLayPtPlainLen sessSmallOp sp_flatSer sp_phaseDesCode sp_prefixedFlatSer sp_sLayPtDesCode sp_sLayPtDesCodeCap)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsLiftRest1 fsLiftRest2 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN copyBitsFromBlob copyBitsFromBlob_length fin2PCN fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubTD fsPubTS fsPubXMax fsRatchetPreBitTSer fsRatchetPreBitTSer_bits_inl fsRatchetPreBitTSer_bits_inr fsSlotAnsCap fsSlotCC fsWireAnsCap fsaeadPubQC nativeRC2 prePCN resPCN saltPrfQC slotOtccaQC wireByte66Step wireByte66Step_length wireBytesVec66SerCode wireBytesVec66SerCode_length wireOtccaChalSerCode wireOtccaChalSerCode_length wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (BindQueryVar0 CompSafeAt ExtCode.sumInl PrimOKCOn QueryCodeOKAt compOps_compilePureComp compOps_reSampC compileExpr_sumInl_okOn fsAdvSampCode fsAdvSampCode_L fsAdvSampCode_R fsAdvSampCode_W fsAdvSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR fsOpB fsOpB0 fsPreOpB fsPreOpB0 fsPureOpB lWireAd66 lWireAd66_decode_encode redOps_compilePureRed redOps_reSampR sumInl_extL sumInl_extR sumInl_extWOp sumInl_gen_of_asmOn_ops)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum fsEMF_eq_fsEMF0 iterSum)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC liftC_compilePureComp_cost_le5 loopFreeE noOpE ovE_le_nine_mul_size postC_fsTbl)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI assoc6Code assoc6Val assoc6Val_fsPubQLOfQ assocSumCode_length assocSumVal encodeListBits flatNSer fsCrOptTSer fsPubQL fsPubQLOfQ fsPubQL_adm fsPubQL_layEnc fsPubRTSer fsRatchetQL fsRatchetQLOfQ fsRatchetQL_adm fsRatchetQL_layEnc fsRatchetRTSer fsRatchetRTSer_bits_arm0 fsRatchetRTSer_bits_arm1 fsRatchetRTSer_bits_arm2 fsRatchetRTSer_bits_arm3 fsRatchetRTSer_bits_inl_none nwTSerCode nwTSerCode_length ofNSerI oneStageGameCodecCode phaseDesAssoc6Code phaseDesAssoc6Len phaseDesCode phaseDesLen singlePhaseCodecCode slotQ_adm slotQ_layEnc slotRTSer sumL6 sumR6 tserList tserListPre tserListStep tserOpt tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn fsaeadPubTargetIfaceR fsaeadPubWireSurjR liftC_reSampC_cost saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compNodes_inlR compNodes_reSampC')
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch cBranches cDepth cDepth_compilePureComp_le_branches cDepth_inlR cDepth_liftC_le cDepth_reSampC cDepth_renameM compReq_asm_le_cDepth compXB_le_dynX_of_fsOpB eBranches eBranches_pos eDepth eDepth_pos eDepth_renameM fits_hmax_fsRatchetDelta fits_of_lt_2pow64 fsQ_lt_pow31 fsRatchetDelta fsRatchetPreBitTSer_tS_ok fsRatchetRTSer_decR_eq fsRatchetRTSer_tS_ok fsTbl_postE_eDepth_le inOK_fsHB_of_le mem_gsupp_query_iff)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybHsOK HybPrePost HybReach1 HybReach2 HybReachP HybSlotOK HybStT anyInTransitE_ok challengeBody_compXBSum corruptReceiverResumeBody_ok corruptSenderBody_ok findInTransitE_ok genUpToC_ok hybChDoneC_ok hybCompOK hybExprOK hybHandlePostC_ok hybHandlePreC_ok hybResumeC_ok hyb_reachOK2QYT liftC_bind_hyb_ok liftC_callC_noOpE_ok liftC_caseOpt_hyb_ok liftC_ite_hyb_ok liftC_ret_hyb_ok liftC_ret_noOpE_hyb_ok liftE_caseOpt_hyb_ok liftE_compileOp_ok liftE_noOpE_hyb_ok mkHybMacroBundle multiInit_ok op_aeadDec_ok op_eqM_ok otSpecialDecC_ok otSpecialEncC_ok otSpecialEncC_sum prependNewSkippedBody_ok slotQueryM slotQueryOps slotSampL slotSampOps slotSampleIdeal_ok slotSampleIdeal_sum transmitBody_compXBSum valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fig8PubAdBound Fs2LiftKit SlotAdBound WireSaltCtBound fig8PubAdBound_mono fig8PubAdBound_of_enc_len liftC_noStbl_renameM pubQIn_challenge pubQIn_deliver pubQIn_inject pubQIn_transmit qFree_renameM slotLiftKit slotLiftKit_queryDec_ok slotLiftKit_queryEnc_ok valFitsW_bv256 wireSaltCtBound_mono)
open Computational.Proofs.WordRAM.Session.FsSimBase (blockAt_rc2_cd_des blockAt_rc2_cd_ser blockAt_rc2_fin_des blockAt_rc2_fin_ser blockAt_rc2_init_des blockAt_rc2_init_ser blockAt_rc2_post_des blockAt_rc2_post_ser blockAt_rc2_pre_des blockAt_rc2_pre_ser blockAt_rc2_res_des blockAt_rc2_res_ser desSerOKG_cdN desSerOKG_fin2N desSerOKG_preN desSerOKG_resN flatDesConst fsCovPrimAns fsPubG_sigma_split fsPubPadA fsPure_extOK35 fsSaltPadA fsSlotPadA fsWirePadA fsaeadPubQC_ok fsaeadPub_ans_layEnc padDomCodec padPairCodec padWireAnsA redQueriesIn2_liftRestRed2_isLeft redQueriesIn_liftRestRed_isLeft sLayPt_desFOKN_flat saltPrfG_sigma_split saltPrf_ans_layEnc slotG_sigma_split slotOtcca_ans_layEnc wireG_sigma_split wireOtccaChalSerCode_serFOK wireOtccaChalTSer wireOtccaQC_okAt wireOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps (slotLiftE_signalMsgEncode)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (fits_bytes_of_len fits_of_lt_2p64 fits_opFitsK_of_headroom fsEMF_extR7 fsTbl_postE_nodes slotE slotE_opX_le slotLiftE slotSiteD)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (idKeyLitExpr_ok qFree_idKeyLitExpr slotLiftE_letE_eq slotLiftE_ret_of_qFree)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (compNodes_liftC_le_tightCN exprNoOp exprNodes_renameM' slotSwQB slotSwQueryMacro_tightCN_le slotSwSB slotSwSampMacro_tightCN_le srcExprN srcTightCN srcTightEN swOpB swOpMacro_exprNodes_le swOpMacro_tightEN_le swOpN tightCN tightCN_compilePureComp_le tightCN_reSampC tightCN_renameM tightEN tightENP tightENP_fst_le tightENP_renameM)
open Computational.Proofs.WordRAM.Session.FsSimW (ReachOK2QYT)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsPubAnsCap fits_fsSlotAnsCap fits_fsWireAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fig8PubAdOfV_fig8PubAdV fsaeadPubWireBij saltPrfWireBij slotAdOfV_slotAdV slotOtccaWireBij wireOtccaSurj wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt sessQueryMaxSlot sessSendMaxSlot)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length encode_pair_length)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser desSerOKG_finishN desSerOKG_handleN desSerOK_initN finishPCN handlePCN initPCN nativeRC sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj WireSurj sLiftOfQ_toQ_inr sLiftOfQ_toQ_ptag)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open CryptoGames (Party)
open CryptoGames.AEAD.Costed (lctTy saltWireOps saltWireSig slotAdTy wireTagTy)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Costed (FSort fsStateSampleSort ratchetCodec ratchetQ ratchetR)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE anyUncompInTransitBody anyUncompInTransitE appendKcE beqBoolE callC callE chainFromBody chainFromC challengeBody challsContainsBody challsContainsE corruptReceiverDBody corruptReceiverResumeBody corruptSenderBody decIdxBody deliverBody encIdxBody eqAdE eqCE eqME findInTransitBody findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls hsCorrAt hsCorrKey hsEnded hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin hybChDoneC hybFinishAuthC hybFinishC hybHandlePostC hybHandlePreC hybResumeC initHSE injectBody isCompromisedBody isCompromisedE isSomeE maxNatE mkHS multiRedAuthProg multiRedProg orE otSpecialDecC otSpecialEncC prependNewSkippedBody prgGenE recAd recCt recIdx recMatchesE recMsg receiveBody removeFromTransitBody removeFromTransitE revealBody senderKeyBody skippedContainsE skippedRemoveBody skippedRemoveE stTy transmitBody withKcE withSkippedE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (idealSamplers otccaIface)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (dummyKey lAeadR lChainPRG lIdeal)
open CryptoGames.Ratchet.LibsignalInst.Costed (chalOptTy chalPairTy eqChalSomeE eqSaltE lSaltDecC lSaltEncC lSaltRedProg saltOfE saltRedStTy)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN idsOf ratchetCostBudgetN ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (instBitCodecX25519PtAbstract instInhabitedX25519PtAbstract saltPrfAnsBudget sessionWireMin)
open CryptoVerification.E2E.RAM (FsG FsPubG PtPrfG SaltPrfG SessPrimArgs SlotG WireG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMCfg RAMCond RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum evalRAMPhase natToBits packBits ramCanonQueriesWhere ramInstrPreCost ramLoad ramProgramBits ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open MainSecurity.RAMBound (nativeWire ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec Iface OTCCATag Ops PK PlainT PtT Sig SigCodec TwoStageCostedReduction Ty U32 U64 U8 UniformSamplerTag Var anyML atomicFsOps atomicPureOps atomicSig bits consumeFirstML derivedMsgKeysT emptyOps extractPtPrfBaseIface fig8HdrT fig8PubAdOfV fig8PubAdT fig8PubAdV findML foldML fsRecvStT fsRrT fsSendStT fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec get_liftRen iterM lctOfV lctT lctV liftRen lpubT mapML one_le_bits saltPrfTargetIface signalParsedT slotAdOfV slotAdT slotAdV slotOtccaCodec slotOtccaTargetIface toLEBytes unifSamplers wireOtccaTargetIface wireSaltCtOfV wireSaltCtT wireSaltCtV wireSignalHdrT)
open SessionPrim (SessOp curveOpList grpOpList instBitCodecSessCod sessPrimSpec spqrOpList symOpList)

namespace Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core

/-! ## §1. `exactXSum`, `noIterC`, `exactXSum_liftC_elimDynComp_noLIds_le`, & `Comp.queries` -/

@[expose] noncomputable def exactXSum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → ℕ
  | _, _, .ret e, ρ => exprExtra E e ρ
  | _, _, .bind c k, ρ =>
      exactXSum A E EC c ρ +
        sSup ((fun x => exactXSum A E EC k (.cons x ρ)) '' gsupp I A (wireEval c ρ))
  | _, _, .ite b c d, ρ =>
      exprExtra E b ρ + if b.eval ρ then exactXSum A E EC c ρ else exactXSum A E EC d ρ
  | _, _, .caseOpt e n s, ρ =>
      exprExtra E e ρ +
        Option.elim (e.eval ρ) (exactXSum A E EC n ρ) (fun v => exactXSum A E EC s (.cons v ρ))
  | _, _, .caseSum e l r, ρ =>
      exprExtra E e ρ +
        Sum.elim (fun a => exactXSum A E EC l (.cons a ρ))
          (fun b => exactXSum A E EC r (.cons b ρ)) (e.eval ρ)
  | _, _, .sample s e, ρ => exprExtra E e ρ + EC.sampX s (e.eval ρ)
  | _, _, .query g e, ρ => exprExtra E e ρ + EC.queryX g (e.eval ρ)
  | _, _, .iter n e body, ρ =>
      exprExtra E e ρ +
        iterSum (fun k => sSup {v | ∃ a ∈ gsupp I A
          (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
          v = exactXSum A E EC body (.cons a ρ)}) n
  | _, _, .findM K l p, ρ =>
      exprExtra E l ρ + loopX K (l.eval ρ) (fun x => exactXSum A E EC p (.cons x ρ))
  | _, _, .anyM K l p, ρ =>
      exprExtra E l ρ + loopX K (l.eval ρ) (fun x => exactXSum A E EC p (.cons x ρ))
  | _, _, .mapM K l f, ρ =>
      exprExtra E l ρ + loopX K (l.eval ρ) (fun x => exactXSum A E EC f (.cons x ρ))
  | _, _, .consumeFirstM K l p mk, ρ =>
      exprExtra E l ρ +
        loopX K (l.eval ρ) (fun x => exactXSum A E EC p (.cons x ρ) + exprExtra E mk (.cons x ρ))
  | _, _, .foldM K l z f, ρ =>
      exprExtra E l ρ + exprExtra E z ρ +
        K * sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
          ∃ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)),
          v = exactXSum A E EC f (.cons x (.cons acc ρ))}

theorem iterSum_mono_local {f g : ℕ → ℕ} :
    ∀ n, (∀ k < n, f k ≤ g k) → iterSum f n ≤ iterSum g n
  | 0, _ => le_rfl
  | n + 1, h => by
      have ih := iterSum_mono_local n (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have hn := h n (Nat.lt_succ_self n)
      dsimp only [iterSum]; omega

theorem loopX_mono_local {α : Type} :
    ∀ (K : ℕ) (xs : List α) {f g : α → ℕ},
      (∀ x ∈ xs.take K, f x ≤ g x) → loopX K xs f ≤ loopX K xs g
  | 0, _, _, _, _ => le_rfl
  | _ + 1, [], _, _, _ => le_rfl
  | K + 1, x :: xs, f, g, h => by
      simp only [List.take_succ_cons] at h
      have hx := h x (List.mem_cons_self ..)
      have htl := loopX_mono_local K xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [loopX, List.take_succ_cons, List.map_cons, List.sum_cons] at htl ⊢
      omega

theorem compXBSum_exactXSum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} (hfin : GsuppFiniteAll I A)
    (E : ExtCode O) (EC : ExtCodeC O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      CompXBSum A E EC cm (exactXSum A E EC cm)
  | _, _, .ret e => .ret e _ fun _ => le_rfl
  | _, _, .bind c k =>
      .bind c k (exactXSum A E EC c) (exactXSum A E EC k) _
        (compXBSum_exactXSum hfin E EC c) (compXBSum_exactXSum hfin E EC k) fun ρ =>
          ⟨Nat.le_add_right _ _, fun x hx =>
            Nat.add_le_add_left
              (le_csSup ((hfin (wireEval c ρ)).image (fun y => exactXSum A E EC k (.cons y ρ))).bddAbove
                ⟨x, hx, rfl⟩) _⟩
  | _, _, .ite b c d =>
      .ite b c d _ _ _ (compXBSum_exactXSum hfin E EC c) (compXBSum_exactXSum hfin E EC d)
        fun _ => le_rfl
  | _, _, .caseOpt e n s =>
      .caseOpt e n s _ _ _ (compXBSum_exactXSum hfin E EC n) (compXBSum_exactXSum hfin E EC s)
        fun _ => le_rfl
  | _, _, .caseSum e l r =>
      .caseSum e l r _ _ _ (compXBSum_exactXSum hfin E EC l) (compXBSum_exactXSum hfin E EC r)
        fun _ => le_rfl
  | _, _, .sample s e => .sample s e _ fun _ => le_rfl
  | _, _, .query g e => .query g e _ fun _ => le_rfl
  | _, _, .iter n e body =>
      .iterSum n e body (exactXSum A E EC body)
        (fun k ρ => sSup {v | ∃ a ∈ gsupp I A
          (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
          v = exactXSum A E EC body (.cons a ρ)})
        _
        (compXBSum_exactXSum hfin E EC body)
        (fun ρ k _ a ha => by
          have hbdd : BddAbove {v | ∃ a' ∈ gsupp I A
              (iterM (fun a' => wireEval body (.cons a' ρ)) k (e.eval ρ)),
              v = exactXSum A E EC body (.cons a' ρ)} := by
            refine ((hfin (iterM (fun a' => wireEval body (.cons a' ρ)) k (e.eval ρ))).image
              (fun a' => exactXSum A E EC body (.cons a' ρ))).bddAbove.mono ?_
            rintro _ ⟨a', ha', rfl⟩; exact ⟨a', ha', rfl⟩
          exact le_csSup hbdd ⟨a, ha, rfl⟩)
        fun _ => le_rfl
  | _, _, .findM K l p => .findM K l p _ _ (compXBSum_exactXSum hfin E EC p) fun _ => le_rfl
  | _, _, .anyM K l p => .anyM K l p _ _ (compXBSum_exactXSum hfin E EC p) fun _ => le_rfl
  | _, _, .mapM K l f => .mapM K l f _ _ (compXBSum_exactXSum hfin E EC f) fun _ => le_rfl
  | _, _, .consumeFirstM K l p mk =>
      .consumeFirstM K l p mk _ _ (compXBSum_exactXSum hfin E EC p) fun _ => le_rfl
  | _, _, .foldM K l z f =>
      .foldM K l z f _ _ _ (compXBSum_exactXSum hfin E EC f)
        (fun ρ k hk x hx acc ha =>
          le_csSup
            (bdd_fold_local K ((l.eval ρ).take K)
              (fun j => gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
                (z.eval ρ) ((l.eval ρ).take j)))
              (fun x acc => exactXSum A E EC f (.cons x (.cons acc ρ)))
              (fun _ => hfin _))
            ⟨k, hk, x, hx, acc, ha, rfl⟩)
        fun _ => le_rfl

theorem exactXSum_le_of_compXBSum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXBSum A E EC cm X) :
    ∀ ρ, exactXSum A E EC cm ρ ≤ X ρ := by
  induction hX with
  | ret _ _ h => exact h
  | bind c k Xc Xk X _ _ h ihc ihk =>
      intro ρ
      dsimp only [exactXSum]
      have hc : exactXSum A E EC c ρ ≤ X ρ := (ihc ρ).trans (h ρ).1
      have hsup : sSup ((fun x => exactXSum A E EC k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤
          X ρ - exactXSum A E EC c ρ := by
        refine nat_sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        have h1 := ihc ρ; have h2 := ihk (.cons x ρ); have h3 := (h ρ).2 x hx
        dsimp only; omega
      omega
  | ite b _ _ _ _ _ _ _ h ihc ihd =>
      intro ρ; dsimp only [exactXSum]
      split_ifs with hb
      · exact (Nat.add_le_add_left (ihc ρ) _).trans (by simpa [hb] using h ρ)
      · exact (Nat.add_le_add_left (ihd ρ) _).trans (by simpa [hb] using h ρ)
  | caseOpt e _ _ _ _ _ _ _ h ihn ihs =>
      intro ρ; dsimp only [exactXSum]
      have h0 := h ρ
      cases he : e.eval ρ with
      | none => simp only [he, Option.elim_none] at h0 ⊢; exact (Nat.add_le_add_left (ihn ρ) _).trans h0
      | some v =>
          simp only [he, Option.elim_some] at h0 ⊢
          exact (Nat.add_le_add_left (ihs (.cons v ρ)) _).trans h0
  | caseSum e _ _ _ _ _ _ _ h ihl ihr =>
      intro ρ; dsimp only [exactXSum]
      have h0 := h ρ
      cases he : e.eval ρ with
      | inl a => simp only [he, Sum.elim_inl] at h0 ⊢; exact (Nat.add_le_add_left (ihl (.cons a ρ)) _).trans h0
      | inr b => simp only [he, Sum.elim_inr] at h0 ⊢; exact (Nat.add_le_add_left (ihr (.cons b ρ)) _).trans h0
  | sample _ _ _ h => exact h
  | query _ _ _ h => exact h
  | iterSum n e body Xb Y X _ hY h ihb =>
      intro ρ; dsimp only [exactXSum]
      refine (Nat.add_le_add_left (iterSum_mono_local n fun k hk => ?_) _).trans (h ρ)
      refine nat_sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (ihb (.cons a ρ)).trans (hY ρ k hk a ha)
  | findM K l _ _ _ _ h ihp =>
      intro ρ; dsimp only [exactXSum]
      exact (Nat.add_le_add_left (loopX_mono_local K (l.eval ρ) fun x _ => ihp (.cons x ρ)) _).trans (h ρ)
  | anyM K l _ _ _ _ h ihp =>
      intro ρ; dsimp only [exactXSum]
      exact (Nat.add_le_add_left (loopX_mono_local K (l.eval ρ) fun x _ => ihp (.cons x ρ)) _).trans (h ρ)
  | mapM K l _ _ _ _ h ihf =>
      intro ρ; dsimp only [exactXSum]
      exact (Nat.add_le_add_left (loopX_mono_local K (l.eval ρ) fun x _ => ihf (.cons x ρ)) _).trans (h ρ)
  | consumeFirstM K l _ mk _ _ _ h ihp =>
      intro ρ; dsimp only [exactXSum]
      refine (Nat.add_le_add_left (loopX_mono_local K (l.eval ρ) fun x _ => ?_) _).trans (h ρ)
      exact Nat.add_le_add_right (ihp (.cons x ρ)) _
  | foldM K l z f Xf Y X _ hY h ihf =>
      intro ρ; dsimp only [exactXSum]
      have hsup : sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
          ∃ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)),
          v = exactXSum A E EC f (.cons x (.cons acc ρ))} ≤ Y ρ := by
        refine nat_sSup_le ?_
        rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
        exact (ihf (.cons x (.cons acc ρ))).trans (hY ρ k hk x hx acc ha)
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left K hsup) _).trans (h ρ)

@[expose] def noIterC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noIterC c && noIterC k
  | _, _, .iter _ _ _ => false
  | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _
  | _, _, .foldM _ _ _ b => noIterC b

theorem noIterC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      noIterC (c.renameM ξ) = noIterC c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ | _, _, _, _, .iter _ _ _ => rfl
  | _, _, ξ, _, .bind c k | _, _, ξ, _, .ite _ c k => by
      simp only [Comp.renameM, noIterC, noIterC_renameM ξ c, noIterC_renameM _ k]
  | _, _, ξ, _, .caseOpt _ c k => by
      simp only [Comp.renameM, noIterC, noIterC_renameM ξ c, noIterC_renameM (liftRen ξ) k]
  | _, _, ξ, _, .caseSum _ c k => by
      simp only [Comp.renameM, noIterC, noIterC_renameM (liftRen ξ) c, noIterC_renameM (liftRen ξ) k]
  | _, _, ξ, _, .findM _ _ b | _, _, ξ, _, .anyM _ _ b | _, _, ξ, _, .mapM _ _ b
  | _, _, ξ, _, .consumeFirstM _ _ b _ => by
      simp only [Comp.renameM, noIterC, noIterC_renameM (liftRen ξ) b]
  | _, _, ξ, _, .foldM _ _ _ b => by
      simp only [Comp.renameM, noIterC, noIterC_renameM (liftRen (liftRen ξ)) b]

theorem noIterC_guardQ {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S T} {Emb : TEmbed T T'} (tbl : OpQTbl O T')
    {stbl : SampQTbl I T'} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (c : Comp O (withOpQ I Emb tbl stbl) Γ t) (hc : noIterC c = true) :
    noIterC (guardQ tbl e c) = true := by
  unfold guardQ; split_ifs <;> [rfl; exact hc]

theorem noIterC_liftE {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      noIterC (liftE I Emb tbl stbl e) = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      exact noIterC_guardQ tbl _ _ (by simp [noIterC, ih])
  | letE a b iha ihb =>
      exact noIterC_guardQ tbl _ _ (by simp [noIterC, iha, ihb])
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      exact noIterC_guardQ tbl _ _ (by simp [noIterC, Comp.wk1, noIterC_renameM, iha, ihb])
  | ite c a b ihc iha ihb =>
      exact noIterC_guardQ tbl _ _ (by simp [noIterC, Comp.wk1, noIterC_renameM, ihc, iha, ihb])
  | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
      exact noIterC_guardQ tbl _ _ (by simp [noIterC, Comp.wk1, noIterC_renameM, ihc, iha, ihb])
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      exact noIterC_guardQ tbl _ _ (by simp [noIterC, noIterC_renameM, iha, ihb])
  | foldrB _ a b c iha ihb ihc =>
      exact noIterC_guardQ tbl _ _
        (by simp [noIterC, Comp.wk2, noIterC_renameM, iha, ihb, ihc])
  | tset c a b ihc iha ihb =>
      exact noIterC_guardQ tbl _ _
        (by simp [noIterC, Comp.wk1, Comp.wk2, noIterC_renameM, ihc, iha, ihb])
  | op o a iha =>
      dsimp only [liftE]
      split_ifs
      · simp [noIterC, iha]
      · exact noIterC_guardQ tbl _ _ (by simp [noIterC, iha])

theorem exactXSum_eq_exactX_of_noIter {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      noIterC c = true → ∀ ρ, exactXSum A E EC c ρ = exactX A E EC c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .iter _ _ _, h, _ => Bool.noConfusion h
  | _, _, .bind c k, h, ρ => by
      simp only [noIterC, Bool.and_eq_true] at h
      dsimp only [exactXSum, exactX]
      rw [exactXSum_eq_exactX_of_noIter A E EC c h.1 ρ]
      congr 1; congr 1; ext v; simp only [Set.mem_image]
      exact exists_congr fun x => and_congr_right fun _ =>
        by rw [exactXSum_eq_exactX_of_noIter A E EC k h.2 (.cons x ρ)]
  | _, _, .ite b c d, h, ρ => by
      simp only [noIterC, Bool.and_eq_true] at h
      dsimp only [exactXSum, exactX]
      split_ifs <;>
        simp [exactXSum_eq_exactX_of_noIter A E EC c h.1 ρ,
          exactXSum_eq_exactX_of_noIter A E EC d h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [noIterC, Bool.and_eq_true] at h
      dsimp only [exactXSum, exactX]
      cases e.eval ρ <;>
        simp [exactXSum_eq_exactX_of_noIter A E EC n h.1 ρ,
          exactXSum_eq_exactX_of_noIter A E EC s h.2]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [noIterC, Bool.and_eq_true] at h
      dsimp only [exactXSum, exactX]
      cases e.eval ρ <;>
        simp [exactXSum_eq_exactX_of_noIter A E EC l h.1,
          exactXSum_eq_exactX_of_noIter A E EC r h.2]
  | _, _, .findM _ _ b, h, ρ | _, _, .anyM _ _ b, h, ρ | _, _, .mapM _ _ b, h, ρ => by
      dsimp only [exactXSum, exactX]
      congr 1; congr 1; funext x
      exact exactXSum_eq_exactX_of_noIter A E EC b h (.cons x ρ)
  | _, _, .consumeFirstM _ _ b _, h, ρ => by
      dsimp only [exactXSum, exactX]
      congr 1; congr 1; funext x
      rw [exactXSum_eq_exactX_of_noIter A E EC b h (.cons x ρ)]
  | _, _, .foldM _ _ _ b, h, ρ => by
      dsimp only [exactXSum, exactX]
      congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred]
      exact exists_congr fun k => and_congr_right fun _ =>
        exists_congr fun x => and_congr_right fun _ =>
          exists_congr fun acc => and_congr_right fun _ =>
            by rw [exactXSum_eq_exactX_of_noIter A E EC b h (.cons x (.cons acc ρ))]

theorem exactXSum_renameM_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t)
      {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      exactXSum A E EC (c.renameM ξ) ρ₂ = exactXSum A E EC c ρ₁ := by
  intro Γ Δ ξ t c
  induction c generalizing Δ with
  | ret e => intro ρ₁ ρ₂ h; exact exprExtra_renameM_eq E e h
  | sample s e =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      rw [exprExtra_renameM_eq E e h, Expr.renameM_eval e h]
  | query g e =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      rw [exprExtra_renameM_eq E e h, Expr.renameM_eval e h]
  | bind c k ihc ihk =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      rw [ihc ξ h, wireEval_renameM_eq ξ c h]
      congr 1; congr 1; ext v; simp only [Set.mem_image]
      exact exists_congr fun x => and_congr_right fun _ => by rw [ihk (liftRen ξ) (get_liftRen h x)]
  | ite b c d ihc ihd =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      rw [exprExtra_renameM_eq E b h, Expr.renameM_eval b h]
      split_ifs <;> [exact congrArg (_ + ·) (ihc ξ h); exact congrArg (_ + ·) (ihd ξ h)]
  | caseOpt e n s ihn ihs =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      rw [exprExtra_renameM_eq E e h, Expr.renameM_eval e h]
      cases e.eval ρ₁ with
      | none => exact congrArg (_ + ·) (ihn ξ h)
      | some x => exact congrArg (_ + ·) (ihs (liftRen ξ) (get_liftRen h x))
  | caseSum e l r ihl ihr =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      rw [exprExtra_renameM_eq E e h, Expr.renameM_eval e h]
      cases e.eval ρ₁ with
      | inl x => exact congrArg (_ + ·) (ihl (liftRen ξ) (get_liftRen h x))
      | inr y => exact congrArg (_ + ·) (ihr (liftRen ξ) (get_liftRen h y))
  | iter n e body ih =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      have hbw : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ₂)) =
          fun a => wireEval body (.cons a ρ₁) :=
        funext fun a => wireEval_renameM_eq (liftRen ξ) body (get_liftRen h a)
      rw [exprExtra_renameM_eq E e h, Expr.renameM_eval e h, hbw]
      congr 1; congr 1; funext k; congr 1; ext v; simp only [Set.mem_ofPred]
      exact exists_congr fun a => and_congr_right fun _ => by rw [ih (liftRen ξ) (get_liftRen h a)]
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      rw [exprExtra_renameM_eq E l h, Expr.renameM_eval l h]
      congr 1; congr 1; funext x; exact ih (liftRen ξ) (get_liftRen h x)
  | consumeFirstM K l p mk ih =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      rw [exprExtra_renameM_eq E l h, Expr.renameM_eval l h]
      congr 1; congr 1; funext x
      rw [ih (liftRen ξ) (get_liftRen h x), exprExtra_renameM_eq E mk (get_liftRen h x)]
  | foldM K l z f ih =>
      intro ρ₁ ρ₂ h; dsimp only [Comp.renameM, exactXSum]
      have hfw : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ₂))) =
          fun x acc => wireEval f (.cons x (.cons acc ρ₁)) :=
        funext fun x => funext fun acc =>
          wireEval_renameM_eq (liftRen (liftRen ξ)) f (get_liftRen (get_liftRen h acc) x)
      rw [exprExtra_renameM_eq E l h, exprExtra_renameM_eq E z h,
        Expr.renameM_eval l h, Expr.renameM_eval z h, hfw]
      congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred]
      exact exists_congr fun k => and_congr_right fun _ =>
        exists_congr fun x => and_congr_right fun _ =>
          exists_congr fun acc => and_congr_right fun _ =>
            by rw [ih (liftRen (liftRen ξ)) (get_liftRen (get_liftRen h acc) x)]

theorem exactXSum_inlR_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (A : AnsPred (Iface.addRest I Rt))
    (E : ExtCode O) (EC : ExtCodeC O (Iface.addRest I Rt)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      exactXSum A E EC (Comp.inlR I Rt c) ρ =
        exactXSum (fun g x y => A (.inl g) x y) E (unpadEC I Rt EC) c ρ := by
  let A₀ : AnsPred I := fun g x y => A (.inl g) x y
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => intro _; rfl
  | bind c k ihc ihk =>
      intro ρ; dsimp only [Comp.inlR, exactXSum]
      rw [ihc ρ, gsupp_inlR_eq I Rt A c ρ]
      congr 1; congr 1; ext v; simp only [Set.mem_image]
      exact exists_congr fun x => and_congr_right fun _ => by rw [ihk (.cons x ρ)]
  | ite b _ _ ihc ihd =>
      intro ρ; dsimp only [Comp.inlR, exactXSum]; cases b.eval ρ <;> simp [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs =>
      intro ρ; dsimp only [Comp.inlR, exactXSum]; cases e.eval ρ <;> simp [ihn ρ, ihs]
  | caseSum e _ _ ihl ihr =>
      intro ρ; dsimp only [Comp.inlR, exactXSum]; cases e.eval ρ <;> simp [ihl, ihr]
  | iter n e body ih =>
      intro ρ; dsimp only [Comp.inlR, exactXSum]
      congr 1; congr 1; funext k
      have hgk : gsupp (Iface.addRest I Rt) A
          (iterM (fun a => wireEval (Comp.inlR I Rt body) (.cons a ρ)) k (e.eval ρ)) =
          gsupp I A₀ (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) := by
        simpa [Comp.inlR, wireEval] using gsupp_inlR_eq I Rt A (.iter k e body) ρ
      rw [hgk]; congr 1; ext v; simp only [Set.mem_ofPred]
      exact exists_congr fun a => and_congr_right fun _ => by rw [ih (.cons a ρ)]
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
      intro ρ; dsimp only [Comp.inlR, exactXSum]; congr 1; congr 1; funext x; exact ih (.cons x ρ)
  | consumeFirstM K l _ _ ih =>
      intro ρ; dsimp only [Comp.inlR, exactXSum]; congr 1; congr 1; funext x; rw [ih (.cons x ρ)]
  | foldM K l z body ih =>
      intro ρ; dsimp only [Comp.inlR, exactXSum]
      congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred]
      refine exists_congr fun k => and_congr_right fun _ =>
        exists_congr fun x => and_congr_right fun _ => ?_
      have hgk : gsupp (Iface.addRest I Rt) A
          (foldML (fun x acc => wireEval (Comp.inlR I Rt body) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) =
          gsupp I A₀ (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
        simpa [Comp.inlR, wireEval] using gsupp_inlR_eq I Rt A (.foldM k l z body) ρ
      rw [hgk]
      exact exists_congr fun acc => and_congr_right fun _ => by rw [ih (.cons x (.cons acc ρ))]

theorem exactXSum_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (hfin : GsuppFiniteAll I A) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ₁ Γ₂ : List (Ty S)} {u v : Ty S}
    (c₁ : Comp O I Γ₁ u) (c₂ : Comp O I Γ₂ u)
    (k₁ : Comp O I (u :: Γ₁) v) (k₂ : Comp O I (u :: Γ₂) v)
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (hw : wireEval c₁ ρ₁ = wireEval c₂ ρ₂)
    (hc : exactXSum A E EC c₁ ρ₁ ≤ exactXSum A E EC c₂ ρ₂)
    (hk : ∀ x ∈ gsupp I A (wireEval c₂ ρ₂),
      exactXSum A E EC k₁ (.cons x ρ₁) ≤ exactXSum A E EC k₂ (.cons x ρ₂)) :
    exactXSum A E EC (.bind c₁ k₁) ρ₁ ≤ exactXSum A E EC (.bind c₂ k₂) ρ₂ := by
  dsimp only [exactXSum]
  rw [hw]
  refine Nat.add_le_add hc (nat_sSup_le ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact (hk x hx).trans
    (le_csSup ((hfin (wireEval c₂ ρ₂)).image (fun y => exactXSum A E EC k₂ (.cons y ρ₂))).bddAbove
      ⟨x, hx, rfl⟩)

theorem exactXSum_liftE_noLIds_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (A : AnsPred (withOpQ I Emb tbl stbl)) (hfin : GsuppFiniteAll (withOpQ I Emb tbl stbl) A)
    (E : ExtCode O) (EC : ExtCodeC O (withOpQ I Emb tbl stbl))
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (hno : noLIdsE e = true) (ρ : Env Γ) :
    exactXSum A E EC (liftE I Emb tbl stbl (elimDynExpr L e))
        (appendEnv ρ (.cons (idA, idB) .nil)) ≤
      exactXSum A E EC (liftE I Emb tbl stbl (instDynExpr L idA idB e)) ρ := by
  rw [exactXSum_eq_exactX_of_noIter A E EC _ (noIterC_liftE I Emb tbl stbl _),
      exactXSum_eq_exactX_of_noIter A E EC _ (noIterC_liftE I Emb tbl stbl _)]
  have hle := exactX_liftE_elimDynExpr_le emb I Emb tbl stbl hTbl A hfin E EC idA idB e ρ
  rw [maxLIdsE_eq_zero_of_noLIds e hno, Nat.mul_zero, Nat.add_zero] at hle
  exact hle

theorem exprExtra_elimDynExpr_noLIds_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    (E : ExtCode O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (hno : noLIdsE e = true) (ρ : Env Γ) :
    exprExtra E (elimDynExpr L e) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
      exprExtra E (instDynExpr L idA idB e) ρ := by
  have hle := exprExtra_elimDynExpr_le emb E idA idB e ρ
  rw [maxLIdsE_eq_zero_of_noLIds e hno, Nat.mul_zero, Nat.add_zero] at hle
  exact hle

theorem exactXSum_liftC_elimDynComp_noLIds_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (A : AnsPred (withOpQ I Emb tbl stbl)) (hfin : GsuppFiniteAll (withOpQ I Emb tbl stbl) A)
    (E : ExtCode O) (EC : ExtCodeC O (withOpQ I Emb tbl stbl))
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC c = true → ∀ (ρ : Env Γ),
      exactXSum A E EC (liftC I Emb tbl stbl (elimDynComp L c))
          (appendEnv ρ (.cons (idA, idB) .nil)) ≤
        exactXSum A E EC (liftC I Emb tbl stbl (instDynComp L idA idB c)) ρ := by
  have hPure := emb_qFree_pure emb tbl hTbl
  have wk1_eq : ∀ {Γ₀ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
      (cm : Comp O (withOpQ I Emb tbl stbl) Γ₀ u) (x : a.denote) (δ : Env Γ₀),
      exactXSum A E EC (cm.renameM (fun ⦃_⦄ v => .succ v)) (.cons x δ) = exactXSum A E EC cm δ :=
    fun cm _ _ => exactXSum_renameM_eq A E EC _ cm (fun _ _ => rfl)
  have l1_wk1_eq : ∀ {Γ₀ : List (Ty (atomicSig ℓ Pt))} {a b u : Ty (atomicSig ℓ Pt)}
      (cm : Comp O (withOpQ I Emb tbl stbl) (a :: Γ₀) u)
      (x : a.denote) (y : b.denote) (δ : Env Γ₀),
      exactXSum A E EC (cm.renameM (liftRen fun ⦃_⦄ v => .succ v)) (.cons x (.cons y δ)) =
        exactXSum A E EC cm (.cons x δ) :=
    fun cm _ _ _ => exactXSum_renameM_eq A E EC _ cm (fun _ v => by cases v <;> rfl)
  have l1_wk3_eq : ∀ {Γ₀ : List (Ty (atomicSig ℓ Pt))} {a b c0 d u : Ty (atomicSig ℓ Pt)}
      (cm : Comp O (withOpQ I Emb tbl stbl) (a :: Γ₀) u)
      (x : a.denote) (y : b.denote) (z : c0.denote) (w0 : d.denote) (δ : Env Γ₀),
      exactXSum A E EC (cm.renameM (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))
          (.cons x (.cons y (.cons z (.cons w0 δ)))) =
        exactXSum A E EC cm (.cons x δ) :=
    fun cm _ _ _ _ _ => exactXSum_renameM_eq A E EC _ cm (fun _ v => by cases v <;> rfl)
  have l2_wk2_eq : ∀ {Γ₀ : List (Ty (atomicSig ℓ Pt))} {a b c0 d u : Ty (atomicSig ℓ Pt)}
      (cm : Comp O (withOpQ I Emb tbl stbl) (a :: b :: Γ₀) u)
      (x : a.denote) (acc : b.denote) (y : c0.denote) (z : d.denote) (δ : Env Γ₀),
      exactXSum A E EC (cm.renameM (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v))))
          (.cons x (.cons acc (.cons y (.cons z δ)))) =
        exactXSum A E EC cm (.cons x (.cons acc δ)) :=
    fun cm _ _ _ _ _ => exactXSum_renameM_eq A E EC _ cm
      (fun _ v => by cases v with | zero => rfl | succ v => cases v <;> rfl)
  intro Γ t c
  induction c with
  | ret e =>
      intro hno ρ
      exact exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB e hno ρ
  | bind c k ihc ihk =>
      intro hno ρ
      simp only [noLIdsC, Bool.and_eq_true] at hno
      exact exactXSum_bind_le A hfin E EC _ _ _ _ _ _
        (wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB c ρ)
        (ihc hno.1 ρ) (fun x _ => ihk hno.2 (.cons x ρ))
  | ite b c d ihc ihd =>
      intro hno ρ
      simp only [noLIdsC, Bool.and_eq_true] at hno
      dsimp only [elimDynComp, instDynComp, liftC]
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
      by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
      · simp only [hq, ↓reduceIte, exactXSum, DynIdBase.elimDynExpr_eval L idA idB b ρ]
        have hb := exprExtra_elimDynExpr_noLIds_le emb E idA idB b hno.1.1 ρ
        split_ifs
        · exact Nat.add_le_add hb (ihc hno.1.2 ρ)
        · exact Nat.add_le_add hb (ihd hno.2 ρ)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB b hno.1.1 ρ)
          (fun bv _ => ?_)
        cases bv <;>
          simp only [exactXSum, exprExtra, Expr.eval, env_get_zero, Comp.wk1,
            Bool.false_eq_true, ↓reduceIte, wk1_eq]
        · exact Nat.add_le_add_left (ihd hno.2 ρ) _
        · exact Nat.add_le_add_left (ihc hno.1.2 ρ) _
  | caseOpt b c d ihc ihd =>
      intro hno ρ
      simp only [noLIdsC, Bool.and_eq_true] at hno
      dsimp only [elimDynComp, instDynComp, liftC]
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
      by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
      · simp only [hq, ↓reduceIte, exactXSum, DynIdBase.elimDynExpr_eval L idA idB b ρ]
        have hb := exprExtra_elimDynExpr_noLIds_le emb E idA idB b hno.1.1 ρ
        cases (instDynExpr L idA idB b).eval ρ with
        | none => exact Nat.add_le_add hb (ihc hno.1.2 ρ)
        | some xv => dsimp only [Option.elim_some]; rw [cons_appendEnv]; exact Nat.add_le_add hb (ihd hno.2 (.cons xv ρ))
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB b hno.1.1 ρ)
          (fun ov _ => ?_)
        cases ov with
        | none =>
            dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero, Option.elim_none, Comp.wk1]
            rw [wk1_eq, wk1_eq]; exact Nat.add_le_add_left (ihc hno.1.2 ρ) _
        | some xv =>
            dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero, Option.elim_some]
            rw [l1_wk1_eq, l1_wk1_eq, cons_appendEnv]
            exact Nat.add_le_add_left (ihd hno.2 (.cons xv ρ)) _
  | caseSum b c d ihc ihd =>
      intro hno ρ
      simp only [noLIdsC, Bool.and_eq_true] at hno
      dsimp only [elimDynComp, instDynComp, liftC]
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB b]
      by_cases hq : qFree tbl (instDynExpr L idA idB b) = true
      · simp only [hq, ↓reduceIte, exactXSum, DynIdBase.elimDynExpr_eval L idA idB b ρ]
        have hb := exprExtra_elimDynExpr_noLIds_le emb E idA idB b hno.1.1 ρ
        cases (instDynExpr L idA idB b).eval ρ with
        | inl xv => dsimp only [Sum.elim_inl]; rw [cons_appendEnv]; exact Nat.add_le_add hb (ihc hno.1.2 (.cons xv ρ))
        | inr yv => dsimp only [Sum.elim_inr]; rw [cons_appendEnv]; exact Nat.add_le_add hb (ihd hno.2 (.cons yv ρ))
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB b ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB b hno.1.1 ρ)
          (fun sv _ => ?_)
        cases sv with
        | inl xv =>
            dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero, Sum.elim_inl]
            rw [l1_wk1_eq, l1_wk1_eq, cons_appendEnv]
            exact Nat.add_le_add_left (ihc hno.1.2 (.cons xv ρ)) _
        | inr yv =>
            dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero, Sum.elim_inr]
            rw [l1_wk1_eq, l1_wk1_eq, cons_appendEnv]
            exact Nat.add_le_add_left (ihd hno.2 (.cons yv ρ)) _
  | sample s e =>
      intro hno ρ
      dsimp only [elimDynComp, instDynComp, liftC]
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
      by_cases hs : (stbl s).isSome = true <;> simp only [hs, Bool.false_eq_true, ↓reduceDIte] <;>
        by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
      · simp only [hq, ↓reduceIte, exactXSum]; dsimp only [withOpQ, Sum.elim]
        rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]
        exact Nat.add_le_add_right (exprExtra_elimDynExpr_noLIds_le emb E idA idB e hno ρ) _
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB e hno ρ)
          (fun _ _ => le_rfl)
      · simp only [hq, ↓reduceIte, exactXSum]; dsimp only [withOpQ, Sum.elim]
        rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]
        exact Nat.add_le_add_right (exprExtra_elimDynExpr_noLIds_le emb E idA idB e hno ρ) _
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB e hno ρ)
          (fun _ _ => le_rfl)
  | query g e =>
      intro hno ρ
      dsimp only [elimDynComp, instDynComp, liftC]
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
      by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
      · simp only [hq, ↓reduceIte, exactXSum]; dsimp only [withOpQ, Sum.elim]
        rw [DynIdBase.elimDynExpr_eval L idA idB e ρ]
        exact Nat.add_le_add_right (exprExtra_elimDynExpr_noLIds_le emb E idA idB e hno ρ) _
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB e hno ρ)
          (fun _ _ => le_rfl)
  | iter n e body ih =>
      intro hno ρ
      simp only [noLIdsC, Bool.and_eq_true] at hno
      dsimp only [elimDynComp, instDynComp, liftC]
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB e]
      by_cases hq : qFree tbl (instDynExpr L idA idB e) = true
      · have hbw : (fun a => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
              (.cons a (appendEnv ρ (.cons (idA, idB) .nil)))) =
            fun a => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a ρ) :=
          funext fun a => wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB body (.cons a ρ)
        simp only [hq, ↓reduceIte, exactXSum, DynIdBase.elimDynExpr_eval L idA idB e ρ, hbw]
        refine Nat.add_le_add (exprExtra_elimDynExpr_noLIds_le emb E idA idB e hno.1 ρ)
          (iterSum_mono_local n fun k _ => nat_sSup_le ?_)
        rintro _ ⟨a, ha, rfl⟩
        have hbdd : BddAbove {v | ∃ a' ∈ gsupp (withOpQ I Emb tbl stbl) A
            (iterM (fun a' => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a' ρ))
              k ((instDynExpr L idA idB e).eval ρ)),
            v = exactXSum A E EC (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a' ρ)} := by
          refine ((hfin (iterM
            (fun a' => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a' ρ))
            k ((instDynExpr L idA idB e).eval ρ))).image (fun a' =>
            exactXSum A E EC (liftC I Emb tbl stbl (instDynComp L idA idB body)) (.cons a' ρ))).bddAbove.mono ?_
          rintro _ ⟨a', ha', rfl⟩; exact ⟨a', ha', rfl⟩
        rw [cons_appendEnv]
        exact (ih hno.2 (.cons a ρ)).trans (le_csSup hbdd ⟨a, ha, rfl⟩)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB e ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB e hno.1 ρ)
          (fun ev _ => ?_)
        dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero, env_get_succ]
        rw [wireEval_lift1_wk1_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) ev ρ _
          (fun a => wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB body (.cons a ρ))]
        refine Nat.add_le_add_left (iterSum_mono_local n fun k _ => nat_sSup_le ?_) _
        rintro _ ⟨a, ha, rfl⟩
        have hbdd : BddAbove {v | ∃ a' ∈ gsupp (withOpQ I Emb tbl stbl) A
            (iterM (fun a' => wireEval
              ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen fun ⦃_⦄ v => .succ v))
              (.cons a' (.cons ev ρ))) k ev),
            v = exactXSum A E EC
              ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen fun ⦃_⦄ v => .succ v))
              (.cons a' (.cons ev ρ))} := by
          refine ((hfin (iterM (fun a' => wireEval
              ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen fun ⦃_⦄ v => .succ v))
              (.cons a' (.cons ev ρ))) k ev)).image (fun a' => exactXSum A E EC
            ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen fun ⦃_⦄ v => .succ v))
            (.cons a' (.cons ev ρ)))).bddAbove.mono ?_
          rintro _ ⟨a', ha', rfl⟩; exact ⟨a', ha', rfl⟩
        refine (?_ : _ ≤ exactXSum A E EC
          ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM (liftRen fun ⦃_⦄ v => .succ v))
          (.cons a (.cons ev ρ))).trans (le_csSup hbdd ⟨a, ha, rfl⟩)
        rw [l1_wk1_eq, l1_wk1_eq, cons_appendEnv]
        exact ih hno.2 (.cons a ρ)
  | findM K l body ih | anyM K l body ih | mapM K l body ih =>
      intro hno ρ
      simp only [noLIdsC, Bool.and_eq_true] at hno
      dsimp only [elimDynComp, instDynComp, liftC]
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB l]
      by_cases hq : qFree tbl (instDynExpr L idA idB l) = true
      · simp only [hq, ↓reduceIte, exactXSum, DynIdBase.elimDynExpr_eval L idA idB l ρ]
        exact Nat.add_le_add (exprExtra_elimDynExpr_noLIds_le emb E idA idB l hno.1 ρ)
          (loopX_mono_local K _ fun x _ => by rw [cons_appendEnv]; exact ih hno.2 (.cons x ρ))
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB l ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB l hno.1 ρ)
          (fun xs _ => ?_)
        dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero, env_get_succ]
        exact Nat.add_le_add_left (loopX_mono_local K xs fun x _ => by
          rw [l1_wk1_eq, l1_wk1_eq, cons_appendEnv]; exact ih hno.2 (.cons x ρ)) _
  | consumeFirstM K l p mk ih =>
      intro hno ρ
      simp only [noLIdsC, Bool.and_eq_true] at hno
      dsimp only [elimDynComp, instDynComp, liftC]
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB mk]
      by_cases hq : (qFree tbl (instDynExpr L idA idB l) &&
          qFree tbl (instDynExpr L idA idB mk)) = true
      · simp only [hq, ↓reduceIte, exactXSum, DynIdBase.elimDynExpr_eval L idA idB l ρ]
        exact Nat.add_le_add (exprExtra_elimDynExpr_noLIds_le emb E idA idB l hno.1.1 ρ)
          (loopX_mono_local K _ fun x _ => by
            rw [cons_appendEnv]
            exact Nat.add_le_add (ih hno.1.2 (.cons x ρ))
              (exprExtra_elimDynExpr_noLIds_le emb E idA idB mk hno.2 (.cons x ρ)))
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB l ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB l hno.1.1 ρ)
          (fun xs _ => ?_)
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (by dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]
              rw [wireEval_consume_mk_append _ (liftE I Emb tbl stbl (instDynExpr L idA idB mk))
                xs ρ _ (fun x =>
                  wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB mk (.cons x ρ))])
          (by dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero, env_get_succ]
              refine Nat.add_le_add_left (loopX_mono_local K xs fun x _ => ?_) _
              refine exactXSum_bind_le A hfin E EC
                ((liftE I Emb tbl stbl (elimDynExpr L mk)).renameM (liftRen fun ⦃_⦄ v => .succ v))
                ((liftE I Emb tbl stbl (instDynExpr L idA idB mk)).renameM
                  (liftRen fun ⦃_⦄ v => .succ v))
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))
                (.ret (.pair (.var (.succ .zero)) (.var .zero)))
                (.cons x (.cons xs (appendEnv ρ (.cons (idA, idB) .nil))))
                (.cons x (.cons xs ρ))
                ?_ ?_ (fun _ _ => le_rfl)
              · rw [wireEval_lift1_wk1, wireEval_lift1_wk1, cons_appendEnv]
                exact wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB mk (.cons x ρ)
              · rw [l1_wk1_eq, l1_wk1_eq, cons_appendEnv]
                exact exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB mk
                  hno.2 (.cons x ρ))
          (fun prs _ => ?_)
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (by dsimp only [wireEval, Expr.eval, env_get_zero, env_get_succ]
              rw [wireEval_consume_p_append _ (liftC I Emb tbl stbl (instDynComp L idA idB p))
                prs xs ρ _ (fun x =>
                  wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB p (.cons x ρ))])
          (by dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero, env_get_succ]
              refine Nat.add_le_add_left (loopX_mono_local K prs fun pr _ => ?_) _
              refine Nat.add_le_add_right ?_ _
              refine exactXSum_bind_le A hfin E EC
                (.ret (.fst (.var .zero))) (.ret (.fst (.var .zero)))
                ((liftC I Emb tbl stbl (elimDynComp L p)).renameM
                  (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))
                ((liftC I Emb tbl stbl (instDynComp L idA idB p)).renameM
                  (liftRen fun ⦃_⦄ v => .succ (.succ (.succ v))))
                (.cons pr (.cons prs (.cons xs (appendEnv ρ (.cons (idA, idB) .nil)))))
                (.cons pr (.cons prs (.cons xs ρ)))
                rfl le_rfl (fun x' _ => ?_)
              rw [l1_wk3_eq, l1_wk3_eq, cons_appendEnv]
              exact ih hno.1.2 (.cons x' ρ))
          (fun _ _ => by dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero]; exact le_rfl)
  | foldM K l z body ih =>
      intro hno ρ
      simp only [noLIdsC, Bool.and_eq_true] at hno
      dsimp only [elimDynComp, instDynComp, liftC]
      rw [qFree_elimDynExpr_eq L tbl hPure idA idB l, qFree_elimDynExpr_eq L tbl hPure idA idB z]
      by_cases hq : (qFree tbl (instDynExpr L idA idB l) &&
          qFree tbl (instDynExpr L idA idB z)) = true
      · have hbw : (fun x acc => wireEval (liftC I Emb tbl stbl (elimDynComp L body))
              (.cons x (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
            fun x acc => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body))
              (.cons x (.cons acc ρ)) :=
          funext fun x => funext fun acc =>
            wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB body (.cons x (.cons acc ρ))
        simp only [hq, ↓reduceIte, exactXSum, DynIdBase.elimDynExpr_eval L idA idB l ρ,
          DynIdBase.elimDynExpr_eval L idA idB z ρ, hbw]
        refine Nat.add_le_add
          (Nat.add_le_add (exprExtra_elimDynExpr_noLIds_le emb E idA idB l hno.1.1 ρ)
            (exprExtra_elimDynExpr_noLIds_le emb E idA idB z hno.1.2 ρ))
          (Nat.mul_le_mul_left K (nat_sSup_le ?_))
        rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
        rw [cons_appendEnv, cons_appendEnv]
        exact (ih hno.2 (.cons x (.cons acc ρ))).trans
          (le_csSup
            (bdd_fold_local K (((instDynExpr L idA idB l).eval ρ).take K)
              (fun j => gsupp _ A (foldML
                (fun x acc => wireEval (liftC I Emb tbl stbl (instDynComp L idA idB body))
                  (.cons x (.cons acc ρ)))
                ((instDynExpr L idA idB z).eval ρ)
                (((instDynExpr L idA idB l).eval ρ).take j)))
              (fun x acc => exactXSum A E EC (liftC I Emb tbl stbl (instDynComp L idA idB body))
                (.cons x (.cons acc ρ)))
              (fun _ => hfin _))
            ⟨k, hk, x, hx, acc, ha, rfl⟩)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB l ρ)
          (exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB l hno.1.1 ρ)
          (fun xs _ => ?_)
        refine exactXSum_bind_le A hfin E EC _ _ _ _ _ _
          (by dsimp only [Comp.wk1]; rw [wireEval_wk1, wireEval_wk1]
              exact wireEval_liftE_elimDynExpr_eq emb I Emb tbl stbl hTbl idA idB z ρ)
          (by dsimp only [Comp.wk1]; rw [wk1_eq, wk1_eq]
              exact exactXSum_liftE_noLIds_le emb I Emb tbl stbl hTbl A hfin E EC idA idB z hno.1.2 ρ)
          (fun zv _ => ?_)
        dsimp only [exactXSum, exprExtra, Expr.eval, env_get_zero, env_get_succ]
        rw [wireEval_lift2_wk2_append _ (liftC I Emb tbl stbl (instDynComp L idA idB body)) zv xs ρ _
          (fun x acc => wireEval_liftC_elimDynComp_eq emb I Emb tbl stbl hTbl idA idB body
            (.cons x (.cons acc ρ)))]
        refine Nat.add_le_add_left (Nat.mul_le_mul_left K (nat_sSup_le ?_)) _
        rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
        refine (?_ : _ ≤ exactXSum A E EC
          ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM
            (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v))))
          (.cons x (.cons acc (.cons zv (.cons xs ρ))))).trans
          (le_csSup
            (bdd_fold_local K (xs.take K)
              (fun j => gsupp _ A (foldML
                (fun x acc => wireEval
                  ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM
                    (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v))))
                  (.cons x (.cons acc (.cons zv (.cons xs ρ)))))
                zv (xs.take j)))
              (fun x acc => exactXSum A E EC
                ((liftC I Emb tbl stbl (instDynComp L idA idB body)).renameM
                  (liftRen (liftRen fun ⦃_⦄ v => .succ (.succ v))))
                (.cons x (.cons acc (.cons zv (.cons xs ρ)))))
              (fun _ => hfin _))
            ⟨k, hk, x, hx, acc, ha, rfl⟩)
        rw [l2_wk2_eq, l2_wk2_eq, cons_appendEnv, cons_appendEnv]
        exact ih hno.2 (.cons x (.cons acc ρ))

theorem expr_cost_pos {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ e.cost
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .nat n => by change 1 ≤ Nat.log 2 n + 1; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      have := expr_cost_pos a; dsimp only [Expr.cost, bits]; omega
  | _, _, .op _ a | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => by
      have := expr_cost_pos a; dsimp only [Expr.cost]; omega
  | _, _, .add a _ | _, _, .sub a _ | _, _, .lt a _ | _, _, .eqN a _ | _, _, .and a _
  | _, _, .pair a _ | _, _, .letE a _ | _, _, .cons a _ | _, _, .take a _ | _, _, .appendL _ a _
  | _, _, .findB _ a _ | _, _, .anyB _ a _ | _, _, .mapB _ a _ | _, _, .tget a _
  | _, _, .ite a _ _ | _, _, .caseOpt a _ _ | _, _, .caseSum a _ _ | _, _, .foldrB _ a _ _
  | _, _, .tset a _ _ => by
      have := expr_cost_pos a; dsimp only [Expr.cost]; omega

theorem comp_queries_one_le_cost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      cm.queries (fun _ => 1) (fun _ => 0) ≤ cm.cost
  | _, _, .ret _ | _, _, .sample _ _ => Nat.zero_le _
  | _, _, .query _ e => by
      have := expr_cost_pos e; dsimp only [Comp.queries, Comp.cost]; omega
  | _, _, .bind c k =>
      (Nat.add_le_add (comp_queries_one_le_cost c) (comp_queries_one_le_cost k)).trans
        (Nat.le_succ _)
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      have hm := max_le_max (comp_queries_one_le_cost c) (comp_queries_one_le_cost d)
      dsimp only [Comp.queries, Comp.cost]; omega
  | _, _, .iter K _ b | _, _, .findM K _ b | _, _, .anyM K _ b | _, _, .mapM K _ b => by
      have hb : K * b.queries (fun _ => 1) (fun _ => 0) ≤ K * (b.cost + 1) :=
        Nat.mul_le_mul_left K ((comp_queries_one_le_cost b).trans (Nat.le_succ _))
      dsimp only [Comp.queries, Comp.cost]; omega
  | _, _, .consumeFirstM K _ p mk => by
      have hp := comp_queries_one_le_cost p
      have hm : K * p.queries (fun _ => 1) (fun _ => 0) ≤ K * (p.cost + mk.cost + 1) :=
        Nat.mul_le_mul_left K (by omega)
      dsimp only [Comp.queries, Comp.cost]; omega
  | _, _, .foldM K _ _ f => by
      have hf : K * f.queries (fun _ => 1) (fun _ => 0) ≤ K * (f.cost + 1) :=
        Nat.mul_le_mul_left K ((comp_queries_one_le_cost f).trans (Nat.le_succ _))
      dsimp only [Comp.queries, Comp.cost]; omega

theorem comp_queries_le_add_tags {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w₀ w₁ w₂ : I.Tag → ℕ} (hw : ∀ g, w₀ g ≤ w₁ g + w₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      cm.queries w₀ (fun _ => 0) ≤ cm.queries w₁ (fun _ => 0) + cm.queries w₂ (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ => Nat.zero_le _
  | _, _, .query g _ => hw g
  | _, _, .bind c k => by
      have hc := comp_queries_le_add_tags hw c
      have hk := comp_queries_le_add_tags hw k
      dsimp only [Comp.queries]; omega
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      have hc := comp_queries_le_add_tags hw c
      have hd := comp_queries_le_add_tags hw d
      dsimp only [Comp.queries]; omega
  | _, _, .iter K _ b | _, _, .findM K _ b | _, _, .anyM K _ b | _, _, .mapM K _ b
  | _, _, .consumeFirstM K _ b _ | _, _, .foldM K _ _ b => by
      have hb := Nat.mul_le_mul_left K (comp_queries_le_add_tags hw b)
      dsimp only [Comp.queries]; rw [Nat.mul_add] at hb; exact hb

theorem comp_queries_mono_tags {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w₁ w₂ : I.Tag → ℕ} (hw : ∀ g, w₁ g ≤ w₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      cm.queries w₁ (fun _ => 0) ≤ cm.queries w₂ (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ => le_rfl
  | _, _, .query g _ => hw g
  | _, _, .bind c k =>
      Nat.add_le_add (comp_queries_mono_tags hw c) (comp_queries_mono_tags hw k)
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      max_le_max (comp_queries_mono_tags hw c) (comp_queries_mono_tags hw d)
  | _, _, .iter K _ b | _, _, .findM K _ b | _, _, .anyM K _ b | _, _, .mapM K _ b
  | _, _, .consumeFirstM K _ b _ | _, _, .foldM K _ _ b =>
      Nat.mul_le_mul_left K (comp_queries_mono_tags hw b)

theorem cost_liftC_elimDynComp_noLIds_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {L : PureOpLift ℓ Pt O} (emb : PureOpEmb ℓ Pt O L)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC c = true →
      (liftC I Emb tbl stbl (elimDynComp L c)).cost ≤
        (liftC I Emb tbl stbl (instDynComp L idA idB c)).cost := by
  intro Γ t c hno
  have hle := cost_liftC_elimDynComp_le emb I Emb tbl stbl hTbl idA idB c
  rw [maxLIdsC_eq_zero_of_noLIds c hno, Nat.mul_zero, Nat.add_zero] at hle
  exact hle


/-! ## §2. `wCost_of_compXBSum_div`, `wCost_wireEval_*`, & Canon Support Subset -/

theorem loopX_sum_le_local {α : Type} :
    ∀ (K : ℕ) (xs : List α) (g : α → ℕ),
      ((xs.take K).map g).sum ≤ loopX K xs g
  | 0, _, _ => by simp [loopX]
  | _ + 1, [], _ => by simp [loopX]
  | K + 1, x :: xs, g => by
      have ih := loopX_sum_le_local K xs g
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, loopX]
      omega

theorem iterSum_div_sum_le {D : ℕ} (hD : 0 < D) (Y : ℕ → ℕ) :
    ∀ n, iterSum (fun j => Y j / D) n ≤ iterSum Y n / D
  | 0 => by simp [iterSum]
  | n + 1 => by
      have ih := iterSum_div_sum_le hD Y n
      dsimp only [iterSum]
      exact (Nat.add_le_add_right ih (Y n / D)).trans (div_add_div_le hD _ _)

theorem iterSum_add_local (g : ℕ → ℕ) (m : ℕ) :
    ∀ k, iterSum g (m + k) = iterSum g m + iterSum (fun j => g (m + j)) k
  | 0 => by simp [iterSum]
  | k + 1 => by
      rw [Nat.add_succ]; dsimp only [iterSum]
      rw [iterSum_add_local g m k, Nat.add_assoc]

theorem wCost_of_compXBSum_div {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {E : ExtCode O} {sc : SampCode I} {qc : QueryCode I}
    {mc : CompMapCfmCode} {Uq : I.Tag → Prop} {wt : (wireSpec I).Domain → ℕ} {D : ℕ} (hD : 0 < D)
    (hXQ : ∀ g, Uq g → ∀ x, D * wt ⟨g, x⟩ ≤ qc.XQ g x)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXBSum A E (asmExtCodeC sc qc mc) cm X)
    (hU : QueriesIn Uq cm) :
    ∀ ρ : Env Γ, WCost (fun q y => A q.1 q.2 y) wt (wireEval cm ρ) (X ρ / D) := by
  revert hU
  induction hX with
  | ret _ _ _ => intro _ _; simp [wireEval, WCost]
  | sample s e _ _ =>
      intro _ ρ
      exact wCost_mono (wCost_wireCoins_zero (I := I) (I.smp.samp s (e.eval ρ))) (Nat.zero_le _)
  | query g e X hXq =>
      intro hU ρ
      have h1 := hXQ g hU (e.eval ρ)
      have h2 := hXq ρ
      simp only [asmExtCodeC, mkExtCodeC] at h2
      have hdiv : wt ⟨g, e.eval ρ⟩ ≤ X ρ / D :=
        (Nat.le_div_iff_mul_le hD).2 (by rw [Nat.mul_comm]; omega)
      dsimp only [wireEval]
      have hq : (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩) :
          OracleComp (unifSpec + wireSpec I) _) =
          (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure) := by simp
      rw [hq]; simp only [WCost]; exact ⟨hdiv, fun _ _ => trivial⟩
  | bind c k Xc Xk X _ _ hXY ihc ihk =>
      intro hU ρ
      have hXYρ := hXY ρ
      exact wCost_bind_gsupp (wireEval c ρ) (fun x => wireEval k (.cons x ρ))
        (Xc ρ / D) (fun x => Xk (.cons x ρ) / D) (X ρ / D) (ihc hU.1 ρ)
        (fun x _ => ihk hU.2 (.cons x ρ))
        (fun x hx => (div_add_div_le hD _ _).trans (Nat.div_le_div_right (hXYρ.2 x hx)))
        (Nat.div_le_div_right hXYρ.1)
  | ite b _ _ _ _ _ _ _ hXite ihc ihd =>
      intro hU ρ; have h1 := hXite ρ; dsimp only [wireEval]
      split_ifs with hb
      · simp only [hb, ↓reduceIte] at h1
        exact wCost_mono (ihc hU.1 ρ) (Nat.div_le_div_right (by omega))
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
        exact wCost_mono (ihd hU.2 ρ) (Nat.div_le_div_right (by omega))
  | caseOpt e _ _ _ _ _ _ _ hXopt ihn ihs =>
      intro hU ρ; have h1 := hXopt ρ; dsimp only [wireEval]
      rcases he : e.eval ρ with _ | x
      · simp only [he, Option.elim] at h1
        exact wCost_mono (ihn hU.1 ρ) (Nat.div_le_div_right (by omega))
      · simp only [he, Option.elim] at h1
        exact wCost_mono (ihs hU.2 (.cons x ρ)) (Nat.div_le_div_right (by omega))
  | caseSum e _ _ _ _ _ _ _ hXsum ihl ihr =>
      intro hU ρ; have h1 := hXsum ρ; dsimp only [wireEval]
      rcases he : e.eval ρ with x | y
      · simp only [he, Sum.elim_inl] at h1
        exact wCost_mono (ihl hU.1 (.cons x ρ)) (Nat.div_le_div_right (by omega))
      · simp only [he, Sum.elim_inr] at h1
        exact wCost_mono (ihr hU.2 (.cons y ρ)) (Nat.div_le_div_right (by omega))
  | iterSum n e body Xb Y X _ hY hXit ihb =>
      intro hU ρ
      have ih := ihb hU
      dsimp only [wireEval]
      let fsem := fun s => wireEval body (.cons s ρ)
      have hStep : ∀ (k m : ℕ) (s₀ : _), m + k = n →
          s₀ ∈ gsupp I A (iterM fsem m (e.eval ρ)) →
          WCost (fun q y => A q.1 q.2 y) wt (iterM fsem k s₀)
            (iterSum (fun j => Y (m + j) ρ / D) k) := by
        intro k
        induction k with
        | zero => intro _ _ _ _; simp [iterM, WCost, iterSum]
        | succ k' ihk =>
            intro m s₀ hmk hs₀
            dsimp only [iterM]
            have hm_lt : m < n := by omega
            have hXb_le : Xb (.cons s₀ ρ) / D ≤ Y m ρ / D :=
              Nat.div_le_div_right (hY ρ m hm_lt s₀ hs₀)
            have hEqSum : iterSum (fun j => Y (m + j) ρ / D) (1 + k') =
                Y m ρ / D + iterSum (fun j => Y ((m + 1) + j) ρ / D) k' := by
              have h0 := iterSum_add_local (fun j => Y (m + j) ρ / D) 1 k'
              simpa [iterSum, Nat.add_assoc] using h0
            rw [show k' + 1 = 1 + k' by omega, hEqSum]
            refine wCost_bind_gsupp (fsem s₀) (iterM fsem k')
              (Y m ρ / D) (fun _ => iterSum (fun j => Y ((m + 1) + j) ρ / D) k') _
              (wCost_mono (ih (.cons s₀ ρ)) hXb_le)
              (fun s' hs' => ihk (m + 1) s' (by omega) ?_)
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
            have hEqM : iterM fsem (m + 1) (e.eval ρ) = (iterM fsem m (e.eval ρ) >>= fsem) := by
              simpa [iterM] using iterM_add fsem m 1 (e.eval ρ)
            rw [hEqM]
            exact mem_gsupp_bind_of_mem hs₀ hs'
      have h0 := hStep n 0 (e.eval ρ) (Nat.zero_add n) (mem_gsupp_pure_self (e.eval ρ))
      simp only [Nat.zero_add] at h0
      exact wCost_mono h0
        ((iterSum_div_sum_le hD (fun j => Y j ρ) n).trans
          (Nat.div_le_div_right (by have := hXit ρ; omega)))
  | findM K l p Xp X _ hXfm ihp =>
      intro hU ρ; have ih := ihp hU; dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => A q.1 q.2 y) wt (findML (fun x => wireEval p (.cons x ρ)) xs)
            ((xs.map (fun x => Xp (.cons x ρ) / D)).sum) := by
        intro xs; induction xs with
        | nil => simp [findML, WCost]
        | cons x xs ihxs =>
            dsimp only [findML]; simp only [List.map_cons, List.sum_cons]
            exact wCost_bind_gsupp (wireEval p (.cons x ρ)) _
              (Xp (.cons x ρ) / D) (fun _ => (xs.map (fun y => Xp (.cons y ρ) / D)).sum) _
              (ih (.cons x ρ))
              (fun b _ => by cases b <;> [exact ihxs; simp [WCost]])
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact wCost_mono (haux ((l.eval ρ).take K))
        ((list_map_div_sum_le hD (fun x => Xp (.cons x ρ)) _).trans
          (Nat.div_le_div_right ((loopX_sum_le_local K (l.eval ρ) _).trans
            (by have := hXfm ρ; omega))))
  | anyM K l p Xp X _ hXam ihp =>
      intro hU ρ; have ih := ihp hU; dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => A q.1 q.2 y) wt (anyML (fun x => wireEval p (.cons x ρ)) xs)
            ((xs.map (fun x => Xp (.cons x ρ) / D)).sum) := by
        intro xs; induction xs with
        | nil => simp [anyML, WCost]
        | cons x xs ihxs =>
            dsimp only [anyML]; simp only [List.map_cons, List.sum_cons]
            exact wCost_bind_gsupp (wireEval p (.cons x ρ)) _
              (Xp (.cons x ρ) / D) (fun _ => (xs.map (fun y => Xp (.cons y ρ) / D)).sum) _
              (ih (.cons x ρ))
              (fun b _ => by cases b <;> [exact ihxs; simp [WCost]])
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact wCost_mono (haux ((l.eval ρ).take K))
        ((list_map_div_sum_le hD (fun x => Xp (.cons x ρ)) _).trans
          (Nat.div_le_div_right ((loopX_sum_le_local K (l.eval ρ) _).trans
            (by have := hXam ρ; omega))))
  | mapM K l f Xf X _ hXmm ihf =>
      intro hU ρ; have ih := ihf hU; dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => A q.1 q.2 y) wt (mapML (fun x => wireEval f (.cons x ρ)) xs)
            ((xs.map (fun x => Xf (.cons x ρ) / D)).sum) := by
        intro xs; induction xs with
        | nil => simp [mapML, WCost]
        | cons x xs ihxs =>
            dsimp only [mapML]; simp only [List.map_cons, List.sum_cons]
            exact wCost_bind_gsupp (wireEval f (.cons x ρ)) _
              (Xf (.cons x ρ) / D) (fun _ => (xs.map (fun y => Xf (.cons y ρ) / D)).sum) _
              (ih (.cons x ρ))
              (fun y _ => wCost_bind_gsupp (mapML (fun z => wireEval f (.cons z ρ)) xs)
                (fun ys => pure (y :: ys))
                ((xs.map (fun z => Xf (.cons z ρ) / D)).sum) (fun _ => 0) _
                ihxs (fun _ _ => by simp [WCost]) (fun _ _ => by omega) le_rfl)
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact wCost_mono (haux ((l.eval ρ).take K))
        ((list_map_div_sum_le hD (fun x => Xf (.cons x ρ)) _).trans
          (Nat.div_le_div_right ((loopX_sum_le_local K (l.eval ρ) _).trans
            (by have := hXmm ρ; omega))))
  | consumeFirstM K l p mk Xp X _ hXcm ihp =>
      intro hU ρ; have ih := ihp hU; dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => A q.1 q.2 y) wt
            (consumeFirstML (fun x => wireEval p (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs)
            ((xs.map (fun x => Xp (.cons x ρ) / D)).sum) := by
        intro xs; induction xs with
        | nil => simp [consumeFirstML, WCost]
        | cons x xs ihxs =>
            dsimp only [consumeFirstML]; simp only [List.map_cons, List.sum_cons]
            exact wCost_bind_gsupp (wireEval p (.cons x ρ)) _
              (Xp (.cons x ρ) / D) (fun _ => (xs.map (fun y => Xp (.cons y ρ) / D)).sum) _
              (ih (.cons x ρ))
              (fun b _ => by
                cases b
                · exact wCost_bind_gsupp _ (fun r => pure (r.1, x :: r.2))
                    ((xs.map (fun y => Xp (.cons y ρ) / D)).sum) (fun _ => 0) _
                    ihxs (fun _ _ => by simp [WCost]) (fun _ _ => by omega) le_rfl
                · simp [WCost])
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact wCost_mono (haux ((l.eval ρ).take K))
        ((list_map_div_sum_le hD (fun x => Xp (.cons x ρ)) _).trans
          (Nat.div_le_div_right ((List.sum_le_sum fun x _ =>
            Nat.le_add_right (Xp (.cons x ρ)) (exprExtra E mk (.cons x ρ))).trans
            ((loopX_sum_le_local K (l.eval ρ) _).trans (by have := hXcm ρ; omega)))))
  | foldM K l z f Xf Y X _ hY hXfm ihf =>
      intro hU ρ; have ih := ihf hU; dsimp only [wireEval]
      let fsem := fun x acc => wireEval f (.cons x (.cons acc ρ))
      have hStep : ∀ k, k ≤ ((l.eval ρ).take K).length →
          WCost (fun q y => A q.1 q.2 y) wt
            (foldML fsem (z.eval ρ) (((l.eval ρ).take K).take k)) (k * (Y ρ / D)) := by
        intro k
        induction k with
        | zero => intro _; simp [foldML, WCost]
        | succ k' ihk =>
            intro hk
            have hk_lt : k' < ((l.eval ρ).take K).length := by omega
            have hkK : k' < K := lt_of_lt_of_le hk_lt (List.length_take_le K _)
            let xk := ((l.eval ρ).take K)[k']
            have hxk_mem : xk ∈ (l.eval ρ).take K := List.getElem_mem hk_lt
            have htake_eq : ((l.eval ρ).take K).take k' = (l.eval ρ).take k' := by
              rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hkK)]
            rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
              foldML_append_singleton]
            have hprev := ihk (Nat.le_of_lt hk_lt)
            rw [Nat.succ_mul]
            refine wCost_bind_gsupp _ (fun acc => fsem xk acc)
              (k' * (Y ρ / D)) (fun _ => Y ρ / D) _ hprev
              (fun acc hacc => ?_) (fun _ _ => le_rfl) (Nat.le_add_right _ _)
            rw [htake_eq] at hacc
            exact wCost_mono (ih (.cons xk (.cons acc ρ)))
              (Nat.div_le_div_right (hY ρ k' hkK xk hxk_mem acc hacc))
      have hfull := hStep (((l.eval ρ).take K).length) le_rfl
      rw [List.take_length] at hfull
      exact wCost_mono hfull
        ((Nat.mul_le_mul_right _ (List.length_take_le K _)).trans
          ((mul_div_le_div_mul hD K (Y ρ)).trans
            (Nat.div_le_div_right (by have := hXfm ρ; omega))))

/-- Universal tag-weighted `WCost` bound on `wireEval` (`wt := fun q => wTag q.1`). -/
theorem wCost_wireEval_queries_tag {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (wTag : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      WCost (fun q y => A q.1 q.2 y) (fun q => wTag q.1) (wireEval cm ρ)
        (cm.queries wTag (fun _ => 0)) := by
  intro Γ t cm
  induction cm with
  | ret _ => intro _; simp [wireEval, WCost]
  | sample s e =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      exact wCost_mono (wCost_wireCoins_zero (I := I) (I.smp.samp s (e.eval ρ))) (Nat.zero_le _)
  | query g e =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      have hq : (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩) :
          OracleComp (unifSpec + wireSpec I) _) =
          (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure) := by simp
      rw [hq]; simp only [WCost]; exact ⟨le_rfl, fun _ _ => trivial⟩
  | bind c k ihc ihk =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      exact wCost_bind_gsupp _ _ _ _ _ (ihc ρ) (fun x _ => ihk (.cons x ρ))
        (fun _ _ => le_rfl) (Nat.le_add_right _ _)
  | ite b c d ihc ihd =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      split_ifs
      · exact wCost_mono (ihc ρ) (le_max_left _ _)
      · exact wCost_mono (ihd ρ) (le_max_right _ _)
  | caseOpt e n s ihn ihs =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      cases e.eval ρ with
      | none => exact wCost_mono (ihn ρ) (le_max_left _ _)
      | some x => exact wCost_mono (ihs (.cons x ρ)) (le_max_right _ _)
  | caseSum e l r ihl ihr =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      cases e.eval ρ with
      | inl x => exact wCost_mono (ihl (.cons x ρ)) (le_max_left _ _)
      | inr y => exact wCost_mono (ihr (.cons y ρ)) (le_max_right _ _)
  | iter n e body ih =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      have haux : ∀ k a, WCost (fun q y => A q.1 q.2 y) (fun q => wTag q.1)
          (iterM (fun a' => wireEval body (.cons a' ρ)) k a)
          (k * body.queries wTag (fun _ => 0)) := by
        intro k; induction k with
        | zero => intro _; simp [iterM, WCost]
        | succ k' ihk =>
            intro a; dsimp only [iterM]; rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_gsupp _ _ _ _ _ (ih (.cons a ρ)) (fun a' _ => ihk a')
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact haux n (e.eval ρ)
  | findM K l p ih =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _, WCost (fun q y => A q.1 q.2 y) (fun q => wTag q.1)
          (findML (fun x => wireEval p (.cons x ρ)) xs)
          (xs.length * p.queries wTag (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => simp [findML, WCost]
        | cons x xs ihxs =>
            dsimp only [findML, List.length_cons]; rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_gsupp _ _ _ _ _ (ih (.cons x ρ))
              (fun b _ => by cases b <;> [exact ihxs; simp [WCost]])
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact wCost_mono (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | anyM K l p ih =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _, WCost (fun q y => A q.1 q.2 y) (fun q => wTag q.1)
          (anyML (fun x => wireEval p (.cons x ρ)) xs)
          (xs.length * p.queries wTag (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => simp [anyML, WCost]
        | cons x xs ihxs =>
            dsimp only [anyML, List.length_cons]; rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_gsupp _ _ _ _ _ (ih (.cons x ρ))
              (fun b _ => by cases b <;> [exact ihxs; simp [WCost]])
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact wCost_mono (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | mapM K l f ih =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _, WCost (fun q y => A q.1 q.2 y) (fun q => wTag q.1)
          (mapML (fun x => wireEval f (.cons x ρ)) xs)
          (xs.length * f.queries wTag (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => simp [mapML, WCost]
        | cons x xs ihxs =>
            dsimp only [mapML, List.length_cons]; rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_gsupp _ _ _ _ _ (ih (.cons x ρ))
              (fun y _ => wCost_bind_gsupp _ (fun ys => pure (y :: ys))
                (xs.length * f.queries wTag (fun _ => 0)) (fun _ => 0) _
                ihxs (fun _ _ => by simp [WCost]) (fun _ _ => by omega) le_rfl)
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact wCost_mono (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | consumeFirstM K l p mk ih =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _, WCost (fun q y => A q.1 q.2 y) (fun q => wTag q.1)
          (consumeFirstML (fun x => wireEval p (.cons x ρ)) (fun x => mk.eval (.cons x ρ)) xs)
          (xs.length * p.queries wTag (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => simp [consumeFirstML, WCost]
        | cons x xs ihxs =>
            dsimp only [consumeFirstML, List.length_cons]; rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_gsupp _ _ _ _ _ (ih (.cons x ρ))
              (fun b _ => by
                cases b
                · exact wCost_bind_gsupp _ (fun r => pure (r.1, x :: r.2))
                    (xs.length * p.queries wTag (fun _ => 0)) (fun _ => 0) _
                    ihxs (fun _ _ => by simp [WCost]) (fun _ _ => by omega) le_rfl
                · simp [WCost])
              (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact wCost_mono (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | foldM K l z f ih =>
      intro ρ; dsimp only [wireEval, Comp.queries]
      have haux : ∀ (xs : List _) acc, WCost (fun q y => A q.1 q.2 y) (fun q => wTag q.1)
          (foldML (fun x a => wireEval f (.cons x (.cons a ρ))) acc xs)
          (xs.length * f.queries wTag (fun _ => 0)) := by
        intro xs; induction xs with
        | nil => intro _; simp [foldML, WCost]
        | cons x xs ihxs =>
            intro acc; dsimp only [foldML, List.length_cons]; rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_gsupp _ _ _ _ _ (ih (.cons x (.cons acc ρ)))
              (fun acc' _ => ihxs acc') (fun _ _ => le_rfl) (Nat.le_add_right _ _)
      exact wCost_mono (haux ((l.eval ρ).take K) (z.eval ρ))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))

theorem wCost_zero_of_one_zero {ι : Type} {spec : OracleSpec ι}
    {Ok : ∀ q : spec.Domain, spec.Range q → Prop} (wt : spec.Domain → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + spec) α)
    (h0 : WCost Ok (fun _ => 1) oa 0) :
    WCost Ok wt oa 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [WCost]
  | query_bind t mx ih =>
      simp only [WCost, OracleComp.construct_query_bind] at h0 ⊢
      rcases t with u | q
      · exact fun v => ih v (h0 v)
      · exact absurd h0.1 (by decide)

@[expose] def wTagPrim {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag → ℕ
  | .inl (.inr (.inr _)) => 0
  | _ => 1

@[expose] def wTagGame {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w} :
    (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag → ℕ
  | .inl (.inl _) => 0
  | _ => 1

theorem wTag_one_le_add {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag) :
    1 ≤ wTagPrim g + wTagGame g := by
  rcases g with (_ | ⟨_, hs⟩ | _) | _
  · dsimp only [wTagPrim, wTagGame]; omega
  · exact nomatch hs
  · dsimp only [wTagPrim, wTagGame]; omega
  · dsimp only [wTagPrim, wTagGame]; omega


theorem wCost_wireEval_le_comp_queries_on {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (Ans : AnsPred I) {U : I.Tag → Prop}
    {wt : (wireSpec I).Domain → ℕ} {wQ : I.Tag → ℕ}
    (hwt : ∀ g x, U g → wt ⟨g, x⟩ ≤ wQ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), QueriesIn U cm →
      ∀ (ρ : Env Γ), WCost (fun q y => Ans q.1 q.2 y) wt (wireEval cm ρ)
        (cm.queries wQ (fun _ => 0))
  | _, _, .ret _, _, _ => by simp [wireEval, Comp.queries, WCost]
  | _, _, .sample s e, _, ρ => by
      simpa [wireEval, Comp.queries] using
        wCost_wireCoins_zero (I := I) (Ok := fun q y => Ans q.1 q.2 y) (wt := wt)
          (I.smp.samp s (e.eval ρ))
  | _, _, .query g e, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      have hq : (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩) :
          OracleComp (unifSpec + wireSpec I) _) =
          (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure) := by simp
      rw [hq]
      simp only [WCost]
      exact ⟨hwt g (e.eval ρ) hU, fun _ _ => trivial⟩
  | _, _, .bind c k, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      exact wCost_bind_add (wCost_wireEval_le_comp_queries_on Ans hwt c hU.1 ρ)
        (fun x => wCost_wireEval_le_comp_queries_on Ans hwt k hU.2 (.cons x ρ))
  | _, _, .ite b c d, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      split_ifs
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries_on Ans hwt c hU.1 ρ)
          (Nat.le_max_left _ _)
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries_on Ans hwt d hU.2 ρ)
          (Nat.le_max_right _ _)
  | _, _, .caseOpt e n s, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      rcases e.eval ρ with _ | x
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries_on Ans hwt n hU.1 ρ)
          (Nat.le_max_left _ _)
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries_on Ans hwt s hU.2 (.cons x ρ))
          (Nat.le_max_right _ _)
  | _, _, .caseSum e l r, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      rcases e.eval ρ with x | y
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries_on Ans hwt l hU.1 (.cons x ρ))
          (Nat.le_max_left _ _)
      · exact wCost_mono_rem (wCost_wireEval_le_comp_queries_on Ans hwt r hU.2 (.cons y ρ))
          (Nat.le_max_right _ _)
  | _, _, .iter n e body, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ k s₀,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (iterM (fun s => wireEval body (.cons s ρ)) k s₀)
            (k * body.queries wQ (fun _ => 0)) := by
        intro k
        induction k with
        | zero => intro _; simp [iterM, WCost]
        | succ _ ih =>
            intro s₀
            dsimp only [iterM]
            simpa [Nat.succ_mul, Nat.add_comm] using
              wCost_bind_add (wCost_wireEval_le_comp_queries_on Ans hwt body hU (.cons s₀ ρ))
                (fun s' => ih s')
      exact haux n (e.eval ρ)
  | _, _, .findM K l p, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (findML (fun x => wireEval p (.cons x ρ)) xs)
            (xs.length * p.queries wQ (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => simp [findML, WCost]
        | cons x _ ih =>
            dsimp only [findML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add (wCost_wireEval_le_comp_queries_on Ans hwt p hU (.cons x ρ))
              (fun b => by
                rcases b with _ | _
                · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
                · simp [WCost])
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | _, _, .anyM K l p, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (anyML (fun x => wireEval p (.cons x ρ)) xs)
            (xs.length * p.queries wQ (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => simp [anyML, WCost]
        | cons x _ ih =>
            dsimp only [anyML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add (wCost_wireEval_le_comp_queries_on Ans hwt p hU (.cons x ρ))
              (fun b => by
                rcases b with _ | _
                · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
                · simp [WCost])
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | _, _, .mapM K l f, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (mapML (fun x => wireEval f (.cons x ρ)) xs)
            (xs.length * f.queries wQ (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => simp [mapML, WCost]
        | cons x _ ih =>
            dsimp only [mapML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add (wCost_wireEval_le_comp_queries_on Ans hwt f hU (.cons x ρ))
              (fun _ => by
                simpa only [Nat.add_zero] using
                  wCost_bind_add (b₂ := 0) ih (fun _ => by simp [WCost]))
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | _, _, .consumeFirstM K l p mk, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (consumeFirstML (fun x => wireEval p (.cons x ρ))
              (fun x => mk.eval (.cons x ρ)) xs)
            (xs.length * p.queries wQ (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => simp [consumeFirstML, WCost]
        | cons x _ ih =>
            dsimp only [consumeFirstML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add (wCost_wireEval_le_comp_queries_on Ans hwt p hU (.cons x ρ))
              (fun b => by
                rcases b with _ | _
                · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using
                    wCost_bind_add (b₂ := 0) ih (fun _ => by simp [WCost])
                · simp [WCost])
      exact wCost_mono_rem (haux ((l.eval ρ).take K))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))
  | _, _, .foldM K l z f, hU, ρ => by
      dsimp only [wireEval, Comp.queries]
      have haux : ∀ (xs : List _) (acc : _),
          WCost (fun q y => Ans q.1 q.2 y) wt
            (foldML (fun x a => wireEval f (.cons x (.cons a ρ))) acc xs)
            (xs.length * f.queries wQ (fun _ => 0)) := by
        intro xs
        induction xs with
        | nil => intro _; simp [foldML, WCost]
        | cons x _ ih =>
            intro acc
            dsimp only [foldML, List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
            exact wCost_bind_add
              (wCost_wireEval_le_comp_queries_on Ans hwt f hU (.cons x (.cons acc ρ)))
              (fun acc' => ih acc')
      exact wCost_mono_rem (haux ((l.eval ρ).take K) (z.eval ρ))
        (Nat.mul_le_mul_right _ (List.length_take_le K _))

/-- Zero `WCost` whenever all query tags in `cm` satisfy `U` and `wt ⟨g, x⟩ = 0` for `U g`. -/
theorem wCost_zero_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (Ans : AnsPred I) {U : I.Tag → Prop}
    {wt : (wireSpec I).Domain → ℕ} (hwt : ∀ g x, U g → wt ⟨g, x⟩ = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), QueriesIn U cm →
      ∀ (ρ : Env Γ), WCost (fun q y => Ans q.1 q.2 y) wt (wireEval cm ρ) 0
  | _, _, .ret _, _, _ => by simp [wireEval, WCost]
  | _, _, .sample s e, _, ρ => by
      simpa [wireEval] using
        wCost_wireCoins_zero (I := I) (Ok := fun q y => Ans q.1 q.2 y) (wt := wt)
          (I.smp.samp s (e.eval ρ))
  | _, _, .query g e, hU, ρ => by
      dsimp only [wireEval]
      have hq : (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩) :
          OracleComp (unifSpec + wireSpec I) _) =
          (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure) := by simp
      rw [hq]
      simp only [WCost]
      exact ⟨le_of_eq (hwt g (e.eval ρ) hU), fun _ _ => trivial⟩
  | _, _, .bind c k, hU, ρ => by
      simpa [wireEval] using
        wCost_bind_add (wCost_zero_of_queriesIn Ans hwt c hU.1 ρ)
          (fun x => wCost_zero_of_queriesIn Ans hwt k hU.2 (.cons x ρ))
  | _, _, .ite b c d, hU, ρ => by
      dsimp only [wireEval]
      split_ifs
      · exact wCost_zero_of_queriesIn Ans hwt c hU.1 ρ
      · exact wCost_zero_of_queriesIn Ans hwt d hU.2 ρ
  | _, _, .caseOpt e n s, hU, ρ => by
      dsimp only [wireEval]
      rcases e.eval ρ with _ | x
      · exact wCost_zero_of_queriesIn Ans hwt n hU.1 ρ
      · exact wCost_zero_of_queriesIn Ans hwt s hU.2 (.cons x ρ)
  | _, _, .caseSum e l r, hU, ρ => by
      dsimp only [wireEval]
      rcases e.eval ρ with x | y
      · exact wCost_zero_of_queriesIn Ans hwt l hU.1 (.cons x ρ)
      · exact wCost_zero_of_queriesIn Ans hwt r hU.2 (.cons y ρ)
  | _, _, .iter n e body, hU, ρ => by
      dsimp only [wireEval]
      have haux : ∀ k s₀,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (iterM (fun s => wireEval body (.cons s ρ)) k s₀) 0 := by
        intro k
        induction k with
        | zero => intro _; simp [iterM, WCost]
        | succ _ ih =>
            intro s₀
            simpa [iterM] using
              wCost_bind_add (wCost_zero_of_queriesIn Ans hwt body hU (.cons s₀ ρ))
                (fun s' => ih s')
      exact haux n (e.eval ρ)
  | _, _, .findM K l p, hU, ρ => by
      dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (findML (fun x => wireEval p (.cons x ρ)) xs) 0 := by
        intro xs
        induction xs with
        | nil => simp [findML, WCost]
        | cons x _ ih =>
            dsimp only [findML]
            simpa only [Nat.add_zero] using
              wCost_bind_add (b₂ := 0) (wCost_zero_of_queriesIn Ans hwt p hU (.cons x ρ))
                (fun b => by
                  rcases b with _ | _
                  · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
                  · exact wCost_pure _ 0)
      exact haux ((l.eval ρ).take K)
  | _, _, .anyM K l p, hU, ρ => by
      dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (anyML (fun x => wireEval p (.cons x ρ)) xs) 0 := by
        intro xs
        induction xs with
        | nil => simp [anyML, WCost]
        | cons x _ ih =>
            dsimp only [anyML]
            simpa only [Nat.add_zero] using
              wCost_bind_add (b₂ := 0) (wCost_zero_of_queriesIn Ans hwt p hU (.cons x ρ))
                (fun b => by
                  rcases b with _ | _
                  · simpa only [Bool.false_eq_true, ↓reduceIte] using ih
                  · exact wCost_pure _ 0)
      exact haux ((l.eval ρ).take K)
  | _, _, .mapM K l f, hU, ρ => by
      dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (mapML (fun x => wireEval f (.cons x ρ)) xs) 0 := by
        intro xs
        induction xs with
        | nil => simp [mapML, WCost]
        | cons x _ ih =>
            dsimp only [mapML]
            exact wCost_bind_add (b₁ := 0) (b₂ := 0)
              (wCost_zero_of_queriesIn Ans hwt f hU (.cons x ρ))
              (fun _ => wCost_bind_add (b₁ := 0) (b₂ := 0) ih (fun _ => wCost_pure _ 0))
      exact haux ((l.eval ρ).take K)
  | _, _, .consumeFirstM K l p mk, hU, ρ => by
      dsimp only [wireEval]
      have haux : ∀ xs : List _,
          WCost (fun q y => Ans q.1 q.2 y) wt
            (consumeFirstML (fun x => wireEval p (.cons x ρ))
              (fun x => mk.eval (.cons x ρ)) xs) 0 := by
        intro xs
        induction xs with
        | nil => simp [consumeFirstML, WCost]
        | cons x _ ih =>
            dsimp only [consumeFirstML]
            exact wCost_bind_add (b₁ := 0) (b₂ := 0)
              (wCost_zero_of_queriesIn Ans hwt p hU (.cons x ρ))
              (fun b => by
                rcases b with _ | _
                · simpa only [Bool.false_eq_true, ↓reduceIte] using
                    wCost_bind_add (b₁ := 0) (b₂ := 0) ih (fun _ => wCost_pure _ 0)
                · exact wCost_pure _ 0)
      exact haux ((l.eval ρ).take K)
  | _, _, .foldM K l z f, hU, ρ => by
      dsimp only [wireEval]
      have haux : ∀ (xs : List _) (acc : _),
          WCost (fun q y => Ans q.1 q.2 y) wt
            (foldML (fun x a => wireEval f (.cons x (.cons a ρ))) acc xs) 0 := by
        intro xs
        induction xs with
        | nil => intro _; simp [foldML, WCost]
        | cons x _ ih =>
            intro acc
            dsimp only [foldML]
            simpa using wCost_bind_add
              (wCost_zero_of_queriesIn Ans hwt f hU (.cons x (.cons acc ρ)))
              (fun acc' => ih acc')
      exact haux ((l.eval ρ).take K) (z.eval ρ)

theorem genClampOKC_of_genOKC_id {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {g : Gen} {lB req : ℕ} {X : Env Γ → ℕ}
    {cm : Comp O I Γ t}
    (h : GenOKC w RAMMacros.none enc A B g lB req X cm) :
    GenClampOKC A (fun _ _ a => a) w enc A B g lB req X cm :=
  ⟨h.1, let ⟨tm, htm, hok⟩ := h.2
    ⟨tm, htm, fun p offs dst room o hr hblk =>
      compClampOKG_of_compOKG_noChal (U_eq := fun _ => True)
        (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => rfl)
        (hok p offs dst room o hr hblk) (queriesIn_true cm)⟩⟩

/-- **Unified `RAMPhaseRawHaltsAt` builder from `DesSerOKG` + `GenClampOKC` + `WireIso`**
(handles both clamped `pubRed` and unclamped `slot*`/`l*` reductions via `genClampOKC_of_genOKC_id`). -/

theorem iterSum_const (c : ℕ) : ∀ n : ℕ, iterSum (fun _ => c) n = n * c
  | 0 => by simp [iterSum]
  | n + 1 => by
      dsimp only [iterSum]
      rw [iterSum_const c n, Nat.succ_mul]

/-- Lift any `CompXB` witness to `CompXBSum`. -/
theorem compXBSum_of_compXB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (h : CompXB A E EC cm X) :
    CompXBSum A E EC cm X := by
  induction h with
  | ret e X hX => exact .ret e X hX
  | sample s e X hX => exact .sample s e X hX
  | query g e X hX => exact .query g e X hX
  | bind c k Xc Xk X _ _ hXY ihc ihk => exact .bind c k Xc Xk X ihc ihk hXY
  | ite b c d Xc Xd X _ _ hX ihc ihd => exact .ite b c d Xc Xd X ihc ihd hX
  | caseOpt e n s Xn Xs X _ _ hX ihn ihs => exact .caseOpt e n s Xn Xs X ihn ihs hX
  | caseSum e l r Xl Xr X _ _ hX ihl ihr => exact .caseSum e l r Xl Xr X ihl ihr hX
  | iter n e body Xb Y X _ hY hX ihb =>
      exact .iterSum n e body Xb (fun _ => Y) X ihb hY (fun ρ => by
        rw [iterSum_const (Y ρ)]; exact hX ρ)
  | findM K l p Xp X _ hX ihp => exact .findM K l p Xp X ihp hX
  | anyM K l p Xp X _ hX ihp => exact .anyM K l p Xp X ihp hX
  | mapM K l f Xf X _ hX ihf => exact .mapM K l f Xf X ihf hX
  | consumeFirstM K l p mk Xp X _ hX ihp => exact .consumeFirstM K l p mk Xp X ihp hX
  | foldM K l z f Xf Y X _ hY hX ihf => exact .foldM K l z f Xf Y X ihf hY hX

theorem mem_supportWhere_query_inr {ι : Type} {W : OracleSpec ι}
    (P : ∀ q : W.Domain, W.Range q → Prop) (q : W.Domain) (a : W.Range q) :
    a ∈ supportWhere P
      (query (spec := unifSpec + W) (.inr q) : OracleComp (unifSpec + W) (W.Range q)) ↔ P q a := by
  change (a ∈ ⋃ (a' : W.Range q) (_ : P q a'), ({a'} : Set (W.Range q))) ↔ P q a
  simp

theorem supportWhere_ramStep_nonQuery {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (P₁ P₂ : ∀ q : W.Domain, W.Range q → Prop)
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (c : RAMCfg r)
    (hnoQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol)) :
    ∀ st ∈ supportWhere P₁ (ramStep (spec := W) w RAMMacros.none p c),
      st ∈ supportWhere P₂ (ramStep (spec := W) w RAMMacros.none p c) := by
  unfold ramStep
  rcases hp : p[c.pc]? with _ | instr
  · intro _ hst; exact hst
  · dsimp only
    cases instr with
    | query ptr len o ol => exact False.elim (hnoQ ptr len o ol hp)
    | rand dst bits =>
        intro st hst
        rw [supportWhere_eq_support_simulateQ] at hst ⊢
        simpa [implWhere] using hst
    | «macro» id ptr len o ol =>
        dsimp only [RAMMacros.none]
        split_ifs
        · intro st hst
          rw [supportWhere_eq_support_simulateQ] at hst ⊢
          simpa [implWhere] using hst
        · intro _ hst; exact hst
    | const d v | copy d s | bin f d i j | load d a | store a s | jump t | branch cnd t =>
        intro st hst
        rw [supportWhere_eq_support_simulateQ] at hst ⊢
        simpa [implWhere] using hst
    | halt ptr len =>
        dsimp only
        split_ifs <;> intro st hst <;>
          (rw [supportWhere_eq_support_simulateQ] at hst ⊢; simpa [implWhere] using hst)

theorem supportWhere_ramStepWithin_subset_of_qBuf {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r) (maxTime : ℕ)
    (ans₁ ans₂ : W.Domain → ℕ)
    (hAns : ∀ rawLen qbs (q : W.Domain) rest,
      qBufOK rawLen qbs → BitCodec.decode qbs = some (q, rest) → ans₁ q ≤ ans₂ q)
    (c : RAMCfg r)
    (hHere : match p[c.pc]? with
      | some (.query ptr len _ _) =>
          c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime →
          qBufOK (c.data.regs len)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len))
      | _ => True) :
    ∀ st ∈ supportWhere (ShortAnsAt W ans₁) (ramStepWithin (spec := W) w RAMMacros.none maxTime p c),
      st ∈ supportWhere (ShortAnsAt W ans₂) (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) := by
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | instr
  · simp [supportWhere]
  · simp only [hp] at hHere ⊢
    split_ifs with hpre
    · intro st hst
      obtain ⟨st₀, hst₀, hfin⟩ := (mem_supportWhere_bind (ShortAnsAt W ans₁)).1 hst
      refine (mem_supportWhere_bind (ShortAnsAt W ans₂)).2 ⟨st₀, ?_, ?_⟩
      · cases instr with
        | query ptr len o ol =>
            have hqb : qBufOK (c.data.regs len)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) :=
              hHere (by simpa [ramInstrPreCost, Nat.add_assoc] using hpre)
            unfold ramStep at hst₀ ⊢
            simp only [hp] at hst₀ ⊢
            split_ifs at hst₀ ⊢
            · rcases hd : BitCodec.decode (α := W.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rest⟩
              · simp [hd, supportWhere] at hst₀ ⊢; exact hst₀
              · simp only [hd] at hst₀ ⊢
                have hle := hAns _ _ q rest hqb hd
                obtain ⟨ans, hans₁, hst₀'⟩ := (mem_supportWhere_bind (ShortAnsAt W ans₁)).1 hst₀
                rw [mem_supportWhere_query_inr] at hans₁
                have hans₂ : ShortAnsAt W ans₂ q ans := by
                  unfold ShortAnsAt at hans₁ ⊢; omega
                refine (mem_supportWhere_bind (ShortAnsAt W ans₂)).2
                  ⟨ans, (mem_supportWhere_query_inr _ q ans).2 hans₂, ?_⟩
                split_ifs at hst₀' ⊢ <;> simpa only [supportWhere_pure] using hst₀'
            · exact hst₀
        | _ =>
            exact supportWhere_ramStep_nonQuery W (ShortAnsAt W ans₁) (ShortAnsAt W ans₂) w p c
              (by intro ptr len o ol heq; rw [hp] at heq; cases heq) st₀ hst₀
      · cases st₀ with
        | fault => simpa only [supportWhere_pure] using hfin
        | halt out c' =>
            dsimp only at hfin ⊢
            split_ifs at hfin ⊢ <;> simpa only [supportWhere_pure] using hfin
        | next c' =>
            dsimp only at hfin ⊢
            split_ifs at hfin ⊢ <;> simpa only [supportWhere_pure] using hfin
    · simp [supportWhere]

theorem supportWhere_ramRunWithin_subset_of_canonQueriesWhere {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r) (maxTime : ℕ)
    (ans₁ ans₂ : W.Domain → ℕ)
    (hAns : ∀ rawLen qbs (q : W.Domain) rest,
      qBufOK rawLen qbs → BitCodec.decode qbs = some (q, rest) → ans₁ q ≤ ans₂ q) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere W w qBufOK p maxTime ans₁ fuel c →
      ∀ o ∈ supportWhere (ShortAnsAt W ans₁)
          (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c),
        o ∈ supportWhere (ShortAnsAt W ans₂)
          (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c)
  | 0, _, _, o, ho => ho
  | fuel + 1, c, ⟨hHere, hNext⟩, o, ho => by
      dsimp only [ramRunWithin] at ho ⊢
      obtain ⟨st, hst₁, hcont⟩ := (mem_supportWhere_bind (ShortAnsAt W ans₁)).1 ho
      have hst₂ := supportWhere_ramStepWithin_subset_of_qBuf W w qBufOK p maxTime ans₁ ans₂
        hAns c hHere st hst₁
      refine (mem_supportWhere_bind (ShortAnsAt W ans₂)).2 ⟨st, hst₂, ?_⟩
      cases st with
      | fault => simpa [supportWhere_pure] using hcont
      | halt out c' => simpa [supportWhere_pure] using hcont
      | next c' =>
          have hstAns : RAMStep.next c' ∈ supportAnsAt ans₁
              (ramStepWithin (spec := W) w RAMMacros.none maxTime p c) := by
            rwa [supportAnsAt_eq_supportWhere]
          exact supportWhere_ramRunWithin_subset_of_canonQueriesWhere W w qBufOK p maxTime
            ans₁ ans₂ hAns fuel c' (hNext (.next c') hstAns) o hcont

/-- **Phase-level `supportWhere` widening along `RAMPhaseCanonQueriesWhere`**: if every canonical
query buffer decoded along `p` has `ans₁ q ≤ ans₂ q`, then every halting trace under `ans₁` is also
a halting trace under `ans₂` (transferring `< B` touched-memory bounds from `fsWireAnsCap ℓ n` to
`wireAnsBudget ℓ`). -/
theorem supportWhere_ramRunPhase_subset_of_canonQueriesWhere {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r) (T : ℕ)
    (ans₁ ans₂ : W.Domain → ℕ)
    (hAns : ∀ rawLen qbs (q : W.Domain) rest,
      qBufOK rawLen qbs → BitCodec.decode qbs = some (q, rest) → ans₁ q ≤ ans₂ q)
    {snap : RAMSnapshot r} {bs : List Bool}
    (hCan : RAMPhaseCanonQueriesWhere W w qBufOK p T ans₁ snap bs) :
    ∀ o ∈ supportWhere (ShortAnsAt W ans₁) (ramRunPhase (spec := W) w RAMMacros.none p T snap bs),
      o ∈ supportWhere (ShortAnsAt W ans₂) (ramRunPhase (spec := W) w RAMMacros.none p T snap bs) := by
  dsimp only [ramRunPhase]
  rcases hload : ramLoad w snap bs with _ | c₀
  · intro o ho; exact ho
  · exact supportWhere_ramRunWithin_subset_of_canonQueriesWhere W w qBufOK p T ans₁ ans₂ hAns
      T c₀ (hCan c₀ hload)

theorem ramCanonQueriesWhere_mono_qBuf {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w : ℕ) {qBuf₁ qBuf₂ : ℕ → List Bool → Prop}
    (hImp : ∀ rawLen qbs, qBuf₁ rawLen qbs → qBuf₂ rawLen qbs)
    (p : RAMProgram r) (maxTime : ℕ) (ans : W.Domain → ℕ) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere W w qBuf₁ p maxTime ans fuel c →
      ramCanonQueriesWhere W w qBuf₂ p maxTime ans fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨hHere, hNext⟩ =>
      ⟨by rcases hp : p[c.pc]? with _ | instr
          · trivial
          · cases instr with
            | query ptr len o ol =>
                simp only [hp] at hHere
                exact fun ht => hImp _ _ (hHere ht)
            | _ => trivial,
       fun st hst => by
         cases st with
         | next c' =>
             exact ramCanonQueriesWhere_mono_qBuf W w hImp p maxTime ans fuel c'
               (hNext (.next c') hst)
         | _ => trivial⟩

/-- Monotonicity of `RAMPhaseCanonQueriesWhere` in `qBufOK`. -/
theorem ramPhaseCanonQueriesWhere_mono_qBuf {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : ℕ} (w : ℕ) {qBuf₁ qBuf₂ : ℕ → List Bool → Prop}
    (hImp : ∀ rawLen qbs, qBuf₁ rawLen qbs → qBuf₂ rawLen qbs)
    (p : RAMProgram r) (T : ℕ) (ans : W.Domain → ℕ)
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseCanonQueriesWhere W w qBuf₁ p T ans snap bs) :
    RAMPhaseCanonQueriesWhere W w qBuf₂ p T ans snap bs :=
  fun c₀ hload => ramCanonQueriesWhere_mono_qBuf W w hImp p T ans T c₀ (h c₀ hload)

/-! ## §3. `noLIds*`, `eDepth/cDepth_elimDyn*`, `inlR_renameM_comm`, & `bind_*_epi` -/

theorem noLIdsC_reSampC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC (reSampC f c) = noLIdsC c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp only [reSampC, noLIdsC, noLIdsC_reSampC f c, noLIdsC_reSampC f k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [reSampC, noLIdsC, noLIdsC_reSampC f b]

theorem noLIdsE_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      noLIdsE (liftStaticE e) = true := by
  intro Γ t e
  induction e <;> simp [liftStaticE, noLIdsE, *]

theorem noLIdsC_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      noLIdsC (liftStaticC c) = true := by
  intro Γ t c
  induction c <;> simp [liftStaticC, noLIdsC, noLIdsE_liftStaticE, *]

theorem noLIdsE_hybOpMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ o, noLIdsE ((multiMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o) = true := by
  rintro (⟨⟩ | (_ | _ | _ | _ | _ | _ | _))
  · exact noLIdsE_liftStaticE _
  · rfl
  · rfl
  · rfl
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · rfl

theorem noLIdsC_multiSampMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ s, noLIdsC ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = true :=
  fun _ => noLIdsC_liftStaticC _

theorem noLIdsC_multiQueryMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g, noLIdsC ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = true :=
  fun _ => noLIdsC_liftStaticC _

theorem noLIdsE_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE (e.renameM ξ) = noLIdsE e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, ξ, _, .mulK _ a | _, _, ξ, _, .divK _ a | _, _, ξ, _, .modK _ a | _, _, ξ, _, .not a
  | _, _, ξ, _, .fst a | _, _, ξ, _, .snd a | _, _, ξ, _, .inl a | _, _, ξ, _, .inr a
  | _, _, ξ, _, .some a | _, _, ξ, _, .len a | _, _, ξ, _, .tconst a => noLIdsE_renameM ξ a
  | _, _, ξ, _, .op (Sum.inl _) a | _, _, ξ, _, .op (Sum.inr (.idKey _)) a => noLIdsE_renameM ξ a
  | _, _, _, _, .op (Sum.inr (.lIds66 _)) _ => rfl
  | _, _, ξ, _, .add a b | _, _, ξ, _, .sub a b | _, _, ξ, _, .lt a b | _, _, ξ, _, .eqN a b
  | _, _, ξ, _, .and a b | _, _, ξ, _, .pair a b | _, _, ξ, _, .cons a b | _, _, ξ, _, .take a b
  | _, _, ξ, _, .appendL _ a b | _, _, ξ, _, .tget a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ a, noLIdsE_renameM ξ b]
  | _, _, ξ, _, .letE a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ a, noLIdsE_renameM (liftRen ξ) b]
  | _, _, ξ, _, .ite c a b | _, _, ξ, _, .tset c a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ c, noLIdsE_renameM ξ a, noLIdsE_renameM ξ b]
  | _, _, ξ, _, .caseOpt c a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ c, noLIdsE_renameM ξ a,
        noLIdsE_renameM (liftRen ξ) b]
  | _, _, ξ, _, .caseSum c a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ c,
        noLIdsE_renameM (liftRen ξ) a, noLIdsE_renameM (liftRen ξ) b]
  | _, _, ξ, _, .findB _ a b | _, _, ξ, _, .anyB _ a b | _, _, ξ, _, .mapB _ a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ a, noLIdsE_renameM (liftRen ξ) b]
  | _, _, ξ, _, .foldrB _ a b c => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ a, noLIdsE_renameM ξ b,
        noLIdsE_renameM (liftRen (liftRen ξ)) c]

theorem noLIdsC_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noLIdsC (c.renameM ξ) = noLIdsC c
  | _, _, ξ, _, .ret e | _, _, ξ, _, .sample _ e | _, _, ξ, _, .query _ e => noLIdsE_renameM ξ e
  | _, _, ξ, _, .bind c k => by
      simp only [Comp.renameM, noLIdsC, noLIdsC_renameM ξ c, noLIdsC_renameM (liftRen ξ) k]
  | _, _, ξ, _, .ite b c k => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ b, noLIdsC_renameM ξ c, noLIdsC_renameM ξ k]
  | _, _, ξ, _, .caseOpt b c k => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ b, noLIdsC_renameM ξ c,
        noLIdsC_renameM (liftRen ξ) k]
  | _, _, ξ, _, .caseSum b c k => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ b,
        noLIdsC_renameM (liftRen ξ) c, noLIdsC_renameM (liftRen ξ) k]
  | _, _, ξ, _, .iter _ e b | _, _, ξ, _, .findM _ e b | _, _, ξ, _, .anyM _ e b
  | _, _, ξ, _, .mapM _ e b => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ e, noLIdsC_renameM (liftRen ξ) b]
  | _, _, ξ, _, .consumeFirstM _ l p mk => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ l, noLIdsC_renameM (liftRen ξ) p,
        noLIdsE_renameM (liftRen ξ) mk]
  | _, _, ξ, _, .foldM _ l z f => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ l, noLIdsE_renameM ξ z,
        noLIdsC_renameM (liftRen (liftRen ξ)) f]

theorem noLIdsE_compilePureExpr {S₁ : Sig} {O₁ : Ops S₁} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (MB : PureMacroBundle O₁ (dynExtOps O) I₁ I₂)
    (hOp : ∀ o, noLIdsE (MB.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      noLIdsE (compilePureExpr MB e) = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
  | mapB _ _ _ iha ihb => simp [compilePureExpr, noLIdsE, iha, ihb]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb | foldrB _ _ _ _ ihc iha ihb =>
      simp [compilePureExpr, noLIdsE, ihc, iha, ihb]
  | op o _ iha =>
      simp [compilePureExpr, noLIdsE, iha, noLIdsE_renameM, hOp o]

theorem noLIdsC_compilePureComp {S₁ : Sig} {O₁ : Ops S₁} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (MB : PureMacroBundle O₁ (dynExtOps O) I₁ I₂)
    (hOp : ∀ o, noLIdsE (MB.opMacro o) = true)
    (hSmp : ∀ s, noLIdsC (MB.sampMacro s) = true)
    (hQry : ∀ g, noLIdsC (MB.queryMacro g) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      noLIdsC (compilePureComp MB c) = true := by
  have hE : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      noLIdsE (compilePureExpr MB e) = true :=
    noLIdsE_compilePureExpr MB hOp
  intro Γ t c
  induction c with
  | ret e => exact hE e
  | bind _ _ ihc ihk => simp [compilePureComp, noLIdsC, ihc, ihk]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      simp [compilePureComp, noLIdsC, hE b, ihc, ihd]
  | sample s e =>
      simp [compilePureComp, noLIdsC, hE e, compWkTop1, noLIdsC_renameM, hSmp s]
  | query g e =>
      simp [compilePureComp, noLIdsC, hE e, compWkTop1, noLIdsC_renameM, hQry g]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      simp [compilePureComp, noLIdsC, hE e, ih]
  | consumeFirstM _ l _ mk ih => simp [compilePureComp, noLIdsC, hE l, ih, hE mk]
  | foldM _ l z _ ih => simp [compilePureComp, noLIdsC, hE l, hE z, ih]

theorem eDepth_elimDynExpr_le_two_mul_inst {ℓ : ℕ} {Pt : Type}
    {C : Crypto} {encT : Pt → PublicKey} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      noLIdsE e = true →
      eDepth (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e) ≤
        2 * eDepth (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; dsimp [elimDynExpr, instDynExpr, eDepth]; omega
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      intro hno; have := ih hno; dsimp only [elimDynExpr, instDynExpr, eDepth]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
      intro hno; simp only [noLIdsE, Bool.and_eq_true] at hno
      have := iha hno.1; have := ihb hno.2; dsimp only [elimDynExpr, instDynExpr, eDepth]; omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      intro hno; simp only [noLIdsE, Bool.and_eq_true] at hno
      have := ihc hno.1.1; have := iha hno.1.2; have := ihb hno.2
      dsimp only [elimDynExpr, instDynExpr, eDepth]; omega
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      intro hno; simp only [noLIdsE, Bool.and_eq_true] at hno
      have := iha hno.1; have := ihb hno.2; dsimp only [elimDynExpr, instDynExpr, eDepth]; omega
  | foldrB _ a b c iha ihb ihc =>
      intro hno; simp only [noLIdsE, Bool.and_eq_true] at hno
      have := iha hno.1.1; have := ihb hno.1.2; have := ihc hno.2
      dsimp only [elimDynExpr, instDynExpr, eDepth]; omega
  | op o a iha =>
      intro hno
      rcases o with o | (isB | odd)
      · have := iha hno; dsimp only [elimDynExpr, instDynExpr, eDepth]; omega
      · have := iha hno
        have ha1 := eDepth_pos (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a)
        cases isB
        · change max (eDepth (elimDynExpr (pureOpLiftFs ℓ Pt C encT) a)) (1 + 1) + 1 ≤
            2 * (eDepth (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a) + 1 + 1)
          omega
        · change max (eDepth (elimDynExpr (pureOpLiftFs ℓ Pt C encT) a)) (1 + 1) + 1 ≤
            2 * (eDepth (instDynExpr (pureOpLiftFs ℓ Pt C encT) idA idB a) + 1 + 1)
          omega
      · exact Bool.noConfusion hno

theorem cDepth_elimDynComp_le_two_mul_inst {ℓ : ℕ} {Pt : Type}
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t),
      noLIdsC c = true →
      cDepth (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) ≤
        2 * cDepth (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e =>
      intro hno
      have := eDepth_elimDynExpr_le_two_mul_inst idA idB e hno
      dsimp only [elimDynComp, instDynComp, cDepth]; omega
  | bind c k ihc ihk =>
      intro hno; simp only [noLIdsC, Bool.and_eq_true] at hno
      have := ihc hno.1; have := ihk hno.2; dsimp only [elimDynComp, instDynComp, cDepth]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      intro hno; simp only [noLIdsC, Bool.and_eq_true] at hno
      have := eDepth_elimDynExpr_le_two_mul_inst idA idB b hno.1.1
      have := ihc hno.1.2; have := ihd hno.2; dsimp only [elimDynComp, instDynComp, cDepth]; omega
  | iter _ e b ih | findM _ e b ih | anyM _ e b ih | mapM _ e b ih =>
      intro hno; simp only [noLIdsC, Bool.and_eq_true] at hno
      have := eDepth_elimDynExpr_le_two_mul_inst idA idB e hno.1; have := ih hno.2
      dsimp only [elimDynComp, instDynComp, cDepth]; omega
  | consumeFirstM _ l p mk ih =>
      intro hno; simp only [noLIdsC, Bool.and_eq_true] at hno
      have := eDepth_elimDynExpr_le_two_mul_inst idA idB l hno.1.1; have := ih hno.1.2
      have := eDepth_elimDynExpr_le_two_mul_inst idA idB mk hno.2
      dsimp only [elimDynComp, instDynComp, cDepth]; omega
  | foldM _ l z f ih =>
      intro hno; simp only [noLIdsC, Bool.and_eq_true] at hno
      have := eDepth_elimDynExpr_le_two_mul_inst idA idB l hno.1.1
      have := eDepth_elimDynExpr_le_two_mul_inst idA idB z hno.1.2; have := ih hno.2
      dsimp only [elimDynComp, instDynComp, cDepth]; omega

theorem max_add_right_local (a b k : ℕ) : max a b + k = max (a + k) (b + k) := by omega
theorem add_max_right_local (k a b : ℕ) : k + max a b = max (k + a) (k + b) := by omega

theorem hybOpMacro_eDepth_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (o) :
    eDepth (hybOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ 35 := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · dsimp only [hybOpMacro, chainGenExpr, opPure, opSym, eDepth]; decide
  · dsimp only [hybOpMacro, aeadREncExpr, aeadKEncExpr, exprWkTop1, Expr.renameM,
      saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr, opPure, opPtEncPk, opSym, eDepth]
    decide
  · dsimp only [hybOpMacro, aeadRDecExpr, aeadKDecExpr, exprWkTop1, Expr.renameM,
      saltOfSlotAdExpr, eqWireSignalHdrExpr, lHeaderExpr, optBytesEqExpr, pkLitExpr,
      idKeyLitExpr, opPure, opPtEncPk, opSym, eDepth]
    decide
  · dsimp only [hybOpMacro, eDepth]; decide
  · dsimp only [hybOpMacro, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr,
      Expr.renameM, opPure, opPtEncPk, eDepth]
    decide
  · dsimp only [hybOpMacro, eqPlainExpr, opPure, eDepth]; decide
  · dsimp only [hybOpMacro, eqWireSaltCtExpr, opPure, eDepth]; decide
  · dsimp only [hybOpMacro, eDepth]; decide


theorem bind_ret_pro {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {u v : Ty S}
    (e₀ : Expr O Γ u) (k : Comp O I (u :: Γ) v) (ρ : Env Γ)
    (hρ : EnvFitsW w enc ρ) (heFit : exprFitsW w enc e₀ ρ) (heEx : exprExtra E e₀ ρ = 0) :
    (compFitsW w enc A k (.cons (e₀.eval ρ) ρ) → compFitsW w enc A (.bind (.ret e₀) k) ρ) ∧
    gsupp I A (wireEval (.bind (.ret e₀) k) ρ) = gsupp I A (wireEval k (.cons (e₀.eval ρ) ρ)) ∧
    exactXSum A E EC (.bind (.ret e₀) k) ρ = exactXSum A E EC k (.cons (e₀.eval ρ) ρ) := by
  refine ⟨fun hk => ⟨heFit, fun x hx => ?_⟩, by simp [wireEval], ?_⟩
  · rw [mem_gsupp_pure hx]
    exact ⟨exprFitsW_val w enc e₀ ρ hρ heFit, hk⟩
  · dsimp only [exactXSum, wireEval]
    have hg : gsupp I A (pure (e₀.eval ρ)) = {e₀.eval ρ} := by
      ext z; simp [gsupp, OptionT.run_pure]
    rw [hg, Set.image_singleton, csSup_singleton, heEx, Nat.zero_add]

theorem bind_ret_epi {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {u v : Ty S}
    (m : Comp O I Γ u) (e₁ : Expr O (u :: Γ) v) (ρ : Env Γ)
    (hρ : EnvFitsW w enc ρ) (hmFit : compFitsW w enc A m ρ)
    (heFit : ∀ x, exprFitsW w enc e₁ (.cons x ρ))
    (heEx : ∀ x, exprExtra E e₁ (.cons x ρ) = 0) :
    compFitsW w enc A (.bind m (.ret e₁)) ρ ∧
    (∀ z ∈ gsupp I A (wireEval (.bind m (.ret e₁)) ρ),
      ∃ x ∈ gsupp I A (wireEval m ρ), z = e₁.eval (.cons x ρ)) ∧
    exactXSum A E EC (.bind m (.ret e₁)) ρ = exactXSum A E EC m ρ := by
  refine ⟨⟨hmFit, fun x hx => ⟨compFitsW_val w enc A m ρ hρ hmFit x hx, heFit x⟩⟩,
    fun z hz => ?_, ?_⟩
  · obtain ⟨x, hx, hz'⟩ := mem_gsupp_bind hz
    exact ⟨x, hx, mem_gsupp_pure hz'⟩
  · dsimp only [exactXSum]
    have hsup : sSup ((fun x => exprExtra E e₁ (.cons x ρ)) '' gsupp I A (wireEval m ρ)) = 0 := by
      refine Nat.eq_zero_of_le_zero (nat_sSup_le ?_)
      rintro _ ⟨x, _, rfl⟩; exact (heEx x).le
    rw [hsup, Nat.add_zero]

theorem bind_caseSum_epi {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {a b v : Ty S}
    (m : Comp O I Γ (.sum a b))
    (eL : Expr O (a :: .sum a b :: Γ) v)
    (eR : Expr O (b :: .sum a b :: Γ) v)
    (ρ : Env Γ)
    (hρ : EnvFitsW w enc ρ) (hmFit : compFitsW w enc A m ρ)
    (hLFit : ∀ x, exprFitsW w enc eL (.cons x (.cons (.inl x) ρ)))
    (hRFit : ∀ y, exprFitsW w enc eR (.cons y (.cons (.inr y) ρ)))
    (hLEx : ∀ x, exprExtra E eL (.cons x (.cons (.inl x) ρ)) = 0)
    (hREx : ∀ y, exprExtra E eR (.cons y (.cons (.inr y) ρ)) = 0) :
    compFitsW w enc A (.bind m (.caseSum (.var .zero) (.ret eL) (.ret eR))) ρ ∧
    (∀ z ∈ gsupp I A (wireEval (.bind m (.caseSum (.var .zero) (.ret eL) (.ret eR))) ρ),
      (∃ x, .inl x ∈ gsupp I A (wireEval m ρ) ∧ z = eL.eval (.cons x (.cons (.inl x) ρ))) ∨
      (∃ y, .inr y ∈ gsupp I A (wireEval m ρ) ∧ z = eR.eval (.cons y (.cons (.inr y) ρ)))) ∧
    exactXSum A E EC (.bind m (.caseSum (.var .zero) (.ret eL) (.ret eR))) ρ =
      exactXSum A E EC m ρ := by
  refine ⟨⟨hmFit, fun s hs => ⟨compFitsW_val w enc A m ρ hρ hmFit s hs, ?_⟩⟩,
    fun z hz => ?_, ?_⟩
  · rcases s with x | y
    · exact ⟨trivial, hLFit x⟩
    · exact ⟨trivial, hRFit y⟩
  · obtain ⟨s, hs, hz'⟩ := mem_gsupp_bind hz
    rcases s with x | y
    · exact Or.inl ⟨x, hs, mem_gsupp_pure hz'⟩
    · exact Or.inr ⟨y, hs, mem_gsupp_pure hz'⟩
  · dsimp only [exactXSum]
    have hsup : sSup ((fun s => exprExtra E (.var .zero) (.cons s ρ) +
        Sum.elim (fun x => exprExtra E eL (.cons x (.cons s ρ)))
          (fun y => exprExtra E eR (.cons y (.cons s ρ)))
          ((Expr.var .zero : Expr O _ _).eval (.cons s ρ))) '' gsupp I A (wireEval m ρ)) = 0 := by
      refine Nat.eq_zero_of_le_zero (nat_sSup_le ?_)
      rintro _ ⟨s, _, rfl⟩
      rcases s with x | y
      · simp only [exprExtra, Expr.eval, Env.get, Sum.elim_inl, Nat.zero_add]; exact (hLEx x).le
      · simp only [exprExtra, Expr.eval, Env.get, Sum.elim_inr, Nat.zero_add]; exact (hREx y).le
    rw [hsup, Nat.add_zero]


theorem gsuppFiniteAll_unpad {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (A : AnsPred (Iface.addRest I Rt))
    (hfin : GsuppFiniteAll (Iface.addRest I Rt) A) :
    GsuppFiniteAll I (fun g x y => A (.inl g) x y) := by
  refine gsupp_finite_of_ansFinite _ fun g x => ?_
  have hqFin := hfin (wireEval (Comp.query (O := O) (I := Iface.addRest I Rt)
    (Γ := [I.dom g]) (Sum.inl g) (.var .zero)) (.cons x .nil))
  exact hqFin.subset (fun y hy =>
    (mem_gsupp_query_iff A (Sum.inl g) (.var .zero) (.cons x .nil) y).mpr hy)

theorem queries_inlR_zero_samp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (wTag : (Iface.addRest I Rt).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      (Comp.inlR I Rt cm).queries wTag (fun _ => 0) =
        cm.queries (fun g => wTag (.inl g)) (fun _ => 0) := by
  intro Γ t cm
  induction cm <;> simp only [Comp.inlR, Comp.queries, *]

theorem queries_renameM_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wQ : I.Tag → ℕ) (wS : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (cm : Comp O I Γ t),
      (cm.renameM ξ).queries wQ wS = cm.queries wQ wS := by
  intro Γ Δ t ξ cm
  induction cm generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

theorem inlR_renameM_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (cm : Comp O I Γ t),
      Comp.inlR I Rt (cm.renameM ξ) = (Comp.inlR I Rt cm).renameM ξ
  | _, _, _, _, .ret _ => rfl
  | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .bind c k => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt ξ c, inlR_renameM_comm I Rt (liftRen ξ) k]
  | _, _, _, ξ, .ite _ c d => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt ξ c, inlR_renameM_comm I Rt ξ d]
  | _, _, _, ξ, .caseOpt _ n s => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt ξ n, inlR_renameM_comm I Rt (liftRen ξ) s]
  | _, _, _, ξ, .caseSum _ l r => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt (liftRen ξ) l, inlR_renameM_comm I Rt (liftRen ξ) r]
  | _, _, _, ξ, .iter _ _ b => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt (liftRen ξ) b]
  | _, _, _, ξ, .findM _ _ p => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt (liftRen ξ) p]
  | _, _, _, ξ, .anyM _ _ p => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt (liftRen ξ) p]
  | _, _, _, ξ, .mapM _ _ f => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt (liftRen ξ) f]
  | _, _, _, ξ, .consumeFirstM _ _ p _ => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt (liftRen ξ) p]
  | _, _, _, ξ, .foldM _ _ _ f => by
      dsimp only [Comp.inlR, Comp.renameM]
      rw [inlR_renameM_comm I Rt (liftRen (liftRen ξ)) f]


theorem hybOpMacro_lift_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I : Iface (atomicSig ℓ Pt) T} (Emb : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (hℓ : ℓ < 10 ^ 6) (o) :
    (liftE I Emb (fsTbl ℓ Pt pe C encT) (noStbl I) (hybOpMacro (Pt := Pt) C ℓ encT idOf o)).cost +
      3 ≤ 5 * hybOpCU o := by
  have hc := hybOpMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ o
  have hl := liftE_cost_le_add (I := I) (E := Emb) (tbl := fsTbl ℓ Pt pe C encT) (stbl := noStbl I)
    (hybOpMacro (Pt := Pt) C ℓ encT idOf o)
  have hsz := hybOpMacro_size_le (Pt := Pt) C ℓ encT idOf o
  have hlf : loopFreeE (hybOpMacro (Pt := Pt) C ℓ encT idOf o) = true := by
    rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
  have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe) hlf
  have hov : ovE (fsTbl ℓ Pt pe C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) + 3 ≤
      4 * hybOpCU o := by
    rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
    · have hcg := chainGenExpr_size C ℓ encT (Γ := [.prod .nat BV256]) (.snd (.var .zero))
      dsimp only [hybOpMacro, Ops.sum, Sum.elim, CryptoGames.PRG.Costed.prgOps, mapTy,
        hybBaseTy] at h9 ⊢
      simp only [Expr.size] at hcg h9
      dsimp only [hybOpCU]; omega
    · dsimp only [hybOpCU]; omega
    · dsimp only [hybOpCU]; omega
    · simp [hybOpMacro, hybOpCU, ovE]
    · have hInl : ∀ op : ReductionDsl.AtomicPureOp,
          (fsTbl ℓ Pt pe C encT (.inl op)).isSome = false := fun _ => rfl
      have hPtS : (fsTbl ℓ Pt pe C encT (.inr (.inl .ptEncPk))).isSome = true := rfl
      have hPtP : postC (fsTbl ℓ Pt pe C encT) (.inr (.inl .ptEncPk)) = 1 := rfl
      have heqAd : ovE (fsTbl ℓ Pt pe C encT)
          (eqFig8PubAdExpr ℓ Pt C encT (Γ := [.prod fig8PubAdT fig8PubAdT])
            (.fst (.var .zero)) (.snd (.var .zero))) ≤ 60 := by
        simp [eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, opPure, opPtEncPk,
          ovE, qFree, hInl, hPtS, hPtP]
      dsimp only [hybOpMacro, Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, mapTy,
        hybBaseTy, hybOpCU] at heqAd ⊢
      omega
    · simp [hybOpMacro, eqPlainExpr, opPure, hybOpCU, ovE, qFree, fsTbl, OpQTbl.sum, OpQTbl.none']
    · simp [hybOpMacro, eqWireSaltCtExpr, opPure, hybOpCU, ovE, qFree, fsTbl, OpQTbl.sum,
        OpQTbl.none']
    · simp [hybOpMacro, hybOpCU, ovE]
  omega



/-! ## §4. `exprLitsLt_liftE`, `elimDynExpr_renameM`, `tightEN`/`swOpMacroExt`, & `slotLiftE` -/

/-- All `.nat`, `.mulK`/`.divK`/`.modK`, and bounded-loop counts in `e` are `< M`. -/
@[expose] def ExprLitsLt {S : Sig} {O : Ops S} (M : ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => True
  | _, _, .nat n => n < M
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => k < M ∧ ExprLitsLt M a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a | _, _, .op _ a => ExprLitsLt M a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      ExprLitsLt M a ∧ ExprLitsLt M b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      K < M ∧ ExprLitsLt M a ∧ ExprLitsLt M b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
      ExprLitsLt M a ∧ ExprLitsLt M b ∧ ExprLitsLt M c
  | _, _, .foldrB K a b c => K < M ∧ ExprLitsLt M a ∧ ExprLitsLt M b ∧ ExprLitsLt M c

/-- All `.nat` and loop counts in `cm` are `< M`. -/
@[expose] def CompLitsLt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (M : ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => ExprLitsLt M e
  | _, _, .bind c k => CompLitsLt M c ∧ CompLitsLt M k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ExprLitsLt M b ∧ CompLitsLt M c ∧ CompLitsLt M d
  | _, _, .iter K e body | _, _, .findM K e body | _, _, .anyM K e body | _, _, .mapM K e body =>
      K < M ∧ ExprLitsLt M e ∧ CompLitsLt M body
  | _, _, .consumeFirstM K l p mk => K < M ∧ ExprLitsLt M l ∧ CompLitsLt M p ∧ ExprLitsLt M mk
  | _, _, .foldM K l z f => K < M ∧ ExprLitsLt M l ∧ ExprLitsLt M z ∧ CompLitsLt M f

theorem exprLitW_le_nodes_192 {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprLitsLt (2 ^ 192) e → exprLitW e ≤ 386 * exprNodes e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => by
      simp [exprLitW, exprNodes]
  | _, _, .nat n, h => by
      have hb : bits n ≤ 192 := bits_le_of_lt_two_pow (by decide) h
      simp only [exprLitW, exprNodes]; omega
  | _, _, .mulK k a, h | _, _, .divK k a, h | _, _, .modK k a, h => by
      have hb : bits k ≤ 192 := bits_le_of_lt_two_pow (by decide) h.1
      have iha := exprLitW_le_nodes_192 a h.2
      simp only [exprLitW, exprNodes, Nat.mul_add]; omega
  | _, _, .not a, ha | _, _, .fst a, ha | _, _, .snd a, ha | _, _, .inl a, ha | _, _, .inr a, ha
  | _, _, .some a, ha | _, _, .len a, ha | _, _, .tconst a, ha | _, _, .op _ a, ha => by
      have iha := exprLitW_le_nodes_192 a ha
      simp only [exprLitW, exprNodes, Nat.mul_add]; omega
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h
  | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .tget a b, h
  | _, _, .letE a b, h => by
      have iha := exprLitW_le_nodes_192 a h.1
      have ihb := exprLitW_le_nodes_192 b h.2
      simp only [exprLitW, exprNodes, Nat.mul_add]; omega
  | _, _, .appendL K a b, h | _, _, .findB K a b, h
  | _, _, .anyB K a b, h | _, _, .mapB K a b, h => by
      have hbK : bits K ≤ 192 := bits_le_of_lt_two_pow (by decide) h.1
      have iha := exprLitW_le_nodes_192 a h.2.1
      have ihb := exprLitW_le_nodes_192 b h.2.2
      simp only [exprLitW, exprNodes, Nat.mul_add]; omega
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h
  | _, _, .caseSum a b c, h | _, _, .tset a b c, h => by
      have iha := exprLitW_le_nodes_192 a h.1
      have ihb := exprLitW_le_nodes_192 b h.2.1
      have ihc := exprLitW_le_nodes_192 c h.2.2
      simp only [exprLitW, exprNodes, Nat.mul_add]; omega
  | _, _, .foldrB K a b c, h => by
      have hbK : bits K ≤ 192 := bits_le_of_lt_two_pow (by decide) h.1
      have iha := exprLitW_le_nodes_192 a h.2.1
      have ihb := exprLitW_le_nodes_192 b h.2.2.1
      have ihc := exprLitW_le_nodes_192 c h.2.2.2
      simp only [exprLitW, exprNodes, Nat.mul_add]; omega


theorem exprLitsLt_renameM {S : Sig} {O : Ops S} {M : ℕ} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      ExprLitsLt M (e.renameM ξ) ↔ ExprLitsLt M e := by
  intro Γ Δ t ξ e
  induction e generalizing Δ <;> simp only [Expr.renameM, ExprLitsLt, *]

theorem compLitsLt_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {M : ℕ} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      CompLitsLt M (c.renameM ξ) ↔ CompLitsLt M c := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, CompLitsLt, exprLitsLt_renameM, *]

theorem compLitsLt_inlR {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S T') (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ S T') {M : ℕ}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t) :
    CompLitsLt M (Comp.inlR I' Rt c) ↔ CompLitsLt M c := by
  induction c <;> first | exact Iff.rfl | simp only [Comp.inlR, CompLitsLt, *]

theorem compLitsLt_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {M : ℕ} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    CompLitsLt M (reSampC f c) ↔ CompLitsLt M c := by
  induction c <;> first | exact Iff.rfl | simp only [reSampC, CompLitsLt, *]

theorem exprLitsLt_ren {S : Sig} {O : Ops S} {M : ℕ}
    {Γ Δ : List (Ty S)} {t : Ty S} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {e : Expr O Γ t}
    (h : ExprLitsLt M e) : ExprLitsLt M (e.renameM ξ) :=
  (exprLitsLt_renameM ξ e).2 h

theorem compLitsLt_ren {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {M : ℕ} {Γ Δ : List (Ty S)} {t : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {c : Comp O I Γ t}
    (h : CompLitsLt M c) : CompLitsLt M (c.renameM ξ) :=
  (compLitsLt_renameM ξ c).2 h

theorem exprLitsLt_liftE {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {M : ℕ}
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) (Γ : List (Ty S)),
      ExprLitsLt M (((tbl o).get h).postE Γ)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprLitsLt M e → CompLitsLt M (liftE I Emb tbl stbl e) := by
  have hguard : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (c : Comp O (withOpQ I Emb tbl stbl) Γ t),
      ExprLitsLt M e → CompLitsLt M c → CompLitsLt M (guardQ tbl e c) := by
    intro Γ t e c he hc
    dsimp only [guardQ]
    split_ifs
    · exact he
    · exact hc
  intro Γ t e he
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact he
  | @op Γ0 o a iha =>
      dsimp only [liftE]
      split_ifs with h
      · exact ⟨iha he, trivial, hpost o h Γ0⟩
      · exact hguard _ _ he ⟨iha he, trivial⟩
  | mulK _ a iha | divK _ a iha | modK _ a iha =>
      exact hguard _ _ he ⟨iha he.2, he.1, trivial⟩
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha =>
      exact hguard _ _ he ⟨iha he, trivial⟩
  | letE a b iha ihb =>
      exact hguard _ _ he ⟨iha he.1, ihb he.2⟩
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | tget a b iha ihb =>
      exact hguard _ _ he ⟨iha he.1, compLitsLt_ren (ihb he.2), ⟨trivial, trivial⟩⟩
  | appendL _ a b iha ihb =>
      exact hguard _ _ he ⟨iha he.2.1, compLitsLt_ren (ihb he.2.2), he.1, trivial, trivial⟩
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc =>
      exact hguard _ _ he ⟨iha he.1, trivial, compLitsLt_ren (ihb he.2.1),
        compLitsLt_ren (ihc he.2.2)⟩
  | tset a b c iha ihb ihc =>
      exact hguard _ _ he ⟨iha he.1, compLitsLt_ren (ihb he.2.1),
        compLitsLt_ren (ihc he.2.2), trivial, trivial, trivial⟩
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      exact hguard _ _ he ⟨iha he.2.1, he.1, trivial, compLitsLt_ren (ihb he.2.2)⟩
  | foldrB _ a b c iha ihb ihc =>
      refine hguard _ _ he ?_
      dsimp only [CompLitsLt, ExprLitsLt]
      repeat' first
        | refine ⟨?_, ?_⟩
        | exact iha he.2.1
        | exact compLitsLt_ren (ihb he.2.2.1)
        | exact compLitsLt_ren (ihc he.2.2.2)
        | exact he.1
        | trivial

theorem compLitsLt_liftC {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') {M : ℕ}
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) (Γ : List (Ty S)),
      ExprLitsLt M (((tbl o).get h).postE Γ)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompLitsLt M c → CompLitsLt M (liftC I Emb tbl (noStbl I) c) := by
  intro Γ t c hc
  induction c with
  | ret e => exact exprLitsLt_liftE I Emb tbl (noStbl I) hpost e hc
  | bind c k ihc ihk => exact ⟨ihc hc.1, ihk hc.2⟩
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      dsimp only [liftC]
      split_ifs
      · exact ⟨hc.1, ihc hc.2.1, ihd hc.2.2⟩
      · exact ⟨exprLitsLt_liftE I Emb tbl (noStbl I) hpost b hc.1, trivial,
          compLitsLt_ren (ihc hc.2.1), compLitsLt_ren (ihd hc.2.2)⟩
  | sample s e =>
      have he : ExprLitsLt M e := hc
      dsimp only [liftC, noStbl]
      cases qFree tbl e
      · exact ⟨exprLitsLt_liftE I Emb tbl (noStbl I) hpost e he, trivial⟩
      · exact he
  | query g e =>
      have he : ExprLitsLt M e := hc
      dsimp only [liftC]
      cases qFree tbl e
      · exact ⟨exprLitsLt_liftE I Emb tbl (noStbl I) hpost e he, trivial⟩
      · exact he
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
      dsimp only [liftC]
      split_ifs
      · exact ⟨hc.1, hc.2.1, ih hc.2.2⟩
      · exact ⟨exprLitsLt_liftE I Emb tbl (noStbl I) hpost e hc.2.1, hc.1, trivial,
          compLitsLt_ren (ih hc.2.2)⟩
  | consumeFirstM _ l p mk ih =>
      dsimp only [liftC]
      split_ifs
      · exact ⟨hc.1, hc.2.1, ih hc.2.2.1, hc.2.2.2⟩
      · dsimp only [CompLitsLt, ExprLitsLt]
        repeat' first
          | refine ⟨?_, ?_⟩
          | exact exprLitsLt_liftE I Emb tbl (noStbl I) hpost l hc.2.1
          | exact compLitsLt_ren (exprLitsLt_liftE I Emb tbl (noStbl I) hpost mk hc.2.2.2)
          | exact compLitsLt_ren (ih hc.2.2.1)
          | exact hc.1
          | trivial
  | foldM _ l z f ih =>
      dsimp only [liftC]
      split_ifs
      · exact ⟨hc.1, hc.2.1, hc.2.2.1, ih hc.2.2.2⟩
      · dsimp only [CompLitsLt, ExprLitsLt]
        repeat' first
          | refine ⟨?_, ?_⟩
          | exact exprLitsLt_liftE I Emb tbl (noStbl I) hpost l hc.2.1
          | exact compLitsLt_ren (exprLitsLt_liftE I Emb tbl (noStbl I) hpost z hc.2.2.1)
          | exact compLitsLt_ren (ih hc.2.2.2)
          | exact hc.1
          | trivial



@[expose] def liftBotRen {S : Sig} {z : Ty S} :
    (Γ Δ : List (Ty S)) → (∀ ⦃u⦄, Var Γ u → Var Δ u) →
    ∀ ⦃u⦄, Var (Γ ++ [z]) u → Var (Δ ++ [z]) u
  | [], Δ, _, _, .zero => botVar Δ
  | _ :: _, Δ, ξ, _, .zero => wkBotVar Δ (ξ .zero)
  | _ :: Γ, Δ, ξ, _, .succ v => liftBotRen Γ Δ (fun _ w => ξ (.succ w)) v

theorem liftBotRen_botVar {S : Sig} {z : Ty S} :
    ∀ (Γ Δ : List (Ty S)) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftBotRen (z := z) Γ Δ ξ (botVar Γ) = botVar Δ
  | [], _, _ => rfl
  | _ :: Γ, Δ, ξ => liftBotRen_botVar Γ Δ (fun _ w => ξ (.succ w))

theorem liftBotRen_wkBotVar {S : Sig} {z : Ty S} :
    ∀ (Γ Δ : List (Ty S)) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (v : Var Γ t),
      liftBotRen (z := z) Γ Δ ξ (wkBotVar Γ v) = wkBotVar Δ (ξ v)
  | _ :: _, _, _, _, .zero => rfl
  | _ :: Γ, Δ, ξ, _, .succ v => liftBotRen_wkBotVar Γ Δ (fun _ w => ξ (.succ w)) v

theorem liftBotRen_succ {S : Sig} {z a : Ty S} :
    ∀ (Γ Δ : List (Ty S)) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (v : Var (Γ ++ [z]) t),
      liftBotRen (z := z) Γ (a :: Δ) (fun _ w => (ξ w).succ) v =
        (liftBotRen (z := z) Γ Δ ξ v).succ
  | [], _, _, _, .zero => rfl
  | _ :: _, _, _, _, .zero => rfl
  | _ :: Γ, Δ, ξ, _, .succ v => liftBotRen_succ Γ Δ (fun _ w => ξ (.succ w)) v

theorem liftBotRen_liftRen {S : Sig} {z a : Ty S}
    (Γ Δ : List (Ty S)) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∀ {t : Ty S} (v : Var (a :: (Γ ++ [z])) t),
      liftBotRen (z := z) (a :: Γ) (a :: Δ) (liftRen ξ) v =
        liftRen (liftBotRen (z := z) Γ Δ ξ) v
  | _, .zero => rfl
  | _, .succ v => liftBotRen_succ Γ Δ ξ v

theorem liftBotRen_liftRen_eq {S : Sig} {z a : Ty S}
    (Γ Δ : List (Ty S)) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    liftBotRen (z := z) (a :: Γ) (a :: Δ) (liftRen ξ) =
      liftRen (liftBotRen (z := z) Γ Δ ξ) :=
  funext fun _ => funext fun v => liftBotRen_liftRen Γ Δ ξ v

theorem elimDynExpr_renameM {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      elimDynExpr (pureOpLiftFs ℓ Pt C encT) (e.renameM ξ) =
        (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e).renameM (liftBotRen Γ Δ ξ)
  | Γ, Δ, _, ξ, .var v => congrArg Expr.var (liftBotRen_wkBotVar Γ Δ ξ v).symm
  | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _ | _, _, _, _, .none
  | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .op (Sum.inl o) a =>
      congrArg (Expr.op o) (elimDynExpr_renameM ξ a)
  | Γ, Δ, _, ξ, .op (Sum.inr (.idKey isB)) a => by
      have iha := elimDynExpr_renameM ξ a
      have hb : liftRen (a := .unit) (liftBotRen (z := IdsT ℓ Pt) Γ Δ ξ) (botVar Γ).succ =
          (botVar Δ).succ :=
        congrArg (Var.succ (u := .unit)) (liftBotRen_botVar (z := IdsT ℓ Pt) Γ Δ ξ)
      dsimp only [Expr.renameM, elimDynExpr]
      rw [iha]
      refine congrArg (Expr.letE _) ?_
      cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, Expr.renameM, hb]
  | Γ, Δ, _, ξ, .op (Sum.inr (.lIds66 odd)) a => by
      dsimp only [dynExtOps] at a ⊢
      have iha := elimDynExpr_renameM ξ a
      have hb : liftRen (a := .unit) (liftBotRen (z := IdsT ℓ Pt) Γ Δ ξ) (botVar Γ).succ =
          (botVar Δ).succ :=
        congrArg (Var.succ (u := .unit)) (liftBotRen_botVar (z := IdsT ℓ Pt) Γ Δ ξ)
      dsimp only [Expr.renameM, elimDynExpr]
      rw [iha]
      refine congrArg (Expr.letE _) ?_
      cases odd <;>
        (dsimp only [pureOpLiftFs]
         simp only [Bool.false_eq_true, ↓reduceIte, Expr.renameM]
         erw [hb]; rfl)
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a | _, _, _, ξ, .not a
  | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a | _, _, _, ξ, .inl a | _, _, _, ξ, .inr a
  | _, _, _, ξ, .some a | _, _, _, ξ, .len a | _, _, _, ξ, .tconst a => by
      simp only [Expr.renameM, elimDynExpr, elimDynExpr_renameM ξ a]
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .lt a b | _, _, _, ξ, .eqN a b
  | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b
  | _, _, _, ξ, .appendL _ a b | _, _, _, ξ, .tget a b => by
      simp only [Expr.renameM, elimDynExpr, elimDynExpr_renameM ξ a, elimDynExpr_renameM ξ b]
  | _, _, _, ξ, .letE a b | _, _, _, ξ, .findB _ a b | _, _, _, ξ, .anyB _ a b
  | _, _, _, ξ, .mapB _ a b => by
      simp only [Expr.renameM, elimDynExpr, elimDynExpr_renameM ξ a,
        elimDynExpr_renameM (liftRen ξ) b, liftBotRen_liftRen_eq]
  | _, _, _, ξ, .ite c a b | _, _, _, ξ, .tset c a b => by
      simp only [Expr.renameM, elimDynExpr, elimDynExpr_renameM ξ c, elimDynExpr_renameM ξ a,
        elimDynExpr_renameM ξ b]
  | _, _, _, ξ, .caseOpt c a b => by
      simp only [Expr.renameM, elimDynExpr, elimDynExpr_renameM ξ c, elimDynExpr_renameM ξ a,
        elimDynExpr_renameM (liftRen ξ) b, liftBotRen_liftRen_eq]
  | _, _, _, ξ, .caseSum c a b => by
      simp only [Expr.renameM, elimDynExpr, elimDynExpr_renameM ξ c,
        elimDynExpr_renameM (liftRen ξ) a, elimDynExpr_renameM (liftRen ξ) b, liftBotRen_liftRen_eq]
  | _, _, _, ξ, .foldrB _ l z f => by
      simp only [Expr.renameM, elimDynExpr, elimDynExpr_renameM ξ l, elimDynExpr_renameM ξ z,
        elimDynExpr_renameM (liftRen (liftRen ξ)) f, liftBotRen_liftRen_eq]

theorem elimDynComp_renameM {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t),
      elimDynComp (pureOpLiftFs ℓ Pt C encT) (c.renameM ξ) =
        (elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM (liftBotRen Γ Δ ξ) := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e =>
      simp only [Comp.renameM, elimDynComp, elimDynExpr_renameM ξ e]
  | bind c k ihc ihk =>
      simp only [Comp.renameM, elimDynComp, ihc ξ, ihk (liftRen ξ), liftBotRen_liftRen_eq]
  | ite b c d ihc ihd =>
      simp only [Comp.renameM, elimDynComp, elimDynExpr_renameM ξ b, ihc ξ, ihd ξ]
  | caseOpt e n s ihn ihs =>
      simp only [Comp.renameM, elimDynComp, elimDynExpr_renameM ξ e, ihn ξ, ihs (liftRen ξ),
        liftBotRen_liftRen_eq]
  | caseSum e l r ihl ihr =>
      simp only [Comp.renameM, elimDynComp, elimDynExpr_renameM ξ e, ihl (liftRen ξ),
        ihr (liftRen ξ), liftBotRen_liftRen_eq]
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
      simp only [Comp.renameM, elimDynComp, elimDynExpr_renameM ξ e, ih (liftRen ξ),
        liftBotRen_liftRen_eq]
  | consumeFirstM _ l p mk ih =>
      simp only [Comp.renameM, elimDynComp, elimDynExpr_renameM ξ l, ih (liftRen ξ),
        elimDynExpr_renameM (liftRen ξ) mk, liftBotRen_liftRen_eq]
  | foldM _ l z f ih =>
      simp only [Comp.renameM, elimDynComp, elimDynExpr_renameM ξ l, elimDynExpr_renameM ξ z,
        ih (liftRen (liftRen ξ)), liftBotRen_liftRen_eq]

theorem wkBotVar_cons_eq_liftRen {S : Sig} {z a : Ty S} (Γ : List (Ty S)) :
    wkBotVar (u := z) (a :: Γ) = liftRen (a := a) (wkBotVar (u := z) Γ) := by
  funext _ v; cases v <;> rfl

theorem elimDynExpr_liftStaticE {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      elimDynExpr (pureOpLiftFs ℓ Pt C encT) (liftStaticE e) = e.renameM (wkBotVar Γ) := by
  intro Γ t e
  induction e <;>
    simp only [liftStaticE, elimDynExpr, Expr.renameM, wkBotVar_cons_eq_liftRen, *]

theorem elimDynComp_liftStaticC {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t),
      elimDynComp (pureOpLiftFs ℓ Pt C encT) (liftStaticC c) = c.renameM (wkBotVar Γ) := by
  intro Γ t c
  induction c <;>
    simp only [liftStaticC, elimDynComp, Comp.renameM, elimDynExpr_liftStaticE,
      wkBotVar_cons_eq_liftRen, *]

theorem exprNodes_elimDyn_compilePureExpr_le {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps (atomicFsOps ℓ Pt C encT)) I₁ I₂) (opN : O₁.Op → ℕ)
    (hopN : ∀ o, exprNodes (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (M.opMacro o)) ≤ opN o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprNodes (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (compilePureExpr M e)) ≤ srcExprN opN e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      simp only [compilePureExpr, elimDynExpr, exprNodes, srcExprN]; omega
  | op o a iha =>
      dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1, elimDynExpr, exprNodes, srcExprN]
      rw [elimDynExpr_renameM, exprNodes_renameM']
      have ho := hopN o
      omega
  | _ => dsimp only [compilePureExpr, elimDynExpr, exprNodes, srcExprN]; omega

theorem tightENP_elimDyn_of_exprNoOp {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps (atomicFsOps ℓ Pt C encT)) I₁ I₂)
    (tbl : OpQTbl (atomicFsOps ℓ Pt C encT) T') (opN : O₁.Op → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprNoOp e = true →
      (tightENP tbl (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (compilePureExpr M e))).1 = true ∧
      (tightENP tbl (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (compilePureExpr M e))).2.1 =
        srcExprN opN e := by
  intro Γ t e h
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      simp only [compilePureExpr, elimDynExpr, tightENP, srcExprN]; trivial
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      obtain ⟨hq, hn⟩ := iha h
      simp only [compilePureExpr, elimDynExpr, tightENP, srcExprN, hq, hn]; trivial
  | letE a b iha ihb | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
      simp only [exprNoOp, Bool.and_eq_true] at h
      obtain ⟨hqa, hna⟩ := iha h.1
      obtain ⟨hqb, hnb⟩ := ihb h.2
      simp only [compilePureExpr, elimDynExpr, tightENP, srcExprN, hqa, hqb, hna, hnb,
        Bool.and_self]; trivial
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      simp only [exprNoOp, Bool.and_eq_true] at h
      obtain ⟨hqc, hnc⟩ := ihc h.1.1
      obtain ⟨hqa, hna⟩ := iha h.1.2
      obtain ⟨hqb, hnb⟩ := ihb h.2
      simp only [compilePureExpr, elimDynExpr, tightENP, srcExprN, hqc, hqa, hqb, hnc, hna, hnb,
        Bool.and_self]; trivial
  | op _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      exact Bool.noConfusion h

theorem tightEN_elimDyn_compilePureExpr_le {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps (atomicFsOps ℓ Pt C encT)) I₁ I₂)
    (tbl : OpQTbl (atomicFsOps ℓ Pt C encT) T') (opB opN : O₁.Op → ℕ)
    (hopB : ∀ o, tightEN tbl (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (M.opMacro o)) ≤ opB o)
    (hopN : ∀ o, exprNodes (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (M.opMacro o)) ≤ opN o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      tightEN tbl (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (compilePureExpr M e)) ≤
        srcTightEN opB opN e := by
  let L := pureOpLiftFs ℓ Pt C encT
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      simp only [compilePureExpr, elimDynExpr, tightEN, tightENP, srcTightEN]; omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      by_cases h : exprNoOp a = true
      · obtain ⟨hq, hn⟩ := tightENP_elimDyn_of_exprNoOp M tbl opN a h
        simp only [compilePureExpr, elimDynExpr, tightEN, tightENP, srcTightEN, h, hq, hn,
          ↓reduceIte]; omega
      · have hla := tightENP_fst_le tbl (elimDynExpr L (compilePureExpr M a))
        dsimp only [L, compilePureExpr, elimDynExpr, tightEN, tightENP, srcTightEN] at hla iha ⊢
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
  | letE a b iha ihb =>
      by_cases h : (exprNoOp a && exprNoOp b) = true
      · have h' := h; simp only [Bool.and_eq_true] at h'
        obtain ⟨hqa, hna⟩ := tightENP_elimDyn_of_exprNoOp M tbl opN a h'.1
        obtain ⟨hqb, hnb⟩ := tightENP_elimDyn_of_exprNoOp M tbl opN b h'.2
        simp only [compilePureExpr, elimDynExpr, tightEN, tightENP, srcTightEN, h, hqa, hqb, hna,
          hnb, Bool.and_self, ↓reduceIte]; omega
      · have hla := tightENP_fst_le tbl (elimDynExpr L (compilePureExpr M a))
        have hlb := tightENP_fst_le tbl (elimDynExpr L (compilePureExpr M b))
        dsimp only [L, compilePureExpr, elimDynExpr, tightEN, tightENP, srcTightEN] at hla hlb iha ihb ⊢
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      by_cases h : (exprNoOp a && exprNoOp b) = true
      · have h' := h; simp only [Bool.and_eq_true] at h'
        obtain ⟨hqa, hna⟩ := tightENP_elimDyn_of_exprNoOp M tbl opN a h'.1
        obtain ⟨hqb, hnb⟩ := tightENP_elimDyn_of_exprNoOp M tbl opN b h'.2
        simp only [compilePureExpr, elimDynExpr, tightEN, tightENP, srcTightEN, h, hqa, hqb, hna,
          hnb, Bool.and_self, ↓reduceIte]; omega
      · have hla := tightENP_fst_le tbl (elimDynExpr L (compilePureExpr M a))
        have hlb := tightENP_fst_le tbl (elimDynExpr L (compilePureExpr M b))
        dsimp only [L, compilePureExpr, elimDynExpr, tightEN, tightENP, srcTightEN] at hla hlb iha ihb ⊢
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      by_cases h : ((exprNoOp c && exprNoOp a) && exprNoOp b) = true
      · have h' := h; simp only [Bool.and_eq_true] at h'
        obtain ⟨hqc, hnc⟩ := tightENP_elimDyn_of_exprNoOp M tbl opN c h'.1.1
        obtain ⟨hqa, hna⟩ := tightENP_elimDyn_of_exprNoOp M tbl opN a h'.1.2
        obtain ⟨hqb, hnb⟩ := tightENP_elimDyn_of_exprNoOp M tbl opN b h'.2
        simp only [compilePureExpr, elimDynExpr, tightEN, tightENP, srcTightEN, h, hqc, hqa, hqb,
          hnc, hna, hnb, Bool.and_self, ↓reduceIte]; omega
      · have hlc := tightENP_fst_le tbl (elimDynExpr L (compilePureExpr M c))
        have hla := tightENP_fst_le tbl (elimDynExpr L (compilePureExpr M a))
        have hlb := tightENP_fst_le tbl (elimDynExpr L (compilePureExpr M b))
        dsimp only [L, compilePureExpr, elimDynExpr, tightEN, tightENP, srcTightEN] at hlc hla hlb ihc iha ihb ⊢
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
  | op o a iha =>
      have hla := tightENP_fst_le tbl (elimDynExpr L (compilePureExpr M a))
      have hlo := tightENP_fst_le tbl (elimDynExpr L (M.opMacro o))
      have ho : (tightENP tbl (elimDynExpr L (M.opMacro o))).2.2 ≤ opB o := hopB o
      dsimp only [L, compilePureExpr, ReductionDsl.Expr.wkTop1, elimDynExpr, tightEN, tightENP,
        srcTightEN] at hla hlo ho iha ⊢
      rw [elimDynExpr_renameM, tightENP_renameM tbl]
      split_ifs <;> omega
  | findB _ l p _ _ | anyB _ l p _ _ | mapB _ l p _ _ =>
      have hl := exprNodes_elimDyn_compilePureExpr_le M opN hopN l
      have hp := exprNodes_elimDyn_compilePureExpr_le M opN hopN p
      dsimp only [compilePureExpr, elimDynExpr, tightEN, tightENP, exprNodes, srcTightEN]; omega
  | foldrB _ l z f _ _ _ =>
      have hl := exprNodes_elimDyn_compilePureExpr_le M opN hopN l
      have hz := exprNodes_elimDyn_compilePureExpr_le M opN hopN z
      have hf := exprNodes_elimDyn_compilePureExpr_le M opN hopN f
      dsimp only [compilePureExpr, elimDynExpr, tightEN, tightENP, exprNodes, srcTightEN]; omega

theorem tightCN_elimDyn_compilePureComp_le {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    {O₁ : Ops S₁} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps (atomicFsOps ℓ Pt C encT)) I₁ I₂)
    (tbl : OpQTbl (atomicFsOps ℓ Pt C encT) T')
    (opB opN : O₁.Op → ℕ) (sB : I₁.smp.Samp → ℕ) (qB : I₁.Tag → ℕ)
    (hopB : ∀ o, tightEN tbl (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (M.opMacro o)) ≤ opB o)
    (hopN : ∀ o, exprNodes (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (M.opMacro o)) ≤ opN o)
    (hsB : ∀ s, tightCN tbl (elimDynComp (pureOpLiftFs ℓ Pt C encT) (M.sampMacro s)) ≤ sB s)
    (hqB : ∀ g, tightCN tbl (elimDynComp (pureOpLiftFs ℓ Pt C encT) (M.queryMacro g)) ≤ qB g) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      tightCN tbl (elimDynComp (pureOpLiftFs ℓ Pt C encT) (compilePureComp M c)) ≤
        srcTightCN opB opN sB qB c := by
  intro Γ t c
  induction c with
  | ret e => exact tightEN_elimDyn_compilePureExpr_le M tbl opB opN hopB hopN e
  | bind c k ihc ihk => dsimp only [compilePureComp, elimDynComp, tightCN, srcTightCN]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      have hb := tightEN_elimDyn_compilePureExpr_le M tbl opB opN hopB hopN b
      dsimp only [compilePureComp, elimDynComp, tightCN, srcTightCN]; omega
  | sample s e =>
      have he := tightEN_elimDyn_compilePureExpr_le M tbl opB opN hopB hopN e
      have hs := hsB s
      dsimp only [compilePureComp, compWkTop1, elimDynComp, tightCN, srcTightCN]
      rw [elimDynComp_renameM, tightCN_renameM tbl]; omega
  | query g e =>
      have he := tightEN_elimDyn_compilePureExpr_le M tbl opB opN hopB hopN e
      have hq := hqB g
      dsimp only [compilePureComp, compWkTop1, elimDynComp, tightCN, srcTightCN]
      rw [elimDynComp_renameM, tightCN_renameM tbl]; omega
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
      have he := tightEN_elimDyn_compilePureExpr_le M tbl opB opN hopB hopN e
      dsimp only [compilePureComp, elimDynComp, tightCN, srcTightCN]; omega
  | consumeFirstM _ l p mk ih =>
      have hl := tightEN_elimDyn_compilePureExpr_le M tbl opB opN hopB hopN l
      have hmk := tightEN_elimDyn_compilePureExpr_le M tbl opB opN hopB hopN mk
      dsimp only [compilePureComp, elimDynComp, tightCN, srcTightCN]; omega
  | foldM _ l z f ih =>
      have hl := tightEN_elimDyn_compilePureExpr_le M tbl opB opN hopB hopN l
      have hz := tightEN_elimDyn_compilePureExpr_le M tbl opB opN hopB hopN z
      dsimp only [compilePureComp, elimDynComp, tightCN, srcTightCN]; omega

@[expose] def swOpBExt :
    (CryptoGames.OTCCA.Costed.OtccaOp ⊕
      (CryptoGames.OTCCA.Costed.OtccaOp ⊕ CryptoGames.AEAD.Costed.WireOp)) → ℕ :=
  fun o => swOpB o + 40

@[expose] def swOpNExt :
    (CryptoGames.OTCCA.Costed.OtccaOp ⊕
      (CryptoGames.OTCCA.Costed.OtccaOp ⊕ CryptoGames.AEAD.Costed.WireOp)) → ℕ
  | .inl .eqSalt | .inr (.inl .eqSalt) => 6
  | _ => 320

theorem swOpMacroExt_tightEN_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW) :
    ∀ o, tightEN (fsTblAdv ℓ Pt C encT W)
        (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (swOpMacroExt (Pt := Pt) ℓ C encT o)) ≤
      swOpBExt o := by
  let tbl := fsTblAdv ℓ Pt C encT W
  let L := pureOpLiftFs ℓ Pt C encT
  have hno : ∀ o, (tbl (.inl o)).isSome = false := fun _ => rfl
  have hpt : ∀ o, (tbl (.inr (.inl o))).isSome = true := fun _ => rfl
  have hsym : ∀ s, (tbl (.inr (.inr s))).isSome = true := fun _ => rfl
  have haK_e : tightEN tbl (elimDynExpr L (aeadKEncExprExt (Pt := Pt) ℓ C encT)) ≤ 270 := by
    dsimp only [L, aeadKEncExprExt, dynPartyIdKeyE, dynIdKeyE, signalEncodeSerOnlyExpr,
      saltOfSlotAdExpr, lHeaderExpr, pkLitExpr, idKeyLitExpr, opSym, opPure, opPtEncPk,
      liftStaticE, elimDynExpr, pureOpLiftFs]
    simp only [tightEN, tightENP, hno, hpt, hsym,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    omega
  have haK_d : tightEN tbl (elimDynExpr L (aeadKDecExprExt (Pt := Pt) ℓ C encT)) ≤ 390 := by
    dsimp only [L, aeadKDecExprExt, dynPartyIdKeyE, dynIdKeyE, eqWireSignalHdrExpr, lHeaderExpr,
      optBytesEqExpr, exprWkTop1, Expr.renameM, pkLitExpr, idKeyLitExpr, opSym, opPure,
      opPtEncPk, liftStaticE, elimDynExpr, pureOpLiftFs]
    simp only [tightEN, tightENP, hno, hpt, hsym,
      Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    omega
  have haR_e : tightEN tbl (elimDynExpr L (aeadREncExprExt (Pt := Pt) ℓ C encT)) ≤ 320 := by
    have hpK_e : (tightENP tbl (elimDynExpr L (aeadKEncExprExt (Pt := Pt) ℓ C encT))).2.2 ≤ 270 :=
      haK_e
    have hlK_e := tightENP_fst_le tbl (elimDynExpr L (aeadKEncExprExt (Pt := Pt) ℓ C encT))
    dsimp only [L, aeadREncExprExt, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      liftStaticE, elimDynExpr] at hpK_e hlK_e ⊢
    simp only [elimDynExpr_renameM, tightENP_renameM, tightEN, tightENP, hno, hsym,
      Bool.and_self, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  have haR_d : tightEN tbl (elimDynExpr L (aeadRDecExprExt (Pt := Pt) ℓ C encT)) ≤ 470 := by
    have hpK_d : (tightENP tbl (elimDynExpr L (aeadKDecExprExt (Pt := Pt) ℓ C encT))).2.2 ≤ 390 :=
      haK_d
    have hlK_d := tightENP_fst_le tbl (elimDynExpr L (aeadKDecExprExt (Pt := Pt) ℓ C encT))
    dsimp only [L, aeadRDecExprExt, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      liftStaticE, elimDynExpr] at hpK_d hlK_d ⊢
    simp only [elimDynExpr_renameM, tightENP_renameM, tightEN, tightENP, hno, hsym,
      Bool.and_self, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  have hStat := swOpMacro_tightEN_le (Pt := Pt) (ℓ := ℓ) C encT defaultIdOf W
  intro o
  change tightEN tbl (elimDynExpr L _) ≤ swOpBExt o
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, mapTy, swBaseTy, swOpBExt]
    exact haK_e.trans (by decide)
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, mapTy, swBaseTy, swOpBExt]
    exact haK_d.trans (by decide)
  · have h := hStat (.inl .saltOf)
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inl .eqAD)
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inl .eqM)
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inl .eqC)
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.lctTy,
      mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inl .eqSalt)
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, mapTy, swBaseTy, swOpBExt]
    exact haR_e.trans (by decide)
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, mapTy, swBaseTy, swOpBExt]
    exact haR_d.trans (by decide)
  · have h := hStat (.inr (.inl .saltOf))
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inr (.inl .eqAD))
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inr (.inl .eqM))
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inr (.inl .eqC))
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.lctTy,
      mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inr (.inl .eqSalt))
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.AEAD.Costed.wireOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy, swOpBExt]
    exact Nat.le_of_ble_eq_true rfl
  · have h := hStat (.inr (.inr .hdrOf))
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.AEAD.Costed.wireOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inr (.inr .eqHdr))
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.AEAD.Costed.wireOps, mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)
  · have h := hStat (.inr (.inr .fitPlainOp))
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.AEAD.Costed.wireOps, mapTy, swBaseTy, swOpBExt, L] at h ⊢
    rw [elimDynExpr_liftStaticE, Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst.tightEN_renameM]
    exact le_trans h (Nat.le_add_right _ 40)

theorem swOpMacroExt_exprNodes_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey) :
    ∀ o, exprNodes
        (elimDynExpr (pureOpLiftFs ℓ Pt C encT) (swOpMacroExt (Pt := Pt) ℓ C encT o)) ≤
      swOpNExt o := by
  let L := pureOpLiftFs ℓ Pt C encT
  have haK_e : exprNodes (elimDynExpr L (aeadKEncExprExt (Pt := Pt) ℓ C encT)) ≤ 220 := by
    dsimp only [L, aeadKEncExprExt, dynPartyIdKeyE, dynIdKeyE, signalEncodeSerOnlyExpr,
      saltOfSlotAdExpr, lHeaderExpr, pkLitExpr, idKeyLitExpr, opSym, opPure, opPtEncPk,
      liftStaticE, elimDynExpr, pureOpLiftFs]
    simp only [Bool.false_eq_true, ↓reduceIte, exprNodes]
    omega
  have haK_d : exprNodes (elimDynExpr L (aeadKDecExprExt (Pt := Pt) ℓ C encT)) ≤ 260 := by
    dsimp only [L, aeadKDecExprExt, dynPartyIdKeyE, dynIdKeyE, eqWireSignalHdrExpr, lHeaderExpr,
      optBytesEqExpr, exprWkTop1, Expr.renameM, pkLitExpr, idKeyLitExpr, opSym, opPure,
      opPtEncPk, liftStaticE, elimDynExpr, pureOpLiftFs]
    simp only [Bool.false_eq_true, ↓reduceIte, exprNodes]
    omega
  have haR_e : exprNodes (elimDynExpr L (aeadREncExprExt (Pt := Pt) ℓ C encT)) ≤ 320 := by
    have hKe := haK_e
    dsimp only [L, aeadREncExprExt, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      liftStaticE, elimDynExpr] at hKe ⊢
    simp only [elimDynExpr_renameM, exprNodes_renameM', exprNodes]; omega
  have haR_d : exprNodes (elimDynExpr L (aeadRDecExprExt (Pt := Pt) ℓ C encT)) ≤ 320 := by
    have hKd := haK_d
    dsimp only [L, aeadRDecExprExt, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      liftStaticE, elimDynExpr] at hKd ⊢
    simp only [elimDynExpr_renameM, exprNodes_renameM', exprNodes]; omega
  have hStat := swOpMacro_exprNodes_le (Pt := Pt) (ℓ := ℓ) C encT defaultIdOf
  intro o
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, mapTy, swBaseTy, swOpNExt]
    exact haK_e.trans (by decide)
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, mapTy, swBaseTy, swOpNExt]
    exact haK_d.trans (by decide)
  · have h := hStat (.inl .saltOf)
    have hN : swOpN (.inl .saltOf) ≤ swOpNExt (.inl .saltOf) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inl .eqAD)
    have hN : swOpN (.inl .eqAD) ≤ swOpNExt (.inl .eqAD) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inl .eqM)
    have hN : swOpN (.inl .eqM) ≤ swOpNExt (.inl .eqM) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inl .eqC)
    have hN : swOpN (.inl .eqC) ≤ swOpNExt (.inl .eqC) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.lctTy,
      mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inl .eqSalt)
    have hN : swOpN (.inl .eqSalt) ≤ swOpNExt (.inl .eqSalt) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, mapTy, swBaseTy, swOpNExt]
    exact haR_e
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      CryptoGames.AEAD.Costed.lctTy, mapTy, swBaseTy, swOpNExt]
    exact haR_d
  · have h := hStat (.inr (.inl .saltOf))
    have hN : swOpN (.inr (.inl .saltOf)) ≤ swOpNExt (.inr (.inl .saltOf)) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inr (.inl .eqAD))
    have hN : swOpN (.inr (.inl .eqAD)) ≤ swOpNExt (.inr (.inl .eqAD)) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inr (.inl .eqM))
    have hN : swOpN (.inr (.inl .eqM)) ≤ swOpNExt (.inr (.inl .eqM)) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inr (.inl .eqC))
    have hN : swOpN (.inr (.inl .eqC)) ≤ swOpNExt (.inr (.inl .eqC)) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.lctTy,
      mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inr (.inl .eqSalt))
    have hN : swOpN (.inr (.inl .eqSalt)) ≤ swOpNExt (.inr (.inl .eqSalt)) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.OTCCA.Costed.otccaOps, mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · dsimp only [swOpMacroExt, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.AEAD.Costed.wireOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy, swOpNExt]
    exact Nat.le_of_ble_eq_true rfl
  · have h := hStat (.inr (.inr .hdrOf))
    have hN : swOpN (.inr (.inr .hdrOf)) ≤ swOpNExt (.inr (.inr .hdrOf)) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.AEAD.Costed.wireOps, CryptoGames.AEAD.Costed.slotAdTy,
      mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inr (.inr .eqHdr))
    have hN : swOpN (.inr (.inr .eqHdr)) ≤ swOpNExt (.inr (.inr .eqHdr)) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.AEAD.Costed.wireOps, mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN
  · have h := hStat (.inr (.inr .fitPlainOp))
    have hN : swOpN (.inr (.inr .fitPlainOp)) ≤ swOpNExt (.inr (.inr .fitPlainOp)) := by decide
    dsimp only [swOpMacroExt, swOpMacro, Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf,
      Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsGen, CryptoGames.AEAD.Costed.saltWireOps,
      Ops.sum, Sum.elim, CryptoGames.AEAD.Costed.wireOps, mapTy, swBaseTy] at h ⊢
    rw [elimDynExpr_liftStaticE, exprNodes_renameM']; exact le_trans h hN


theorem bits_div_256_of_fits_local {w : ℕ} (hw192 : w ≤ 192) (k : ℕ) (hk : Fits w k) :
    bits k / 256 = 0 := by
  have hlog : Nat.log 2 k < 192 := by
    have hk' : k < 2 ^ 192 := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw192)
    by_cases hz : k = 0
    · subst hz; simp
    · exact (Nat.log_lt_iff_lt_pow (by decide) hz).mpr hk'
  have : bits k = Nat.log 2 k + 1 := rfl
  omega

theorem bytesLen32_op_ok_local {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (bs : Bytes)
    (hbs : 9 * bs.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesLen 32) bs + 1)) ∧
      Fits w bs.length ∧
      (slotE ℓ Pt C encT w).opX (.inl (.bytesLen 32)) bs ≤ 44 * bs.length + 2 ^ 16 := by
  have hSMEq : Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot ℓ n =
      sessQueryMaxSlot ℓ n := rfl
  have hfitLen : Fits w bs.length := by
    have hfb := fits_bytes_of_len hWin hℓ hW bs (by rw [hSMEq]; exact hbs)
    rw [Computational.Proofs.WordRAM.Compile.InlineWordOps.encode_bytes_length] at hfb; exact lt_of_le_of_lt (by omega) hfb
  have hb : bits bs.length / 256 = 0 := bits_div_256_of_fits_local hWin.2 bs.length hfitLen
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesLen 32) bs = (bs.length + 31) / 32 + 2 := by
    change ((bs.length + 31) / 32 + 1) + (bits bs.length / 256 + 1) = _; omega
  have hx := slotE_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT (.bytesLen 32) rfl bs
  have hc : (atomicPureOps ℓ Pt).cost (.bytesLen 32) ≤ 10 := by
    change ((32 : ℕ) + 31) / 32 + bits 32 + 1 ≤ 10
    have : bits 32 = 6 := by decide
    omega
  have hsz : compSz ℓ Pt w (.bytesLen 32) bs = (atomicPureOps ℓ Pt).ioW (.bytesLen 32) bs := rfl
  have hdiv : 32 * (bs.length / 32) ≤ bs.length := Nat.mul_div_le bs.length 32
  have hmul : 1377 * ((bs.length + 31) / 32) ≤ 44 * bs.length + 1377 := by
    have h1 : (bs.length + 31) / 32 ≤ bs.length / 32 + 1 := by omega
    have h2 : 1377 * (bs.length / 32) ≤ 44 * (32 * (bs.length / 32)) := by
      have : 1377 ≤ 44 * 32 := by decide
      calc 1377 * (bs.length / 32)
          ≤ (44 * 32) * (bs.length / 32) := Nat.mul_le_mul_right _ this
        _ = 44 * (32 * (bs.length / 32)) := by ring
    omega
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by rw [hSMEq, hio]; omega), hfitLen, ?_⟩
  rw [hsz, hio] at hx
  linarith

theorem bytesTake32_op_ok_local {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (k : ℕ) (hk : Fits w k) (bs : Bytes)
    (hbs : 9 * bs.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesTake 32) (k, bs) + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 32) (bs.take k) ∧
      (slotE ℓ Pt C encT w).opX (.inl (.bytesTake 32)) (k, bs) ≤ 88 * bs.length + 2 ^ 17 := by
  have hSMEq : Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot ℓ n =
      sessQueryMaxSlot ℓ n := rfl
  have hb : bits k / 256 = 0 := bits_div_256_of_fits_local hWin.2 k hk
  have ht : (bs.take k).length ≤ bs.length := by rw [List.length_take]; exact Nat.min_le_right _ _
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesTake 32) (k, bs) ≤ 2 * (bs.length / 32) + 8 := by
    change (1 + (bits k / 256 + 1) + ((bs.length + 31) / 32 + 1)) +
      (((bs.take k).length + 31) / 32 + 1) ≤ _
    omega
  have hx := slotE_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT (.bytesTake 32) rfl (k, bs)
  have hc : (atomicPureOps ℓ Pt).cost (.bytesTake 32) = 33 := rfl
  have hsz : compSz ℓ Pt w (.bytesTake 32) (k, bs) =
      (atomicPureOps ℓ Pt).ioW (.bytesTake 32) (k, bs) := rfl
  have hdiv : 32 * (bs.length / 32) ≤ bs.length := Nat.mul_div_le bs.length 32
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by rw [hSMEq]; omega),
    fits_bytes_of_len hWin hℓ hW (bs.take k) (by rw [hSMEq]; omega), ?_⟩
  rw [hc, hsz] at hx; omega

theorem bv256Lit0_op_ok_local {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bv256Lit 0#256) () + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) BV256 0#256 ∧
      (slotE ℓ Pt C encT w).opX (.inl (.bv256Lit 0#256)) () ≤ 2 ^ 16 := by
  have hio : (atomicPureOps ℓ Pt).ioW (.bv256Lit 0#256) () ≤ 4 := by
    simp only [Ops.ioW, Ty.io, AtomicSort.io]; omega
  have hx := slotE_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT (.bv256Lit 0#256) rfl ()
  have hc : (atomicPureOps ℓ Pt).cost (.bv256Lit 0#256) = 2 := rfl
  have hsz : compSz ℓ Pt w (.bv256Lit 0#256) () =
      (atomicPureOps ℓ Pt).ioW (.bv256Lit 0#256) () := rfl
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega),
    valFitsW_bv256 hWin 0#256, ?_⟩
  rw [hc, hsz] at hx; omega

theorem slotLiftE_signalEncodeSerOnlyExpr_ok_local {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod wireSignalHdrT (B 32)] =>
        9 * (envHd ρ).2.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧
        9 * (envHd ρ).1.2.1.length + 1 ≤ sessSendMaxSlot ℓ ∧
        ∀ ad ∈ (envHd ρ).1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ)
      (slotLiftE hw0 C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
      (fun _ ser => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (8000 * ℓ + 2 ^ 26) := by
  let argT : Ty (atomicSig ℓ Pt) := .prod wireSignalHdrT (B 32)
  let Γ₀ : List (Ty (atomicSig ℓ Pt)) := [argT]
  let P0 : Env Γ₀ → Prop := fun ρ =>
    9 * (envHd ρ).2.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧
    9 * (envHd ρ).1.2.1.length + 1 ≤ sessSendMaxSlot ℓ ∧
    ∀ ad ∈ (envHd ρ).1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ
  let hdr := Expr.fst (.var .zero : Expr (atomicFsOps ℓ Pt C encT) Γ₀ argT)
  let ctBody := Expr.snd (.var .zero : Expr (atomicFsOps ℓ Pt C encT) Γ₀ argT)
  let pq96 := opPure ℓ Pt C encT (.bytesTake 32) (.pair (.nat 96) (Expr.fst (Expr.snd hdr)))
  let addrs128 : Expr (atomicFsOps ℓ Pt C encT) Γ₀ (.opt (B 32)) :=
    Expr.caseOpt (Expr.snd (Expr.snd hdr)) .none
      (.some (opPure ℓ Pt C encT (.bytesTake 32) (.pair (.nat 128) (.var .zero))))
  let dId : IdentityKey := ⟨dummyKey⟩
  let encArgE := Expr.pair (Expr.fst hdr) (.pair ctBody (.pair pq96 (.pair addrs128
    (.pair (idKeyLitExpr ℓ Pt C encT dId)
      (.pair (idKeyLitExpr ℓ Pt C encT dId) (opPure ℓ Pt C encT (.bv256Lit 0#256) .unit))))))
  let fullE := opSym ℓ Pt C encT .signalMsgEncode encArgE
  let takeE : Expr (atomicFsOps ℓ Pt C encT) (B 32 :: Γ₀) (B 32) :=
    opPure ℓ Pt C encT (.bytesTake 32)
      (.pair (.sub (opPure ℓ Pt C encT (.bytesLen 32) (.var .zero)) (.nat 8)) (.var .zero))
  have hqEncArg : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) encArgE = true := by
    dsimp only [encArgE, pq96, addrs128, hdr, ctBody, qFree, opPure]
    simp only [qFree_idKeyLitExpr]; rfl
  have hEncArg : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftE hw0 C encT encArgE)
      (fun _ x => 9 * x.2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧ x.2.2.1.length ≤ 96 ∧
        ∀ ad ∈ x.2.2.2.1, ad.length ≤ 128)
      (1000 * ℓ + 2 ^ 25) := by
    refine slotLiftE_ret_of_qFree hw0 C encT hqEncArg (fun ρ hp _ => ?_) (fun ρ hp _ => ?_)
      (fun ρ hp _ => ?_)
    · have hId := (idKeyLitExpr_ok hWin hℓ hW C encT dId ρ).1
      dsimp only [Γ₀] at ρ
      cases ρ with
      | cons x ρn =>
        cases ρn
        rcases x with ⟨⟨_, pqv, addrs⟩, ctv⟩
        have hSM : sessSendMaxSlot ℓ ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          unfold sessSendMaxSlot sessQueryMaxSlot; omega
        have h96 : Fits w 96 := fits_of_lt_2p64 hWin.1 (by decide)
        have h128 : Fits w 128 := fits_of_lt_2p64 hWin.1 (by decide)
        have hTpq := bytesTake32_op_ok_local hWin hℓ hW C encT 96 h96 pqv (hp.2.1.trans hSM)
        have hZ := bv256Lit0_op_ok_local hWin hℓ hW C encT
        refine ⟨trivial, trivial, ⟨⟨h96, trivial⟩, hTpq.2.1, hTpq.1⟩, ⟨trivial, ?_⟩,
          hId, hId, ⟨trivial, hZ.2.1, hZ.1⟩⟩
        cases addrs with
        | none => trivial
        | some ad' =>
          have hTad := bytesTake32_op_ok_local hWin hℓ hW C encT 128 h128 ad'
            ((hp.2.2 ad' rfl).trans hSM)
          exact ⟨⟨h128, trivial⟩, hTad.2.1, hTad.1⟩
    · dsimp only [Γ₀] at ρ
      cases ρ with
      | cons x ρn =>
        cases ρn
        rcases x with ⟨⟨_, pqv, addrs⟩, ctv⟩
        refine ⟨hp.1, List.length_take_le 96 pqv, fun a ha => ?_⟩
        cases addrs with
        | none => cases ha
        | some ad' =>
          have haeq : ad'.take 128 = a := Option.some.inj ha
          subst haeq; exact List.length_take_le 128 ad'
    · have hIdW := (idKeyLitExpr_ok hWin hℓ hW C encT dId ρ).2
      dsimp only [Γ₀] at ρ
      cases ρ with
      | cons x ρn =>
        cases ρn
        rcases x with ⟨⟨shv, pqv, addrs⟩, ctv⟩
        have hSM : sessSendMaxSlot ℓ ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          unfold sessSendMaxSlot sessQueryMaxSlot; omega
        have h96 : Fits w 96 := fits_of_lt_2p64 hWin.1 (by decide)
        have h128 : Fits w 128 := fits_of_lt_2p64 hWin.1 (by decide)
        have hp1 : 9 * pqv.length + 1 ≤ sessSendMaxSlot ℓ := hp.2.1
        have hpqLen : pqv.length ≤ 4 * ℓ + 140000 := by unfold sessSendMaxSlot at hp1; omega
        have hTpq := (bytesTake32_op_ok_local hWin hℓ hW C encT 96 h96 pqv (hp1.trans hSM)).2.2
        have hZW := (bv256Lit0_op_ok_local hWin hℓ hW C encT).2.2
        cases addrs with
        | none =>
          change 0 + (0 + (((0 + 0) + (slotE ℓ Pt C encT w).opX (.inl (.bytesTake 32)) (96, pqv)) +
            ((0 + 0) +
              (exprWork (slotE ℓ Pt C encT w).opX (idKeyLitExpr ℓ Pt C encT dId) _ +
                (exprWork (slotE ℓ Pt C encT w).opX (idKeyLitExpr ℓ Pt C encT dId) _ +
                  (0 + (slotE ℓ Pt C encT w).opX (.inl (.bv256Lit 0#256)) ())))))) ≤
              1000 * ℓ + 2 ^ 25
          omega
        | some ad' =>
          have hadB : 9 * ad'.length + 1 ≤ sessSendMaxSlot ℓ := hp.2.2 ad' rfl
          have hadLen : ad'.length ≤ 4 * ℓ + 140000 := by unfold sessSendMaxSlot at hadB; omega
          have hTad := (bytesTake32_op_ok_local hWin hℓ hW C encT 128 h128 ad'
            (hadB.trans hSM)).2.2
          change 0 + (0 + (((0 + 0) + (slotE ℓ Pt C encT w).opX (.inl (.bytesTake 32)) (96, pqv)) +
            ((0 + ((0 + 0) + (slotE ℓ Pt C encT w).opX (.inl (.bytesTake 32)) (128, ad'))) +
              (exprWork (slotE ℓ Pt C encT w).opX (idKeyLitExpr ℓ Pt C encT dId) _ +
                (exprWork (slotE ℓ Pt C encT w).opX (idKeyLitExpr ℓ Pt C encT dId) _ +
                  (0 + (slotE ℓ Pt C encT w).opX (.inl (.bv256Lit 0#256)) ())))))) ≤
              1000 * ℓ + 2 ^ 25
          omega
  have hFull := slotLiftE_signalMsgEncode hw0 C encT hWin hℓ hW hEncArg
  have hTake : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (B 32 :: Γ₀) => P0 (envTl ρ') ∧ 9 * (envHd ρ').length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (slotLiftE hw0 C encT takeE)
      (fun _ ser => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (500 * ℓ + 2 ^ 22) := by
    refine slotLiftE_ret_of_qFree hw0 C encT rfl (fun ρ' hp _ => ?_) (fun ρ' hp _ => ?_)
      (fun ρ' hp _ => ?_)
    · cases ρ' with
      | cons raw _ =>
        have h1 : 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16 := hp.2
        have hrawB : 9 * raw.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          unfold sessQueryMaxSlot; omega
        have hL := bytesLen32_op_ok_local hWin hℓ hW C encT raw hrawB
        have h8 : Fits w 8 := fits_of_lt_2p64 hWin.1 (by decide)
        have hSub : Fits w (raw.length - 8) := lt_of_le_of_lt (Nat.sub_le _ _) hL.2.1
        have hT := bytesTake32_op_ok_local hWin hℓ hW C encT (raw.length - 8) hSub raw hrawB
        exact ⟨⟨⟨⟨trivial, hL.2.1, hL.1⟩, h8⟩, trivial⟩, hT.2.1, hT.1⟩
    · cases ρ' with
      | cons raw _ =>
        have h1 : 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16 := hp.2
        have h2 : (raw.take (raw.length - 8)).length ≤ raw.length := by
          rw [List.length_take]; exact Nat.min_le_right _ _
        change 9 * (raw.take (raw.length - 8)).length + 1 ≤ 24 * ℓ + 2 ^ 16
        omega
    · cases ρ' with
      | cons raw _ =>
        have h1 : 9 * raw.length + 1 ≤ 24 * ℓ + 2 ^ 16 := hp.2
        have hrawB : 9 * raw.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          unfold sessQueryMaxSlot; omega
        have hL := bytesLen32_op_ok_local hWin hℓ hW C encT raw hrawB
        have hSub : Fits w (raw.length - 8) := lt_of_le_of_lt (Nat.sub_le _ _) hL.2.1
        have hT := (bytesTake32_op_ok_local hWin hℓ hW C encT (raw.length - 8) hSub raw hrawB).2.2
        have hLW := hL.2.2
        change (((0 + (slotE ℓ Pt C encT w).opX (.inl (.bytesLen 32)) raw) + 0) + 0) +
          (slotE ℓ Pt C encT w).opX (.inl (.bytesTake 32)) (raw.length - 8, raw) ≤
          500 * ℓ + 2 ^ 22
        omega
  dsimp only [signalEncodeSerOnlyExpr]
  rw [slotLiftE_letE_eq hw0 C encT fullE takeE (by dsimp only [fullE, qFree, opSym]; rfl)]
  exact (SessOK.bind (b := B 32) (Qb := fun _ (ser : Bytes) => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
    hFull hTake).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)



end Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
