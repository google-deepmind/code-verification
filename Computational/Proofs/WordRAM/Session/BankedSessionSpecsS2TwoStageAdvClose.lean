/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessAdv2Spec, sessAllPrimCap, sessPhaseTimeMulti, sessPubAnsCap, sessPubQPred, sessQueryMaxPub, sessQueryMaxSlot, sessSlotAnsCap, and sessSlotQPred appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage -- proof-setup: allow-public-import s2TwoStage_AdvPhaseHyps appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem signatures
public import Computational.Specifications.LibsignalCli.CliBudgets -- proof-setup: allow-public-import X25519Pt, realPEParams, and x25519EncT appear in ground witness signatures
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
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
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimW
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.WireSurjIso

/-!
# Unconditional `#22` Slice `s2` Two-Stage `Adv` Phase Specs (`BankedSessionSpecsS2TwoStageAdvClose`)

**Not trusted.** Discharges `BankedSessionSpecsS2TwoStage.s2TwoStage_AdvPhaseHyps` unconditionally
(`0` open hypothesis bundles, `0` epoch-width binders, `0` wire-floor or wire-ceiling binders,
`0` `[SampleableType Pt]`) for `(dynFsCompiledReds …).multiRed la` and
`(dynFsCompiledReds …).multiRedAuth la`:

* `s2TwoStage_multiRed_advPhaseHyps_at`, `s2TwoStage_multiRed_advPhaseHyps_fsCap`,
  `s2TwoStage_multiRed_advPhaseHyps`,
* `s2TwoStage_multiRedAuth_advPhaseHyps_at`, `s2TwoStage_multiRedAuth_advPhaseHyps_fsCap`,
  `s2TwoStage_multiRedAuth_advPhaseHyps`,
* `s2TwoStage_multiRed_at_closed`, `s2TwoStage_multiRed_fsCap_closed`,
  **`s2TwoStage_multiRed_closed`**,
* `s2TwoStage_multiRedAuth_at_closed`, `s2TwoStage_multiRedAuth_fsCap_closed`,
  **`s2TwoStage_multiRedAuth_closed`**,
* **`s2TwoStage_advClose_witness_regimeA`** (`w = 64, n_red = 2 ^ 20, ℓ = 999999`, `(qep = 8, q = 8)` &
  `(qep = 105, q = 100)`) &
  **`s2TwoStage_advClose_witness_regimeB`** (`w = 192, n_red = 2 ^ 130, ℓ = 999999, q = 2 ^ 30`,
  `qep = 8` & `qep = 2 ^ 30 + 5`)
  — closed `0`-binder ground `X25519Pt` + `realPEParams` `SessAdv2Spec` witnesses across all
  `primImpl` and `la : Bool`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD.Costed (FSort fsStateSampleSort ratchetCodec ratchetQ ratchetR)
open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE
  anyUncompInTransitBody anyUncompInTransitE appendKcE beqBoolE callC callE challengeBody
  chainFromBody chainFromC challsContainsBody challsContainsE corruptReceiverDBody
  corruptReceiverResumeBody corruptSenderBody decIdxBody deliverBody encIdxBody eqAdE eqCE eqME
  findInTransitBody findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls hsCorrAt
  hsCorrKey hsEnded hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin
  hybChDoneC hybFinishAuthC hybFinishC hybHandlePostC hybHandlePreC hybResumeC initHSE injectBody
  isCompromisedBody isCompromisedE isSomeE maxNatE mkHS multiRedAuthProg multiRedProg orE
  otSpecialDecC otSpecialEncC prependNewSkippedBody prgGenE recAd recCt recIdx recMatchesE recMsg
  receiveBody removeFromTransitBody removeFromTransitE revealBody senderKeyBody skippedContainsE
  skippedRemoveBody skippedRemoveE stTy transmitBody withKcE withSkippedE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (idealSamplers otccaIface)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal)
open CryptoVerification.E2E (fsRatchetCostBudgetN idsOf ratchetCostBudgetN
  ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (instBitCodecX25519PtAbstract instInhabitedX25519PtAbstract)
open CryptoVerification.E2E.RAM (FsPubG SlotG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt ansBudgetSum evalRAMPhase ramRunPhase restrictAnsAt stepFuel)
open MainSecurity.RAMBound (nativeWire ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicBaseUnif AtomicSymOp B BV256 Comp Env Expr GameCodec Iface OTCCATag Ops
  PlainT PtT Sig TwoStageCostedReduction Ty U32 U64 UniformSamplerTag Var anyML atomicFsOps
  atomicSig bits consumeFirstML fig8HdrT fig8PubAdOfV fig8PubAdT fig8PubAdV findML foldML
  fsaeadRatchetCodec get_liftRen iterM lctOfV lctT lctV liftRen lpubT mapML one_le_bits slotAdOfV
  slotAdT slotAdV slotOtccaTargetIface unifSamplers wireSaltCtOfV wireSaltCtT wireSaltCtV
  wireSignalHdrT)
open SessionPrim (SessOp instBitCodecSessCod sessPrimSpec)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (chainGenExpr_size exprCostBoundUB
  exprWkTop1_size hybHandlePreC_cost_le hybOpCU hybOpMacro_cost_le hybOpMacro_size_le
  hybResumeC_cost_le lHeaderExpr_size multiQC multiQueryMacro_cost_le multiSC
  multiSampMacro_cost_le saltOfSlotAdExpr_size signalEncodeSerOnlyExpr_size)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsMultiRedAtomic
  fsMultiRedAuthAtomic hybBaseTy hybOpMacro multiMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compCostBound compWkTop1
  compilePureComp compilePureExpr compilePureTwoStageRed exprCostBound mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr
  eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym
  optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed guardQ liftC liftC_cost_le_add liftE liftE_cost_le_add ovC ovE ovG postC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl ptEncTbl
  symTbl)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC WireQDom compQFit_of_queriesIn
  ramPhaseCanonQueriesWhere_of_desSerOK_wireIso ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
  wireQDom_bind_iff wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit desSerOKG_of_desSerOK
  phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr ValFitsW exprFitsW gsupp
  numRegs regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono compOps_inlR compOps_liftC
  exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK regC regSt regT regX
  stStoreCode)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT.toSerNatOKP)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le
  encode_vector_const_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_mono)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  primCallWords stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserNat nserOpt nserPrefixed
  nserProd nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_lct_layEnc sessCodIn
  sessCodLay_layEnc sessCodTy sessPrimAdd_encode_inl sessPrimAdd_encode_inr slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPtDesLen
  sLayPt_layEnc_eq_sLay sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer prefixedFlatSer ptEncDomSer
  regQ_ge13 sEnc_eq_aEnc sessDomIn sessDomSer sessDomSer_bits_add sessDomTy sessDom_tyFlat
  sessOpFlat symOpDomSer tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (phaseOKG_wCost_ramRunPhase_q
  primCallWords_le_div splitQWithin_restrictAnsAt_iff_wCost3 wCost_evalRAMPhase_wireIso
  wtStageExtra wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv2Spec pubNatFit60 pubPairFit
  pubQueryFit sessAdv2Spec_hQOutSem_of_qGame_le sessAllPrimCap sessAllPrimCap_ge_1024
  sessPhaseTimeMulti sessPubAnsCap sessPubAnsCap_pos sessPubQPred sessPubQPred_encode_le
  sessQueryMaxFs sessQueryMaxPub sessQueryMaxSlot sessSendMaxPub sessSendMaxSlot sessSlotAnsCap
  sessSlotAnsCap_pos sessSlotQPred sessSlotQPred_encode_le shortAnsNonemptyAt_sessPrim_of_ge_1024
  slotNatFit60 slotPairFit slotQueryFit)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage (s2TwoStage_AdvPhaseHyps
  s2TwoStage_bank_headroom s2TwoStage_compileComp_fsEMF_canonSum s2TwoStage_multiRed
  s2TwoStage_multiRedAuth s2TwoStage_multiRedAuth_at
  s2TwoStage_multiRed_at s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap
  s2TwoStage_slotOtccaQC_canonOn s2TwoStage_slotQDom s2TwoStage_slotQDom_qBufOK)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey
  defaultIdOf dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed2 instDynComp instDynExpr
  instDynRed2 liftC_elimDynComp_queries_eq liftStaticC liftStaticE noLIdsC noLIdsE pureOpLiftFs
  qFree_elimDynExpr_eq ren2 ren3 ren4)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsMultiRed dynFsMultiRedAuth
  dynFsMultiRedAuthExt dynFsMultiRedAuthExt_inst_fs dynFsMultiRedAuthR_ops dynFsMultiRedExt
  dynFsMultiRedExt_inst_fs dynFsMultiRedR_ops fsMultiRedAtomicExt fsMultiRedAuthAtomicExt
  hybOpMacroExt multiMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst
  dynFsCompiledReds)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftE_elimDynExpr_le exprExtra_elimDynExpr_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (bdd_fold_local compFitsW_inlR_iff
  compFitsW_renameM_iff cons_appendEnv cost_inlR env_get_succ env_get_zero exprExtra_renameM_eq
  gsupp_inlR_eq nat_sSup_le reSampC_elimDynComp reSampC_instDynComp reSampC_renameM
  reSampR2_elimDynRed2 reSampR2_instDynRed2 unpadEC wireEval_consume_mk_append
  wireEval_consume_p_append wireEval_lift1_wk1 wireEval_lift1_wk1_append wireEval_lift2_wk2_append
  wireEval_renameM_eq wireEval_wk1)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb cost_liftC_elimDynComp_le
  emb_qFree_pure liftE_of_qFree maxLIdsC_eq_zero_of_noLIds maxLIdsE_eq_zero_of_noLIds pureOpEmbFs
  wireEval_liftC_elimDynComp_eq wireEval_liftE_elimDynExpr_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsCovAdv fsLiftRest2 fsPadIface fsPadSurj
  fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN fin2PCN fsCovPrimCode
  fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsRatchetPreBitTSer
  fsRatchetPreBitTSer_bits_inl fsRatchetPreBitTSer_bits_inr fsSlotAnsCap nativeRC2 prePCN resPCN
  slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp compOps_reSampC
  fsAdvSampCode fsAdvSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR fsOpB fsPreOpB fsPreOpB0 fsPureOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum fsEMF_eq_fsEMF0 iterSum)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC liftC_compilePureComp_cost_le5
  loopFreeE noOpE ovE_le_nine_mul_size postC_fsTbl)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assocSumCode_length fsRatchetQL
  fsRatchetQLOfQ fsRatchetQL_adm fsRatchetQL_layEnc fsRatchetRTSer fsRatchetRTSer_bits_arm0
  fsRatchetRTSer_bits_arm1 fsRatchetRTSer_bits_arm2 fsRatchetRTSer_bits_arm3
  fsRatchetRTSer_bits_inl_none phaseDesAssoc6Code phaseDesAssoc6Len phaseDesCode phaseDesLen
  singlePhaseCodecCode sumL6)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn liftC_reSampC_cost
  slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch
  cBranches cDepth cDepth_compilePureComp_le_branches cDepth_inlR cDepth_liftC_le cDepth_reSampC
  cDepth_renameM compReq_asm_le_cDepth compXB_le_dynX_of_fsOpB eBranches eBranches_pos eDepth
  eDepth_pos eDepth_renameM fits_hmax_fsRatchetDelta fits_of_lt_2pow64 fsQ_lt_pow31 fsRatchetDelta
  fsRatchetPreBitTSer_tS_ok fsRatchetRTSer_decR_eq fsRatchetRTSer_tS_ok fsTbl_postE_eDepth_le
  inOK_fsHB_of_le mem_gsupp_query_iff)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybHsOK HybPrePost HybReach1
  HybReach2 HybReachP HybSlotOK HybStT anyInTransitE_ok challengeBody_compXBSum
  corruptReceiverResumeBody_ok corruptSenderBody_ok findInTransitE_ok genUpToC_ok hybChDoneC_ok
  hybCompOK hybExprOK hybHandlePostC_ok hybHandlePreC_ok hybResumeC_ok hyb_reachOK2QYT liftC_bind_hyb_ok
  liftC_callC_noOpE_ok liftC_caseOpt_hyb_ok liftC_ite_hyb_ok liftC_ret_hyb_ok
  liftC_ret_noOpE_hyb_ok liftE_caseOpt_hyb_ok liftE_compileOp_ok liftE_noOpE_hyb_ok
  mkHybMacroBundle multiInit_ok op_aeadDec_ok op_eqM_ok otSpecialDecC_ok otSpecialEncC_ok
  otSpecialEncC_sum
  prependNewSkippedBody_ok slotQueryM slotQueryOps slotSampL slotSampOps slotSampleIdeal_ok
  slotSampleIdeal_sum transmitBody_compXBSum valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fig8PubAdBound Fs2LiftKit SlotAdBound
  WireSaltCtBound fig8PubAdBound_mono fig8PubAdBound_of_enc_len liftC_noStbl_renameM
  pubQIn_challenge pubQIn_deliver pubQIn_inject pubQIn_transmit qFree_renameM slotLiftKit
  slotLiftKit_queryDec_ok slotLiftKit_queryEnc_ok valFitsW_bv256 wireSaltCtBound_mono)
open Computational.Proofs.WordRAM.Session.FsSimBase (blockAt_rc2_cd_des blockAt_rc2_cd_ser
  blockAt_rc2_fin_des blockAt_rc2_fin_ser blockAt_rc2_init_des blockAt_rc2_init_ser
  blockAt_rc2_post_des blockAt_rc2_post_ser blockAt_rc2_pre_des blockAt_rc2_pre_ser
  blockAt_rc2_res_des blockAt_rc2_res_ser desSerOKG_cdN desSerOKG_fin2N desSerOKG_preN
  desSerOKG_resN flatDesConst fsPubG_sigma_split fsSlotPadA padDomCodec padPairCodec
  redQueriesIn2_liftRestRed2_isLeft slotG_sigma_split slotOtcca_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimW (ReachOK2QYT)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (fig8PubAdOfV_fig8PubAdV slotAdOfV_slotAdV
  slotOtccaWireBij wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (nativeRC2_cd_touched_lt
  nativeRC2_fin_touched_lt nativeRC2_init_touched_lt nativeRC2_post_touched_lt
  nativeRC2_pre_touched_lt nativeRC2_res_touched_lt ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (RedGenOK2HTSum
  dynMultiRedAuth_genHTSum dynMultiRed_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs (sLayPt_desFOKNT_flat)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (keep_fp_st_ok)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (fsRatchet2StageRC_eq
  fsRatchetCCC fsRatchetCCC_desOKT fsRatchetCCC_serNatOKPT fsRatchetCCF fsRatchetCCF_desOKT
  fsRatchetCCF_serNatOKPT fsRatchetCCI fsRatchetCCI_serNatOKPT fsRatchetCCO fsRatchetCCO_serNatOKPT
  fsRatchetCCP fsRatchetCCP_serNatOKPT fsRatchetCCR fsRatchetCCR_desOKT fsRatchetCCR_serNatOKPT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (desFOKT_assocSum
  desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer (
  ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso ramPhaseRawHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Session.SpkExtCode (desSerOKG_handleN desSerOK_initN handlePCN
  initPCN)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (assocSumVal inOK_of_len_le)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStageAdvClose
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (add_max_right_local
  cDepth_elimDynComp_le_two_mul_inst compXBSum_exactXSum comp_queries_le_add_tags
  comp_queries_mono_tags comp_queries_one_le_cost cost_liftC_elimDynComp_noLIds_le exactXSum
  exactXSum_inlR_eq exactXSum_le_of_compXBSum exactXSum_liftC_elimDynComp_noLIds_le
  exactXSum_renameM_eq gsuppFiniteAll_unpad hybOpMacro_eDepth_le_local hybOpMacro_lift_le_local
  inlR_renameM_comm max_add_right_local noLIdsC_compilePureComp noLIdsC_multiQueryMacroExt
  noLIdsC_multiSampMacroExt noLIdsC_reSampC noLIdsE_hybOpMacroExt queries_inlR_zero_samp
  queries_renameM_eq wCost_of_compXBSum_div wCost_wireEval_queries_tag wCost_zero_of_one_zero
  wTagGame wTagPrim wTag_one_le_add)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage (compileRed2B_nativeRC2_eq_mk
  exprFitsW_anyUncompInTransitE exprFitsW_isCompromisedE_local exprOps_hybOpMacro_local
  flatDesConst_fsRatchetQL_le fsRatchetQL_flat fsRatchetRTSer_bits_len_le_sessPubAnsCap_local
  fsRatchetRTSer_encode_sigma_eq_local guardQ_queries_zero ite_neg_local ite_pos_local
  mul_1024_wtExtra_le_slotOtccaQC_XQ natLeavesFit_fsRatchetQLOfQ nat_encode_len_le_130
  nativeRC2_compilePhase_and_fuel sessPubQPred_to_pubQIn ts2_phase_cd ts2_phase_fin ts2_phase_init
  ts2_phase_post ts2_phase_pre ts2_phase_res valFitsW_of_layEnc_flat wrap2_chDone wrap2_finish
  wrap2_handlePost wrap2_handlePre wrap2_init wrap2_resume)


/-! ## §1. `FsPubG` Output Sigma-Encoding, `SlotG` `ShortAnsNonemptyAt`, & `slotShortAns_to_fsSlotPadA` -/

private theorem shortAnsNonemptyAt_sessPrim_slot_sum {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    {ansSlot : (SlotG Pt ℓ).Domain → ℕ}
    (hSlotPos : ∀ gq, 1 ≤ ansSlot gq) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) (ansBudgetSum bPrim ansSlot) := by
  have hPrim := shortAnsNonemptyAt_sessPrim_of_ge_1024 hPt hbMin
  rintro (pq | gq)
  · obtain ⟨y, hy⟩ := hPrim pq
    refine ⟨y, ?_⟩
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt at hy ⊢
    have hsp := sessPrimAdd_encode_inl (W := SlotG Pt ℓ) pq y
    have hsp0 : BitCodec.encode (⟨pq, y⟩ : Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q) =
        BitCodec.encode pq ++ (instBitCodecSessCod ℓ Pt pq.1).encode y := rfl
    rw [hsp, List.length_append]
    rw [hsp0, List.length_append] at hy
    dsimp only [ansBudgetSum]
    change (false :: BitCodec.encode pq).length + _ ≤ (false :: BitCodec.encode pq).length + bPrim pq
    omega
  · rcases gq with gEnc | gDec
    · refine ⟨(none : (SlotG Pt ℓ).Range (.inl gEnc)), ?_⟩
      unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
      have hsp := sessPrimAdd_encode_inr (ℓ := ℓ) (Pt := Pt) (W := SlotG Pt ℓ)
        (.inl gEnc) none (BitCodec.encode (none : (SlotG Pt ℓ).Range (.inl gEnc)))
        (slotG_sigma_split (.inl gEnc) none)
      rw [hsp, List.length_append]
      have hnone : ((OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inl gEnc)).encode none).length = 1 := rfl
      have hpos := hSlotPos (.inl gEnc)
      rw [hnone]
      dsimp only [ansBudgetSum]
      omega
    · refine ⟨(none : (SlotG Pt ℓ).Range (.inr gDec)), ?_⟩
      unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
      have hsp := sessPrimAdd_encode_inr (ℓ := ℓ) (Pt := Pt) (W := SlotG Pt ℓ)
        (.inr gDec) none (BitCodec.encode (none : (SlotG Pt ℓ).Range (.inr gDec)))
        (slotG_sigma_split (.inr gDec) none)
      rw [hsp, List.length_append]
      have hnone : ((OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inr gDec)).encode none).length = 1 := rfl
      have hpos := hSlotPos (.inr gDec)
      rw [hnone]
      dsimp only [ansBudgetSum]
      omega

private theorem slotShortAns_to_fsSlotPadA {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    {ansSlot : (SlotG Pt ℓ).Domain → ℕ}
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let e := WireIso.ofSurj
      (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    ∀ (g : I_slot.Tag) (x : (I_slot.dom g).denote) (y : (I_slot.cod g).denote),
      g.isLeft = true →
      ShortAnsAt (wireSpec I_slot) ((ansBudgetSum bPrim ansSlot) ∘ e.toQ) ⟨g, x⟩ y →
      fsSlotPadA ℓ Pt C encT w hw0 n_red g x y := by
  intro hI _ _ I_slot e g x y hU hS
  let B := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
  rcases g with (⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r
  · rcases op with _ | (ptOp | symOp)
    · exact nomatch ho
    · cases ptOp
      let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
          (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) C encT o).isSome = true } :=
        ⟨.inr (.inl .ptEncPk), ho⟩
      let gTag : I_slot.Tag := .inl (.inl o')
      unfold ShortAnsAt at hS
      have hdom : BitCodec.encode (⟨gTag, x⟩ : (wireSpec I_slot).Domain) =
          BitCodec.encode (B.toQ gTag x) := rfl
      have hsp : BitCodec.encode
          (⟨⟨gTag, x⟩, y⟩ : Σ q : (Σ g : I_slot.Tag, (I_slot.dom g).denote),
            (wireSpec I_slot).Range q) =
          BitCodec.encode (B.toQ gTag x) ++
            (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) := rfl
      let x₀ := sessDomIn ℓ Pt .ptEnc x
      have htoQ : B.toQ gTag x = .inl ⟨.ptEnc, x₀⟩ := rfl
      have heqQ : e.toQ ⟨gTag, x⟩ = B.toQ gTag x := rfl
      rw [hsp, hdom, List.length_append] at hS
      dsimp only [Function.comp_apply] at hS
      change _ ≤ (BitCodec.encode (B.toQ gTag x)).length +
        ansBudgetSum bPrim ansSlot (e.toQ ⟨gTag, x⟩) at hS
      rw [heqQ, htoQ] at hS
      dsimp only [ansBudgetSum] at hS
      have hcap := hbCap .ptEnc x₀ rfl
      exact (show ((instBitCodecSessCod ℓ Pt .ptEnc).encode
        (sessCodIn ℓ Pt .ptEnc y)).length ≤ bPrim ⟨.ptEnc, x₀⟩ by omega).trans hcap
    · let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
          (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) C encT o).isSome = true } :=
        ⟨.inr (.inr symOp), ho⟩
      let gTag : I_slot.Tag := .inl (.inl o')
      unfold ShortAnsAt at hS
      have hdom : BitCodec.encode (⟨gTag, x⟩ : (wireSpec I_slot).Domain) =
          BitCodec.encode (B.toQ gTag x) := rfl
      have hsp : BitCodec.encode
          (⟨⟨gTag, x⟩, y⟩ : Σ q : (Σ g : I_slot.Tag, (I_slot.dom g).denote),
            (wireSpec I_slot).Range q) =
          BitCodec.encode (B.toQ gTag x) ++
            (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
        cases symOp <;> rfl
      let x₀ := sessDomIn ℓ Pt (.sym symOp) x
      have htoQ : B.toQ gTag x = .inl ⟨.sym symOp, x₀⟩ := by cases symOp <;> rfl
      have heqQ : e.toQ ⟨gTag, x⟩ = B.toQ gTag x := rfl
      rw [hsp, hdom, List.length_append] at hS
      dsimp only [Function.comp_apply] at hS
      change _ ≤ (BitCodec.encode (B.toQ gTag x)).length +
        ansBudgetSum bPrim ansSlot (e.toQ ⟨gTag, x⟩) at hS
      rw [heqQ, htoQ] at hS
      dsimp only [ansBudgetSum] at hS
      have hcap := hbCap (.sym symOp) x₀ rfl
      exact (show ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
        (sessCodIn ℓ Pt (.sym symOp) y)).length ≤ bPrim ⟨.sym symOp, x₀⟩ by omega).trans hcap
  · exact nomatch hs
  · let gTag : I_slot.Tag := .inl (.inr (.inr g₀))
    let tCod := (slotOtccaTargetIface ℓ Pt).cod g₀
    let hadm := slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀
    let hnt := adm_noTbl tCod hadm
    unfold ShortAnsAt at hS
    have hsp := sessPrimAdd_encode_inr (ℓ := ℓ) (Pt := Pt) (W := SlotG Pt ℓ)
      ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ((slotOtccaWireBij ℓ Pt).ansFwd g₀ x y)
      ((OracleRangeCodec.codec (G := SlotG Pt ℓ) ((slotOtccaWireBij ℓ Pt).toQ g₀ x)).encode
        ((slotOtccaWireBij ℓ Pt).ansFwd g₀ x y))
      (slotG_sigma_split ((slotOtccaWireBij ℓ Pt).toQ g₀ x)
        ((slotOtccaWireBij ℓ Pt).ansFwd g₀ x y))
    have hlay := slotOtcca_ans_layEnc g₀ x y
    have hpair : BitCodec.encode
        (⟨⟨gTag, x⟩, y⟩ : Σ q : (Σ g : I_slot.Tag, (I_slot.dom g).denote),
          (wireSpec I_slot).Range q) =
        BitCodec.encode (B.toQ gTag x) ++ layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y :=
      hsp.trans (congrArg (BitCodec.encode (B.toQ gTag x) ++ ·) hlay.symm)
    have hdom : BitCodec.encode (⟨gTag, x⟩ : (wireSpec I_slot).Domain) =
        BitCodec.encode (B.toQ gTag x) := rfl
    have heqQ : e.toQ ⟨gTag, x⟩ = .inr ((slotOtccaWireBij ℓ Pt).toQ g₀ x) := rfl
    rw [hpair, hdom, List.length_append] at hS
    change _ ≤ (BitCodec.encode (B.toQ gTag x)).length +
      ansBudgetSum bPrim ansSlot (e.toQ ⟨gTag, x⟩) at hS
    rw [heqQ] at hS
    dsimp only [ansBudgetSum] at hS
    have hcap := hSlotCap g₀ x
    exact (show (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤
      ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) by omega).trans hcap
  · exact Bool.noConfusion hU

/-! ## §2. `exactXSum` (`CompXBSum` Least Bound), Cost/Query Transfer, & Zero-`.lIds66` `elimDynComp` -/


private theorem compOps_liftC_slot_local {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (K.liftC (compilePureComp MB c)) := by
  intro K sampL queryM MB
  have hPost : Computational.Proofs.WordRAM.Compile.LiftOpsOn.TblPostOps
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) K.tbl := by
    rintro (o | ⟨⟩ | symOp) h
    · exact nomatch h
    · trivial
    · cases symOp <;> trivial
  have hPre : ∀ o : (atomicFsOps ℓ Pt C encT).Op,
      fsPreOpB C encT o →
      (K.tbl o).isSome = true ∨ fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) o := by
    rintro (p | (⟨⟩ | symOp)) hp
    · exact Or.inr hp
    · exact Or.inl rfl
    · cases symOp <;> exact Or.inl rfl
  have hSmp0 := slotSampOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  have hQry0 := slotQueryOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  exact (compOps_inlR _ K.Rt _).2
    (compOps_liftC (I := K.I₀R) (Emb := K.Emb) (tbl := K.tbl) (stbl := noStbl K.I₀R)
      hPost _
      (CompOps.mono hPre _
        (compOps_reSampC (fsSampFn ℓ Pt w hw0) _
          (compOps_compilePureComp MB (exprOps_hybOpMacro_local C encT idOf)
            (fun s => by
              rcases s with s₀ | (_ | _ | (_ | _))
              · exact hSmp0 s₀
              all_goals trivial)
            hQry0 c))))


private theorem slot2_lift_phases {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w)
    (pInit : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [.unit] (.prod .unit stTy))
    (pPre : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, ratchetQ] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
    (pCD : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool] .unit)
    (pRes : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .unit, .unit] (.prod ratchetR stTy))
    (pPost : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, ratchetQ] (.prod ratchetR stTy))
    (pFin : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool, .unit] .bool) :
    let K := slotLiftKit ℓ Pt C encT w hw n
    let MB := mkHybMacroBundle C encT idOf K _
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit)
          (fsaeadRatchetCodec ℓ Pt)
          (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
          { σ := stTy, π := .unit, init := pInit, handlePre := pPre,
            chDone := pCD, resume := pRes, handlePost := pPost, finish := pFin }))
    RL.init = K.liftC (compilePureComp MB pInit) ∧
    RL.handlePre = K.liftC (compilePureComp MB pPre) ∧
    RL.chDone = K.liftC (compilePureComp MB pCD) ∧
    RL.resume = K.liftC (compilePureComp MB pRes) ∧
    RL.handlePost = K.liftC (compilePureComp MB pPost) ∧
    RL.finish = K.liftC (compilePureComp MB pFin) := by
  dsimp only [reSampR2, compilePureTwoStageRed]
  have hMB : multiMacroBundle (Pt := Pt) C ℓ encT idOf =
      mkHybMacroBundle C encT idOf
        (slotLiftKit ℓ Pt C encT w hw n)
        (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (w := w) (n := n) hw)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (w := w) (n := n) hw) := by
    dsimp only [multiMacroBundle, mkHybMacroBundle, slotSampL, slotQueryM]
    congr 1
    · funext s
      rcases s with ⟨⟩ | (_ | _ | ⟨_ | _⟩) <;> rfl
    · funext g; cases g <;> rfl
  have hCg : ∀ {Γ t} (p : Comp (HOps0 C ℓ encT idOf)
        ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
          (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t)
      (M₁ M₂ : PureMacroBundle (HOps0 C ℓ encT idOf) (atomicFsOps ℓ Pt C encT)
        ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
          (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (slotOtccaTargetIface ℓ Pt))
      (hM : M₁ = M₂),
      HEq ((slotLiftKit ℓ Pt C encT w hw n).liftC (compilePureComp M₁ p))
          ((slotLiftKit ℓ Pt C encT w hw n).liftC (compilePureComp M₂ p)) := by
    intro _ _ _ _ _ hM; subst hM; rfl
  exact ⟨eq_of_heq (hCg pInit _ _ hMB), eq_of_heq (hCg pPre _ _ hMB),
    eq_of_heq (hCg pCD _ _ hMB), eq_of_heq (hCg pRes _ _ hMB),
    eq_of_heq (hCg pPost _ _ hMB), eq_of_heq (hCg pFin _ _ hMB)⟩


private theorem multiSampMacro_cDepth_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (s) :
    cDepth ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ 35 := by
  rcases s with ⟨⟨⟩⟩ | (_ | _ | b)
  · dsimp only [multiMacroBundle, sampleIdealComp, sampleU64Comp, signalEncodeSerOnlyExpr,
      exprWkTop1, Expr.renameM, lHeaderExpr, saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr,
      opPure, opPtEncPk, opSym, cDepth, eDepth]
    decide
  · dsimp only [multiMacroBundle, cDepth, eDepth]; decide
  · dsimp only [multiMacroBundle, cDepth, eDepth]; decide
  · cases b <;> (dsimp only [multiMacroBundle, cDepth, eDepth]; decide)

private theorem multiQueryMacro_cDepth_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (g) :
    cDepth ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) ≤ 35 := by
  cases g <;> (dsimp only [multiMacroBundle, cDepth, eDepth]; decide)

private theorem static_multiRed_pre_cDepth_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool) :
    let I₀' := otccaIface (S := Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    let N := if la then qR + (maxForwardJumps + 1) else qR
    let sampId : ∀ {Δ}, Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
          Δ (CryptoGames.FSAEAD.Costed.bt .ct) :=
      fun ia => Comp.sample
        (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' (Pt := Pt) C ℓ encT idOf)
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' (Pt := Pt) C ℓ encT)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia
    let sEncOpt : Option (∀ {Δ},
        Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
          (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT) Δ
          (CryptoGames.FSAEAD.Costed.bt .ct)) :=
      some (fun {Δ} => otSpecialEncC (Γ := Δ) ae G 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let sDecOpt : Option (∀ {Δ},
        Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
          (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT) Δ
          (.opt (CryptoGames.FSAEAD.Costed.bt .msg))) :=
      some (fun {Δ} => otSpecialDecC (Γ := Δ) ae G 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    cDepth (hybHandlePreC (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la sampId sEncOpt sDecOpt) ≤ 85 ∧
    cBranches (hybHandlePreC (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la sampId sEncOpt sDecOpt) ≤ 8 := by
  intro I₀' ae G N sampId sEncOpt sDecOpt
  have hGenStep : ∀ {Δ},
      cDepth (genStepKcBody (I₀ := I₀') ae G 1 1 (Γ := Δ)) ≤ 20 ∧
      cBranches (genStepKcBody (I₀ := I₀') ae G 1 1 (Γ := Δ)) ≤ 1 := by
    intro Δ
    dsimp only [genStepKcBody, appendKcE, prgGenE, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Expr.v4, Expr.v5, Expr.v6, Expr.v7, cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hGenUp : ∀ (jPos : ℕ) {Δ}
      (i : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ .nat)
      (s : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ stTy),
      cDepth (genUpToC (I₀ := I₀') ae G 1 1 maxForwardJumps jPos i s) ≤ max (eDepth i) (eDepth s) + 25 ∧
      cBranches (genUpToC (I₀ := I₀') ae G 1 1 maxForwardJumps jPos i s) ≤ max (eBranches i) (eBranches s) := by
    intro jPos Δ i s
    have := eDepth_pos s
    have := eBranches_pos s
    dsimp only [genUpToC, genUpToBody, withKcE, hsNKeys, hsKeysT, callC]
    generalize hbs : genStepKcBody (I₀ := I₀') ae G 1 1 (Γ := _) = bs
    have hbs_b : cDepth bs ≤ 20 ∧ cBranches bs ≤ 1 := by rw [← hbs]; exact hGenStep
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hEncIdx : ∀ {Δ},
      cDepth (encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 N sampId sEncOpt (Γ := Δ)) ≤ 40 ∧
      cBranches (encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 N sampId sEncOpt (Γ := Δ)) ≤ 3 := by
    intro Δ
    dsimp only [encIdxBody, sampId, sEncOpt, otSpecialEncC, hsKeysT, isCompromisedE,
      isCompromisedBody, hsCorrAt, aeadEncE, callE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Expr.v4, Expr.v5, cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hDecIdx : ∀ {Δ},
      cDepth (decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 N sDecOpt (Γ := Δ)) ≤ 40 ∧
      cBranches (decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 N sDecOpt (Γ := Δ)) ≤ 3 := by
    intro Δ
    dsimp only [decIdxBody, sDecOpt, otSpecialDecC, hsKeysT, isCompromisedE, isCompromisedBody,
      hsCorrAt, aeadDecE, callE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hPrep : ∀ {Δ},
      cDepth (prependNewSkippedBody
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 maxForwardJumps (Γ := Δ)) ≤ 15 ∧
      cBranches (prependNewSkippedBody
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 maxForwardJumps (Γ := Δ)) ≤ 1 := by
    intro Δ
    dsimp only [prependNewSkippedBody, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hRecv : ∀ {Δ},
      cDepth (receiveBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N la sDecOpt (Γ := Δ)) ≤ 60 ∧
      cBranches (receiveBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N la sDecOpt (Γ := Δ)) ≤ 5 := by
    intro Δ
    unfold receiveBody
    dsimp only [skippedContainsE, skippedRemoveE, skippedRemoveBody, withSkippedE,
      hsSkipped, hsRecvIdx, hsLastSent, isCompromisedE, isCompromisedBody, hsCorrAt, orE, callE, callC]
    generalize hg0 : genUpToC (I₀ := I₀') ae G 1 1 maxForwardJumps N
      (.fst (.snd (.snd (.fst .v0)))) (.snd .v0) = g0
    generalize hd0 : decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      ae G 1 1 N sDecOpt (Γ := _) = d0
    generalize hd0' : decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      ae G 1 1 N sDecOpt (Γ := _) = d0'
    generalize hp0 : prependNewSkippedBody
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      ae G 1 1 maxForwardJumps (Γ := _) = p0
    have hg0_b : cDepth g0 ≤ 31 ∧ cBranches g0 ≤ 1 := by
      rw [← hg0]
      exact ⟨(hGenUp N _ _).1.trans
          (by simp only [Expr.v0, eDepth, max_add_right_local, Nat.reduceAdd, Nat.max_le]; omega),
        (hGenUp N _ _).2.trans
          (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
    have hd0_b : cDepth d0 ≤ 40 ∧ cBranches d0 ≤ 3 := by rw [← hd0]; exact hDecIdx
    have hd0'_b : cDepth d0' ≤ 40 ∧ cBranches d0' ≤ 3 := by rw [← hd0']; exact hDecIdx
    have hp0_b : cDepth p0 ≤ 15 ∧ cBranches p0 ≤ 1 := by rw [← hp0]; exact hPrep
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hSk : ∀ {Δ},
      cDepth (senderKeyBody (I₀ := I₀') ae G 1 1 qR (Γ := Δ)) ≤ 25 ∧
      cBranches (senderKeyBody (I₀ := I₀') ae G 1 1 qR (Γ := Δ)) ≤ 1 := by
    intro Δ
    dsimp only [senderKeyBody, revealBody, chainFromC, chainFromBody, hsCorrAt, hsCorrKey,
      hsLastSent, prgGenE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hCs : ∀ {Δ},
      cDepth (corruptSenderBody (I₀ := I₀') ae G 1 1 qR la (Γ := Δ)) ≤ 35 ∧
      cBranches (corruptSenderBody (I₀ := I₀') ae G 1 1 qR la (Γ := Δ)) ≤ 2 := by
    intro Δ
    unfold corruptSenderBody
    generalize hsk0 : senderKeyBody (I₀ := I₀') ae G 1 1 qR (Γ := _) = sk0
    have hsk0_b : cDepth sk0 ≤ 25 ∧ cBranches sk0 ≤ 1 := by rw [← hsk0]; exact hSk
    dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin,
      hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hTr : ∀ {Δ},
      cDepth (transmitBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N sampId sEncOpt (Γ := Δ)) ≤ 60 ∧
      cBranches (transmitBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N sampId sEncOpt (Γ := Δ)) ≤ 4 := by
    intro Δ
    unfold transmitBody
    dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
      hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
    generalize hg0 : genUpToC (I₀ := I₀') ae G 1 1 maxForwardJumps N _ _ = g0
    generalize he0 : encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      ae G 1 1 N sampId sEncOpt (Γ := _) = e0
    have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
      rw [← hg0]
      exact ⟨(hGenUp N _ _).1.trans
          (by simp only [Expr.v0, eDepth, max_add_right_local, Nat.reduceAdd, Nat.max_le]; omega),
        (hGenUp N _ _).2.trans
          (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
    have he0_b : cDepth e0 ≤ 40 ∧ cBranches e0 ≤ 3 := by rw [← he0]; exact hEncIdx
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hCh : ∀ {Δ},
      cDepth (challengeBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N sampId sEncOpt (Γ := Δ)) ≤ 60 ∧
      cBranches (challengeBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N sampId sEncOpt (Γ := Δ)) ≤ 4 := by
    intro Δ
    unfold challengeBody
    dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
      hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, orE, isSomeE, callC]
    generalize hg0 : genUpToC (I₀ := I₀') ae G 1 1 maxForwardJumps N _ _ = g0
    generalize he0 : encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      ae G 1 1 N sampId sEncOpt (Γ := _) = e0
    have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
      rw [← hg0]
      exact ⟨(hGenUp N _ _).1.trans
          (by simp only [Expr.v0, eDepth, max_add_right_local, Nat.reduceAdd, Nat.max_le]; omega),
        (hGenUp N _ _).2.trans
          (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
    have he0_b : cDepth e0 ≤ 40 ∧ cBranches e0 ≤ 3 := by rw [← he0]; exact hEncIdx
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hDl : ∀ {Δ},
      cDepth (deliverBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la sDecOpt (Γ := Δ)) ≤ 75 ∧
      cBranches (deliverBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la sDecOpt (Γ := Δ)) ≤ 8 := by
    intro Δ
    unfold deliverBody
    dsimp only [findInTransitE, findInTransitBody, recMatchesE, eqAdE, eqCE, eqME,
      recIdx, recAd, recMsg, recCt, isCompromisedE, isCompromisedBody, challsContainsBody,
      removeFromTransitE, removeFromTransitBody, maxNatE, orE, mkHS, hsB, hsLastSent, hsCorrAt,
      hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey,
      hsSkipped, callE, callC]
    generalize hr0 : receiveBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N la sDecOpt (Γ := _) = r0
    have hr0_b : cDepth r0 ≤ 60 ∧ cBranches r0 ≤ 5 := by rw [← hr0]; exact hRecv
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, add_max_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, add_max_right_local,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hIj : ∀ {Δ},
      cDepth (injectBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la sDecOpt (Γ := Δ)) ≤ 75 ∧
      cBranches (injectBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la sDecOpt (Γ := Δ)) ≤ 8 := by
    intro Δ
    unfold injectBody
    dsimp only [anyInTransitE, anyInTransitBody, recMatchesE, eqAdE, eqCE,
      recIdx, recAd, recCt, isCompromisedE, isCompromisedBody, removeFromTransitE,
      removeFromTransitBody, maxNatE, orE, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded,
      hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callE, callC]
    generalize hr0 : receiveBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N la sDecOpt (Γ := _) = r0
    have hr0_b : cDepth r0 ≤ 60 ∧ cBranches r0 ≤ 5 := by rw [← hr0]; exact hRecv
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, add_max_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, add_max_right_local,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  unfold hybHandlePreC
  dsimp only [anyUncompInTransitE, anyUncompInTransitBody, isCompromisedE,
    isCompromisedBody, recIdx, hsEnded, hsChalls, hsInTransit, hsCorrAt, orE, callE, callC]
  generalize htr0 : transmitBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N sampId sEncOpt (Γ := _) = tr0
  generalize hch0 : challengeBody (I₀ := I₀') ae G 1 1 maxForwardJumps N N sampId sEncOpt (Γ := _) = ch0
  generalize hcs0 : corruptSenderBody (I₀ := I₀') ae G 1 1 qR la (Γ := _) = cs0
  generalize hdl0 : deliverBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la sDecOpt (Γ := _) = dl0
  generalize hij0 : injectBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la sDecOpt (Γ := _) = ij0
  have htr0_b : cDepth tr0 ≤ 60 ∧ cBranches tr0 ≤ 4 := by rw [← htr0]; exact hTr
  have hch0_b : cDepth ch0 ≤ 60 ∧ cBranches ch0 ≤ 4 := by rw [← hch0]; exact hCh
  have hcs0_b : cDepth cs0 ≤ 35 ∧ cBranches cs0 ≤ 2 := by rw [← hcs0]; exact hCs
  have hdl0_b : cDepth dl0 ≤ 75 ∧ cBranches dl0 ≤ 8 := by rw [← hdl0]; exact hDl
  have hij0_b : cDepth ij0 ≤ 75 ∧ cBranches ij0 ≤ 8 := by rw [← hij0]; exact hIj
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
  exact ⟨by simp only [cDepth, eDepth, max_add_right_local, add_max_right_local, Nat.add_assoc,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
    by simp only [cBranches, eBranches, add_max_right_local,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩

private theorem static_multiRed_res_cDepth_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool) :
    let I₀' := otccaIface (S := Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (hybResumeC (I₀ := I₀') ae G 1 1 maxForwardJumps qR la) ≤ 45 ∧
    cBranches (hybResumeC (I₀ := I₀') ae G 1 1 maxForwardJumps qR la) ≤ 3 := by
  intro I₀' ae G
  have hSk : ∀ {Δ},
      cDepth (senderKeyBody (I₀ := I₀') ae G 1 1 qR (Γ := Δ)) ≤ 25 ∧
      cBranches (senderKeyBody (I₀ := I₀') ae G 1 1 qR (Γ := Δ)) ≤ 1 := by
    intro Δ
    dsimp only [senderKeyBody, revealBody, chainFromC, chainFromBody, hsCorrAt, hsCorrKey,
      hsLastSent, prgGenE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  unfold hybResumeC corruptReceiverResumeBody
  dsimp only [corruptReceiverDBody, chainFromC, chainFromBody, prgGenE,
    mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
    hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
  generalize hsk0 : senderKeyBody (I₀ := I₀') ae G 1 1 qR (Γ := _) = sk0
  have hsk0_b : cDepth sk0 ≤ 25 ∧ cBranches sk0 ≤ 1 := by rw [← hsk0]; exact hSk
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
  exact ⟨by simp only [cDepth, eDepth, max_add_right_local, Nat.add_assoc,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
    by simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩

private theorem static_multiRed_cDepth_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool) :
    let Rz := fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf qR la
    let Ra := fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la
    cDepth Rz.init ≤ 450 ∧ cDepth Rz.handlePre ≤ 450 ∧ cDepth Rz.chDone ≤ 450 ∧
    cDepth Rz.resume ≤ 450 ∧ cDepth Rz.handlePost ≤ 450 ∧ cDepth Rz.finish ≤ 450 ∧
    cDepth Ra.finish ≤ 450 := by
  intro Rz Ra
  let M := multiMacroBundle (Pt := Pt) C ℓ encT idOf
  have hM : ∀ {Γ t} (c : Comp _ _ Γ t),
      cDepth (compilePureComp M c) ≤ 2 * cDepth c + 35 * cBranches c :=
    cDepth_compilePureComp_le_branches M (hybOpMacro_eDepth_le_local C encT idOf)
      (multiSampMacro_cDepth_le_local C encT idOf) (multiQueryMacro_cDepth_le_local C encT idOf)
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  let N := if la then qR + (maxForwardJumps + 1) else qR
  have hPreDB := static_multiRed_pre_cDepth_le (ℓ := ℓ) (Pt := Pt) C encT idOf qR la
  have hResDB := static_multiRed_res_cDepth_le (ℓ := ℓ) (Pt := Pt) C encT idOf qR la
  let Pz := multiRedProg ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps N la
  let Pa := multiRedAuthProg ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps N la
  have hRz_eq :
      Rz.init = compilePureComp M Pz.init ∧
      Rz.handlePre = compilePureComp M Pz.handlePre ∧
      Rz.chDone = compilePureComp M Pz.chDone ∧
      Rz.resume = compilePureComp M Pz.resume ∧
      Rz.handlePost = compilePureComp M Pz.handlePost ∧
      Rz.finish = compilePureComp M Pz.finish ∧
      Ra.finish = compilePureComp M Pa.finish :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hRz_eq.1, hRz_eq.2.1, hRz_eq.2.2.1, hRz_eq.2.2.2.1, hRz_eq.2.2.2.2.1,
    hRz_eq.2.2.2.2.2.1, hRz_eq.2.2.2.2.2.2]
  have hPz_init : cDepth Pz.init = 10 ∧ cBranches Pz.init = 1 := ⟨rfl, rfl⟩
  have hPz_cd : cDepth Pz.chDone = 2 ∧ cBranches Pz.chDone = 1 := ⟨rfl, rfl⟩
  have hPz_post : cDepth Pz.handlePost = 4 ∧ cBranches Pz.handlePost = 1 := ⟨rfl, rfl⟩
  have hPa_fin : cDepth Pa.finish = 2 ∧ cBranches Pa.finish = 1 := ⟨rfl, rfl⟩
  have hPz_fin_eq : Pz.finish = hybFinishC ae G 1 1 la := rfl
  have hPz_fin : cDepth Pz.finish ≤ 15 ∧ cBranches Pz.finish ≤ 1 := by
    rw [hPz_fin_eq]
    cases la <;> exact ⟨by dsimp only [hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE,
        Expr.v0, Expr.v1, cDepth, eDepth]; omega,
      by dsimp only [hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE,
        Expr.v0, Expr.v1, cBranches, eBranches]; omega⟩
  refine ⟨(hM Pz.init).trans ?_, (hM Pz.handlePre).trans ?_, (hM Pz.chDone).trans ?_,
    (hM Pz.resume).trans ?_, (hM Pz.handlePost).trans ?_, (hM Pz.finish).trans ?_,
    (hM Pa.finish).trans ?_⟩
  · clear * - hPz_init; omega
  · exact (Nat.add_le_add (Nat.mul_le_mul_left 2 hPreDB.1) (Nat.mul_le_mul_left 35 hPreDB.2)).trans
      (by decide)
  · clear * - hPz_cd; omega
  · exact (Nat.add_le_add (Nat.mul_le_mul_left 2 hResDB.1) (Nat.mul_le_mul_left 35 hResDB.2)).trans
      (by decide)
  · clear * - hPz_post; omega
  · clear * - hPz_fin; omega
  · clear * - hPa_fin; omega


private def ExtAdv2Structural {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool) : Prop :=
  let R0 := instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext
  (noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handlePre = true ∧
   noLIdsC R_ext.chDone = true ∧ noLIdsC R_ext.resume = true ∧
   noLIdsC R_ext.handlePost = true ∧ noLIdsC R_ext.finish = true) ∧
  (cDepth R0.init ≤ 450 ∧ cDepth R0.handlePre ≤ 450 ∧
   cDepth R0.chDone ≤ 450 ∧ cDepth R0.resume ≤ 450 ∧
   cDepth R0.handlePost ≤ 450 ∧ cDepth R0.finish ≤ 450)

private theorem extAdv2Structural_multiRed {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) (la : Bool) :
    ExtAdv2Structural (dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la) := by
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    noLIdsC_compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (noLIdsC_multiSampMacroExt C encT)
      (noLIdsC_multiQueryMacroExt C encT)
  have hInst := dynFsMultiRedExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey qR la
  have hSt := static_multiRed_cDepth_le (Pt := Pt) (ℓ := ℓ) C encT (idsOf defaultIdKey defaultIdKey) qR la
  dsimp (config := { proj := false }) only [ExtAdv2Structural]
  rw [hInst]
  dsimp only [dynFsMultiRedExt, fsCostedRedsInst, guardTwoStageRed]
  by_cases hG : ℓ < 10 ^ 6
  · repeat rw [ite_pos_local hG]
    dsimp only [fsMultiRedAtomicExt, compilePureTwoStageRed]
    exact ⟨⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩,
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1⟩⟩
  · repeat rw [ite_neg_local hG]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]; decide

private theorem extAdv2Structural_multiRedAuth {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) (la : Bool) :
    ExtAdv2Structural (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la) := by
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    noLIdsC_compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (noLIdsC_multiSampMacroExt C encT)
      (noLIdsC_multiQueryMacroExt C encT)
  have hInst := dynFsMultiRedAuthExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey qR la
  have hSt := static_multiRed_cDepth_le (Pt := Pt) (ℓ := ℓ) C encT (idsOf defaultIdKey defaultIdKey) qR la
  dsimp (config := { proj := false }) only [ExtAdv2Structural]
  rw [hInst]
  dsimp only [dynFsMultiRedAuthExt, fsCostedRedsInst, guardTwoStageRed]
  by_cases hG : ℓ < 10 ^ 6
  · repeat rw [ite_pos_local hG]
    dsimp only [fsMultiRedAuthAtomicExt, compilePureTwoStageRed]
    have hAuthEq :
        (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).init =
          (fsMultiRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).init ∧
        (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).handlePre =
          (fsMultiRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).handlePre ∧
        (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).chDone =
          (fsMultiRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).chDone ∧
        (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).resume =
          (fsMultiRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).resume ∧
        (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).handlePost =
          (fsMultiRedAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).handlePost :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hAuthEq.1, hAuthEq.2.1, hAuthEq.2.2.1, hAuthEq.2.2.2.1, hAuthEq.2.2.2.2]
    exact ⟨⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩,
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.2⟩⟩
  · repeat rw [ite_neg_local hG]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]; decide

private theorem layoutOK_of_extAdv2Structural {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
    (hStr : ExtAdv2Structural R_ext) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    (compReq E EC RL.init ≤ 32300 ∧
     compReq E EC RL.handlePre ≤ 32300 ∧
     compReq E EC RL.chDone ≤ 32300 ∧
     compReq E EC RL.resume ≤ 32300 ∧
     compReq E EC RL.handlePost ≤ 32300 ∧
     compReq E EC RL.finish ≤ 32300) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish)) := by
  intro E EC RL
  have hExtR : ExtR 7 E := by
    dsimp only [E]
    rw [fsEMF_eq_fsEMF0 C encT]
    exact fsEMF0_extR ℓ Pt C encT w hw64
  have hscR : ∀ s,
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0).rS s ≤ 5 :=
    fun _ => show 1 ≤ 5 by decide
  have hqcR : ∀ g, (slotOtccaQC ℓ Pt C encT w hw0 n_red).rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _)
    · exact show 1 ≤ 5 by decide
    · exact nomatch hs
    · exact show 1 ≤ 5 by decide
    · exact show 1 ≤ 5 by decide
  have hReqC : ∀ {Γ t} (cm : Comp _ _ Γ t),
      compReq E EC cm ≤ 7 * cDepth cm :=
    compReq_asm_le_cDepth E hExtR
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) hscR hqcR
  have hTopD : ∀ {Γ t}
      (cm : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      cDepth (Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
          (noStbl _) (reSampC (fsSampFn ℓ Pt w hw0) cm))) ≤
        5 * cDepth cm + 10 := by
    intro Γ t cm
    rw [cDepth_inlR]
    have h1 := cDepth_liftC_le (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (fsTbl_postE_eDepth_le C encT _)
      (reSampC (fsSampFn ℓ Pt w hw0) cm)
    rw [cDepth_reSampC] at h1
    omega
  have hE_I := (cDepth_elimDynComp_le_two_mul_inst defaultIdKey defaultIdKey R_ext.init hStr.1.1).trans
    (Nat.mul_le_mul_left 2 hStr.2.1)
  have hE_P := (cDepth_elimDynComp_le_two_mul_inst defaultIdKey defaultIdKey R_ext.handlePre hStr.1.2.1).trans
    (Nat.mul_le_mul_left 2 hStr.2.2.1)
  have hE_C := (cDepth_elimDynComp_le_two_mul_inst defaultIdKey defaultIdKey R_ext.chDone hStr.1.2.2.1).trans
    (Nat.mul_le_mul_left 2 hStr.2.2.2.1)
  have hE_R := (cDepth_elimDynComp_le_two_mul_inst defaultIdKey defaultIdKey R_ext.resume hStr.1.2.2.2.1).trans
    (Nat.mul_le_mul_left 2 hStr.2.2.2.2.1)
  have hE_O := (cDepth_elimDynComp_le_two_mul_inst defaultIdKey defaultIdKey R_ext.handlePost hStr.1.2.2.2.2.1).trans
    (Nat.mul_le_mul_left 2 hStr.2.2.2.2.2.1)
  have hE_F := (cDepth_elimDynComp_le_two_mul_inst defaultIdKey defaultIdKey R_ext.finish hStr.1.2.2.2.2.2).trans
    (Nat.mul_le_mul_left 2 hStr.2.2.2.2.2.2)
  have hDI : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).init ≤ 920 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.init)
      (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) .unit]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v1, Expr.v2]; omega
  have hDP : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePre ≤ 920 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.handlePre)
      (ren3 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v2, Expr.v4]; omega
  have hDC : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).chDone ≤ 920 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.chDone)
      (ren3 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), .bool]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v2]; omega
  have hDR : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).resume ≤ 920 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.resume)
      (ren4 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), R_ext.π, .unit]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v3, Expr.v4]; omega
  have hDO : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePost ≤ 920 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.handlePost)
      (ren3 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v2, Expr.v3]; omega
  have hDF : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).finish ≤ 920 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.finish)
      (ren4 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), .bool, .unit]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v3]; omega
  have hLI : compReq E EC RL.init ≤ 32300 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).init)).trans (by omega))
  have hLP : compReq E EC RL.handlePre ≤ 32300 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePre)).trans (by omega))
  have hLC : compReq E EC RL.chDone ≤ 32300 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).chDone)).trans (by omega))
  have hLR : compReq E EC RL.resume ≤ 32300 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).resume)).trans (by omega))
  have hLO : compReq E EC RL.handlePost ≤ 32300 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePost)).trans (by omega))
  have hLF : compReq E EC RL.finish ≤ 32300 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).finish)).trans (by omega))
  have hLay : ∀ {rm : ℕ}, rm ≤ 32300 → LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst rm := by
    intro rm hrm; dsimp only [LayoutOK, fsHB, fsFB, fsDst]; omega
  exact ⟨⟨hLI, hLP, hLC, hLR, hLO, hLF⟩,
    ⟨hLay hLI, hLay hLP, hLay hLC, hLay hLR, hLay hLO, hLay hLF⟩⟩


private theorem fsSlot_lift_elimDyn_transfer {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w)
    (idA idB : IdentityKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hno : noLIdsC c = true)
    (ρ_st : Env Γ) (ρ_dyn : Env Δ)
    (hren : ∀ ⦃u⦄ (v : Var (Γ ++ [IdsT ℓ Pt]) u),
      ρ_dyn.get (ren v) = (appendEnv ρ_st (.cons (idA, idB) .nil)).get v) :
    let L := pureOpLiftFs ℓ Pt C encT
    let f := fsSampFn ℓ Pt w hw0
    let I_rs := slotOtccaTargetIfaceR ℓ Pt w hw0
    let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
    let Rt := padRestL ℓ Pt (SlotG Pt ℓ) fsCov
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let c_dyn := Comp.inlR _ Rt (liftC I_rs Emb tbl (noStbl I_rs)
      (reSampC f ((elimDynComp L c).renameM ren)))
    let c_st := Comp.inlR _ Rt (liftC I_rs Emb tbl (noStbl I_rs)
      (reSampC f (instDynComp L idA idB c)))
    (compFitsW w (aEnc ℓ Pt) A c_st ρ_st → compFitsW w (aEnc ℓ Pt) A c_dyn ρ_dyn) ∧
    gsupp _ A (wireEval c_dyn ρ_dyn) = gsupp _ A (wireEval c_st ρ_st) ∧
    exactXSum A E EC c_dyn ρ_dyn ≤ exactXSum A E EC c_st ρ_st ∧
    c_dyn.cost ≤ c_st.cost ∧
    (∀ wTag : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag → ℕ,
      c_dyn.queries wTag (fun _ => 0) = c_st.queries wTag (fun _ => 0)) := by
  intro L f I_rs Emb tbl Rt E EC A c_dyn c_st
  let emb := pureOpEmbFs ℓ Pt C encT
  let c_rs := reSampC f c
  have hno_rs : noLIdsC c_rs = true := (noLIdsC_reSampC f c).trans hno
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fun _ => rfl
  have hPure := emb_qFree_pure emb tbl hTbl
  let hK := slotLiftKit ℓ Pt C encT w hw0 n_red
  let I_wq := withOpQ I_rs Emb tbl (noStbl I_rs)
  have hfin₀ : GsuppFiniteAll I_wq (fun g x y => A (Sum.inl g) x y) :=
    gsuppFiniteAll_unpad (O := atomicFsOps ℓ Pt C encT) I_wq Rt A hK.hfin
  have hReE : reSampC f ((elimDynComp L c).renameM ren) = (elimDynComp L c_rs).renameM ren := by
    rw [reSampC_renameM, reSampC_elimDynComp]
  have hReI : reSampC f (instDynComp L idA idB c) = instDynComp L idA idB c_rs :=
    reSampC_instDynComp L f idA idB c
  have hPostRen := (slotLiftKit ℓ Pt C encT w hw0 n_red).tbl_postE_renameM
  have hc_dyn_eq : c_dyn = Comp.inlR I_wq Rt
      ((liftC I_rs Emb tbl (noStbl I_rs) (elimDynComp L c_rs)).renameM ren) := by
    dsimp only [c_dyn]
    rw [hReE, liftC_noStbl_renameM I_rs Emb tbl hPostRen ren (elimDynComp L c_rs)]
  have hc_st_eq : c_st = Comp.inlR I_wq Rt
      (liftC I_rs Emb tbl (noStbl I_rs) (instDynComp L idA idB c_rs)) := by
    dsimp only [c_st]; rw [hReI]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hfit
    have hfit0 := (compFitsW_inlR_iff (I := I_wq) (Rt := Rt)
      (w := w) (enc := aEnc ℓ Pt) (A := A) _ ρ_st).mp (hc_st_eq ▸ hfit)
    rw [hc_dyn_eq]
    refine (compFitsW_inlR_iff (I := I_wq) (Rt := Rt)
      (w := w) (enc := aEnc ℓ Pt) (A := A) _ ρ_dyn).mpr ?_
    refine (compFitsW_renameM_iff (I := I_wq) w (aEnc ℓ Pt) (fun g x y => A (Sum.inl g) x y)
      ren _ hren).mpr ?_
    exact compFitsW_liftC_elimDynComp emb hWin I_rs Emb tbl (noStbl I_rs) hTbl
      (fun g x y => A (Sum.inl g) x y) idA idB c_rs ρ_st hfit0
  · rw [hc_dyn_eq, hc_st_eq]
    refine Eq.trans (gsupp_inlR_eq I_wq Rt A _ ρ_dyn)
      (Eq.trans ?_ (gsupp_inlR_eq I_wq Rt A _ ρ_st).symm)
    rw [wireEval_renameM_eq ren _ hren,
      wireEval_liftC_elimDynComp_eq emb I_rs Emb tbl (noStbl I_rs) hTbl idA idB c_rs ρ_st]
  · rw [hc_dyn_eq, hc_st_eq]
    refine (exactXSum_inlR_eq I_wq Rt A E EC _ ρ_dyn).trans_le
      (le_trans ?_ (exactXSum_inlR_eq I_wq Rt A E EC _ ρ_st).symm.le)
    refine (exactXSum_renameM_eq (I := I_wq) (fun g x y => A (Sum.inl g) x y) E
      (unpadEC I_wq Rt EC) ren _ hren).trans_le ?_
    exact exactXSum_liftC_elimDynComp_noLIds_le emb I_rs Emb tbl (noStbl I_rs) hTbl
      (fun g x y => A (Sum.inl g) x y) hfin₀ E (unpadEC I_wq Rt EC) idA idB c_rs hno_rs ρ_st
  · rw [hc_dyn_eq, hc_st_eq, cost_inlR, cost_inlR, Comp.renameM_cost]
    exact cost_liftC_elimDynComp_noLIds_le emb I_rs Emb tbl (noStbl I_rs) hTbl idA idB c_rs hno_rs
  · intro wTag
    rw [hc_dyn_eq, hc_st_eq]
    refine (queries_inlR_zero_samp I_wq Rt wTag _).trans
      (Eq.trans ?_ (queries_inlR_zero_samp I_wq Rt wTag _).symm)
    refine (queries_renameM_eq (fun g => wTag (.inl g)) (fun _ => 0) ren _).trans ?_
    exact liftC_elimDynComp_queries_eq L I_rs Emb tbl (noStbl I_rs) hPure idA idB
      (fun g => wTag (.inl g)) (fun _ => 0) c_rs


/-! ### §4c. `SampleableType`-Free Static Phase Costs, Wrapper Bounds, & `wTagGame` Query Equalities -/


private theorem multiSampMacro_lift_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * multiSC s := by
  have hc := multiSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with u | (_ | N | (_ | _))
  · cases u
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    have hret : ovE (fsTbl ℓ Pt pe C encT)
        (let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT :=
          .var (.succ (.succ .zero))
         let hdr := lHeaderExpr ℓ Pt C encT a
         let ser := .letE (.pair hdr (.var (.succ .zero)))
           (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
         .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)) ≤ 2500 := by
      refine (ovE_le_nine_mul_size (postC_fsTbl C encT pe) rfl).trans ?_
      have hhdr := lHeaderExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT])
        (.var (.succ (.succ .zero)))
      have hser := signalEncodeSerOnlyExpr_size C ℓ encT
      have hsalt := saltOfSlotAdExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT])
        (.var (.succ (.succ .zero)))
      simp only [Expr.size] at hhdr hsalt
      simp only [Expr.size, exprWkTop1_size]; omega
    have hov : ovC (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (.inl ())) ≤ 2500 := by
      dsimp only [multiMacroBundle, fsTblAdv, sampleIdealComp, sampleU64Comp]
      simp only [ovC, ovG, qFree, opPure, fsTbl, OpQTbl.sum, OpQTbl.none', ↓reduceIte, Nat.zero_add]
      exact hret
    have hl' := hl.trans (Nat.add_le_add_left hov _)
    dsimp only [multiSC] at hc ⊢; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega

private theorem multiQueryMacro_lift_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (g) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)).cost + 2 ≤ 5 * multiQC g := by
  have hc := multiQueryMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ g
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)
  cases g <;> (change _ ≤ _ + 0 at hl; dsimp only [multiQC] at hc ⊢; omega)

/-- `SampleableType`-free static phase step-cost bounds (`multiRed` & `multiRedAuth`). -/
private theorem adv2_static_phase_costs {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool) :
    let RLm := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) la))
    let RLa := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) la))
    (RLm.init.cost ≤ 5 * (500 + fsQ q) ∧
     RLm.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
     RLm.chDone.cost ≤ 50 ∧
     RLm.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
     RLm.handlePost.cost ≤ 100 ∧
     RLm.finish.cost ≤ 500) ∧
    (RLa.init.cost ≤ 5 * (500 + fsQ q) ∧
     RLa.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
     RLa.chDone.cost ≤ 50 ∧
     RLa.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
     RLa.handlePost.cost ≤ 100 ∧
     RLa.finish.cost ≤ 500) := by
  intro RLm RLa
  have hmfj : maxForwardJumps = 25000 := rfl
  let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
  have hN : mSlot ≤ fsQ q + 25002 := by dsimp only [mSlot]; split_ifs <;> omega
  have hb0 : bits 0 = 1 := rfl
  let I₀' := otccaIface
    (S := Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀') (sC := multiSC) (qC := multiQC)
    (by dsimp [multiSC]; omega) (by dsimp [multiSC]; omega) hN hN la
    (fun {Δ} ia =>
      Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun {Δ} ia => by
      change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    (fun {Δ} x => by
      dsimp only [I₀', otSpecialEncC, callC,
        Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps',
        Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface',
        Ops.sum, CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
        otccaIface, Iface.withSamp, Expr.v0, Expr.v1,
        Computational.Proofs.ReductionDsl.FsAtomicBounds.compCostBoundUB,
        exprCostBoundUB, multiSC, multiQC]; omega)
    (fun {Δ} x => by
      change exprCostBoundUB hybOpCU x + 63000 ≤ exprCostBoundUB hybOpCU x + 70000; omega)
  have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀') (sC := multiSC) (qC := multiQC)
    (by dsimp [multiSC]; omega) (fsQ q) la
  have h5 : ∀ {Γ t} (c : Comp _ _ Γ t) (hc : cleanC c = true),
      (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤
      5 * compCostBound hybOpCU multiSC multiQC c := fun c hc =>
    liftC_compilePureComp_cost_le5 _ _ _ _ _ _
      (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le_local C encT idOf _ (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) hℓ)
      (multiSampMacro_lift_le_local C encT idOf hℓ)
      (multiQueryMacro_lift_le_local C encT idOf hℓ) hc
  have hRsEq : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      (Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
        (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) c))).cost =
      (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt)) c).cost := by
    intro Γ t c
    rw [cost_inlR]
    exact liftC_reSampC_cost (fsSampFn ℓ Pt w hw0)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) c
  have hcI : RLm.init.cost ≤ 5 * (500 + fsQ q) := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic,
      compilePureTwoStageRed, slotOtccaTargetIfaceR]
    rw [hRsEq]
    refine (h5 _ rfl).trans (Nat.mul_le_mul_left 5 ?_)
    dsimp only [multiRedProg, initHSE, mkHS, Expr.v0, compCostBound, exprCostBound, multiSC]
    simp only [hb0]; omega
  have hcP : RLm.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic,
      compilePureTwoStageRed, slotOtccaTargetIfaceR]
    rw [hRsEq]
    exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5 hh)
  have hcC : RLm.chDone.cost ≤ 50 := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic,
      compilePureTwoStageRed, slotOtccaTargetIfaceR]
    rw [hRsEq]
    refine (h5 _ rfl).trans ?_
    dsimp only [multiRedProg, hybChDoneC, compCostBound, exprCostBound]; omega
  have hcR : RLm.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic,
      compilePureTwoStageRed, slotOtccaTargetIfaceR]
    rw [hRsEq]
    exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5 hr)
  have hcO : RLm.handlePost.cost ≤ 100 := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic,
      compilePureTwoStageRed, slotOtccaTargetIfaceR]
    rw [hRsEq]
    refine (h5 _ rfl).trans ?_
    dsimp only [multiRedProg, hybHandlePostC, Expr.v0, compCostBound, exprCostBound]; omega
  have hcFm : RLm.finish.cost ≤ 500 := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic,
      compilePureTwoStageRed, slotOtccaTargetIfaceR]
    rw [hRsEq]
    refine (h5 _ rfl).trans ?_
    dsimp only [multiRedProg, hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE, Expr.v0, Expr.v1,
      compCostBound, exprCostBound]; omega
  have hcFa : RLa.finish.cost ≤ 500 := by
    dsimp only [RLa, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAuthAtomic,
      compilePureTwoStageRed, slotOtccaTargetIfaceR]
    rw [hRsEq]
    refine (h5 _ rfl).trans ?_
    dsimp only [multiRedAuthProg, hybFinishAuthC, compCostBound, exprCostBound]; omega
  exact ⟨⟨hcI, hcP, hcC, hcR, hcO, hcFm⟩, ⟨hcI, hcP, hcC, hcR, hcO, hcFa⟩⟩

/-- Wrapper step-cost (`+ 50`) and arbitrary tag-weighted query equalities for
`fsLiftRest2 ... (reSampR2 ... (elimDynRed2 ... R_ext))`. -/
private theorem fsLiftRest2_elimDynRed2_wrappers {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    let wrap {Γ Δ t} (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
        (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t) :=
      Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ren)))
    (RL.init.cost ≤ (wrap (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) .unit])) R_ext.init).cost + 50 ∧
     RL.handlePre.cost ≤ (wrap (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R_ext.handlePre).cost + 50 ∧
     RL.chDone.cost ≤ (wrap (ren3 (Γ := [RL.σ, .bool])) R_ext.chDone).cost + 50 ∧
     RL.resume.cost ≤ (wrap (ren4 (Γ := [RL.σ, RL.π, .unit])) R_ext.resume).cost + 50 ∧
     RL.handlePost.cost ≤ (wrap (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R_ext.handlePost).cost + 50 ∧
     RL.finish.cost ≤ (wrap (ren4 (Γ := [RL.σ, .bool, .unit])) R_ext.finish).cost + 50) ∧
    (∀ wTag : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag → ℕ,
      RL.init.queries wTag (fun _ => 0) =
        (wrap (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) .unit])) R_ext.init).queries wTag (fun _ => 0) ∧
      RL.handlePre.queries wTag (fun _ => 0) =
        (wrap (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R_ext.handlePre).queries wTag (fun _ => 0) ∧
      RL.chDone.queries wTag (fun _ => 0) =
        (wrap (ren3 (Γ := [RL.σ, .bool])) R_ext.chDone).queries wTag (fun _ => 0) ∧
      RL.resume.queries wTag (fun _ => 0) =
        (wrap (ren4 (Γ := [RL.σ, RL.π, .unit])) R_ext.resume).queries wTag (fun _ => 0) ∧
      RL.handlePost.queries wTag (fun _ => 0) =
        (wrap (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R_ext.handlePost).queries wTag (fun _ => 0) ∧
      RL.finish.queries wTag (fun _ => 0) =
        (wrap (ren4 (Γ := [RL.σ, .bool, .unit])) R_ext.finish).queries wTag (fun _ => 0)) := by
  intro RL wrap
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun wTag => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.cost,
      Expr.cost, Expr.v0, Expr.v1, Expr.v2]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.cost,
      Expr.cost, Expr.v0, Expr.v2, Expr.v4, Nat.max_def, Nat.reduceAdd, Nat.reduceLeDiff]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, ↓reduceIte, Comp.cost, Expr.cost,
      Expr.v0, Expr.v2]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.cost,
      Expr.cost, Expr.v0, Expr.v3, Expr.v4]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.cost,
      Expr.cost, Expr.v0, Expr.v2, Expr.v3]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, ↓reduceIte, Comp.cost, Expr.cost,
      Expr.v0, Expr.v3]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.queries,
      Expr.v0, Expr.v1, Expr.v2]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.queries,
      Expr.v0, Expr.v2, Expr.v4]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, ↓reduceIte, Comp.queries,
      Expr.v0, Expr.v2]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.queries,
      Expr.v0, Expr.v3, Expr.v4]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.queries,
      Expr.v0, Expr.v2, Expr.v3]; omega
  · simp only [RL, wrap, fsLiftRest2, liftRestRed2, slotOtccaTargetIfaceR, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, ↓reduceIte, Comp.queries,
      Expr.v0, Expr.v3]; omega

/-- Opaque-variable `compilePhase` & `phaseFuel` monotonicity lemmas on `nativeRC2` so callers
never unfold `phaseDesAssoc6Code` (`ccP.des`, `ccO.des`) or `RL`. -/

private theorem liftE_queries_zero_of_inl_zero {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T')
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T')
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T')
    (wQ : (withOpQ I Emb tbl stbl).Tag → ℕ)
    (hw : ∀ g : {o : O.Op // (tbl o).isSome = true}, wQ (.inl g) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      (liftE I Emb tbl stbl e).queries wQ (fun _ => 0) = 0
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [liftE]
      split_ifs with h
      · dsimp only [Comp.queries]
        rw [liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a, hw ⟨o, h⟩]
      · refine guardQ_queries_zero tbl wQ _ _ ?_
        dsimp only [Comp.queries]
        rw [liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [liftE]
      refine guardQ_queries_zero tbl wQ _ _ ?_
      dsimp only [Comp.queries]
      rw [liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => by
      dsimp only [liftE]
      refine guardQ_queries_zero tbl wQ _ _ ?_
      dsimp only [Comp.queries, Comp.wk1]
      rw [queries_renameM_eq, liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw b]
  | _, _, .letE a b => by
      dsimp only [liftE]
      refine guardQ_queries_zero tbl wQ _ _ ?_
      dsimp only [Comp.queries]
      rw [liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw b]
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      dsimp only [liftE]
      refine guardQ_queries_zero tbl wQ _ _ ?_
      dsimp only [Comp.queries]
      rw [queries_renameM_eq, liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw b]
      simp
  | _, _, .ite a b c => by
      dsimp only [liftE]
      refine guardQ_queries_zero tbl wQ _ _ ?_
      dsimp only [Comp.queries, Comp.wk1]
      rw [queries_renameM_eq, queries_renameM_eq,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw b,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw c]
      rfl
  | _, _, .caseOpt a b c => by
      dsimp only [liftE]
      refine guardQ_queries_zero tbl wQ _ _ ?_
      dsimp only [Comp.queries, Comp.wk1]
      rw [queries_renameM_eq, queries_renameM_eq,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw b,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw c]
      rfl
  | _, _, .caseSum a b c => by
      dsimp only [liftE]
      refine guardQ_queries_zero tbl wQ _ _ ?_
      dsimp only [Comp.queries]
      rw [queries_renameM_eq, queries_renameM_eq,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw b,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw c]
      rfl
  | _, _, .foldrB _ a b c => by
      dsimp only [liftE]
      refine guardQ_queries_zero tbl wQ _ _ ?_
      dsimp only [Comp.queries, Comp.wk2]
      rw [queries_renameM_eq, queries_renameM_eq,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw b,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw c]
      rfl
  | _, _, .tset a b c => by
      dsimp only [liftE]
      refine guardQ_queries_zero tbl wQ _ _ ?_
      dsimp only [Comp.queries, Comp.wk1, Comp.wk2]
      rw [queries_renameM_eq, queries_renameM_eq,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw a,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw b,
        liftE_queries_zero_of_inl_zero I Emb tbl stbl wQ hw c]

/-- Exact structural equality `(K.liftC (compilePureComp MB c)).queries wTagGame 0 = c.queries 1 0`
on all `HOps0` computations (`liftE` only emits `.inl (.inl o')` primitive calls where `wTagGame = 0`,
and `fsSampFn` / `slotSampL` emit zero oracle queries). -/
private theorem queries_wTagGame_liftC_compilePureComp {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    (K.liftC (compilePureComp MB c)).queries
        (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) := by
  intro K sampL queryM MB
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  let wG₀ : (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)).Tag → ℕ :=
    fun g => wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0) (.inl g)
  have hLiftE0 : ∀ {Δ' u'} (e : Expr (atomicFsOps ℓ Pt C encT) Δ' u'),
      (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).queries wG₀ (fun _ => 0) = 0 :=
    fun e => liftE_queries_zero_of_inl_zero K.I₀R K.Emb K.tbl (noStbl K.I₀R) wG₀ (fun _ => rfl) e
  have hLiftC1 : ∀ {Δ' u'} (c1 : Comp (atomicFsOps ℓ Pt C encT) K.I₀R Δ' u'),
      (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R) c1).queries wG₀ (fun _ => 0) =
        c1.queries (fun _ => 1) (fun _ => 0) := by
    intro _ _ c1
    induction c1 with
    | ret e => exact hLiftE0 e
    | sample s e =>
        change Comp.queries wG₀ (fun _ => 0)
          (if qFree K.tbl e = true then Comp.sample (I := I_wq) s e
           else (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).bind
             (Comp.sample (I := I_wq) s (.var .zero))) = 0
        cases hq : qFree K.tbl e
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).queries wG₀ (fun _ => 0) + 0 = 0
          rw [hLiftE0]
        · simp only [↓reduceIte]; rfl
    | query g₀ e =>
        change Comp.queries wG₀ (fun _ => 0)
          (if qFree K.tbl e = true then Comp.query (I := I_wq) (.inr (.inr g₀)) e
           else (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).bind
             (Comp.query (I := I_wq) (.inr (.inr g₀)) (.var .zero))) = 1
        cases hq : qFree K.tbl e
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).queries wG₀ (fun _ => 0) + 1 = 1
          rw [hLiftE0, Nat.zero_add]
        · simp only [↓reduceIte]; rfl
    | bind _ _ ih1 ih2 =>
        dsimp only [liftC, Comp.queries]; rw [ih1, ih2]
    | ite b _ _ ih1 ih2 =>
        dsimp only [liftC]
        split_ifs
        · dsimp only [Comp.queries]; rw [ih1, ih2]
        · dsimp only [Comp.queries, Comp.wk1]
          rw [hLiftE0, queries_renameM_eq, queries_renameM_eq, ih1, ih2]
          simp only [Nat.zero_add]
    | caseOpt b _ _ ih1 ih2 =>
        dsimp only [liftC]
        split_ifs
        · dsimp only [Comp.queries]; rw [ih1, ih2]
        · dsimp only [Comp.queries, Comp.wk1]
          rw [hLiftE0, queries_renameM_eq, queries_renameM_eq, ih1, ih2]
          simp only [Nat.zero_add]
    | caseSum b _ _ ih1 ih2 =>
        dsimp only [liftC]
        split_ifs
        · dsimp only [Comp.queries]; rw [ih1, ih2]
        · dsimp only [Comp.queries]
          rw [hLiftE0, queries_renameM_eq, queries_renameM_eq, ih1, ih2]
          simp only [Nat.zero_add]
    | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
        dsimp only [liftC]
        split_ifs
        · dsimp only [Comp.queries]; rw [ih]
        · dsimp only [Comp.queries]
          rw [hLiftE0, queries_renameM_eq, ih]
          simp only [Nat.zero_add]
    | consumeFirstM _ l _ mk ih =>
        dsimp only [liftC]
        split_ifs
        · dsimp only [Comp.queries]; rw [ih]
        · dsimp only [Comp.queries]
          rw [hLiftE0, queries_renameM_eq, hLiftE0, queries_renameM_eq, ih]
          simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero]
    | foldM _ l z _ ih =>
        dsimp only [liftC]
        split_ifs
        · dsimp only [Comp.queries]; rw [ih]
        · dsimp only [Comp.queries, Comp.wk1]
          rw [hLiftE0, queries_renameM_eq, hLiftE0, queries_renameM_eq, ih]
          simp only [Nat.zero_add]
  have hReS : (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB c)).queries
      (fun _ => 1) (fun _ => 0) =
      (compilePureComp MB c).queries (I := slotOtccaTargetIface ℓ Pt)
        (fun _ => 1) (fun _ => 0) :=
    queries_reSampC (I := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
      (fun _ => 1) (fun _ => 0) (compilePureComp MB c)
  dsimp only [Fs2LiftKit.liftC]
  refine (queries_inlR_zero_samp I_wq K.Rt wTagGame _).trans
    ((hLiftC1 _).trans (hReS.trans ?_))
  clear hReS
  induction c with
  | ret _ => rfl
  | sample s _ =>
      dsimp only [compilePureComp, mkHybMacroBundle, Comp.queries, compWkTop1]
      rw [queries_renameM_eq (fun _ => 1) (fun _ => 0)]
      rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _)) <;> rfl
  | query g₀ _ =>
      dsimp only [compilePureComp, mkHybMacroBundle, Comp.queries, compWkTop1]
      rw [queries_renameM_eq (fun _ => 1) (fun _ => 0)]
      cases g₀ <;> rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact congrArg₂ max ih1 ih2
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
      exact congrArg (n * ·) ih


section AdvPhaseClose

private def advCapPair (ℓ n_red : ℕ) : ℕ :=
  sessQueryMaxFs ℓ n_red + 2 ^ 15

private theorem advCapPair_le_pub (ℓ n_red : ℕ) :
    advCapPair ℓ n_red ≤ sessQueryMaxPub ℓ n_red := by
  dsimp only [advCapPair, sessQueryMaxFs, sessQueryMaxPub]; omega

private theorem advCapPair_le_slot (ℓ n_red : ℕ) :
    advCapPair ℓ n_red ≤ sessQueryMaxSlot ℓ n_red :=
  (advCapPair_le_pub ℓ n_red).trans (by dsimp only [sessQueryMaxPub, sessQueryMaxSlot]; omega)

/-- Tightened `handlePre` extra-step fuel (`720 * n_red` linear slope + `2 ^ 30 * qF`, strictly
below `fsOtherXMax ℓ n_red q` and fitting both `sessPhaseTimeMulti`'s `1100 * n_red` slope and
`1024`-divided `wPrimExtra` below `64 * c_map + 4 * (qF + 1) * (n_red + 1)`). -/
private def advXP_tight (ℓ n_red q : ℕ) : ℕ :=
  fsQ q * 2 ^ 30 + 360 * advCapPair ℓ n_red + 1220000 * ℓ + (2 ^ 36 + 2 ^ 35)

private theorem advXP_tight_le_fsOtherXMax (ℓ n_red q : ℕ) :
    advXP_tight ℓ n_red q ≤ fsOtherXMax ℓ n_red q := by
  dsimp only [advXP_tight, advCapPair, sessQueryMaxFs, fsOtherXMax]; omega

private def advXR_tight (q : ℕ) : ℕ :=
  33000000000 * fsQ q + 2 ^ 20

private theorem advXR_tight_le_fsOtherXMax (ℓ n_red q : ℕ) :
    advXR_tight q ≤ fsOtherXMax ℓ n_red q := by
  dsimp only [advXR_tight, fsOtherXMax]; omega

private theorem advXI_tight_le_fsOtherXMax (ℓ n_red q : ℕ) :
    2 ^ 20 ≤ fsOtherXMax ℓ n_red q := by
  dsimp only [fsOtherXMax]; omega

private theorem ite_true_left {c : Bool} {P : Prop} (h : c = false → P) :
    (if c = true then True else P) := by
  cases c <;> [exact h rfl; exact trivial]

/-- `otSpecialDecC` `hybCompOK` parameterized by an arbitrary `cap ≤ sessQueryMaxSlot ℓ n_red`. -/
private theorem otSpecialDecC_cap_ok {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) (hw : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
    {Δ : List (Ty (HSig0 Pt ℓ))}
    (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)))
    (hno : noOpE iae = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop}
    (hiae : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n_red) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae) ρ ∧
      ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n_red) _
        (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae).eval ρ).1.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV
        ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n_red) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae).eval ρ).1.2)).length ≤
        cap ∧
      WireSaltCtBound cap
        ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n_red) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae).eval ρ).2) :
    hybCompOK idOf (slotLiftKit ℓ Pt C encT w hw n_red)
      (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw) P
      (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae)
      (fun _ _ => True)
      (200 * cap + 1000 * ℓ + 2 ^ 24) := by
  let K := slotLiftKit ℓ Pt C encT w hw n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  dsimp only [otSpecialDecC, hybCompOK, compilePureComp, mkHybMacroBundle, slotQueryM]
  change K.ok P (.bind (K.liftE (compilePureExpr MB iae))
    (K.liftC (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))) _ _
  rw [K.liftC_compWkTop1]
  have heArg : K.ok P (K.liftE (compilePureExpr MB iae))
      (fun _ x => x.1.1 < 2 ^ 64 ∧ (BitCodec.encode (fig8PubAdOfV x.1.2)).length ≤ cap ∧
        x.2.1.1.length ≤ cap / 9) 0 :=
    liftE_noOpE_hyb_ok idOf K sampL queryM hno
      (fun ρ hp hρ => (hiae ρ hp hρ).1)
      (fun ρ hp hρ => by
        obtain ⟨_, hi0, had, hct0⟩ := hiae ρ hp hρ
        rcases h : (compilePureExpr MB iae).eval ρ with ⟨⟨idx, ad⟩, ct⟩
        rw [h] at hi0 had hct0
        have hi : (idx : ℕ) < 2 ^ 60 := hi0
        have hct : 9 * ct.1.1.length + 1 ≤ cap := hct0
        dsimp only at had ⊢
        exact ⟨lt_trans hi (by omega : (2 : ℕ) ^ 60 < 2 ^ 64), had,
          (Nat.le_div_iff_mul_le (by omega : 0 < 9)).mpr (by omega)⟩)
  exact (slotLiftKit_queryDec_ok (n := n_red) (Lad := cap) (Lser := cap / 9)
    hWin hℓ hW C encT hw heArg).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial)
    (by
      have hdiv : 9 * (cap / 9) ≤ cap := Nat.mul_div_le _ 9
      have hslot : cap + 9 * (cap / 9) ≤ 2 * cap := by omega
      have hcapSlot : 9 * (cap / 9) + 1 ≤ sessQueryMaxSlot ℓ n_red + 2 ^ 16 := by omega
      generalize cap / 9 = D at hdiv hslot ⊢
      omega)

/-- `decIdxBody` `hybCompOK` (`Q := True`) parameterized over opaque `(K, sampL, queryM, specialDec)`
and `cap ≤ sessQueryMaxSlot ℓ n_red` so kernel checking never unfolds `slotLiftKit` or `otSpecialDecC`. -/
private theorem decIdxBody_cap_ok {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n_red)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
    (mSlot : ℕ) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : Option (∀ {Δ},
      Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps0 C ℓ encT idOf)
          (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
          Δ (.opt (.base .msg))))
    (hsDec : ∀ sDec, specialDec = some sDec →
      ∀ {Δ : List (Ty (HSig0 Pt ℓ))}
        (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        noOpE iae = true →
        ∀ {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop},
          (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
            exprFitsW w (aEnc ℓ Pt)
              (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae) ρ ∧
            ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.1 < 2 ^ 60 ∧
            (BitCodec.encode (fig8PubAdOfV
              ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.2)).length ≤
              cap ∧
            WireSaltCtBound cap
              ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).2) →
          hybCompOK idOf K sampL queryM P (sDec iae) (fun _ _ => True)
            (200 * cap + 1000 * ℓ + 2 ^ 24))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          (.prod (.prod (.opt (Ty.base FSort.msg))
            (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ)) =>
        (envHd ρ).1.2.1 < 2 ^ 60 ∧
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.2.1)).length ≤ cap ∧
        WireSaltCtBound cap (envHd ρ).1.2.2.2)
      (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (Γ := Γ) mSlot specialDec)
      (fun _ _ => True)
      (360 * cap + 4000 * ℓ + 2 ^ 28) := by
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hFitM : Fits w mSlot := fits_of_lt_2pow64 hWin (by omega)
  have hFitM1 : Fits w (mSlot + 1) := fits_of_lt_2pow64 hWin (by omega)
  let P0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      (.prod (.prod (.opt (Ty.base FSort.msg))
        (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ)) → Prop :=
    fun ρ => (envHd ρ).1.2.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.2.1)).length ≤ cap ∧
      WireSaltCtBound cap (envHd ρ).1.2.2.2
  let realArm : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      (.prod (.prod (.opt (Ty.base FSort.msg))
        (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ)
      (.opt (.base .msg)) :=
    .ret (.caseOpt (.tget (hsKeysT (.snd (.var .zero))) (.sub (.fst (.snd (.fst (.var .zero)))) (.nat 1)))
      .none
      (.op (O := HOps0 C ℓ encT idOf) (.inr .dec)
        (.pair (.var .zero) (.pair (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
          (.fst (.snd (.snd (.fst (.var (.succ .zero)))))))
          (.snd (.snd (.snd (.fst (.var (.succ .zero))))))))))
  have hReal : ∀ {P' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        (.prod (.prod (.opt (Ty.base FSort.msg))
          (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ)) → Prop},
      (∀ ρ, P' ρ → P0 ρ) →
      hybCompOK idOf K sampL queryM P' realArm (fun _ _ => True)
        (350 * cap + 2000 * ℓ + 2 ^ 27) := by
    intro P' hP'
    apply hybCompOK.weaken_B
    · exact liftC_ret_hyb_ok idOf K sampL queryM
        (liftE_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
          (by dsimp only [HOps0, Ops.sum, CryptoGames.PRG.Costed.prgOps,
                CryptoGames.OTCCA.Costed.otccaOps, Sum.elim, hsKeysT, compilePureExpr,
                mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
              rw [qFree_renameM]; rfl)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun _ _ _ => ⟨trivial, trivial, hFit1⟩)
            (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (liftE_compileOp_ok
            (Pa := fun x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2)
            idOf K sampL queryM (.inr .dec) _
            (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
              (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩)
              (fun ρ1 hp1 _ => by
                cases ρ1 with | cons _ ρ0 =>
                  have hp0 := hP' ρ0 hp1.1
                  cases ρ0 with | cons x _ =>
                    dsimp only [P0, envHd, compilePureExpr, mkHybMacroBundle, Expr.eval,
                      mapPureVar] at hp0 ⊢
                    simp only [env_get_zero, env_get_succ]
                    exact ⟨fig8PubAdBound_of_enc_len _ hp0.2.1, hp0.2.2⟩))
            (op_aeadDec_ok idOf K hWin hPtF hℓ hW cap hcap)))
    · omega
  dsimp only [decIdxBody]
  apply hybCompOK.weaken_B
  · apply liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
    · exact liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial)
        (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩)
    · apply liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
      · exact liftE_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨⟨trivial, hFit0⟩, exprFitsW_isCompromisedE_local idOf K sampL queryM trivial trivial⟩)
          (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
      · exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      · cases hSpec : specialDec with
        | none =>
          exact hReal (fun _ h => h.1.1)
        | some sDec =>
          dsimp only
          apply hybCompOK.weaken_B
          · apply liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
            · exact liftE_noOpE_hyb_ok idOf K sampL queryM rfl
                (fun _ _ _ => ⟨⟨trivial, hFitM, hFit1, hFitM1⟩,
                  exprFitsW_isCompromisedE_local idOf K sampL queryM trivial trivial⟩)
                (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
            · exact hsDec sDec hSpec _ rfl (fun ρ hp _ => by
                have hp0 := hp.1.1.1
                cases ρ with | cons x _ =>
                  dsimp only [P0, envHd, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hp0 ⊢
                  exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hp0.1, hp0.2.1, hp0.2.2⟩)
            · exact hReal (fun _ h => h.1.1.1)
          · omega
    · exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
        (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  · omega

private def ReceiveInP0 {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (cap maxSkip qR u : ℕ) {Γ : List (Ty (HSig0 Pt ℓ))} :
    Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      (.prod (.prod (.opt (Ty.base FSort.msg))
        (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)) → Prop :=
  fun ρ => (envHd ρ).1.2.2.1 < 2 ^ 60 ∧
    (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ cap ∧
    WireSaltCtBound cap (envHd ρ).1.2.2.2 ∧
    HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧
    HybSlotOK (envHd ρ).2.2

private theorem hybCompOK_weaken_B_local {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n_red)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {B B' : ℕ}
    (h : hybCompOK idOf K sampL queryM P c Q B) (hle : B ≤ B') :
    hybCompOK idOf K sampL queryM P c Q B' :=
  h.weaken_B hle

private theorem hybCompOK_conseq_local {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n_red)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {P P' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    {Q Q' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {B B' : ℕ}
    (h : hybCompOK idOf K sampL queryM P c Q B)
    (hP : ∀ ρ, P' ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → Q ρ y → Q' ρ y)
    (hB : B ≤ B') :
    hybCompOK idOf K sampL queryM P' c Q' B' :=
  h.conseq hP hQ hB

section IrredHybCapOK

attribute [local irreducible] hybCompOK

private theorem receiveSkipBr_cap_ok {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n_red)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
    (maxSkip qR u mSlot : ℕ) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : Option (∀ {Δ},
      Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps0 C ℓ encT idOf)
          (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
          Δ (.opt (.base .msg))))
    (hsDec : ∀ sDec, specialDec = some sDec →
      ∀ {Δ : List (Ty (HSig0 Pt ℓ))}
        (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        noOpE iae = true →
        ∀ {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop},
          (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
            exprFitsW w (aEnc ℓ Pt)
              (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae) ρ ∧
            ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.1 < 2 ^ 60 ∧
            (BitCodec.encode (fig8PubAdOfV
              ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.2)).length ≤
              cap ∧
            WireSaltCtBound cap
              ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).2) →
          hybCompOK idOf K sampL queryM P (sDec iae) (fun _ _ => True)
            (200 * cap + 1000 * ℓ + 2 ^ 24))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ => ReceiveInP0 cap maxSkip qR u (Γ := Γ) ρ ∧ True)
      (Comp.bind
        (callC (.pair (.pair (.fst (.fst .v0))
          (.pair (.fst (.snd (.snd (.fst .v0))))
            (.pair (.fst (.snd (.fst .v0))) (.snd (.snd (.snd (.fst .v0))))))) (.fst (.snd .v0)))
          (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            mSlot specialDec))
        (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
          (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v2)))) .v0))
            (.pair (skippedRemoveE (.fst (.snd .v2)) (.fst (.snd (.snd (.fst .v2)))))
              (.snd (.snd .v2)))))))
      (fun _ _ => True)
      (360 * cap + 4000 * ℓ + 2 ^ 29) := by
  apply hybCompOK_weaken_B_local idOf K sampL queryM
    (B := (0 + (360 * cap + 4000 * ℓ + 2 ^ 28)) + (0 + max 0 0))
  · exact liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
      (liftC_callC_noOpE_ok idOf K sampL queryM rfl
        (Qa := fun _ (arg : (Option (Plain ℓ) × ℕ × fig8PubAdT.denote × wireSaltCtT.denote) × _) =>
          arg.1.2.1 < 2 ^ 60 ∧
          (BitCodec.encode (fig8PubAdOfV arg.1.2.2.1)).length ≤ cap ∧
          WireSaltCtBound cap arg.1.2.2.2)
        (fun ρ hp _ => by
          cases ρ with | cons x _ =>
            dsimp only [ReceiveInP0, envHd] at hp
            exact ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩,
              hp.1.1, hp.1.2.1, hp.1.2.2.1⟩)
        (hybCompOK_conseq_local idOf K sampL queryM
          (decIdxBody_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap mSlot hmSlot
            specialDec hsDec)
          (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl))
      (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial)
          (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨⟨trivial, trivial⟩,
            ⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩,
              trivial⟩⟩)
          (fun _ _ _ => trivial)))
  · omega

private theorem receiveAfterMsg_cap_ok {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n_red)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hWin : RAMWordWindow w)
    (cap maxSkip qR u : ℕ) (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (Γ := Ty.base FSort.msg :: .opt (Ty.base FSort.msg) :: stTy ::
        .prod (.prod (.opt (Ty.base FSort.msg))
          (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)
      (t := .prod (.opt (.prod .nat (Ty.base FSort.msg))) stTy)
      (fun ρ3 =>
        (((((ReceiveInP0 cap maxSkip qR u (Γ := Γ) (envTl (envTl (envTl ρ3))) ∧ True) ∧ True) ∧ True) ∧
          (envHd (envTl (envTl ρ3))).1.2.2.2 = (envHd (envTl (envTl (envTl ρ3)))).2.1.2.2.2) ∧ True) ∧ True)
      (Comp.bind
        (callC (.pair (hsRecvIdx (.fst (.snd .v3)))
            (.pair (.fst (.snd (.snd (.fst .v3)))) (hsSkipped (.fst .v2))))
          (prependNewSkippedBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
            (lChainPRG C.F) 1 1 maxSkip))
        (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v4)))) .v1))
          (.pair (withSkippedE (.fst .v3) .v0) (.snd .v3)))))
      (fun _ _ => True)
      ((0 + ((maxSkip + 1) * 512 + 2 ^ 16)) + 0) := by
  have hBu : (maxSkip + 1) * u < 2 ^ 60 := by nlinarith
  exact liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
    (liftC_callC_noOpE_ok idOf K sampL queryM rfl
      (Qa := fun _ (arg : ℕ × ℕ × (ℕ → Bool)) =>
        arg.1 ≤ (maxSkip + 1) * u ∧
        (∀ idx, arg.2.2 idx = true → idx ≤ (maxSkip + 1) * u + (maxSkip + 1)))
      (fun ρ3 hp3 _ => by
        cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 =>
          cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ =>
            dsimp only [ReceiveInP0] at hp3
            simp only [envHd_cons, envTl_cons] at hp3
            have hst0 : HybHsOK ℓ maxSkip qR u x.2.1 := hp3.1.1.1.1.1.1.2.2.2.1
            have hs' := hp3.1.1.2
            dsimp only [hsRecvIdx, hsSkipped, Expr.v2, Expr.v3, compilePureExpr,
              mkHybMacroBundle, Expr.eval, mapPureVar]
            simp only [env_get_zero, env_get_succ]
            refine ⟨⟨trivial, ⟨trivial, trivial⟩⟩, hst0.2.2.1, fun idx hidx => ?_⟩
            rw [hs'] at hidx
            exact (hst0.2.2.2.2.2.2.2.2 idx hidx).trans (Nat.le_add_right _ _))
      (hybCompOK_conseq_local idOf K sampL queryM
        (prependNewSkippedBody_ok idOf K sampL queryM hWin maxSkip
          ((maxSkip + 1) * u) hSkip hBu)
        (fun _ h => h.2) (fun _ _ _ _ => trivial) (by omega)))
    (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
      (fun _ _ _ => ⟨⟨trivial, trivial⟩,
        ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩)
      (fun _ _ _ => trivial))

private theorem receiveGenBr_cap_ok {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n_red)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
    (maxSkip qR u jPos mSlot : ℕ)
    (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : Option (∀ {Δ},
      Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps0 C ℓ encT idOf)
          (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
          Δ (.opt (.base .msg))))
    (hsDec : ∀ sDec, specialDec = some sDec →
      ∀ {Δ : List (Ty (HSig0 Pt ℓ))}
        (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        noOpE iae = true →
        ∀ {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop},
          (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
            exprFitsW w (aEnc ℓ Pt)
              (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae) ρ ∧
            ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.1 < 2 ^ 60 ∧
            (BitCodec.encode (fig8PubAdOfV
              ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.2)).length ≤
              cap ∧
            WireSaltCtBound cap
              ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).2) →
          hybCompOK idOf K sampL queryM P (sDec iae) (fun _ _ => True)
            (200 * cap + 1000 * ℓ + 2 ^ 24))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (Γ := .prod (.prod (.opt (Ty.base FSort.msg))
        (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)
      (t := .prod (.opt (.prod .nat (Ty.base FSort.msg))) stTy)
      (fun ρ => ((ReceiveInP0 cap maxSkip qR u (Γ := Γ) ρ ∧ True) ∧ True) ∧ True)
      (Comp.bind
        (genUpToC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxSkip jPos (.fst (.snd (.snd (.fst .v0)))) (.snd .v0))
        (Comp.bind
          (callC (.pair (.pair (.fst (.fst .v1))
            (.pair (.fst (.snd (.snd (.fst .v1))))
              (.pair (.fst (.snd (.fst .v1))) (.snd (.snd (.snd (.fst .v1))))))) (.fst .v0))
            (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
              mSlot specialDec))
          (.caseOpt .v0 (.ret (.pair .none .v1))
            (Comp.bind
              (callC (.pair (hsRecvIdx (.fst (.snd .v3)))
                  (.pair (.fst (.snd (.snd (.fst .v3)))) (hsSkipped (.fst .v2))))
                (prependNewSkippedBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
                  (lChainPRG C.F) 1 1 maxSkip))
              (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v4)))) .v1))
                (.pair (withSkippedE (.fst .v3) .v0) (.snd .v3))))))))
      (fun _ _ => True)
      (360 * cap + 4000 * ℓ + 2 ^ 35) := by
  have hNu : (maxSkip + 1) * u + (maxSkip + 1) < 2 ^ 60 := by nlinarith
  apply hybCompOK_weaken_B_local idOf K sampL queryM
    (B := ((maxSkip + 1) * 1300000 + 2 ^ 20) +
      ((0 + (360 * cap + 4000 * ℓ + 2 ^ 28)) +
        (0 + max 0 ((0 + ((maxSkip + 1) * 512 + 2 ^ 16)) + 0))))
  · exact liftC_bind_hyb_ok idOf K sampL queryM
      (Γ := .prod (.prod (.opt (Ty.base FSort.msg))
        (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)
      (Qa := fun ρ (s' : (HybStT ℓ Pt).denote) => s'.1.2.2.2 = (envHd ρ).2.1.2.2.2)
      (hybCompOK_conseq_local idOf K sampL queryM
        (genUpToC_ok idOf K sampL queryM hWin hℓ hW maxSkip jPos hSkip hjPos
          (N := (maxSkip + 1) * u) hNu
          (.fst (.snd (.snd (.fst .v0)))) rfl (.snd .v0) rfl
          (fun ρ hp _ => by
            cases ρ with | cons x _ =>
              dsimp only [ReceiveInP0, envHd] at hp
              exact ⟨trivial, trivial, hp.1.1.1.2.2.2.1.2.2.2.2.2.2.2.1,
                hp.1.1.1.2.2.2.2⟩))
        (fun _ h => h)
        (fun ρ s' _ hs' => by
          cases ρ with | cons x _ =>
            dsimp only [envHd]
            dsimp only [Expr.v0, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hs'
            exact hs'.2.2.1)
        (by omega))
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
        (liftC_callC_noOpE_ok idOf K sampL queryM rfl
          (Qa := fun _ (arg : (Option (Plain ℓ) × ℕ × fig8PubAdT.denote × wireSaltCtT.denote) × _) =>
            arg.1.2.1 < 2 ^ 60 ∧
            (BitCodec.encode (fig8PubAdOfV arg.1.2.2.1)).length ≤ cap ∧
            WireSaltCtBound cap arg.1.2.2.2)
          (fun ρ1 hp1 _ => by
            cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ =>
              simp only [envTl_cons] at hp1
              dsimp only [ReceiveInP0, envHd] at hp1
              exact ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩,
                hp1.1.1.1.1.1, hp1.1.1.1.1.2.1, hp1.1.1.1.1.2.2.1⟩)
          (hybCompOK_conseq_local idOf K sampL queryM
            (decIdxBody_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap mSlot hmSlot
              specialDec hsDec)
            (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl))
        (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial)
            (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
          (receiveAfterMsg_cap_ok idOf K sampL queryM hWin cap maxSkip qR u hSkip hu hqR)))
  · omega

/-- `receiveBody` `hybCompOK` (`Q := True`) parameterized over opaque `(K, sampL, queryM, specialDec)`
and `cap ≤ sessQueryMaxSlot ℓ n_red`. -/
private theorem receiveBody_cap_ok {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n_red)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
    (maxSkip qR u jPos mSlot : ℕ) (la : Bool)
    (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : Option (∀ {Δ},
      Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps0 C ℓ encT idOf)
          (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
          Δ (.opt (.base .msg))))
    (hsDec : ∀ sDec, specialDec = some sDec →
      ∀ {Δ : List (Ty (HSig0 Pt ℓ))}
        (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        noOpE iae = true →
        ∀ {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop},
          (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
            exprFitsW w (aEnc ℓ Pt)
              (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae) ρ ∧
            ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.1 < 2 ^ 60 ∧
            (BitCodec.encode (fig8PubAdOfV
              ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.2)).length ≤
              cap ∧
            WireSaltCtBound cap
              ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).2) →
          hybCompOK idOf K sampL queryM P (sDec iae) (fun _ _ => True)
            (200 * cap + 1000 * ℓ + 2 ^ 24))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (ReceiveInP0 cap maxSkip qR u (Γ := Γ))
      (receiveBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot la specialDec)
      (fun _ _ => True)
      (360 * cap + 4000 * ℓ + (2 ^ 35 + 2 ^ 28)) := by
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hFitSkip : Fits w maxSkip :=
    fits_of_lt_2pow64 hWin (lt_of_le_of_lt hSkip (by decide))
  dsimp only [receiveBody]
  apply hybCompOK_weaken_B_local idOf K sampL queryM
  · apply liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
    · exact liftE_noOpE_hyb_ok idOf K sampL queryM rfl
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
    · exact receiveSkipBr_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap maxSkip qR u mSlot
        hmSlot specialDec hsDec
    · apply liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
      · exact liftE_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun ρ hp _ => by
            cases ρ with | cons x _ =>
              dsimp only [ReceiveInP0, envHd] at hp
              let rIdx : ℕ := x.2.1.1.1.2.2
              have hr : rIdx ≤ (maxSkip + 1) * u := hp.1.2.2.2.1.2.2.1
              have hmul : (maxSkip + 1) * u < 25001 * 2 ^ 32 :=
                Nat.mul_lt_mul_of_le_of_lt (Nat.succ_le_succ hSkip) (lt_trans hu hqR) (by decide)
              have hr1 : rIdx + 1 < 2 ^ 64 :=
                lt_of_le_of_lt (Nat.succ_le_succ hr)
                  (lt_trans (Nat.succ_lt_succ hmul) (by decide))
              exact ⟨⟨trivial, ⟨trivial, hFit1, fits_of_lt_2pow64 hWin hr1⟩⟩,
                ite_true_left fun _ => ⟨hFitSkip, ⟨⟨trivial, trivial⟩, hFit1⟩⟩⟩)
          (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
      · exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      · apply liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
        · exact liftE_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩,
              exprFitsW_isCompromisedE_local idOf K sampL queryM trivial trivial⟩)
            (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
        · exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
        · exact receiveGenBr_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap maxSkip qR u
            jPos mSlot hSkip hu hqR hjPos hmSlot specialDec hsDec
  · simp only [Nat.zero_add]
    exact max_le (Nat.add_le_add_left (by decide) _)
      (max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (Nat.add_le_add_left (by decide) _)))

end IrredHybCapOK

private theorem exprExtra_zero_of_noOp {S : Sig} {O : Ops S} (E : ExtCode O)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : noOpE e = true) (ρ : Env Γ) :
    exprExtra E e ρ = 0 :=
  Computational.Proofs.WordRAM.Session.FsSim2Inst.exprExtra_of_noOpE E ρ h

private theorem noOpE_compilePureExpr_local {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t}
    (h : noOpE e = true) :
    noOpE (compilePureExpr M e) = true :=
  Computational.Proofs.WordRAM.Session.FsSim2Inst.noOpE_compilePureExpr M h

/-- Component-pair bound from `sessPubQPred` on `.dl`/`.ij` queries `(a, c)`:
`|enc a| ≤ advCapPair ℓ n_red` and `WireSaltCtBound (advCapPair ℓ n_red) (lctV c).2`. -/
private theorem pubPairFit_to_advCapPair {ℓ n_red : ℕ} {Pt : Type} [BitCodec Pt]
    {a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart}
    {c : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32}
    (ha : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hc : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    (BitCodec.encode (fig8PubAdOfV (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a))).length ≤
      advCapPair ℓ n_red ∧
    WireSaltCtBound (advCapPair ℓ n_red) (lctV (ℓ := ℓ) (Pt := Pt) c).2 := by
  rw [fig8PubAdOfV_fig8PubAdV]
  have hc2 : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n_red := by
    have hsplit : (BitCodec.encode c).length =
        (BitCodec.encode c.1).length + (BitCodec.encode c.2).length := by
      change (BitCodec.encode c.1 ++ BitCodec.encode c.2).length = _
      exact List.length_append
    omega
  have hlct : (lctV (ℓ := ℓ) (Pt := Pt) c).2 = wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2 := rfl
  have hlen := Computational.Proofs.WordRAM.Session.FsSim2Ops.encode_wireSaltCtOfV_len
    (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2)
  rw [wireSaltCtOfV_wireSaltCtV] at hlen
  refine ⟨ha, ?_⟩
  rw [hlct]
  dsimp only [WireSaltCtBound, advCapPair]
  omega

/-- Opaque-branch `exactXSum` combinator for `K.liftC (compilePureComp MB (.caseOpt e cn cs))`
when `qFree K.tbl (compilePureExpr MB e) = false` (avoids unfolding `cn`/`cs` or `Iface.addRest`). -/
private theorem exactXSum_liftC_caseOpt_qFree_false {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Γ : List (Ty (HSig0 Pt ℓ))} {a u : Ty (HSig0 Pt ℓ)}
    (e : Expr (HOps0 C ℓ encT idOf) Γ (.opt a))
    (cn : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ u)
    (cs : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (a :: Γ) u)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ))
    {B_e B_br : ℕ} :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    qFree K.tbl (compilePureExpr MB e) = false →
    exactXSum K.A E K.EC (K.liftE (compilePureExpr MB e)) ρ ≤ B_e →
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB cn)) ρ ≤ B_br →
    (∀ x, some x ∈ gsupp K.padI K.A (wireEval (K.liftE (compilePureExpr MB e)) ρ) →
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB cs)) (.cons x ρ) ≤ B_br) →
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB (.caseOpt e cn cs))) ρ ≤ B_e + B_br := by
  intro K sampL queryM MB hqf he hcn hcs
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  let A₀ : AnsPred I_wq := fun g x y => K.A (.inl g) x y
  let EC₀ : ExtCodeC (atomicFsOps ℓ Pt C encT) I_wq := unpadEC I_wq K.Rt K.EC
  have he0 : exactXSum A₀ E EC₀
      (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB e)) ρ ≤ B_e :=
    (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC
      (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB e)) ρ).symm.trans_le he
  have hcn0 : exactXSum A₀ E EC₀
      (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
        (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB cn))) ρ ≤ B_br :=
    (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC
      (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
        (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB cn))) ρ).symm.trans_le hcn
  refine (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC
    (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
      (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB (.caseOpt e cn cs)))) ρ).trans_le ?_
  dsimp only [compilePureComp, reSampC, liftC]
  rw [hqf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [exactXSum]
  refine Nat.add_le_add he0 (nat_sSup_le ?_)
  rintro _ ⟨optR, hoptR, rfl⟩
  dsimp only [exprExtra]
  rw [Nat.zero_add]
  rcases optR with _ | x
  · simp only [Expr.eval, env_get_zero, Option.elim, Comp.wk1]
    exact (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) E
      (unpadEC I_wq K.Rt K.EC) (fun ⦃_⦄ v => v.succ) _
      (ρ₁ := ρ)
      (ρ₂ := (Env.cons none ρ :
        Env (.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) ::
          mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)))
      (fun _ _ => rfl)).trans_le hcn0
  · simp only [Expr.eval, env_get_zero, Option.elim]
    let ρ_opt : Env (.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) ::
        mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) := Env.cons (some x) ρ
    refine (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) E
      (unpadEC I_wq K.Rt K.EC) (liftRen fun ⦃_⦄ v => v.succ) _
      (ρ₁ := (Env.cons x ρ :
        Env (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a ::
          mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)))
      (ρ₂ := (Env.cons x ρ_opt :
        Env (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a ::
          .opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) ::
          mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)))
      (fun _ v => by cases v <;> rfl)).trans_le ?_
    have hmem : some x ∈ gsupp K.padI K.A (wireEval (K.liftE (compilePureExpr MB e)) ρ) :=
      (gsupp_inlR_eq I_wq K.Rt K.A
        (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB e)) ρ).symm ▸ hoptR
    exact (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC
      (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
        (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB cs))) (.cons x ρ)).symm.trans_le
      (hcs x hmem)

/-- Opaque-branch `exactXSum` combinator for `K.liftC (compilePureComp MB (.ite b ct cf))`
when `qFree K.tbl (compilePureExpr MB b) = false` (avoids unfolding `ct`/`cf` or `Iface.addRest`). -/
private theorem exactXSum_liftC_ite_qFree_false {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Γ : List (Ty (HSig0 Pt ℓ))} {u : Ty (HSig0 Pt ℓ)}
    (b : Expr (HOps0 C ℓ encT idOf) Γ .bool)
    (ct cf : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ u)
    (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ))
    {B_b B_br : ℕ} :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    qFree K.tbl (compilePureExpr MB b) = false →
    exactXSum K.A E K.EC (K.liftE (compilePureExpr MB b)) ρ ≤ B_b →
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB ct)) ρ ≤ B_br →
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB cf)) ρ ≤ B_br →
    exactXSum K.A E K.EC (K.liftC (compilePureComp MB (.ite b ct cf))) ρ ≤ B_b + B_br := by
  intro K sampL queryM MB hqf hb hct hcf
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  let A₀ : AnsPred I_wq := fun g x y => K.A (.inl g) x y
  let EC₀ : ExtCodeC (atomicFsOps ℓ Pt C encT) I_wq := unpadEC I_wq K.Rt K.EC
  have hb0 : exactXSum A₀ E EC₀
      (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB b)) ρ ≤ B_b :=
    (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC
      (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB b)) ρ).symm.trans_le hb
  have hct0 : exactXSum A₀ E EC₀
      (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
        (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB ct))) ρ ≤ B_br :=
    (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC
      (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
        (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB ct))) ρ).symm.trans_le hct
  have hcf0 : exactXSum A₀ E EC₀
      (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
        (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB cf))) ρ ≤ B_br :=
    (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC
      (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
        (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB cf))) ρ).symm.trans_le hcf
  refine (exactXSum_inlR_eq I_wq K.Rt K.A E K.EC
    (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
      (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB (.ite b ct cf)))) ρ).trans_le ?_
  dsimp only [compilePureComp, reSampC, liftC]
  rw [hqf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [exactXSum]
  refine Nat.add_le_add hb0 (nat_sSup_le ?_)
  rintro _ ⟨bv, _, rfl⟩
  dsimp only [exprExtra]
  rw [Nat.zero_add]
  cases bv
  · simp only [Expr.eval, env_get_zero, Bool.false_eq_true, ↓reduceIte, Comp.wk1]
    exact (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) E
      (unpadEC I_wq K.Rt K.EC) (fun ⦃_⦄ v => v.succ) _
      (ρ₁ := ρ)
      (ρ₂ := (Env.cons false ρ :
        Env (Ty.bool :: mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)))
      (fun _ _ => rfl)).trans_le hcf0
  · simp only [Expr.eval, env_get_zero, ↓reduceIte, Comp.wk1]
    exact (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) E
      (unpadEC I_wq K.Rt K.EC) (fun ⦃_⦄ v => v.succ) _
      (ρ₁ := ρ)
      (ρ₂ := (Env.cons true ρ :
        Env (Ty.bool :: mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)))
      (fun _ _ => rfl)).trans_le hct0

private theorem gsupp_liftE_some_valFitsW_elim {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    {Δ : List (Ty (HSig0 Pt ℓ))} {a : Ty (HSig0 Pt ℓ)}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop}
    (e : Expr (HOps0 C ℓ encT idOf) Δ (.opt a))
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (.opt a)).denote → Prop}
    {B : ℕ}
    (hok : hybExprOK idOf K sampL queryM P e Q B)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    (Goal : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote → Prop)
    (hGoal : ∀ x, ValFitsW w (aEnc ℓ Pt) (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) x → Goal x) :
    ∀ x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote,
      some x ∈ gsupp K.padI K.A
        (wireEval (K.liftE (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) e)) ρ) →
      Goal x :=
  fun x hx => hGoal x (compFitsW_val w (aEnc ℓ Pt) K.A _ ρ hρ (hok.fits ρ hp hρ) (some x) hx)

private theorem compilePureExpr_fst_v0_eval {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {Γ : List (Ty S₁)} {t₁ t₂ : Ty S₁}
    (x : (mapTy M.baseTy (.prod t₁ t₂)).denote) (ρ : Env (mapPureCtx M.baseTy Γ)) :
    (compilePureExpr M (Expr.fst (Expr.v0 (O := O₁) (Γ := Γ) (t := .prod t₁ t₂)))).eval
      (Env.cons x ρ) = x.1 := rfl

private theorem exactXSum_ret_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ) :
    exactXSum A E EC (.ret e) ρ = exprExtra E e ρ := rfl

private theorem adv2_hOK_le {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    ∀ {Δ u P Q B} (c : Comp (HOps0 C ℓ encT idOf) I_ot Δ u),
      hybCompOK idOf K sampL queryM P c Q B →
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB c)) ρ ≤ B := by
  intro hw0 idOf K sampL queryM MB E I_ot Δ u P Q B c hok ρ hP hρ
  have hdyn := hok.dyn ρ hP hρ
  obtain ⟨X0, hX0, hle0⟩ := compXB_le_dynX_of_fsOpB hWin.1 K.A K.hfin K.EC
    (K.liftC (compilePureComp MB c))
    (compOps_liftC_slot_local (n_red := n_red) C encT idOf hw0 c)
  exact (exactXSum_le_of_compXBSum (CompXBSum.of_compXB hX0) ρ).trans ((hle0 ρ).trans hdyn)

private theorem adv2_iteQFree_exactXSum_eq {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    ∀ {Δ u} (b : Expr (HOps0 C ℓ encT idOf) Δ .bool)
      (c1 c2 : Comp (HOps0 C ℓ encT idOf) I_ot Δ u),
      noOpE b = true →
      ∀ (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)),
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB (.ite b c1 c2))) ρ =
        if (compilePureExpr MB b).eval ρ = true then
          exactXSum K.A E K.EC (K.liftC (compilePureComp MB c1)) ρ
        else
          exactXSum K.A E K.EC (K.liftC (compilePureComp MB c2)) ρ := by
  intro hw0 idOf K sampL queryM MB E I_ot Δ u b c1 c2 hb0 ρ
  have hno' := noOpE_compilePureExpr_local MB hb0
  have hqf : qFree K.tbl (compilePureExpr MB b) = true :=
    Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE K.tbl hno'
  dsimp only [Fs2LiftKit.liftC]
  rw [exactXSum_inlR_eq]
  simp only [compilePureComp, reSampC, liftC, hqf, ↓reduceIte]
  dsimp only [exactXSum]
  rw [exprExtra_zero_of_noOp E _ hno' ρ, Nat.zero_add]
  split_ifs <;>
    exact (exactXSum_inlR_eq (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) K.Rt K.A E K.EC _ _).symm

private theorem adv2_qFree_recMatchesE_false {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    ∀ {Ξ : List (Ty (HSig0 Pt ℓ))},
      qFree K.tbl
        (compilePureExpr MB
          (recMatchesE (CK := BitVec 256) (MK := BitVec 256)
            (AD := CryptoGames.SM.Construction.Header Pt ×
              CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
            (M := Plain ℓ) (C := CryptoVerification.LibsignalSession.LCt)
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (Γ := Ξ))) = false := by
  intro hw0 idOf K sampL queryM MB Ξ
  have hGen : ∀ (K' : Fs2LiftKit ℓ Pt C encT w hw0 n_red)
      {I₀_h : Iface (HSig0 Pt ℓ) K'.T}
      (sL : (s : I₀_h.smp.Samp) →
        Comp (atomicFsOps ℓ Pt C encT) K'.I₀
          [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_h.smp.sDom s)]
          (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_h.smp.sTy s)))
      (qM : (g : I₀_h.Tag) →
        Comp (atomicFsOps ℓ Pt C encT) K'.I₀
          [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_h.dom g)]
          (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_h.cod g))),
      qFree K'.tbl
        (compilePureExpr (mkHybMacroBundle C encT idOf K' I₀_h sL qM)
          (recMatchesE (CK := BitVec 256) (MK := BitVec 256)
            (AD := CryptoGames.SM.Construction.Header Pt ×
              CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
            (M := Plain ℓ) (C := CryptoVerification.LibsignalSession.LCt)
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (Γ := Ξ))) = false := by
    intro K' I₀_h sL qM
    dsimp only [recMatchesE, CryptoGames.FSAEAD.Thm5.Costed.eqAdE,
      CryptoGames.FSAEAD.Thm5.Costed.eqCE, HOps0, Ops.sum,
      CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
      Sum.elim, recAd, recCt, Expr.v0, Expr.v1, compilePureExpr,
      mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
    rw [qFree_renameM]; rfl
  exact hGen K sampL queryM

private theorem adv2_qFree_pair_right_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    {Γ : List (Ty S₁)} {t₁ t₂ : Ty S₁} {a : Expr O₁ Γ t₁} {b : Expr O₁ Γ t₂}
    (ha : noOpE a = true) (hb : qFree tbl (compilePureExpr M b) = true) :
    qFree tbl (compilePureExpr M (.pair a b)) = true := by
  dsimp only [compilePureExpr, qFree]
  rw [Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE tbl (noOpE_compilePureExpr_local M ha),
    hb]; rfl

private theorem adv2_qFree_pair_left_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    {Γ : List (Ty S₁)} {t₁ t₂ : Ty S₁} {a : Expr O₁ Γ t₁} {b : Expr O₁ Γ t₂}
    (hb : noOpE b = true) (ha : qFree tbl (compilePureExpr M a) = true) :
    qFree tbl (compilePureExpr M (.pair a b)) = true := by
  dsimp only [compilePureExpr, qFree]
  rw [ha, Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE tbl (noOpE_compilePureExpr_local M hb)]
  rfl

private theorem adv2_qFree_letE_left_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    {Γ : List (Ty S₁)} {t₁ t₂ : Ty S₁} {a : Expr O₁ Γ t₁} {b : Expr O₁ (t₁ :: Γ) t₂}
    (hb : noOpE b = true) (ha : qFree tbl (compilePureExpr M a) = true) :
    qFree tbl (compilePureExpr M (.letE a b)) = true := by
  dsimp only [compilePureExpr, qFree]
  rw [ha, Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE tbl (noOpE_compilePureExpr_local M hb)]
  rfl

private theorem adv2_qFree_ite_else_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    {Γ : List (Ty S₁)} {t : Ty S₁} {c : Expr O₁ Γ .bool} {a b : Expr O₁ Γ t}
    (hc : noOpE c = true) (ha : noOpE a = true) (hb : qFree tbl (compilePureExpr M b) = true) :
    qFree tbl (compilePureExpr M (.ite c a b)) = true := by
  dsimp only [compilePureExpr, qFree]
  rw [Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE tbl (noOpE_compilePureExpr_local M hc),
    Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE tbl (noOpE_compilePureExpr_local M ha),
    hb]; rfl

private theorem adv2_qFree_and_right_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    {Γ : List (Ty S₁)} {a b : Expr O₁ Γ .bool}
    (ha : noOpE a = true) (hb : qFree tbl (compilePureExpr M b) = true) :
    qFree tbl (compilePureExpr M (.and a b)) = true := by
  dsimp only [compilePureExpr, qFree]
  rw [Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE tbl (noOpE_compilePureExpr_local M ha),
    hb]; rfl

private theorem adv2_qFree_not_of {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    {Γ : List (Ty S₁)} {a : Expr O₁ Γ .bool}
    (ha : qFree tbl (compilePureExpr M a) = true) :
    qFree tbl (compilePureExpr M (.not a)) = true := ha

private theorem adv2_qFree_eqME_true {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    ∀ {Δ} (e : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.base .msg) (.base .msg))),
      noOpE e = true →
      qFree K.tbl (compilePureExpr MB
        (eqME (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 e)) = true := by
  intro hw0 idOf K sampL queryM MB Δ e he
  dsimp only [eqME, compilePureExpr, qFree, MB, mkHybMacroBundle]
  have h1 : qFree K.tbl (compilePureExpr MB e) = true :=
    Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE K.tbl (noOpE_compilePureExpr_local MB he)
  have h2 : qFree K.tbl (Expr.wkTop1 (Γ := mapPureCtx MB.baseTy Δ) (hybOpMacro C ℓ encT idOf
      (Sum.inr SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp.eqM))) = true := by
    dsimp only [hybOpMacro, eqPlainExpr, opPure, Expr.wkTop1]
    exact (qFree_renameM K.tbl _ _).trans rfl
  exact congrArg₂ (· && ·) h1 h2

private theorem adv2_exprExtra_pair_right_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : ExtCode O₂)
    {Γ : List (Ty S₁)} {t₁ t₂ : Ty S₁} {a : Expr O₁ Γ t₁} {b : Expr O₁ Γ t₂}
    {ρ : Env (mapPureCtx M.baseTy Γ)} {B : ℕ}
    (ha : noOpE a = true) (hb : exprExtra E (compilePureExpr M b) ρ ≤ B) :
    exprExtra E (compilePureExpr M (.pair a b)) ρ ≤ B := by
  dsimp only [compilePureExpr, exprExtra]
  rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local M ha), Nat.zero_add]
  exact hb

private theorem adv2_exprExtra_pair_left_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : ExtCode O₂)
    {Γ : List (Ty S₁)} {t₁ t₂ : Ty S₁} {a : Expr O₁ Γ t₁} {b : Expr O₁ Γ t₂}
    {ρ : Env (mapPureCtx M.baseTy Γ)} {B : ℕ}
    (hb : noOpE b = true) (ha : exprExtra E (compilePureExpr M a) ρ ≤ B) :
    exprExtra E (compilePureExpr M (.pair a b)) ρ ≤ B := by
  dsimp only [compilePureExpr, exprExtra]
  rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local M hb), Nat.add_zero]
  exact ha

private theorem adv2_exprExtra_letE_left_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : ExtCode O₂)
    {Γ : List (Ty S₁)} {t₁ t₂ : Ty S₁} {a : Expr O₁ Γ t₁} {b : Expr O₁ (t₁ :: Γ) t₂}
    {ρ : Env (mapPureCtx M.baseTy Γ)} {B : ℕ}
    (hb : noOpE b = true) (ha : exprExtra E (compilePureExpr M a) ρ ≤ B) :
    exprExtra E (compilePureExpr M (.letE a b)) ρ ≤ B := by
  dsimp only [compilePureExpr, exprExtra]
  rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local M hb), Nat.add_zero]
  exact ha

private theorem adv2_exprExtra_ite_else_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : ExtCode O₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} {c : Expr O₁ Γ .bool} {a b : Expr O₁ Γ t}
    {ρ : Env (mapPureCtx M.baseTy Γ)} {B : ℕ}
    (hc : noOpE c = true) (ha : noOpE a = true) (hb : exprExtra E (compilePureExpr M b) ρ ≤ B) :
    exprExtra E (compilePureExpr M (.ite c a b)) ρ ≤ B := by
  dsimp only [compilePureExpr, exprExtra]
  rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local M hc),
    exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local M ha),
    Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
  exact hb

private theorem adv2_exprExtra_and_right_of_noOp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : ExtCode O₂)
    {Γ : List (Ty S₁)} {a b : Expr O₁ Γ .bool}
    {ρ : Env (mapPureCtx M.baseTy Γ)} {B : ℕ}
    (ha : noOpE a = true) (hb : exprExtra E (compilePureExpr M b) ρ ≤ B) :
    exprExtra E (compilePureExpr M (.and a b)) ρ ≤ B := by
  dsimp only [compilePureExpr, exprExtra]
  rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local M ha), Nat.zero_add]
  exact hb

private theorem adv2_exprExtra_not_of {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : ExtCode O₂)
    {Γ : List (Ty S₁)} {a : Expr O₁ Γ .bool}
    {ρ : Env (mapPureCtx M.baseTy Γ)} {B : ℕ}
    (ha : exprExtra E (compilePureExpr M a) ρ ≤ B) :
    exprExtra E (compilePureExpr M (.not a)) ρ ≤ B := ha

private theorem adv2_exprExtra_eqME_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    ∀ {Δ} (e : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.base .msg) (.base .msg)))
      (ρ : Env (mapPureCtx MB.baseTy Δ)),
      noOpE e = true →
      exprExtra E (compilePureExpr MB
        (eqME (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 e)) ρ ≤
        200 * ℓ + 2 ^ 16 := by
  intro hw0 idOf K sampL queryM MB E Δ e ρ he
  dsimp only [eqME, compilePureExpr, exprExtra, MB, mkHybMacroBundle]
  have h0 : exprExtra E (compilePureExpr MB e) ρ = 0 :=
    exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local MB he) ρ
  rcases hzv : (compilePureExpr MB e).eval ρ with ⟨m1, m2⟩
  have h1 : E.opX (.inl .plainEq) (m1, m2) ≤
      Computational.Proofs.WordRAM.Session.FsSim2Ops.fsSiteOpX ℓ Pt C encT w
        (.inl .plainEq) (m1, m2) := by
    dsimp only [E]
    rw [Computational.Proofs.WordRAM.Session.FsSim2Base.fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
    exact Computational.Proofs.WordRAM.Session.FsExtCode.fsEMF0_opTableOKSize
      ℓ Pt C encT w hWin.1 (.inl .plainEq)
      (Computational.Proofs.WordRAM.Session.FsSim2Base.fsOpB_imp_covers hWin.1
        (.inl .plainEq) (by show fsPureOpB .plainEq = true; rfl))
      (m1, m2)
  have h3 := (Computational.Proofs.WordRAM.Session.FsSim2Ops.plainEq_op_ok
    hWin hℓ hW C encT m1 m2).2
  have hExEq : exprExtra E
      (hybOpMacro C ℓ encT idOf
        (Sum.inr SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp.eqM)).wkTop1
      (.cons (m1, m2) ρ) =
      E.opX (.inl .plainEq) (m1, m2) := by
    dsimp only [hybOpMacro, eqPlainExpr, opPure, Expr.wkTop1, Expr.renameM,
      exprExtra, Expr.eval, Env.get, mapPureVar, hybBaseTy, mapTy, PlainT]
    simp only [Nat.zero_add]
    exact congrArg (E.opX (.inl .plainEq)) rfl
  have h2 : exprExtra E
      (hybOpMacro C ℓ encT idOf
        (Sum.inr SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp.eqM)).wkTop1
      (.cons ((compilePureExpr MB e).eval ρ) ρ) ≤ 200 * ℓ + 2 ^ 16 := by
    rw [hzv]
    exact hExEq.le.trans (h1.trans h3)
  exact (Nat.add_le_add h0.le h2).trans (by omega)

private theorem adv2_callReceive_caseOpt_exactXSum_le {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    ∀ {u v outTy : Ty (HSig0 Pt ℓ)} {Δ : List (Ty (HSig0 Pt ℓ))}
      (argE : Expr (HOps0 C ℓ encT idOf) Δ u)
      (body : Comp (HOps0 C ℓ encT idOf) I_ot (u :: Δ) (.prod (.opt v) stTy))
      (eNone : Expr (HOps0 C ℓ encT idOf) (.prod (.opt v) stTy :: Δ) outTy)
      (eSome : Expr (HOps0 C ℓ encT idOf) (v :: .prod (.opt v) stTy :: Δ) outTy),
      noOpE argE = true →
      qFree K.tbl (compilePureExpr MB eNone) = true →
      qFree K.tbl (compilePureExpr MB eSome) = true →
      ∀ (ρ : Env (mapPureCtx MB.baseTy Δ)) {B_recv B_cont : ℕ},
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB body))
        (.cons ((compilePureExpr MB argE).eval ρ) ρ) ≤ B_recv →
      (∀ res, exprExtra E (compilePureExpr MB eNone) (.cons res ρ) ≤ B_cont) →
      (∀ res im, exprExtra E (compilePureExpr MB eSome) (.cons im (.cons res ρ)) ≤ B_cont) →
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB
        (.bind (callC argE body) (.caseOpt (.fst .v0) (.ret eNone) (.ret eSome))))) ρ ≤
      B_recv + B_cont := by
  intro hw0 idOf K sampL queryM MB E I_ot u v outTy Δ argE body eNone eSome
    hArgNoOp hqNone hqSome ρ B_recv B_cont hRecv hNone hSome
  let A_sub : AnsPred (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) :=
    fun g x y => K.A (.inl g) x y
  let EC_sub := unpadEC (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) K.Rt K.EC
  dsimp only [Fs2LiftKit.liftC] at hRecv ⊢
  rw [exactXSum_inlR_eq] at hRecv ⊢
  change exactXSum A_sub E EC_sub _ _ ≤ _ at hRecv ⊢
  dsimp only [callC, compilePureComp, reSampC, liftC, exactXSum]
  have hArgNo' := noOpE_compilePureExpr_local MB hArgNoOp
  rw [liftE_of_qFree _ _ _ _ _
    (Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE K.tbl hArgNo')]
  dsimp only [exactXSum, wireEval]
  have hgsA : gsupp _ A_sub (pure ((compilePureExpr MB argE).eval ρ)) =
      {(compilePureExpr MB argE).eval ρ} := by
    ext z; simp [gsupp, OptionT.run_pure]
  rw [hgsA, Set.image_singleton, csSup_singleton,
    exprExtra_zero_of_noOp E (compilePureExpr MB argE) hArgNo' ρ, Nat.zero_add]
  refine Nat.add_le_add hRecv (nat_sSup_le (M := B_cont) ?_)
  rintro _ ⟨res, _, rfl⟩
  rw [ite_pos_local (Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE K.tbl
    (noOpE_compilePureExpr_local MB rfl))]
  dsimp only [exactXSum]
  rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local MB rfl), Nat.zero_add,
    compilePureExpr_fst_v0_eval]
  rcases res.1 with _ | im
  · dsimp only [Option.elim]
    rw [liftE_of_qFree _ _ _ _ _ hqNone, exactXSum_ret_eq]
    exact hNone res
  · dsimp only [Option.elim]
    rw [liftE_of_qFree _ _ _ _ _ hqSome, exactXSum_ret_eq]
    exact hSome res im

/-- Tight `exactXSum` bound on `deliverBody` at `advCapPair ℓ n_red`. -/
private theorem adv2_deliverBody_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool)
    (k : ℕ) (hk : k < fsQ q) {Γ_dl : List (Ty (HSig0 Pt ℓ))} :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let cap := advCapPair ℓ n_red
    let inDlTy : Ty (HSig0 Pt ℓ) := .prod (.prod (.base .ad) (.prod .nat (.base .ct))) stTy
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let sDec : Option (∀ {Δ},
        Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps0 C ℓ encT idOf) I_ot Δ (.opt (.base .msg))) :=
      some (fun {Δ} => otSpecialDecC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let P_dl_in : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (inDlTy :: Γ_dl)) → Prop :=
      fun ρ =>
        (envHd ρ).1.2.1 < 2 ^ 60 ∧
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ cap ∧
        WireSaltCtBound cap (envHd ρ).1.2.2 ∧
        HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (envHd ρ).2.1 ∧
        HybSlotOK (envHd ρ).2.2
    ∀ (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (inDlTy :: Γ_dl))),
      P_dl_in ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exactXSum K.A E K.EC
        (K.liftC (compilePureComp MB
          (deliverBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (I₀ := _) (Γ := Γ_dl)
            maxForwardJumps (fsQ q) mSlot mSlot la sDec))) ρ ≤
        fsQ q * 2 ^ 30 + (360 * cap + 5000 * ℓ + 2 ^ 36) := by
  intro hw0 idOf K sampL queryM MB mSlot E cap inDlTy I_ot sDec P_dl_in ρ0 hp0 hρ0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hqR64 : fsQ q < 2 ^ 64 := by omega
  have hSkip : maxForwardJumps ≤ 25000 := le_rfl
  have hmSlot60 : mSlot < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl; dsimp only [mSlot]; split_ifs <;> omega
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  have hCapSlot := advCapPair_le_slot ℓ n_red
  dsimp only [deliverBody]
  refine (adv2_iteQFree_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    _ _ _ rfl ρ0).trans_le ?_
  split_ifs
  · refine (exactXSum_inlR_eq (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R))
      K.Rt K.A E K.EC _ ρ0).trans_le ?_
    dsimp only [compilePureComp, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ rfl]
    dsimp only [exactXSum]
    rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local MB rfl) ρ0]
    exact Nat.zero_le _
  · have hFindOK := findInTransitE_ok (qep := qep) (q := q) (n := n_red)
      idOf K sampL queryM hWin hPtF hℓ hW (fsQ q) hqR64
      (Γ := inDlTy :: Γ_dl)
      (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl
      (P := P_dl_in)
      (fun ρ hp _ => by
        cases ρ with | cons x _ =>
          dsimp only [P_dl_in, envHd] at hp
          exact ⟨trivial, trivial, hp.2.2.2.1.2.2.2.2.1,
            fig8PubAdBound_mono hCapSlot (fig8PubAdBound_of_enc_len _ hp.2.1),
            wireSaltCtBound_mono hCapSlot hp.2.2.1⟩)
    let findE : Expr (HOps0 C ℓ encT idOf) (inDlTy :: Γ_dl) _ :=
      findInTransitE (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (fsQ q) (.fst (.snd (.var .zero))) (.fst (.var .zero))
    have hqFind : qFree K.tbl (compilePureExpr MB findE) = false := by
      dsimp only [findE, findInTransitE, callE, findInTransitBody, hsInTransit,
        Expr.v0, Expr.v1, compilePureExpr, qFree]
      rw [adv2_qFree_recMatchesE_false (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB]
      rfl
    have hFindX : exactXSum K.A E K.EC (K.liftE (compilePureExpr MB findE)) ρ0 ≤
        fsQ q * 2 ^ 30 :=
      adv2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
        (Comp.ret (I := I_ot) findE) hFindOK ρ0 hp0 hρ0
    refine (exactXSum_liftC_caseOpt_qFree_false (n_red := n_red)
      (B_e := fsQ q * 2 ^ 30) (B_br := 360 * cap + 5000 * ℓ + 2 ^ 36)
      idOf hw0 findE _ _ E ρ0 hqFind hFindX ?_ ?_).trans (by omega)
    · refine (exactXSum_inlR_eq (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R))
        K.Rt K.A E K.EC _ ρ0).trans_le ?_
      dsimp only [compilePureComp, reSampC, liftC]
      rw [liftE_of_qFree _ _ _ _ _ rfl]
      dsimp only [exactXSum]
      rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local MB rfl) ρ0]
      exact Nat.zero_le _
    · refine gsupp_liftE_some_valFitsW_elim idOf K sampL queryM findE hFindOK ρ0 hp0 hρ0 _ ?_
      intro rRec hoptFit
      let ρ1 := Env.cons rRec ρ0
      have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 := ⟨hoptFit, hρ0⟩
      have hRecvOK := receiveBody_cap_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW
        cap hCapSlot maxForwardJumps (fsQ q) (fsQ q - (k + 1)) mSlot mSlot la hSkip hu hqR32
        hmSlot60 hmSlot60 sDec
        (fun f hf {Δ} iae hno _ hiae => by
          injection hf with hf'; subst hf'
          exact otSpecialDecC_cap_ok idOf hw0 hWin hℓ hW cap hCapSlot iae hno hiae)
        (Γ := CryptoGames.FSAEAD.Thm5.Costed.recTy :: inDlTy :: Γ_dl)
      let argE : Expr (HOps0 C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.recTy :: inDlTy :: Γ_dl) _ :=
        .pair (.pair (.some (recMsg .v0)) (.fst .v1)) (.snd .v1)
      have hArgFit : ValFitsW w (aEnc ℓ Pt) _ ((compilePureExpr MB argE).eval ρ1) :=
        exprFitsW_val w (aEnc ℓ Pt) _ ρ1 hρ1 ⟨⟨trivial, trivial⟩, trivial⟩
      have hRecvX := adv2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
        _ hRecvOK (.cons ((compilePureExpr MB argE).eval ρ1) ρ1)
        (by cases ρ0 with | cons x _ =>
              dsimp only [P_dl_in, ReceiveInP0, envHd] at hp0 ⊢
              exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2⟩)
        ⟨hArgFit, hρ1⟩
      refine (adv2_callReceive_caseOpt_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
        hWin C encT idA idB argE _ _ _ rfl
        (Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE K.tbl
          (noOpE_compilePureExpr_local MB rfl))
        ?_ ρ1 (B_cont := 200 * ℓ + 2 ^ 16) hRecvX ?_ ?_).trans (by clear * - hℓ; omega)
      · dsimp only [removeFromTransitE, callE, mkHS, orE]
        refine adv2_qFree_pair_right_of_noOp MB K.tbl rfl ?_
        refine adv2_qFree_pair_left_of_noOp MB K.tbl rfl ?_
        refine adv2_qFree_letE_left_of_noOp MB K.tbl rfl ?_
        refine adv2_qFree_pair_left_of_noOp MB K.tbl rfl ?_
        refine adv2_qFree_pair_left_of_noOp MB K.tbl rfl ?_
        refine adv2_qFree_pair_right_of_noOp MB K.tbl rfl ?_
        refine adv2_qFree_pair_right_of_noOp MB K.tbl rfl ?_
        refine adv2_qFree_pair_left_of_noOp MB K.tbl rfl ?_
        refine adv2_qFree_ite_else_of_noOp MB K.tbl rfl rfl ?_
        refine adv2_qFree_and_right_of_noOp MB K.tbl rfl ?_
        refine adv2_qFree_ite_else_of_noOp MB K.tbl rfl rfl ?_
        refine adv2_qFree_not_of MB K.tbl ?_
        exact adv2_qFree_eqME_true (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB _ rfl
      · intro res
        rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local MB rfl)]
        exact Nat.zero_le _
      · intro res im
        dsimp only [removeFromTransitE, callE, mkHS, orE]
        refine adv2_exprExtra_pair_right_of_noOp MB E rfl ?_
        refine adv2_exprExtra_pair_left_of_noOp MB E rfl ?_
        refine adv2_exprExtra_letE_left_of_noOp MB E rfl ?_
        refine adv2_exprExtra_pair_left_of_noOp MB E rfl ?_
        refine adv2_exprExtra_pair_left_of_noOp MB E rfl ?_
        refine adv2_exprExtra_pair_right_of_noOp MB E rfl ?_
        refine adv2_exprExtra_pair_right_of_noOp MB E rfl ?_
        refine adv2_exprExtra_pair_left_of_noOp MB E rfl ?_
        refine adv2_exprExtra_ite_else_of_noOp MB E rfl rfl ?_
        refine adv2_exprExtra_and_right_of_noOp MB E rfl ?_
        refine adv2_exprExtra_ite_else_of_noOp MB E rfl rfl ?_
        refine adv2_exprExtra_not_of MB E ?_
        exact adv2_exprExtra_eqME_le (qep := qep) (q := q) (n_red := n_red) hWin hℓ hW C encT idA idB _ _ rfl

/-- Tight `exactXSum` bound on `injectBody` at `advCapPair ℓ n_red`. -/
private theorem adv2_injectBody_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool)
    (k : ℕ) (hk : k < fsQ q) {Γ_dl : List (Ty (HSig0 Pt ℓ))} :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let cap := advCapPair ℓ n_red
    let inDlTy : Ty (HSig0 Pt ℓ) := .prod (.prod (.base .ad) (.prod .nat (.base .ct))) stTy
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let sDec : Option (∀ {Δ},
        Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps0 C ℓ encT idOf) I_ot Δ (.opt (.base .msg))) :=
      some (fun {Δ} => otSpecialDecC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let P_dl_in : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (inDlTy :: Γ_dl)) → Prop :=
      fun ρ =>
        (envHd ρ).1.2.1 < 2 ^ 60 ∧
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ cap ∧
        WireSaltCtBound cap (envHd ρ).1.2.2 ∧
        HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (envHd ρ).2.1 ∧
        HybSlotOK (envHd ρ).2.2
    ∀ (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (inDlTy :: Γ_dl))),
      P_dl_in ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exactXSum K.A E K.EC
        (K.liftC (compilePureComp MB
          (injectBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            (I₀ := _) (Γ := Γ_dl)
            maxForwardJumps (fsQ q) mSlot mSlot la sDec))) ρ ≤
        fsQ q * 2 ^ 30 + (360 * cap + 5000 * ℓ + 2 ^ 36) := by
  intro hw0 idOf K sampL queryM MB mSlot E cap inDlTy I_ot sDec P_dl_in ρ0 hp0 hρ0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hqR64 : fsQ q < 2 ^ 64 := by omega
  have hSkip : maxForwardJumps ≤ 25000 := le_rfl
  have hmSlot60 : mSlot < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl; dsimp only [mSlot]; split_ifs <;> omega
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  have hCapSlot := advCapPair_le_slot ℓ n_red
  dsimp only [injectBody]
  have hAnyOK := anyInTransitE_ok (qep := qep) (q := q) (n := n_red)
    idOf K sampL queryM hWin hPtF hℓ hW (fsQ q) hqR64
    (Γ := inDlTy :: Γ_dl)
    (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl
    (P := P_dl_in)
    (fun ρ hp _ => by
      cases ρ with | cons x _ =>
        dsimp only [P_dl_in, envHd] at hp
        exact ⟨trivial, trivial, hp.2.2.2.1.2.2.2.2.1,
          fig8PubAdBound_mono hCapSlot (fig8PubAdBound_of_enc_len _ hp.2.1),
          wireSaltCtBound_mono hCapSlot hp.2.2.1⟩)
  let guardE : Expr (HOps0 C ℓ encT idOf) (inDlTy :: Γ_dl) .bool :=
    orE (hsEnded (.fst (.snd (.var .zero))))
      (anyInTransitE (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (fsQ q) (.fst (.snd (.var .zero))) (.fst (.var .zero)))
  have hqGuard : qFree K.tbl (compilePureExpr MB guardE) = false := by
    dsimp only [guardE, orE, hsEnded, anyInTransitE, callE, anyInTransitBody, hsInTransit,
      Expr.v0, Expr.v1, compilePureExpr, qFree]
    rw [adv2_qFree_recMatchesE_false (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB]
    rfl
  have hGuardOK : K.ok P_dl_in
      (K.liftE (compilePureExpr MB guardE))
      (fun _ _ => True) (0 + (0 + max 0 (fsQ q * 2 ^ 30))) :=
    Computational.Proofs.WordRAM.Session.FsSim2Inst.liftE_ite_hyb_ok idOf K sampL queryM
      (Pt_t := fun _ => True) (Pt_f := fun _ => True) hqGuard
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial)
        (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (hAnyOK.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
  have hGuardX : exactXSum K.A E K.EC (K.liftE (compilePureExpr MB guardE)) ρ0 ≤
      fsQ q * 2 ^ 30 :=
    (adv2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
      (Comp.ret (I := I_ot) guardE) hGuardOK ρ0 hp0 hρ0).trans (by simp)
  refine (exactXSum_liftC_ite_qFree_false (n_red := n_red)
    (B_b := fsQ q * 2 ^ 30) (B_br := 360 * cap + 5000 * ℓ + 2 ^ 36)
    idOf hw0 guardE _ _ E ρ0 hqGuard hGuardX ?_ ?_).trans (by omega)
  · refine (exactXSum_inlR_eq (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R))
      K.Rt K.A E K.EC _ ρ0).trans_le ?_
    dsimp only [compilePureComp, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ rfl]
    dsimp only [exactXSum]
    rw [exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local MB rfl) ρ0]
    exact Nat.zero_le _
  · have hRecvOK := receiveBody_cap_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW
      cap hCapSlot maxForwardJumps (fsQ q) (fsQ q - (k + 1)) mSlot mSlot la hSkip hu hqR32
      hmSlot60 hmSlot60 sDec
      (fun f hf {Δ} iae hno _ hiae => by
        injection hf with hf'; subst hf'
        exact otSpecialDecC_cap_ok idOf hw0 hWin hℓ hW cap hCapSlot iae hno hiae)
      (Γ := inDlTy :: Γ_dl)
    let argE : Expr (HOps0 C ℓ encT idOf) (inDlTy :: Γ_dl) _ :=
      .pair (.pair (.none (t := .base FSort.msg)) (.fst .v0)) (.snd .v0)
    have hArgFit : ValFitsW w (aEnc ℓ Pt) _ ((compilePureExpr MB argE).eval ρ0) :=
      exprFitsW_val w (aEnc ℓ Pt) _ ρ0 hρ0 ⟨⟨trivial, trivial⟩, trivial⟩
    have hRecvX := adv2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
      _ hRecvOK (.cons ((compilePureExpr MB argE).eval ρ0) ρ0)
      (by cases ρ0 with | cons x _ =>
            dsimp only [P_dl_in, ReceiveInP0, envHd] at hp0 ⊢
            exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2⟩)
      ⟨hArgFit, hρ0⟩
    refine (adv2_callReceive_caseOpt_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB argE _ _ _ rfl
      (Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE K.tbl
        (noOpE_compilePureExpr_local MB rfl))
      (Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE K.tbl
        (noOpE_compilePureExpr_local MB rfl))
      ρ0 (B_cont := 0) hRecvX
      (fun res => (exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local MB rfl) _).le)
      (fun res im => (exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local MB rfl) _).le)).trans
      (by clear * - hℓ; omega)

private theorem adv2_callPair_exactXSum_le {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    ∀ {Δ u v} (arg : Expr (HOps0 C ℓ encT idOf) Δ u)
      (body : Comp (HOps0 C ℓ encT idOf) I_ot (u :: Δ) v)
      (retE : Expr (HOps0 C ℓ encT idOf) (v :: Δ)
        (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy)))),
      qFree K.tbl (compilePureExpr MB arg) = true →
      (∀ ρ, exprExtra E (compilePureExpr MB arg) ρ = 0) →
      qFree K.tbl (compilePureExpr MB retE) = true →
      (∀ ρ, exprExtra E (compilePureExpr MB retE) ρ = 0) →
      ∀ (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {B_arm : ℕ},
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB body))
        (.cons ((compilePureExpr MB arg).eval ρ) ρ) ≤ B_arm →
      exactXSum K.A E K.EC
        (K.liftC (compilePureComp MB (.bind (callC arg body) (.ret retE)))) ρ ≤ B_arm := by
  intro hw0 idOf K sampL queryM MB E I_ot Δ u v arg body retE hqArg hArgEx hqRet hRetEx ρ B_arm hBody
  dsimp only [Fs2LiftKit.liftC] at hBody ⊢
  rw [exactXSum_inlR_eq] at hBody ⊢
  dsimp only [callC, compilePureComp, reSampC, liftC, exactXSum]
  rw [liftE_of_qFree _ _ _ _ _ hqArg]
  dsimp only [exactXSum, wireEval]
  have hgs1 : gsupp _ (fun g x y => K.A (.inl g) x y) (pure ((compilePureExpr MB arg).eval ρ)) =
      {(compilePureExpr MB arg).eval ρ} := by
    ext z; simp [gsupp, OptionT.run_pure]
  rw [hgs1, Set.image_singleton, csSup_singleton, hArgEx ρ, Nat.zero_add]
  have hret0 : ∀ z, exactXSum (fun g x y => K.A (.inl g) x y) E
      (unpadEC (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) K.Rt K.EC)
      (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB retE)) (.cons z ρ) = 0 := by
    intro z
    rw [liftE_of_qFree _ _ _ _ _ hqRet]
    exact hRetEx (.cons z ρ)
  have hsup0 : sSup ((fun z => exactXSum (fun g x y => K.A (.inl g) x y) E
      (unpadEC (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) K.Rt K.EC)
      (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB retE)) (.cons z ρ)) ''
      gsupp _ (fun g x y => K.A (.inl g) x y)
        (wireEval (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
            (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB body)))
          (.cons ((compilePureExpr MB arg).eval ρ) ρ))) = 0 := by
    refine Nat.eq_zero_of_le_zero (nat_sSup_le ?_)
    rintro _ ⟨z, _, rfl⟩; exact (hret0 z).le
  exact (Nat.add_le_add_left hsup0.le _).trans (by simpa using hBody)

private theorem adv2_caseStep_exactXSum_eq {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    ∀ {Δ a b u} (v : Var Δ (.sum a b))
      (l : Comp (HOps0 C ℓ encT idOf) I_ot (a :: Δ) u)
      (r : Comp (HOps0 C ℓ encT idOf) I_ot (b :: Δ) u)
      (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)),
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB (.caseSum (.var v) l r))) ρ =
        Sum.elim
          (fun x => exactXSum K.A E K.EC (K.liftC (compilePureComp MB l)) (.cons x ρ))
          (fun y => exactXSum K.A E K.EC (K.liftC (compilePureComp MB r)) (.cons y ρ))
          (ρ.get (mapPureVar _ v)) := by
  intro hw0 idOf K sampL queryM MB E I_ot Δ a b u v l r ρ
  dsimp (config := { zeta := false }) only [Fs2LiftKit.liftC]
  rw [exactXSum_inlR_eq]
  simp (config := { zeta := false }) only [compilePureComp, compilePureExpr, reSampC, liftC,
    qFree, ↓reduceIte, exactXSum, exprExtra, Expr.eval, Nat.zero_add]
  rcases ρ.get (mapPureVar MB.baseTy v) with x | y <;>
    dsimp (config := { zeta := false }) only [Sum.elim] <;>
    exact (exactXSum_inlR_eq _ K.Rt K.A E K.EC _ _).symm

private theorem adv2_caseSum6_exactXSum_le {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let trQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.base FSort.msg)
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    let r3Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum dlQTy dlQTy)
    let r4Ty : Ty (HSig0 Pt ℓ) := .sum dlQTy dlQTy
    let outTy : Ty (HSig0 Pt ℓ) := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))
    ∀ (c0 : Comp (HOps0 C ℓ encT idOf) I_ot [trQTy, stTy, ratchetQ] outTy)
      (c1 : Comp (HOps0 C ℓ encT idOf) I_ot [chQTy, r1Ty, stTy, ratchetQ] outTy)
      (c2 : Comp (HOps0 C ℓ encT idOf) I_ot [.unit, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (c3 : Comp (HOps0 C ℓ encT idOf) I_ot [.unit, r3Ty, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (c4 : Comp (HOps0 C ℓ encT idOf) I_ot [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (c5 : Comp (HOps0 C ℓ encT idOf) I_ot [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (s : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) stTy).denote)
      (t : (FsPubG Pt ℓ).Domain) (B : ℕ),
      (∀ a m_pt, t = .inl (.inl (.inl (.inl (.inl (a, m_pt))))) →
        let vTr : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) trQTy).denote := (fig8PubAdV a, m_pt)
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inl vTr
        exactXSum K.A E K.EC (K.liftC (compilePureComp MB c0))
          (.cons vTr (.cons s (.cons q0 .nil))) ≤ B) →
      (∀ a m0 m1, t = .inl (.inl (.inl (.inl (.inr (a, m0, m1))))) →
        let vCh : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) chQTy).denote := (fig8PubAdV a, (m0, m1))
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inl vCh
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        exactXSum K.A E K.EC (K.liftC (compilePureComp MB c1))
          (.cons vCh (.cons r1 (.cons s (.cons q0 .nil)))) ≤ B) →
      (t = .inl (.inl (.inl (.inr ()))) →
        let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inl ()
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        exactXSum K.A E K.EC (K.liftC (compilePureComp MB c2))
          (.cons () (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))) ≤ B) →
      (t = .inl (.inl (.inr ())) →
        let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inl ()
        let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        exactXSum K.A E K.EC (K.liftC (compilePureComp MB c3))
          (.cons () (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil)))))) ≤ B) →
      (∀ a c, t = .inl (.inr (a, c)) →
        let vDl : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) dlQTy).denote := (fig8PubAdV a, lctV c)
        let r4 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r4Ty).denote := Sum.inl vDl
        let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inr r4
        let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        exactXSum K.A E K.EC (K.liftC (compilePureComp MB c4))
          (.cons vDl (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))) ≤ B) →
      (∀ a c, t = .inr (a, c) →
        let vIj : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) dlQTy).denote := (fig8PubAdV a, lctV c)
        let r4 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r4Ty).denote := Sum.inr vIj
        let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inr r4
        let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        exactXSum K.A E K.EC (K.liftC (compilePureComp MB c5))
          (.cons vIj (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))) ≤ B) →
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB
        (.caseSum (.var (.succ .zero)) c0
          (.caseSum (.var .zero) c1
            (.caseSum (.var .zero) c2
              (.caseSum (.var .zero) c3
                (.caseSum (.var .zero) c4 c5)))))))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ B := by
  intro hw0 idOf K sampL queryM MB E I_ot trQTy chQTy dlQTy r1Ty r2Ty r3Ty r4Ty outTy
    c0 c1 c2 c3 c4 c5 s t B h0 h1 h2 h3 h4 h5
  refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
    hWin C encT idA idB (.succ .zero) _ _ _).trans_le ?_
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · change Sum.elim _ _ (Sum.inl (fig8PubAdV a, m_pt)) ≤ _
    exact h0 a m_pt rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inl (fig8PubAdV a, (m0, m1)))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inl (fig8PubAdV a, (m0, m1))) ≤ _
    exact h1 a m0 m1 rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inl ()))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inl ())) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inl ()) ≤ _
    exact h2 rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inl ()))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inl ())) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inl ()) ≤ _
    exact h3 rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (fig8PubAdV a, lctV c)))))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (fig8PubAdV a, lctV c))))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inl (fig8PubAdV a, lctV c)))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inl (fig8PubAdV a, lctV c))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inl (fig8PubAdV a, lctV c)) ≤ _
    exact h4 a c rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (fig8PubAdV a, lctV c)))))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (fig8PubAdV a, lctV c))))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (fig8PubAdV a, lctV c)))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (fig8PubAdV a, lctV c))) ≤ _
    dsimp only [Sum.elim]
    refine (adv2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (fig8PubAdV a, lctV c)) ≤ _
    exact h5 a c rfl

private theorem adv2_arm_tr_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot0 := otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let I_ot := I_ot0.withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let trQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.base FSort.msg)
    ∀ k a m_pt s,
      sessPubQPred ℓ n_red (.inl (.inl (.inl (.inl (.inl (a, m_pt)))))) → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let vTr : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) trQTy).denote := (fig8PubAdV a, m_pt)
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inl vTr
      exactXSum K.A E K.EC (K.liftC (compilePureComp (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) MB
        (.bind (callC (.pair .v0 .v1)
          (transmitBody (I₀ := I_ot0) (Γ := [trQTy, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            maxForwardJumps mSlot mSlot
            (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_ot)
              (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
            (some (fun {Δ} => otSpecialEncC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
              (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))))
          (.ret (.inl (.pair (.inl (.fst .v0)) (.snd .v0)))))))
        (.cons vTr (.cons s (.cons q0 .nil))) ≤ advXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB mSlot E I_ot0 I_ot trQTy k a m_pt s htQ hk hs vTr q0
  have ht := sessPubQPred_to_pubQIn hWin htQ
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hSkip : maxForwardJumps ≤ 25000 := le_rfl
  have hmSlot60 : mSlot < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl; dsimp only [mSlot]; split_ifs <;> omega
  have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ q0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hv_fit : ValFitsW w (aEnc ℓ Pt) _ vTr := hq0_fit
  obtain ⟨Xtr, hTrSum, hTrLe⟩ := transmitBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
    (slotSampOps hw0) (slotQueryOps hw0) maxForwardJumps (fsQ q) mSlot mSlot hSkip hqR32 hmSlot60
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_ot)
      (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (fun {Δ} => otSpecialEncC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun {Δ} ia hno P hia => slotSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia)
    (fun f hf {Δ} iam hno P hiam => by
      injection hf with hf'; subst hf'
      exact otSpecialEncC_sum idOf hw0 hWin hPtF hℓ hW iam hno P hiam)
    (Γ := [trQTy, stTy, ratchetQ])
  have h1 := (exactXSum_le_of_compXBSum hTrSum
    (.cons (vTr, s) (.cons vTr (.cons s (.cons q0 .nil))))).trans
    (hTrLe _ ⟨(pubQIn_transmit ht).1, hHs1, hs.2.2⟩
      ⟨⟨hv_fit, hs.1⟩, hv_fit, hs.1, hq0_fit, trivial⟩)
  have h2 := adv2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    (Δ := [trQTy, stTy, ratchetQ])
    (.pair .v0 .v1) _ (.inl (.pair (.inl (.fst .v0)) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl)
    (.cons vTr (.cons s (.cons q0 .nil))) h1
  refine h2.trans ?_; clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega

private theorem adv2_arm_ch_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot0 := otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let I_ot := I_ot0.withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    ∀ k a m0 m1 s,
      sessPubQPred ℓ n_red (.inl (.inl (.inl (.inl (.inr (a, m0, m1)))))) → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let vCh : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) chQTy).denote := (fig8PubAdV a, (m0, m1))
      let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inl vCh
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
      exactXSum K.A E K.EC (K.liftC (compilePureComp (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) MB
        (.bind (callC (.pair .v0 .v2)
          (challengeBody (I₀ := I_ot0) (Γ := [chQTy, r1Ty, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            maxForwardJumps mSlot mSlot
            (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_ot)
              (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
            (some (fun {Δ} => otSpecialEncC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
              (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))))
          (.ret (.inl (.pair (.inl (.fst .v0)) (.snd .v0)))))))
        (.cons vCh (.cons r1 (.cons s (.cons q0 .nil)))) ≤ advXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB mSlot E I_ot0 I_ot chQTy dlQTy r1Ty k a m0 m1 s htQ hk hs vCh r1 q0
  have ht := sessPubQPred_to_pubQIn hWin htQ
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hSkip : maxForwardJumps ≤ 25000 := le_rfl
  have hmSlot60 : mSlot < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl; dsimp only [mSlot]; split_ifs <;> omega
  have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ q0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hr1_fit : ValFitsW w (aEnc ℓ Pt) _ r1 := hq0_fit
  have hv_fit : ValFitsW w (aEnc ℓ Pt) _ vCh := hr1_fit
  obtain ⟨Xch, hChSum, hChLe⟩ := challengeBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
    (slotSampOps hw0) (slotQueryOps hw0) maxForwardJumps (fsQ q) mSlot mSlot hSkip hqR32 hmSlot60
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_ot)
      (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (fun {Δ} => otSpecialEncC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun {Δ} ia hno P hia => slotSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia)
    (fun f hf {Δ} iam hno P hiam => by
      injection hf with hf'; subst hf'
      exact otSpecialEncC_sum idOf hw0 hWin hPtF hℓ hW iam hno P hiam)
    (Γ := [chQTy, r1Ty, stTy, ratchetQ])
  have h1 := (exactXSum_le_of_compXBSum hChSum
    (.cons (vCh, s) (.cons vCh (.cons r1 (.cons s (.cons q0 .nil)))))).trans
    (hChLe _ ⟨(pubQIn_challenge ht).1, hHs1, hs.2.2⟩
      ⟨⟨hv_fit, hs.1⟩, hv_fit, hr1_fit, hs.1, hq0_fit, trivial⟩)
  have h2 := adv2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    (Δ := [chQTy, r1Ty, stTy, ratchetQ])
    (.pair .v0 .v2) _ (.inl (.pair (.inl (.fst .v0)) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl)
    (.cons vCh (.cons r1 (.cons s (.cons q0 .nil)))) h1
  refine h2.trans ?_; clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega

private theorem adv2_arm_cs_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot0 := otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    ∀ k s, k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inl ()
      let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
      exactXSum K.A E K.EC (K.liftC (compilePureComp (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) MB
        (.bind (callC .v3
          (corruptSenderBody (I₀ := I_ot0) (Γ := [.unit, r2Ty, r1Ty, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
            (lChainPRG C.F) 1 1 (fsQ q) la))
          (.ret (.inl (.pair (.inr (.inl (.fst .v0))) (.snd .v0)))))))
        (.cons () (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))) ≤ advXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB E I_ot0 chQTy dlQTy r1Ty r2Ty k s hk hs r2 r1 q0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  have hCsOK := corruptSenderBody_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM
    hWin hℓ hW maxForwardJumps (fsQ q) (fsQ q - (k + 1)) la hu hqR32
    (Γ := [.unit, r2Ty, r1Ty, stTy, ratchetQ])
  have h1 := adv2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    _ hCsOK
    (.cons s (.cons () (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))
    ⟨hs.2.1, hs.2.2⟩ ⟨hs.1, trivial, trivial, trivial, hs.1, trivial, trivial⟩
  have h2 := adv2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    (Δ := [.unit, r2Ty, r1Ty, stTy, ratchetQ])
    .v3 _ (.inl (.pair (.inr (.inl (.fst .v0))) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl)
    (.cons () (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))) h1
  refine h2.trans ?_; clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega

private theorem adv2_arm_cr_exactXSum_le {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    let r3Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum dlQTy dlQTy)
    ∀ k s, HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inl ()
      let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
      let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB
        ((.ite
          (orE (hsEnded (.fst .v4))
            (orE (.lt (.nat 0) (.len (hsChalls (.fst .v4)))) (anyUncompInTransitE (fsQ q) (.fst .v4))))
          (.ret (.inl (.pair (.inl .none) .v4)))
          (.ret (.inr (.pair .unit (.pair .unit .v4))))) :
            Comp (HOps0 C ℓ encT idOf) I_ot [.unit, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]
              (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))))
        (.cons () (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil)))))) ≤ advXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB E I_ot chQTy dlQTy r1Ty r2Ty r3Ty k s hs r3 r2 r1 q0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hqR64 : fsQ q < 2 ^ 64 := by omega
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hCrOK : hybCompOK idOf K sampL queryM
      (fun _ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          [.unit, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]) => True)
      ((.ite
        (orE (hsEnded (.fst .v4))
          (orE (.lt (.nat 0) (.len (hsChalls (.fst .v4)))) (anyUncompInTransitE (fsQ q) (.fst .v4))))
        (.ret (.inl (.pair (.inl .none) .v4)))
        (.ret (.inr (.pair .unit (.pair .unit .v4))))) :
          Comp (HOps0 C ℓ encT idOf) I_ot [.unit, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]
            (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
      (fun _ _ => True) 64 := by
    apply hybCompOK.weaken_B
    · apply liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
      · exact liftE_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun ρ4 _ _ => by
            cases ρ4 with | cons v ρ3 => cases ρ3 with | cons r3' ρ2 =>
              cases ρ2 with | cons r2' ρ1 => cases ρ1 with | cons r1' ρ0 =>
                cases ρ0 with | cons s0 ρt =>
                  have hAny := exprFitsW_anyUncompInTransitE idOf K sampL queryM hWin (fsQ q) hqR64
                    (st := .fst .v4)
                    (ρ := .cons v (.cons r3' (.cons r2' (.cons r1' (.cons s0 ρt))))) trivial
                  dsimp only [orE, hsEnded, hsChalls, Expr.v4, compilePureExpr, mkHybMacroBundle,
                    exprFitsW]
                  repeat' first
                    | exact trivial
                    | exact hFit0
                    | exact hAny
                    | refine ⟨?_, ?_⟩
                    | split)
          (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)
      · exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
      · exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ _ => trivial)
    · omega
  have h1 := adv2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    _ hCrOK
    (.cons () (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))
    trivial ⟨trivial, trivial, trivial, trivial, hs.1, trivial, trivial⟩
  refine h1.trans ?_; clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega

private theorem adv2_arm_dl_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot0 := otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    let r3Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum dlQTy dlQTy)
    let r4Ty : Ty (HSig0 Pt ℓ) := .sum dlQTy dlQTy
    ∀ k a c s, sessPubQPred ℓ n_red (.inl (.inr (a, c))) → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let vDl : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) dlQTy).denote := (fig8PubAdV a, lctV c)
      let r4 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r4Ty).denote := Sum.inl vDl
      let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inr r4
      let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
      let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
      exactXSum K.A E K.EC (K.liftC (compilePureComp (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) MB
        (.bind (callC (.pair .v0 .v5)
          (deliverBody (I₀ := I_ot0) (Γ := [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            maxForwardJumps (fsQ q) mSlot mSlot la
            (some (fun {Δ} => otSpecialDecC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
              (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))))
          (.ret (.inl (.pair (.inr (.inr (.inr (.fst .v0)))) (.snd .v0)))))))
        (.cons vDl (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))) ≤
        advXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB mSlot E I_ot0 chQTy dlQTy r1Ty r2Ty r3Ty r4Ty k a c s htQ hk hs
    vDl r4 r3 r2 r1 q0
  have ht := sessPubQPred_to_pubQIn hWin htQ
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ q0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hv_fit : ValFitsW w (aEnc ℓ Pt) _ vDl := hq0_fit
  let Γ_dl : List (Ty (HSig0 Pt ℓ)) := [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]
  have hDeliverX := adv2_deliverBody_exactXSum_le (qep := qep) (q := q)
    hWin hPtF hℓ hq32 hW C encT idA idB la k hk (Γ_dl := Γ_dl)
  have hpair := pubPairFit_to_advCapPair htQ.2.2.1 htQ.2.2.2
  have h1 := hDeliverX
    (.cons (vDl, s) (.cons vDl (.cons r4 (.cons r3 (.cons r2 (.cons r1
      (.cons s (.cons q0 .nil))))))))
    ⟨htQ.2.1.2, hpair.1, hpair.2, hs.2.1, hs.2.2⟩
    ⟨⟨hv_fit, hs.1⟩, hv_fit, hv_fit, hv_fit, hv_fit, hv_fit, hs.1, hq0_fit, trivial⟩
  have h2 := adv2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    (Δ := Γ_dl)
    (.pair .v0 .v5) _ (.inl (.pair (.inr (.inr (.inr (.fst .v0)))) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl)
    (.cons vDl (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))) h1
  refine h2.trans ?_; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; clear * - hℓ; omega

private theorem adv2_arm_ij_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_ot0 := otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    let r3Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum dlQTy dlQTy)
    let r4Ty : Ty (HSig0 Pt ℓ) := .sum dlQTy dlQTy
    ∀ k a c s, sessPubQPred ℓ n_red (.inr (a, c)) → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let vIj : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) dlQTy).denote := (fig8PubAdV a, lctV c)
      let r4 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r4Ty).denote := Sum.inr vIj
      let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inr r4
      let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
      let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
      exactXSum K.A E K.EC (K.liftC (compilePureComp (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) MB
        (.bind (callC (.pair .v0 .v5)
          (injectBody (I₀ := I_ot0) (Γ := [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            maxForwardJumps (fsQ q) mSlot mSlot la
            (some (fun {Δ} => otSpecialDecC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
              (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))))
          (.ret (.inl (.pair (.inr (.inr (.inr (.fst .v0)))) (.snd .v0)))))))
        (.cons vIj (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))) ≤
        advXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB mSlot E I_ot0 chQTy dlQTy r1Ty r2Ty r3Ty r4Ty k a c s htQ hk hs
    vIj r4 r3 r2 r1 q0
  have ht := sessPubQPred_to_pubQIn hWin htQ
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ q0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hv_fit : ValFitsW w (aEnc ℓ Pt) _ vIj := hq0_fit
  let Γ_dl : List (Ty (HSig0 Pt ℓ)) := [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]
  have hInjectX := adv2_injectBody_exactXSum_le (qep := qep) (q := q)
    hWin hPtF hℓ hq32 hW C encT idA idB la k hk (Γ_dl := Γ_dl)
  have hpair := pubPairFit_to_advCapPair htQ.2.2.1 htQ.2.2.2
  have h1 := hInjectX
    (.cons (vIj, s) (.cons vIj (.cons r4 (.cons r3 (.cons r2 (.cons r1
      (.cons s (.cons q0 .nil))))))))
    ⟨htQ.2.1.2, hpair.1, hpair.2, hs.2.1, hs.2.2⟩
    ⟨⟨hv_fit, hs.1⟩, hv_fit, hv_fit, hv_fit, hv_fit, hv_fit, hs.1, hq0_fit, trivial⟩
  have h2 := adv2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    (Δ := Γ_dl)
    (.pair .v0 .v5) _ (.inl (.pair (.inr (.inr (.inr (.fst .v0)))) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl)
    (.cons vIj (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))) h1
  refine h2.trans ?_; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; clear * - hℓ; omega

/-- Static `exactXSum ≤ advXP_tight ℓ n_red q` on `RL_st.handlePre` across all 6 `FsPubG` arms
under `htQ : sessPubQPred ℓ n_red t`. -/
private theorem adv2_static_handlePre_exactXSum_le {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot la
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    ∀ k t s, sessPubQPred ℓ n_red t → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB P0.handlePre))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤
        advXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB mSlot P0 E k t s htQ hk hs
  dsimp only [P0, multiRedProg, hybHandlePreC]
  exact adv2_caseSum6_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    _ _ _ _ _ _ s t (advXP_tight ℓ n_red q)
    (fun a m_pt hteq => adv2_arm_tr_exactXSum_le (qep := qep) (q := q)
      hWin hPtF hℓ hq32 hW C encT idA idB la k a m_pt s (hteq ▸ htQ) hk hs)
    (fun a m0 m1 hteq => adv2_arm_ch_exactXSum_le (qep := qep) (q := q)
      hWin hPtF hℓ hq32 hW C encT idA idB la k a m0 m1 s (hteq ▸ htQ) hk hs)
    (fun _ => adv2_arm_cs_exactXSum_le (qep := qep) (q := q)
      hWin hℓ hq32 hW C encT idA idB la k s hk hs)
    (fun _ => adv2_arm_cr_exactXSum_le (n_red := n_red) (q := q)
      hWin hℓ hq32 C encT idA idB k s hs)
    (fun a c hteq => adv2_arm_dl_exactXSum_le (qep := qep) (q := q)
      hWin hPtF hℓ hq32 hW C encT idA idB la k a c s (hteq ▸ htQ) hk hs)
    (fun a c hteq => adv2_arm_ij_exactXSum_le (qep := qep) (q := q)
      hWin hPtF hℓ hq32 hW C encT idA idB la k a c s (hteq ▸ htQ) hk hs)

/-! ### `WireQDom` (`s2TwoStage_slotQDom`) Combinators & `handlePre` Query-Domain Proof -/

private theorem wireQDom_of_wCost_game_zero {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))) α)
    (h0 : WCost (fun qy y => fsSlotPadA ℓ Pt C encT w hw0 n_red qy.1 qy.2 y)
      (fun qy => wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0) qy.1) oa 0) :
    WireQDom (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t mx ih =>
      simp only [WCost, WireQDom, OracleComp.construct_query_bind] at h0 ⊢
      rcases t with u | ⟨g, x⟩
      · exact fun v => ih v (h0 v)
      · rcases g with (o | ⟨_, hs⟩ | g₀) | r
        · exact ⟨trivial, fun y hy => ih y (h0.2 y hy)⟩
        · exact nomatch hs
        · exact absurd h0.1 (by dsimp [wTagGame] at h0; omega)
        · exact absurd h0.1 (by dsimp [wTagGame] at h0; omega)

private theorem wireQDom_of_wTagGame_zero {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)) Γ t)
    (ρ : Env Γ)
    (hq : cm.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0))
      (fun _ => 0) = 0) :
    WireQDom (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval cm ρ) :=
  wireQDom_of_wCost_game_zero C encT hw0 _
    (hq ▸ wCost_wireEval_queries_tag (fsSlotPadA ℓ Pt C encT w hw0 n_red) _ cm ρ)

private theorem wireQDom_inlR_iff {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (A : AnsPred (Iface.addRest I Rt))
    (Q : ∀ g : (Iface.addRest I Rt).Tag, ((Iface.addRest I Rt).dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      WireQDom (Iface.addRest I Rt) A Q (wireEval (Comp.inlR I Rt cm) ρ) ↔
        WireQDom I (fun g x y => A (.inl g) x y) (fun g x => Q (.inl g) x) (wireEval cm ρ) := by
  let so : QueryImpl (unifSpec + wireSpec I)
      (OracleComp (unifSpec + wireSpec (Iface.addRest I Rt)))
    | .inl u => (query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inl u) :
        OracleComp (unifSpec + wireSpec (Iface.addRest I Rt)) (unifSpec.Range u))
    | .inr ⟨g, x⟩ => (query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inr ⟨.inl g, x⟩) :
        OracleComp (unifSpec + wireSpec (Iface.addRest I Rt)) (I.cod g).denote)
  have hcoins : ∀ {α : Type} (c : ProbComp α),
      simulateQ so
          (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins I) c) =
        simulateQ
          (Computational.Proofs.WordRAM.Compile.Interface.wireCoins (Iface.addRest I Rt)) c := by
    intro α c
    rw [← QueryImpl.simulateQ_compose]
    congr 1
  have hsim : ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      wireEval (Comp.inlR I Rt cm) ρ = simulateQ so (wireEval cm ρ) := by
    intro Γ t cm
    induction cm with
    | ret _ => intro _; simp [Comp.inlR, wireEval]
    | sample s e =>
        intro ρ
        dsimp only [Comp.inlR, wireEval, Iface.addRest]
        exact (hcoins _).symm
    | query g e =>
        intro ρ
        simp only [Comp.inlR, wireEval]
        change query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inr ⟨.inl g, e.eval ρ⟩) =
          simulateQ so (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩))
        exact (simulateQ_HasQuery_query (impl := so) (Sum.inr ⟨g, e.eval ρ⟩)).symm
    | bind _ _ ih1 ih2 =>
        intro ρ; simp [Comp.inlR, wireEval, ih1, ih2]
    | ite _ _ _ ih1 ih2 =>
        intro ρ; dsimp only [Comp.inlR, wireEval]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
    | caseOpt e _ _ ih1 ih2 =>
        intro ρ; dsimp only [Comp.inlR, wireEval]
        cases e.eval ρ <;> [exact ih1 ρ; exact ih2 _]
    | caseSum e _ _ ih1 ih2 =>
        intro ρ; dsimp only [Comp.inlR, wireEval]
        cases e.eval ρ <;> [exact ih1 _; exact ih2 _]
    | iter _ _ _ ih =>
        intro ρ
        simp only [Comp.inlR, wireEval,
          Computational.Proofs.ReductionDsl.OpQuery.simulateQ_iterM, ih]
    | findM _ _ _ ih =>
        intro ρ
        simp only [Comp.inlR, wireEval,
          Computational.Proofs.ReductionDsl.OpQuery.simulateQ_findML, ih]
    | anyM _ _ _ ih =>
        intro ρ
        simp only [Comp.inlR, wireEval,
          Computational.Proofs.ReductionDsl.OpQuery.simulateQ_anyML, ih]
    | mapM _ _ _ ih =>
        intro ρ
        simp only [Comp.inlR, wireEval,
          Computational.Proofs.ReductionDsl.OpQuery.simulateQ_mapML, ih]
    | consumeFirstM _ _ _ _ ih =>
        intro ρ
        simp only [Comp.inlR, wireEval,
          Computational.Proofs.ReductionDsl.OpQuery.simulateQ_consumeFirstML, ih]
    | foldM _ _ _ _ ih =>
        intro ρ
        simp only [Comp.inlR, wireEval,
          Computational.Proofs.ReductionDsl.OpQuery.simulateQ_foldML, ih]
  have hso1 : ∀ u, so (.inl u) =
      query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inl u) := fun _ => rfl
  have hso2 : ∀ g x, so (.inr ⟨g, x⟩) =
      query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inr ⟨.inl g, x⟩) :=
    fun _ _ => rfl
  have hqd_sim : ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α),
      WireQDom (Iface.addRest I Rt) A Q (simulateQ so oa) ↔
        WireQDom I (fun g x y => A (.inl g) x y) (fun g x => Q (.inl g) x) oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => simp [WireQDom]
    | query_bind t mx ih =>
        rcases t with u | ⟨g, x⟩
        · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
            hso1, id_eq]
          change WireQDom (Iface.addRest I Rt) A Q
              (query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inl u) >>=
                fun v => simulateQ so (mx v)) ↔ _
          simp only [WireQDom, OracleComp.construct_query_bind] at ih ⊢
          exact forall_congr' fun v => ih v
        · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
            hso2, id_eq]
          change WireQDom (Iface.addRest I Rt) A Q
              (query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inr ⟨.inl g, x⟩) >>=
                fun a => simulateQ so (mx a)) ↔ _
          simp only [WireQDom, OracleComp.construct_query_bind] at ih ⊢
          exact and_congr_right' (forall_congr' fun a => imp_congr_right fun _ => ih a)
  intro Γ t cm ρ
  rw [hsim, hqd_sim]

private theorem slotQDom_enc_of_send {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (idx : ℕ) (a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (msg : Plain ℓ)
    (hidx : idx < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ) :
    s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
      (.inl (.inr (.inr .enc))) ((idx, fig8PubAdV a), msg) := by
  dsimp only [s2TwoStage_slotQDom, slotOtccaWireBij, slotAdOfV]
  rw [fig8PubAdOfV_fig8PubAdV]
  have hSend : (BitCodec.encode (.inl ((idx, a), msg) : (SlotG Pt ℓ).Domain)).length ≤
      sessSendMaxSlot ℓ := by
    change (false :: ((BitCodec.encode idx ++ BitCodec.encode a) ++ BitCodec.encode msg)).length ≤ _
    rw [List.length_cons, List.length_append, List.length_append,
      Computational.Proofs.WordRAM.Compile.CompMFTable.encode_plain_length ℓ msg]
    have hiL := nat_encode_len_le_130 (lt_trans hidx (by decide : 2 ^ 60 < 2 ^ 64))
    dsimp only [sessSendMaxPub, sessSendMaxSlot] at haLen ⊢
    omega
  have hPred : sessSlotQPred ℓ n_red (.inl ((idx, a), msg)) :=
    ⟨hSend, ⟨hidx, ha60⟩, trivial⟩
  exact ⟨sessSlotQPred_encode_le hPred, hPred⟩

private theorem slotQDom_dec_of_recv {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
      (.inl (.inr (.inr .dec))) ((c.1, fig8PubAdV a), (lctV c).2) := by
  dsimp only [s2TwoStage_slotQDom, slotOtccaWireBij, slotAdOfV]
  have hlct : (lctV (ℓ := ℓ) (Pt := Pt) c).2 = wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2 := rfl
  rw [fig8PubAdOfV_fig8PubAdV, hlct, wireSaltCtOfV_wireSaltCtV]
  have hc1L := nat_encode_len_le_130 (lt_trans hc60 (by decide : 2 ^ 60 < 2 ^ 64))
  have hc2L : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n_red := by
    have hsp : (BitCodec.encode c).length =
        (BitCodec.encode c.1).length + (BitCodec.encode c.2).length := by
      change (BitCodec.encode c.1 ++ BitCodec.encode c.2).length = _
      exact List.length_append
    omega
  have hPair1 : (BitCodec.encode (c.1, a)).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 16 := by
    change (BitCodec.encode c.1 ++ BitCodec.encode a).length ≤ _
    rw [List.length_append]; omega
  have hSlotL : (BitCodec.encode (.inr ((c.1, a), c.2) : (SlotG Pt ℓ).Domain)).length ≤
      sessQueryMaxSlot ℓ n_red := by
    change (true :: (BitCodec.encode (c.1, a) ++ BitCodec.encode c.2)).length ≤ _
    rw [List.length_cons, List.length_append]
    dsimp only [sessQueryMaxFs, sessQueryMaxSlot] at hPair1 hc2L ⊢
    omega
  exact ⟨hSlotL, hSlotL, ⟨hc60, ha60⟩, hPair1, hc2L⟩

/-- Opaque `structure` wrapper over `WireQDom` at the `HOps0` AST level so `whnf`/`isProp` never
unfolds `compilePureComp` into `sampleIdealComp` during combinator elaboration. -/
private structure WireQDomComp {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ : List (Ty (HSig0 Pt ℓ))} {u : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) : Prop where
  out :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
      (sessSlotQPred ℓ n_red)
    WireQDom I_slot K.A Q_dom (wireEval (K.liftC (compilePureComp MB c)) ρ)

private theorem wireQDomComp_zero {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ u}
    (c : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 c ρ :=
  ⟨wireQDom_of_wTagGame_zero C encT hw0 _ ρ
    ((queries_wTagGame_liftC_compilePureComp C encT idOf hw0 c).trans hq)⟩

private theorem wireQDomComp_liftE {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u) (ρ : Env Δ) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
      (sessSlotQPred ℓ n_red)
    WireQDom I_slot K.A Q_dom
      (wireEval (Comp.inlR _ K.Rt (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e)) ρ) := by
  intro K I_slot Q_dom
  refine wireQDom_of_wTagGame_zero C encT hw0 _ ρ ?_
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  refine (queries_inlR_zero_samp I_wq K.Rt wTagGame _).trans ?_
  exact liftE_queries_zero_of_inl_zero K.I₀R K.Emb K.tbl (noStbl K.I₀R)
    (fun g => wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0) (.inl g))
    (fun _ => rfl) e

private theorem wireQDomComp_bind {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ u v}
    (m : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Δ u)
    (f : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (u :: Δ) v)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (hm : WireQDomComp (n_red := n_red) C encT idOf hw0 m ρ)
    (hf : ∀ z, WireQDomComp (n_red := n_red) C encT idOf hw0 f (.cons z ρ)) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.bind m f) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
    (sessSlotQPred ℓ n_red)
  refine ⟨?_⟩
  change WireQDom I_slot K.A Q_dom
    (wireEval (K.liftC (compilePureComp MB m)) ρ >>=
      fun z => wireEval (K.liftC (compilePureComp MB f)) (.cons z ρ))
  exact (wireQDom_bind_iff _ _ _).mpr ⟨hm.out, fun z _ => (hf z).out⟩

private theorem wireQDomComp_callC {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ u v} (arg : Expr (HOps0 C ℓ encT idOf) Δ u)
    (body : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (u :: Δ) v)
    (hqf : qFree (slotLiftKit ℓ Pt C encT w hw0 n_red).tbl
      (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) arg) = true)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (hb : WireQDomComp (n_red := n_red) C encT idOf hw0 body
      (.cons ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) arg).eval ρ) ρ)) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (callC arg body) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
    (sessSlotQPred ℓ n_red)
  refine ⟨?_⟩
  change WireQDom I_slot K.A Q_dom (wireEval (K.liftC (compilePureComp MB (callC arg body))) ρ)
  dsimp only [callC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  rw [liftE_of_qFree _ _ _ _ _ hqf]
  simpa [Comp.inlR, wireEval] using hb.out

private theorem wireQDomComp_ite {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ u} (b : Expr (HOps0 C ℓ encT idOf) Δ .bool)
    (c1 c2 : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (h1 : WireQDomComp (n_red := n_red) C encT idOf hw0 c1 ρ)
    (h2 : WireQDomComp (n_red := n_red) C encT idOf hw0 c2 ρ) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.ite b c1 c2) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
    (sessSlotQPred ℓ n_red)
  refine ⟨?_⟩
  change WireQDom I_slot K.A Q_dom (wireEval (K.liftC (compilePureComp MB (.ite b c1 c2))) ρ)
  dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  split_ifs with hqf
  · dsimp only [Comp.inlR, wireEval]
    split_ifs <;> [exact h1.out; exact h2.out]
  · dsimp only [Comp.inlR, wireEval]
    let I_add := Iface.addRest (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) K.Rt
    refine (wireQDom_bind_iff _ _ _).mpr ⟨wireQDomComp_liftE (n_red := n_red) C encT hw0 _ ρ, fun bv _ => ?_⟩
    simp only [Expr.eval, env_get_zero]
    cases bv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Comp.wk1]
      rw [inlR_renameM_comm]
      exact (congrArg (WireQDom I_slot K.A Q_dom)
        (wireEval_renameM_eq (I := I_add) (fun ⦃_⦄ v => v.succ) _
          (ρ₁ := ρ)
          (ρ₂ := (Env.cons false ρ :
            Env (Ty.bool :: mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)))
          (fun _ _ => rfl))).mpr h2.out
    · simp only [↓reduceIte]
      dsimp only [Comp.wk1]
      rw [inlR_renameM_comm]
      exact (congrArg (WireQDom I_slot K.A Q_dom)
        (wireEval_renameM_eq (I := I_add) (fun ⦃_⦄ v => v.succ) _
          (ρ₁ := ρ)
          (ρ₂ := (Env.cons true ρ :
            Env (Ty.bool :: mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)))
          (fun _ _ => rfl))).mpr h1.out

private theorem wireQDomComp_caseOpt {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ a u} (e : Expr (HOps0 C ℓ encT idOf) Δ (.opt a))
    (cn : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Δ u)
    (cs : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (a :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (hn : WireQDomComp (n_red := n_red) C encT idOf hw0 cn ρ)
    (hs_all : ∀ x, WireQDomComp (n_red := n_red) C encT idOf hw0 cs (.cons x ρ)) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.caseOpt e cn cs) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
    (sessSlotQPred ℓ n_red)
  refine ⟨?_⟩
  change WireQDom I_slot K.A Q_dom (wireEval (K.liftC (compilePureComp MB (.caseOpt e cn cs))) ρ)
  dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  split_ifs with hqf
  · dsimp only [Comp.inlR, wireEval]
    cases (compilePureExpr MB e).eval ρ <;> [exact hn.out; exact (hs_all _).out]
  · dsimp only [Comp.inlR, wireEval]
    let I_add := Iface.addRest (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) K.Rt
    refine (wireQDom_bind_iff _ _ _).mpr ⟨wireQDomComp_liftE (n_red := n_red) C encT hw0 _ ρ, fun ov _ => ?_⟩
    simp only [Expr.eval, env_get_zero]
    cases ov with
    | none =>
        dsimp only [Option.elim, Comp.wk1]
        rw [inlR_renameM_comm]
        exact (congrArg (WireQDom I_slot K.A Q_dom)
          (wireEval_renameM_eq (I := I_add) (fun ⦃_⦄ v => v.succ) _
            (ρ₁ := ρ)
            (ρ₂ := (Env.cons none ρ :
              Env (.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) ::
                mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)))
            (fun _ _ => rfl))).mpr hn.out
    | some x =>
        dsimp only [Option.elim]
        rw [inlR_renameM_comm]
        let ρ_opt : Env (.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) ::
            mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) := Env.cons (some x) ρ
        exact (congrArg (WireQDom I_slot K.A Q_dom)
          (wireEval_renameM_eq (I := I_add) (liftRen fun ⦃_⦄ v => v.succ) _
            (ρ₁ := (Env.cons x ρ :
              Env (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a ::
                mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)))
            (ρ₂ := (Env.cons x ρ_opt :
              Env (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a ::
                .opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) ::
                mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)))
            (fun _ v => by cases v <;> rfl))).mpr (hs_all x).out

private theorem wireQDomComp_caseSum_var {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT idOf)
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.caseSum (.var v) l r) ρ =
      Sum.elim
        (fun x => WireQDomComp (n_red := n_red) C encT idOf hw0 l (.cons x ρ))
        (fun y => WireQDomComp (n_red := n_red) C encT idOf hw0 r (.cons y ρ))
        (ρ.get (mapPureVar _ v)) := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
    (sessSlotQPred ℓ n_red)
  have hW : WireQDom I_slot K.A Q_dom
        (wireEval (K.liftC (compilePureComp MB (.caseSum (.var v) l r))) ρ) =
      Sum.elim
        (fun x => WireQDom I_slot K.A Q_dom (wireEval (K.liftC (compilePureComp MB l)) (.cons x ρ)))
        (fun y => WireQDom I_slot K.A Q_dom (wireEval (K.liftC (compilePureComp MB r)) (.cons y ρ)))
        (ρ.get (mapPureVar _ v)) := by
    simp (config := { zeta := false }) only [Fs2LiftKit.liftC, compilePureComp, compilePureExpr,
      reSampC, liftC, qFree, ↓reduceIte, Comp.inlR, wireEval, Expr.eval]
    rcases ρ.get (mapPureVar MB.baseTy v) with x | y <;> rfl
  rcases hget : ρ.get (mapPureVar (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v) with x | y
  · rw [hget] at hW ⊢
    dsimp only [Sum.elim] at hW ⊢
    exact propext ⟨fun h => ⟨hW ▸ h.out⟩, fun h => ⟨hW.symm ▸ h.out⟩⟩
  · rw [hget] at hW ⊢
    dsimp only [Sum.elim] at hW ⊢
    exact propext ⟨fun h => ⟨hW ▸ h.out⟩, fun h => ⟨hW.symm ▸ h.out⟩⟩

private theorem wireQDomComp_sEnc {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ} (iam : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)))
    (hqf : qFree (slotLiftKit ℓ Pt C encT w hw0 n_red).tbl
      (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) iam) = true)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (idx : ℕ) (a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (msg : Plain ℓ)
    (hev : (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) iam).eval ρ =
      ((idx, fig8PubAdV a), msg))
    (hidx : idx < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ) :
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iam) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
    (sessSlotQPred ℓ n_red)
  let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
  let Δ1 : List (Ty (HSig0 Pt ℓ)) :=
    (Ty.prod (Ty.prod .nat (.base FSort.ad)) (.base FSort.msg)) :: Δ
  let cCont : Comp (HOps0 C ℓ encT idOf) I_ot (.opt (.base FSort.ct) :: Δ1) (.base FSort.ct) :=
    Comp.caseOpt .v0
      (Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_ot)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) (.fst .v1))
      (Comp.ret (O := HOps0 C ℓ encT idOf) (I := I_ot) .v0)
  have hqf' : qFree K.tbl (compilePureExpr MB iam) = true := hqf
  have hev' : (compilePureExpr MB iam).eval ρ = ((idx, fig8PubAdV a), msg) := hev
  have hwe : wireEval (K.liftC (compilePureComp MB
        (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iam))) ρ =
      (query (spec := unifSpec + wireSpec K.padI)
          (.inr ⟨.inl (.inr (.inr OTCCATag.enc)), ((idx, fig8PubAdV a), msg)⟩) >>=
        fun oc => wireEval (K.liftC (compilePureComp MB cCont))
          (Env.cons oc (Env.cons ((idx, fig8PubAdV a), msg) ρ) :
            Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (.opt (.base FSort.ct) :: Δ1)))) := by
    dsimp only [otSpecialEncC, callC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ hqf']
    dsimp only [Comp.inlR, wireEval]
    rw [pure_bind, hev']
    congr 1
  refine ⟨(congrArg (WireQDom K.padI K.A Q_dom) hwe).mpr ((wireQDom_bind_iff _ _ _).mpr ⟨?_, fun oc _ => ?_⟩)⟩
  · have hq : (query (spec := unifSpec + wireSpec K.padI)
        (.inr ⟨.inl (.inr (.inr OTCCATag.enc)), ((idx, fig8PubAdV a), msg)⟩) :
        OracleComp (unifSpec + wireSpec K.padI) _) =
        (liftM ((unifSpec + wireSpec K.padI).query
          (.inr ⟨.inl (.inr (.inr OTCCATag.enc)), ((idx, fig8PubAdV a), msg)⟩)) >>= pure) := by
      simp
    rw [hq]
    simp only [WireQDom, OracleComp.construct_query_bind]
    exact ⟨slotQDom_enc_of_send C encT hw0 idx a msg hidx ha60 haLen, fun _ _ => trivial⟩
  · exact (wireQDomComp_zero (n_red := n_red) C encT idOf hw0 cCont
      (Env.cons oc (Env.cons ((idx, fig8PubAdV a), msg) ρ) :
        Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (.opt (.base FSort.ct) :: Δ1))) rfl).out

private theorem wireQDomComp_sDec {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Δ} (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)))
    (hqf : qFree (slotLiftKit ℓ Pt C encT w hw0 n_red).tbl
      (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) iae) = true)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt)
    (hev : (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) iae).eval ρ =
      ((c.1, fig8PubAdV a), (lctV c).2))
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
    (sessSlotQPred ℓ n_red)
  have hqf' : qFree K.tbl (compilePureExpr MB iae) = true := hqf
  have hev' : (compilePureExpr MB iae).eval ρ = ((c.1, fig8PubAdV a), (lctV c).2) := hev
  have hwe : wireEval (K.liftC (compilePureComp MB
        (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae))) ρ =
      query (spec := unifSpec + wireSpec K.padI)
        (.inr ⟨.inl (.inr (.inr OTCCATag.dec)), ((c.1, fig8PubAdV a), (lctV c).2)⟩) := by
    dsimp only [otSpecialDecC, callC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
    let kDec := liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R)
      (reSampC (fsSampFn ℓ Pt w hw0)
        (compWkTop1 (Γ := mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)
          (MB.queryMacro SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaTag.dec)))
    refine (congrArg (fun cm => wireEval (Comp.inlR (withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)) K.Rt
        (cm.bind kDec)) ρ)
      (liftE_of_qFree K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB iae) hqf')).trans ?_
    dsimp only [kDec, Comp.inlR, wireEval]
    rw [pure_bind, hev']
    rfl
  refine ⟨(congrArg (WireQDom K.padI K.A Q_dom) hwe).mpr ?_⟩
  have hq : (query (spec := unifSpec + wireSpec K.padI)
      (.inr ⟨.inl (.inr (.inr OTCCATag.dec)), ((c.1, fig8PubAdV a), (lctV c).2)⟩) :
      OracleComp (unifSpec + wireSpec K.padI) _) =
      (liftM ((unifSpec + wireSpec K.padI).query
        (.inr ⟨.inl (.inr (.inr OTCCATag.dec)), ((c.1, fig8PubAdV a), (lctV c).2)⟩)) >>= pure) := by
    simp
  rw [hq]
  simp only [WireQDom]
  exact ⟨slotQDom_dec_of_recv C encT hw0 a c hc60 ha60 haLen hcLen, fun _ _ => trivial⟩

private theorem wireQDomComp_encIdx {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    (mSlot : ℕ) {Γ'} (idx : ℕ)
    (a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (msg : Plain ℓ) (hsV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hsTy).denote)
    (ρt : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ'))
    (hidx : idx < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ) :
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (encIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I := I_ot) (Γ := Γ') mSlot
        (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_ot)
          (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
        (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
      (.cons ((idx, (fig8PubAdV a, msg)), hsV) ρt) := by
  dsimp only [encIdxBody]
  refine wireQDomComp_ite C encT idOf hw0 _ _ _ _
    (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
    (wireQDomComp_ite C encT idOf hw0 _ _ _ _
      (wireQDomComp_sEnc C encT idOf hw0 _ rfl _ idx a msg rfl hidx ha60 haLen)
      (wireQDomComp_zero C encT idOf hw0 _ _ rfl))

private theorem wireQDomComp_decIdx {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    (mSlot : ℕ) {Γ'} (om : Option (Plain ℓ))
    (a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt)
    (hsV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hsTy).denote)
    (ρt : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ'))
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I := I_ot) (Γ := Γ') mSlot
        (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
      (.cons ((om, (c.1, (fig8PubAdV a, (lctV c).2))), hsV) ρt) := by
  dsimp only [decIdxBody]
  refine wireQDomComp_caseOpt C encT idOf hw0 _ _ _ _
    (wireQDomComp_ite C encT idOf hw0 _ _ _ _
      (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
      (wireQDomComp_ite C encT idOf hw0 _ _ _ _
        (wireQDomComp_sDec C encT idOf hw0 _ rfl _ a c rfl hc60 ha60 haLen hcLen)
        (wireQDomComp_zero C encT idOf hw0 _ _ rfl)))
    (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)

private theorem wireQDomComp_recv {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    (mSlot : ℕ) (la : Bool) {Γ'} (om : Option (Plain ℓ))
    (a : CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt)
    (stV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) stTy).denote)
    (ρt : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ'))
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (receiveBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := _) (Γ := Γ') maxForwardJumps mSlot mSlot la
        (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
      (.cons ((om, (fig8PubAdV a, (c.1, (lctV c).2))), stV) ρt) := by
  dsimp only [receiveBody]
  have hGen0 : ∀ {Ξ} (iE : Expr (HOps0 C ℓ encT idOf) Ξ .nat)
      (sE : Expr (HOps0 C ℓ encT idOf) Ξ stTy),
      (genUpToC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        maxForwardJumps mSlot iE sE).queries (fun _ => 1) (fun _ => 0) = 0 := fun _ _ => rfl
  refine wireQDomComp_ite C encT idOf hw0 _ _ _ _
    (wireQDomComp_bind C encT idOf hw0 _ _ _
      (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
        (wireQDomComp_decIdx C encT idOf hw0 mSlot om a c stV.1 _ hc60 ha60 haLen hcLen))
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl))
    (wireQDomComp_ite C encT idOf hw0 _ _ _ _
      (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
      (wireQDomComp_ite C encT idOf hw0 _ _ _ _
        (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
        (wireQDomComp_bind C encT idOf hw0 _ _ _
          (wireQDomComp_zero C encT idOf hw0 _ _ (hGen0 _ _)) fun s' =>
          wireQDomComp_bind C encT idOf hw0 _ _ _
            (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
              (wireQDomComp_decIdx C encT idOf hw0 mSlot om a c s'.1 _ hc60 ha60 haLen hcLen))
            fun _ => wireQDomComp_caseOpt C encT idOf hw0 _ _ _ _
              (wireQDomComp_zero C encT idOf hw0 _ _ rfl) fun _ =>
              wireQDomComp_bind C encT idOf hw0 _ _ _
                (wireQDomComp_zero C encT idOf hw0 _ _ rfl) fun _ =>
                wireQDomComp_zero C encT idOf hw0 _ _ rfl)))

private theorem adv2_wireQDomComp_caseSum6 {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w) :
    let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let trQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.base FSort.msg)
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    let r3Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum dlQTy dlQTy)
    let r4Ty : Ty (HSig0 Pt ℓ) := .sum dlQTy dlQTy
    let outTy : Ty (HSig0 Pt ℓ) := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))
    ∀ (c0 : Comp (HOps0 C ℓ encT idOf) I_ot [trQTy, stTy, ratchetQ] outTy)
      (c1 : Comp (HOps0 C ℓ encT idOf) I_ot [chQTy, r1Ty, stTy, ratchetQ] outTy)
      (c2 : Comp (HOps0 C ℓ encT idOf) I_ot [.unit, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (c3 : Comp (HOps0 C ℓ encT idOf) I_ot [.unit, r3Ty, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (c4 : Comp (HOps0 C ℓ encT idOf) I_ot [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (c5 : Comp (HOps0 C ℓ encT idOf) I_ot [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (s : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) stTy).denote)
      (t : (FsPubG Pt ℓ).Domain),
      (∀ a m_pt, t = .inl (.inl (.inl (.inl (.inl (a, m_pt))))) →
        let vTr : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) trQTy).denote := (fig8PubAdV a, m_pt)
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inl vTr
        WireQDomComp (n_red := n_red) C encT idOf hw0 c0
          (.cons vTr (.cons s (.cons q0 .nil)))) →
      (∀ a m0 m1, t = .inl (.inl (.inl (.inl (.inr (a, m0, m1))))) →
        let vCh : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) chQTy).denote := (fig8PubAdV a, (m0, m1))
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inl vCh
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        WireQDomComp (n_red := n_red) C encT idOf hw0 c1
          (.cons vCh (.cons r1 (.cons s (.cons q0 .nil))))) →
      (t = .inl (.inl (.inl (.inr ()))) →
        let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inl ()
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        WireQDomComp (n_red := n_red) C encT idOf hw0 c2
          (.cons () (.cons r2 (.cons r1 (.cons s (.cons q0 .nil)))))) →
      (t = .inl (.inl (.inr ())) →
        let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inl ()
        let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        WireQDomComp (n_red := n_red) C encT idOf hw0 c3
          (.cons () (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))) →
      (∀ a c, t = .inl (.inr (a, c)) →
        let vDl : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) dlQTy).denote := (fig8PubAdV a, lctV c)
        let r4 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r4Ty).denote := Sum.inl vDl
        let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inr r4
        let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        WireQDomComp (n_red := n_red) C encT idOf hw0 c4
          (.cons vDl (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil)))))))) →
      (∀ a c, t = .inr (a, c) →
        let vIj : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) dlQTy).denote := (fig8PubAdV a, lctV c)
        let r4 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r4Ty).denote := Sum.inr vIj
        let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inr r4
        let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
        let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
        let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
        WireQDomComp (n_red := n_red) C encT idOf hw0 c5
          (.cons vIj (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil)))))))) →
      WireQDomComp (n_red := n_red) C encT idOf hw0
        (.caseSum (.var (.succ .zero)) c0
          (.caseSum (.var .zero) c1
            (.caseSum (.var .zero) c2
              (.caseSum (.var .zero) c3
                (.caseSum (.var .zero) c4 c5)))))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) := by
  intro I_ot trQTy chQTy dlQTy r1Ty r2Ty r3Ty r4Ty outTy c0 c1 c2 c3 c4 c5 s t h0 h1 h2 h3 h4 h5
  refine (wireQDomComp_caseSum_var C encT idOf hw0 (.succ .zero) _ _ _).mpr ?_
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · dsimp only [fsaeadRatchetCodec, Sum.elim]
    exact h0 a m_pt rfl
  · dsimp only [fsaeadRatchetCodec, Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    exact h1 a m0 m1 rfl
  · dsimp only [fsaeadRatchetCodec, Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    exact h2 rfl
  · dsimp only [fsaeadRatchetCodec, Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    exact h3 rfl
  · dsimp only [fsaeadRatchetCodec, Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    exact h4 a c rfl
  · dsimp only [fsaeadRatchetCodec, Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    refine (wireQDomComp_caseSum_var C encT idOf hw0 .zero _ _ _).mpr ?_; dsimp only [Sum.elim]
    exact h5 a c rfl

/-- Static `WireQDom` (`s2TwoStage_slotQDom`) on `RL_st.handlePre` across all 6 `FsPubG` arms. -/
private theorem adv2_static_handlePre_wireQDom {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot la
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red)
      (sessSlotQPred ℓ n_red)
    ∀ k t s, sessPubQPred ℓ n_red t → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      WireQDom I_slot K.A Q_dom
        (wireEval (K.liftC (compilePureComp MB P0.handlePre))
          (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) := by
  intro hw0 idOf K sampL queryM MB mSlot P0 I_slot Q_dom k t s htQ hk hs
  suffices hMain : WireQDomComp (n_red := n_red) C encT idOf hw0 P0.handlePre
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) from hMain.out
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have h32_60 : 2 ^ 32 + 1 < 2 ^ 60 := by decide
  have hls60 : s.1.1.1.1.2 + 1 < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (hs.2.1.1.trans (Nat.sub_le _ _)) 1)
      (Nat.lt_trans (Nat.add_lt_add_right hqR32 1) h32_60)
  have hGen0 : ∀ {Ξ} (iE : Expr (HOps0 C ℓ encT idOf) Ξ .nat)
      (sE : Expr (HOps0 C ℓ encT idOf) Ξ stTy),
      (genUpToC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        maxForwardJumps mSlot iE sE).queries (fun _ => 1) (fun _ => 0) = 0 := fun _ _ => rfl
  dsimp only [P0, multiRedProg, hybHandlePreC, Expr.v0, Expr.v1]
  refine adv2_wireQDomComp_caseSum6 (n_red := n_red) C encT idOf hw0 _ _ _ _ _ _ s t
    (fun a m_pt hteq => ?_) (fun a m0 m1 hteq => ?_) (fun _ => ?_) (fun _ => ?_)
    (fun a c hteq => ?_) (fun a c hteq => ?_)
  · subst hteq
    have haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ := by
      have hfit := htQ.1
      change (false :: false :: false :: false :: false ::
        (BitCodec.encode a ++ BitCodec.encode m_pt)).length ≤ sessSendMaxPub ℓ at hfit
      simp only [List.length_cons, List.length_append,
        Computational.Proofs.WordRAM.Compile.CompMFTable.encode_plain_length] at hfit
      omega
    refine wireQDomComp_bind C encT idOf hw0 _ _ _
      (wireQDomComp_callC C encT idOf hw0 _ _ rfl _ ?_)
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
    dsimp only [transmitBody]
    refine wireQDomComp_ite C encT idOf hw0 _ _ _ _
      (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
      (wireQDomComp_bind C encT idOf hw0 _ _ _
        (wireQDomComp_zero C encT idOf hw0 _ _ (hGen0 _ _)) fun s' =>
        wireQDomComp_bind C encT idOf hw0 _ _ _
          (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
            (wireQDomComp_encIdx C encT idOf hw0 mSlot (s.1.1.1.1.2 + 1) a m_pt s'.1 _ hls60 htQ.2.1 haLen))
          fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
  · subst hteq
    have haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ := by
      have hfit := htQ.1
      change (false :: false :: false :: false :: true ::
        (BitCodec.encode a ++ (BitCodec.encode m0 ++ BitCodec.encode m1))).length ≤
        sessSendMaxPub ℓ at hfit
      simp only [List.length_cons, List.length_append,
        Computational.Proofs.WordRAM.Compile.CompMFTable.encode_plain_length] at hfit
      omega
    refine wireQDomComp_bind C encT idOf hw0 _ _ _
      (wireQDomComp_callC C encT idOf hw0 _ _ rfl _ ?_)
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
    dsimp only [challengeBody]
    refine wireQDomComp_ite C encT idOf hw0 _ _ _ _
      (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
      (wireQDomComp_bind C encT idOf hw0 _ _ _
        (wireQDomComp_zero C encT idOf hw0 _ _ (hGen0 _ _)) fun s' =>
        wireQDomComp_bind C encT idOf hw0 _ _ _
          (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
            (wireQDomComp_encIdx C encT idOf hw0 mSlot (s.1.1.1.1.2 + 1) a
              (if s.1.1.1.1.1 then m1 else m0) s'.1 _ hls60 htQ.2.1 haLen))
          fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
  · exact wireQDomComp_zero C encT idOf hw0 _ _ rfl
  · exact wireQDomComp_zero C encT idOf hw0 _ _ rfl
  · subst hteq
    refine wireQDomComp_bind C encT idOf hw0 _ _ _
      (wireQDomComp_callC C encT idOf hw0 _ _ rfl _ ?_)
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
    dsimp only [deliverBody]
    exact wireQDomComp_ite C encT idOf hw0 _ _ _ _
      (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
      (wireQDomComp_caseOpt C encT idOf hw0 _ _ _ _
        (wireQDomComp_zero C encT idOf hw0 _ _ rfl) fun rRec =>
        wireQDomComp_bind C encT idOf hw0 _ _ _
          (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
            (wireQDomComp_recv C encT idOf hw0 mSlot la (some rRec.2.2.1) a c s _
              htQ.2.1.2 htQ.2.1.1 htQ.2.2.1 htQ.2.2.2))
          fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
  · subst hteq
    refine wireQDomComp_bind C encT idOf hw0 _ _ _
      (wireQDomComp_callC C encT idOf hw0 _ _ rfl _ ?_)
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
    dsimp only [injectBody]
    exact wireQDomComp_ite C encT idOf hw0 _ _ _ _
      (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
      (wireQDomComp_bind C encT idOf hw0 _ _ _
        (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
          (wireQDomComp_recv C encT idOf hw0 mSlot la none a c s _
            htQ.2.1.2 htQ.2.1.1 htQ.2.2.1 htQ.2.2.2))
        fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)

/-! ### Core Parameterized `s2TwoStage_AdvPhaseHyps` Closure (`multiRed` & `multiRedAuth`) -/

private theorem fsLiftRest2_reSampR2_phases_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) R)
    RL.init = Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _) (reSampC (fsSampFn ℓ Pt w hw0) R.init)) ∧
    RL.handlePre = Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _) (reSampC (fsSampFn ℓ Pt w hw0) R.handlePre)) ∧
    RL.chDone = Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _) (reSampC (fsSampFn ℓ Pt w hw0) R.chDone)) ∧
    RL.resume = Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _) (reSampC (fsSampFn ℓ Pt w hw0) R.resume)) ∧
    RL.handlePost = Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _) (reSampC (fsSampFn ℓ Pt w hw0) R.handlePost)) ∧
    RL.finish = Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _) (reSampC (fsSampFn ℓ Pt w hw0) R.finish)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem instDynRed2_eq_cost_queries {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (idA idB : IdentityKey)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
    (R_st : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT)
      (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
    (hEq : instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext = R_st) :
    let RL_st := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) R_st)
    let liftInst := fun {Γ t}
        (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t) =>
      Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)))
    ((liftInst R_ext.init).cost = RL_st.init.cost ∧
     (liftInst R_ext.handlePre).cost = RL_st.handlePre.cost ∧
     (liftInst R_ext.chDone).cost = RL_st.chDone.cost ∧
     (liftInst R_ext.resume).cost = RL_st.resume.cost ∧
     (liftInst R_ext.handlePost).cost = RL_st.handlePost.cost ∧
     (liftInst R_ext.finish).cost = RL_st.finish.cost) ∧
    (∀ wTag : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag → ℕ,
      (liftInst R_ext.init).queries wTag (fun _ => 0) = RL_st.init.queries wTag (fun _ => 0) ∧
      (liftInst R_ext.handlePre).queries wTag (fun _ => 0) = RL_st.handlePre.queries wTag (fun _ => 0) ∧
      (liftInst R_ext.chDone).queries wTag (fun _ => 0) = RL_st.chDone.queries wTag (fun _ => 0) ∧
      (liftInst R_ext.resume).queries wTag (fun _ => 0) = RL_st.resume.queries wTag (fun _ => 0) ∧
      (liftInst R_ext.handlePost).queries wTag (fun _ => 0) = RL_st.handlePost.queries wTag (fun _ => 0) ∧
      (liftInst R_ext.finish).queries wTag (fun _ => 0) = RL_st.finish.queries wTag (fun _ => 0)) := by
  subst hEq
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem twoStageRed_mk_eq_phases {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ}
    {I : Iface S T} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out σ π : Ty S}
    {i₁ i₂ : Comp O I [rIn] (.prod aIn σ)}
    {p₁ p₂ : Comp O I [σ, Cd.Q] (.sum (.prod Cd.R σ) (.prod ch (.prod π σ)))}
    {cd₁ cd₂ : Comp O I [σ, aOut] ch}
    {r₁ r₂ : Comp O I [σ, π, rIn2] (.prod Cd.R σ)}
    {po₁ po₂ : Comp O I [σ, Cd.Q] (.prod Cd.R σ)}
    {f₁ f₂ : Comp O I [σ, aOut, rIn2] out}
    (h : ({ σ := σ, π := π, init := i₁, handlePre := p₁, chDone := cd₁,
            resume := r₁, handlePost := po₁, finish := f₁ } :
        TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) =
      { σ := σ, π := π, init := i₂, handlePre := p₂, chDone := cd₂,
        resume := r₂, handlePost := po₂, finish := f₂ }) :
    i₁ = i₂ ∧ p₁ = p₂ ∧ cd₁ = cd₂ ∧ r₁ = r₂ ∧ po₁ = po₂ ∧ f₁ = f₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem compilePureTwoStageRed_with_finish {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : TwoStageCostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .unit .unit .bool)
    (f : Comp O₁ I₁ [R.σ, .bool, .unit] .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q := by rfl)
    (hR : mapTy M.baseTy C₁.R = C₂.R := by rfl) :
    compilePureTwoStageRed C₂ M { R with finish := f } hQ hR =
      { compilePureTwoStageRed C₂ M R hQ hR with finish := compilePureComp M f } := rfl

private theorem fsMultiRedAuthAtomicExt_eq_with_finish {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) (la : Bool) :
    fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT qR la =
      { fsMultiRedAtomicExt (Pt := Pt) ℓ C encT qR la with
        finish := (fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT qR la).finish } := by
  let mSlot := if la then qR + (maxForwardJumps + 1) else qR
  let P0 := CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
    (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps mSlot la
  let Pa := CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg
    (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps mSlot la
  have hP : Pa = { P0 with finish := Pa.finish } := rfl
  change compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (multiMacroBundleExt ℓ C encT) Pa =
    { compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (multiMacroBundleExt ℓ C encT) P0 with
      finish := compilePureComp (multiMacroBundleExt ℓ C encT) Pa.finish }
  exact (congrArg
    (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit)
      (fsaeadRatchetCodec ℓ Pt) (multiMacroBundleExt ℓ C encT)) hP).trans
    (compilePureTwoStageRed_with_finish _ _ P0 Pa.finish)

private theorem fsMultiRedAuthAtomic_eq_with_finish {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool) :
    fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la =
      { fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf qR la with
        finish := (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la).finish } := by
  let mSlot := if la then qR + (maxForwardJumps + 1) else qR
  let P0 := CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps mSlot la
  let Pa := CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg
    (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps mSlot la
  have hP : Pa = { P0 with finish := Pa.finish } := rfl
  change compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (multiMacroBundle (Pt := Pt) C ℓ encT idOf) Pa =
    { compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (multiMacroBundle (Pt := Pt) C ℓ encT idOf) P0 with
      finish := compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) Pa.finish }
  exact (congrArg
    (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit)
      (fsaeadRatchetCodec ℓ Pt) (multiMacroBundle (Pt := Pt) C ℓ encT idOf)) hP).trans
    (compilePureTwoStageRed_with_finish _ _ P0 Pa.finish)

private theorem s2TwoStage_advCore_dynCost {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (la : Bool) (isAuth : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_m0 : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
        (slotOtccaTargetIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
    let R_a0 : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
        (slotOtccaTargetIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
    let R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
        (slotOtccaTargetIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      { R_m0 with finish := if isAuth then R_a0.finish else R_m0.finish }
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧
    RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
    RL.chDone.cost ≤ 100 ∧
    RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
    RL.handlePost.cost ≤ 150 ∧
    RL.finish.cost ≤ 550 := by
  intro hw0 R_m0 R_a0 R_ext RL
  have hR_ext_eq :
      (if isAuth then
          (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la :
            TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
              (slotOtccaTargetIface ℓ Pt)
              (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
        else
          dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = R_ext := by
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [dynFsMultiRedExt, guardTwoStageRed, R_ext]
      exact ite_pos_local hℓ _ _
    · simp only [↓reduceIte]
      dsimp only [dynFsMultiRedAuthExt, guardTwoStageRed, R_ext]
      exact (ite_pos_local hℓ _ _).trans (fsMultiRedAuthAtomicExt_eq_with_finish C encT (fsQ q) la)
  have hStr : ExtAdv2Structural R_ext := by
    rw [← hR_ext_eq]
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact extAdv2Structural_multiRed C encT (fsQ q) la
    · simp only [↓reduceIte]
      exact extAdv2Structural_multiRedAuth C encT (fsQ q) la
  let id0 := defaultIdKey
  let idOf0 := idsOf id0 id0
  let Rm_0 : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
    fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la
  let Ra_0 : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
    fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la
  let R0_atom : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
    { Rm_0 with finish := if isAuth then Ra_0.finish else Rm_0.finish }
  have hR0_eq : R0_atom = if isAuth then Ra_0 else Rm_0 := by
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte, R0_atom]
    · simp only [↓reduceIte, R0_atom]
      exact (fsMultiRedAuthAtomic_eq_with_finish C encT idOf0 (fsQ q) la).symm
  let RL_st0 := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (reSampR2 (fsSampFn ℓ Pt w hw0) R0_atom)
  have hStCosts0 := adv2_static_phase_costs (Pt := Pt) (q := q) C encT idOf0 hw0 hℓ la
  have hRL_st0_costs :
      RL_st0.init.cost ≤ 5 * (500 + fsQ q) ∧
      RL_st0.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
      RL_st0.chDone.cost ≤ 50 ∧
      RL_st0.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
      RL_st0.handlePost.cost ≤ 100 ∧
      RL_st0.finish.cost ≤ 500 := by
    change (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0) R0_atom)).init.cost ≤ _ ∧
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0) R0_atom)).handlePre.cost ≤ _ ∧
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0) R0_atom)).chDone.cost ≤ _ ∧
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0) R0_atom)).resume.cost ≤ _ ∧
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0) R0_atom)).handlePost.cost ≤ _ ∧
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0) R0_atom)).finish.cost ≤ _
    rw [hR0_eq]
    cases isAuth
    · exact hStCosts0.1
    · exact hStCosts0.2
  have hInstEq0 : instDynRed2 (pureOpLiftFs ℓ Pt C encT) id0 id0 R_ext = R0_atom := by
    rw [hR0_eq, ← hR_ext_eq]
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (dynFsMultiRedExt_inst_fs (Pt := Pt) ℓ C encT id0 id0 (fsQ q) la).trans
        (ite_pos_local hℓ _ _)
    · simp only [↓reduceIte]
      exact (dynFsMultiRedAuthExt_inst_fs (Pt := Pt) ℓ C encT id0 id0 (fsQ q) la).trans
        (ite_pos_local hℓ _ _)
  have hCQ0 := (instDynRed2_eq_cost_queries C encT hw0 id0 id0 R_ext R0_atom hInstEq0).1
  have hWrapAll := fsLiftRest2_elimDynRed2_wrappers C encT hw0 R_ext
  let emb := pureOpEmbFs ℓ Pt C encT
  have hTbl : ∀ p, (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) (emb.toOp p)).isSome = false := fun _ => rfl
  have hPostRen := (slotLiftKit ℓ Pt C encT w hw0 n_red).tbl_postE_renameM
  have hCostPh : ∀ {Γ Δ t} (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      noLIdsC c = true →
      (Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ren)))).cost ≤
      (Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) (instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c)))).cost := by
    intro Γ Δ t ren c hno
    dsimp only [slotOtccaTargetIfaceR]
    rw [cost_inlR, cost_inlR, reSampC_renameM, reSampC_elimDynComp, reSampC_instDynComp,
      liftC_noStbl_renameM _ _ _ hPostRen ren _, Comp.renameM_cost]
    exact cost_liftC_elimDynComp_noLIds_le emb _ _ _ _ hTbl id0 id0 _
      ((noLIdsC_reSampC _ c).trans hno)
  have hI0 := hCostPh (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) .unit])) R_ext.init hStr.1.1
  have hP0 := hCostPh (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R_ext.handlePre hStr.1.2.1
  have hC0 := hCostPh (ren3 (Γ := [RL.σ, .bool])) R_ext.chDone hStr.1.2.2.1
  have hR0 := hCostPh (ren4 (Γ := [RL.σ, RL.π, .unit])) R_ext.resume hStr.1.2.2.2.1
  have hO0 := hCostPh (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R_ext.handlePost hStr.1.2.2.2.2.1
  have hF0 := hCostPh (ren4 (Γ := [RL.σ, .bool, .unit])) R_ext.finish hStr.1.2.2.2.2.2
  have hI_st := hCQ0.1.le.trans hRL_st0_costs.1
  have hP_st := hCQ0.2.1.le.trans hRL_st0_costs.2.1
  have hC_st := hCQ0.2.2.1.le.trans hRL_st0_costs.2.2.1
  have hR_st := hCQ0.2.2.2.1.le.trans hRL_st0_costs.2.2.2.1
  have hO_st := hCQ0.2.2.2.2.1.le.trans hRL_st0_costs.2.2.2.2.1
  have hF_st := hCQ0.2.2.2.2.2.le.trans hRL_st0_costs.2.2.2.2.2
  exact ⟨hWrapAll.1.1.trans (Nat.add_le_add_right (hI0.trans hI_st) 50),
    hWrapAll.1.2.1.trans (Nat.add_le_add_right (hP0.trans hP_st) 50),
    (hWrapAll.1.2.2.1.trans (Nat.add_le_add_right (hC0.trans hC_st) 50)).trans (by decide),
    hWrapAll.1.2.2.2.1.trans (Nat.add_le_add_right (hR0.trans hR_st) 50),
    (hWrapAll.1.2.2.2.2.1.trans (Nat.add_le_add_right (hO0.trans hO_st) 50)).trans (by decide),
    (hWrapAll.1.2.2.2.2.2.trans (Nat.add_le_add_right (hF0.trans hF_st) 50)).trans (by decide)⟩

private theorem s2TwoStage_advCore_dynQueries {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (la : Bool) (isAuth : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_m0 : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
        (slotOtccaTargetIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
    let R_a0 : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
        (slotOtccaTargetIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
    let R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
        (slotOtccaTargetIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      { R_m0 with finish := if isAuth then R_a0.finish else R_m0.finish }
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) ∧
    (RL.init.queries wG (fun _ => 0) = 0 ∧
     RL.handlePre.queries wG (fun _ => 0) ≤ 1 ∧
     RL.chDone.queries wG (fun _ => 0) = 0 ∧
     RL.resume.queries wG (fun _ => 0) = 0 ∧
     RL.handlePost.queries wG (fun _ => 0) = 0 ∧
     RL.finish.queries wG (fun _ => 0) = 0) := by
  intro hw0 R_m0 R_a0 R_ext RL wG
  let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
  have hR_ext_eq :
      (if isAuth then
          (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la :
            TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
              (slotOtccaTargetIface ℓ Pt)
              (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
        else
          dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) = R_ext := by
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [dynFsMultiRedExt, guardTwoStageRed, R_ext]
      exact ite_pos_local hℓ _ _
    · simp only [↓reduceIte]
      dsimp only [dynFsMultiRedAuthExt, guardTwoStageRed, R_ext]
      exact (ite_pos_local hℓ _ _).trans (fsMultiRedAuthAtomicExt_eq_with_finish C encT (fsQ q) la)
  let id0 := defaultIdKey
  let idOf0 := idsOf id0 id0
  let mSlot0 := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
  let P0_0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot0 la
  let Pa_0 := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot0 la
  let Rm_0 : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
    fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la
  let Ra_0 : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
    fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la
  let R0_atom : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
    { Rm_0 with finish := if isAuth then Ra_0.finish else Rm_0.finish }
  let RL_st0 := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (reSampR2 (fsSampFn ℓ Pt w hw0) R0_atom)
  have hInstEq0 : instDynRed2 (pureOpLiftFs ℓ Pt C encT) id0 id0 R_ext = R0_atom := by
    rw [← hR_ext_eq]
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte, R0_atom]
      exact (dynFsMultiRedExt_inst_fs (Pt := Pt) ℓ C encT id0 id0 (fsQ q) la).trans
        (ite_pos_local hℓ _ _)
    · simp only [↓reduceIte, R0_atom]
      exact (dynFsMultiRedAuthExt_inst_fs (Pt := Pt) ℓ C encT id0 id0 (fsQ q) la).trans
        ((ite_pos_local hℓ _ _).trans
          (fsMultiRedAuthAtomic_eq_with_finish C encT idOf0 (fsQ q) la))
  have hCQ0 := (instDynRed2_eq_cost_queries C encT hw0 id0 id0 R_ext R0_atom hInstEq0).2
  have hWrapAll := fsLiftRest2_elimDynRed2_wrappers C encT hw0 R_ext
  have hQ_eq_st0 :
      ∀ wTag : I_slot.Tag → ℕ,
        RL.init.queries wTag (fun _ => 0) = RL_st0.init.queries wTag (fun _ => 0) ∧
        RL.handlePre.queries wTag (fun _ => 0) = RL_st0.handlePre.queries wTag (fun _ => 0) ∧
        RL.chDone.queries wTag (fun _ => 0) = RL_st0.chDone.queries wTag (fun _ => 0) ∧
        RL.resume.queries wTag (fun _ => 0) = RL_st0.resume.queries wTag (fun _ => 0) ∧
        RL.handlePost.queries wTag (fun _ => 0) = RL_st0.handlePost.queries wTag (fun _ => 0) ∧
        RL.finish.queries wTag (fun _ => 0) = RL_st0.finish.queries wTag (fun _ => 0) := by
    intro wTag
    have hwQ := hWrapAll.2 wTag
    have hqC := hCQ0 wTag
    have hPhQ : ∀ {Γ' Δ' t'} (ren : ∀ ⦃v⦄, Var (Γ' ++ [IdsT ℓ Pt]) v → Var Δ' v)
        (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ' t'),
        (Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
          (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
            (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
            (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ren)))).queries
          wTag (fun _ => 0) =
        (Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
          (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
            (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
            (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0) (instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c)))).queries
          wTag (fun _ => 0) := by
      intro Γ' Δ' t' ren c
      dsimp only [slotOtccaTargetIfaceR]
      have hPure := emb_qFree_pure (pureOpEmbFs ℓ Pt C encT)
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (fun _ => rfl)
      have hPostRen := (slotLiftKit ℓ Pt C encT w hw0 n_red).tbl_postE_renameM
      let I_wq0 := withOpQ (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        (noStbl (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)))
      refine (queries_inlR_zero_samp I_wq0 (padRestL ℓ Pt (SlotG Pt ℓ) fsCov) wTag _).trans
        (Eq.trans ?_
          (queries_inlR_zero_samp I_wq0 (padRestL ℓ Pt (SlotG Pt ℓ) fsCov) wTag _).symm)
      dsimp only [I_wq0]
      rw [reSampC_renameM, reSampC_elimDynComp, reSampC_instDynComp,
        liftC_noStbl_renameM
          (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) hPostRen ren _]
      refine (queries_renameM_eq (fun g => wTag (.inl g)) (fun _ => 0) ren _).trans ?_
      exact liftC_elimDynComp_queries_eq (pureOpLiftFs ℓ Pt C encT) _ _ _ _ hPure
        id0 id0 (fun g => wTag (.inl g)) (fun _ => 0) _
    exact ⟨hwQ.1.trans ((hPhQ _ R_ext.init).trans hqC.1),
      hwQ.2.1.trans ((hPhQ _ R_ext.handlePre).trans hqC.2.1),
      hwQ.2.2.1.trans ((hPhQ _ R_ext.chDone).trans hqC.2.2.1),
      hwQ.2.2.2.1.trans ((hPhQ _ R_ext.resume).trans hqC.2.2.2.1),
      hwQ.2.2.2.2.1.trans ((hPhQ _ R_ext.handlePost).trans hqC.2.2.2.2.1),
      hwQ.2.2.2.2.2.trans ((hPhQ _ R_ext.finish).trans hqC.2.2.2.2.2)⟩
  have hR0_slot : R0_atom =
      compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit)
        (fsaeadRatchetCodec ℓ Pt)
        (multiMacroBundle (Pt := Pt) C ℓ encT idOf0)
        { σ := stTy, π := .unit, init := P0_0.init, handlePre := P0_0.handlePre,
          chDone := P0_0.chDone, resume := P0_0.resume, handlePost := P0_0.handlePost,
          finish := if isAuth then Pa_0.finish else P0_0.finish } := by
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte, R0_atom, Rm_0, fsMultiRedAtomic]
      exact (compilePureTwoStageRed_with_finish _ _ P0_0 P0_0.finish).symm
    · simp only [↓reduceIte, R0_atom, Rm_0, Ra_0, fsMultiRedAtomic, fsMultiRedAuthAtomic]
      exact (compilePureTwoStageRed_with_finish _ _ P0_0 Pa_0.finish).symm
  have hPh0 := slot2_lift_phases (w := w) (n := n_red) C encT idOf0 hw0
    P0_0.init P0_0.handlePre P0_0.chDone P0_0.resume P0_0.handlePost
    (if isAuth then Pa_0.finish else P0_0.finish)
  have hEq1 := hQ_eq_st0 (fun _ => 1)
  have hEqG := hQ_eq_st0 wG
  have hRL_st0_slot : RL_st0 =
      fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0)
          (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit)
            (fsaeadRatchetCodec ℓ Pt)
            (multiMacroBundle (Pt := Pt) C ℓ encT idOf0)
            { σ := stTy, π := .unit, init := P0_0.init, handlePre := P0_0.handlePre,
              chDone := P0_0.chDone, resume := P0_0.resume, handlePost := P0_0.handlePost,
              finish := if isAuth then Pa_0.finish else P0_0.finish })) :=
    congrArg (fun R => fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) R)) hR0_slot
  rw [hRL_st0_slot] at hEq1 hEqG
  let K0 := slotLiftKit ℓ Pt C encT w hw0 n_red
  let MB0 := mkHybMacroBundle C encT idOf0 K0 _
    (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
  have h1_ret : ∀ {Δ u} (e0 : Expr (HOps0 C ℓ encT idOf0) Δ u),
      noOpE e0 = true →
      (K0.liftC (compilePureComp MB0 (.ret e0))).queries (fun _ => 1) (fun _ => 0) = 0 := by
    intro Δ u e0 hno
    dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _
      (Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE _
        (noOpE_compilePureExpr_local MB0 hno))]
    rfl
  have h1_init : (K0.liftC (compilePureComp MB0 P0_0.init)).queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [Fs2LiftKit.liftC, P0_0, multiRedProg, initHSE, mkHS, compilePureComp,
      MB0, mkHybMacroBundle, slotSampL, compWkTop1, reSampC, liftC, noStbl, guardQ,
      qFree, ↓reduceIte, Comp.inlR, Comp.queries]
    rfl
  have h1_cd : (K0.liftC (compilePureComp MB0 P0_0.chDone)).queries (fun _ => 1) (fun _ => 0) = 0 :=
    h1_ret _ rfl
  have h1_post : (K0.liftC (compilePureComp MB0 P0_0.handlePost)).queries (fun _ => 1) (fun _ => 0) = 0 :=
    h1_ret _ rfl
  have h1_fin : (K0.liftC (compilePureComp MB0
      (if isAuth then Pa_0.finish else P0_0.finish))).queries (fun _ => 1) (fun _ => 0) = 0 := by
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [P0_0, multiRedProg, hybFinishC]
      cases la <;> exact h1_ret _ rfl
    · simp only [↓reduceIte]
      exact h1_ret _ rfl
  have hG_pre : P0_0.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
    dsimp only [P0_0, multiRedProg, hybHandlePreC, transmitBody, challengeBody, encIdxBody,
      otSpecialEncC, corruptSenderBody, senderKeyBody, revealBody, chainFromC, chainFromBody,
      deliverBody, injectBody, receiveBody, decIdxBody, otSpecialDecC, genUpToC, genUpToBody,
      genStepKcBody, prependNewSkippedBody, callC, Comp.queries]
    clear * -; simp
  have hG_res : P0_0.resume.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [P0_0, multiRedProg, hybResumeC, corruptReceiverResumeBody,
      corruptReceiverDBody, senderKeyBody, revealBody, chainFromC, chainFromBody, callC,
      Comp.queries]
    rfl
  exact ⟨⟨hEq1.1.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hPh0.1).trans h1_init),
      hEq1.2.2.1.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hPh0.2.2.1).trans h1_cd),
      hEq1.2.2.2.2.1.trans
        ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hPh0.2.2.2.2.1).trans h1_post),
      hEq1.2.2.2.2.2.trans
        ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hPh0.2.2.2.2.2).trans h1_fin)⟩,
     ⟨hEqG.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.1).trans
        ((queries_wTagGame_liftC_compilePureComp (ℓ := ℓ) (n_red := n_red) C encT idOf0 hw0
          P0_0.init).trans rfl)),
      (hEqG.2.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.1).trans
        (queries_wTagGame_liftC_compilePureComp (ℓ := ℓ) (n_red := n_red) C encT idOf0 hw0
          P0_0.handlePre))).le.trans hG_pre,
      hEqG.2.2.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.2.1).trans
        ((queries_wTagGame_liftC_compilePureComp (ℓ := ℓ) (n_red := n_red) C encT idOf0 hw0
          P0_0.chDone).trans rfl)),
      hEqG.2.2.2.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.2.2.1).trans
        ((queries_wTagGame_liftC_compilePureComp (ℓ := ℓ) (n_red := n_red) C encT idOf0 hw0
          P0_0.resume).trans hG_res)),
      hEqG.2.2.2.2.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.2.2.2.1).trans
        ((queries_wTagGame_liftC_compilePureComp (ℓ := ℓ) (n_red := n_red) C encT idOf0 hw0
          P0_0.handlePost).trans rfl)),
      hEqG.2.2.2.2.2.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.2.2.2.2).trans
        ((queries_wTagGame_liftC_compilePureComp (ℓ := ℓ) (n_red := n_red) C encT idOf0 hw0
          (if isAuth then Pa_0.finish else P0_0.finish)).trans (by cases isAuth <;> rfl)))⟩⟩

private def adv2_R_st_atom {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (q : ℕ) (la isAuth : Bool) :=
  let qF := fsQ q
  let idOf := idsOf idA idB
  let mSlot := if la then qF + (maxForwardJumps + 1) else qF
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit)
    (fsaeadRatchetCodec ℓ Pt)
    (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
    { σ := stTy, π := .unit, init := P0.init, handlePre := P0.handlePre,
      chDone := P0.chDone, resume := P0.resume, handlePost := P0.handlePost,
      finish := if isAuth then Pa.finish else P0.finish }

private def adv2_RL_st {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (idA idB : IdentityKey)
    (q : ℕ) (la isAuth : Bool) :=
  fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (adv2_R_st_atom (Pt := Pt) (ℓ := ℓ) C encT idA idB q la isAuth))

private theorem adv2_RL_st_phases {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (idA idB : IdentityKey)
    (q : ℕ) (la isAuth : Bool) :
    let qF := fsQ q
    let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let mSlot := if la then qF + (maxForwardJumps + 1) else qF
    let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
    let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
    let RL_st := adv2_RL_st (Pt := Pt) (ℓ := ℓ) C encT hw0 idA idB q la isAuth
    RL_st.init = K.liftC (compilePureComp MB P0.init) ∧
    RL_st.handlePre = K.liftC (compilePureComp MB P0.handlePre) ∧
    RL_st.chDone = K.liftC (compilePureComp MB P0.chDone) ∧
    RL_st.resume = K.liftC (compilePureComp MB P0.resume) ∧
    RL_st.handlePost = K.liftC (compilePureComp MB P0.handlePost) ∧
    RL_st.finish = K.liftC (compilePureComp MB (if isAuth then Pa.finish else P0.finish)) :=
  slot2_lift_phases (w := w) (n := n_red) C encT (idsOf idA idB) hw0 _ _ _ _ _ _

private theorem s2TwoStage_advCore_staticOK {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool) (isAuth : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let qF := fsQ q
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let xM := fsOtherXMax ℓ n_red q
    let RL_st := adv2_RL_st (Pt := Pt) (ℓ := ℓ) C encT hw0 idA idB q la isAuth
    K.ok (fun ρ => ρ = .cons () .nil) RL_st.init
      (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
        HybHsOK ℓ maxForwardJumps qF 0 y.2.1 ∧ HybSlotOK y.2.2) xM ∧
    (∀ k t s, PubQIn Pt ℓ w n_red t → k < qF →
      HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL_st.handlePre
        (fun _ y => HybPrePost maxForwardJumps qF k t y)
        (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47))) ∧
    (∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) RL_st.chDone (fun _ _ => True) 0) ∧
    (∀ t pv s y, PubQIn Pt ℓ w n_red t →
      HybReachP ℓ w maxForwardJumps qF Pt t pv s →
      K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL_st.resume
        (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qF v.1) xM) ∧
    (∀ s t, K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL_st.handlePost
      (fun _ v => v.1 = .inl none) 0) ∧
    (∀ s b y, K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) RL_st.finish (fun _ _ => True) 0) ∧
    ReachOK2QYT RL_st A (PubQIn Pt ℓ w n_red) (fun _ : Unit => True)
      (HybReach1 ℓ w maxForwardJumps qF Pt) (HybReach2 ℓ w Pt)
      (HybReachP ℓ w maxForwardJumps qF Pt) qF qF () := by
  intro hw0 qF K A xM RL_st
  let idOf := idsOf idA idB
  let mSlot := if la then qF + (maxForwardJumps + 1) else qF
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  have hRL_st_eq := adv2_RL_st_phases (ℓ := ℓ) (n_red := n_red) C encT hw0 idA idB q la isAuth
  have hqR32 : qF < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hmSlot60 : mSlot < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl; dsimp only [mSlot]; split_ifs <;> omega
  let I_ot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
  have hInitOK : K.ok (fun ρ => ρ = .cons () .nil) RL_st.init
      (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
        HybHsOK ℓ maxForwardJumps qF 0 y.2.1 ∧ HybSlotOK y.2.2) xM :=
    hRL_st_eq.1.symm ▸ multiInit_ok (n := n_red) (q := q) idOf K sampL queryM hWin maxForwardJumps qF
  have hPreOK : ∀ k t s, PubQIn Pt ℓ w n_red t → k < qF →
      HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL_st.handlePre
        (fun _ y => HybPrePost maxForwardJumps qF k t y)
        (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47)) :=
    fun k t s ht hk hs => hRL_st_eq.2.1.symm ▸
      hybHandlePreC_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW
        maxForwardJumps qF k mSlot mSlot la le_rfl hk hqR32 hmSlot60 hmSlot60
        (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_ot)
          (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
        (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (fun ia hno _ hia => slotSampleIdeal_ok idOf hw0 hWin hPtF hℓ hW ia hno hia)
        (fun f hf {Δ} iam hno _ hiam => by
          injection hf with hf'; subst hf'
          exact otSpecialEncC_ok idOf hw0 hWin hPtF hℓ hW iam hno hiam)
        (fun f hf {Δ} iae hno _ hiae => by
          injection hf with hf'; subst hf'
          exact otSpecialDecC_ok idOf hw0 hWin hℓ hW iae hno hiae)
        t ht s ⟨hs.2.1, hs.2.2⟩
  have hCDOK : ∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) RL_st.chDone
      (fun _ _ => True) 0 := by
    intro s b
    rw [hRL_st_eq.2.2.1]
    exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM
      (e := (.unit : Expr (HOps0 C ℓ encT idOf) [stTy, .bool] .unit)) rfl
      (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hResOK : ∀ t pv s y, PubQIn Pt ℓ w n_red t →
      HybReachP ℓ w maxForwardJumps qF Pt t pv s →
      K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL_st.resume
        (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qF v.1) xM :=
    fun t pv s y _ hp => hRL_st_eq.2.2.2.1.symm ▸
      hybResumeC_ok (n := n_red) (qep := qep) (q := q) idOf K sampL queryM hWin hℓ hq32 hW
        la t pv y s hp
  have hPostOK : ∀ s t,
      K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL_st.handlePost
        (fun _ v => v.1 = .inl none) 0 := by
    intro s t
    rw [hRL_st_eq.2.2.2.2.1]
    exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM
      (e := (.pair (.inl .none) .v0 :
        Expr (HOps0 C ℓ encT idOf) [stTy, ratchetQ] (.prod ratchetR stTy))) rfl
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl)
  have hFinOK0 : ∀ s b y,
      K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) RL_st.finish (fun _ _ => True) 0 := by
    intro s b y
    rw [hRL_st_eq.2.2.2.2.2]
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM
        (e := ((Expr.bool la).ite (hsLf (.fst .v0))
          (orE (beqBoolE (hsB (.fst .v0)) .v1) (hsWin (.fst .v0))) :
          Expr (HOps0 C ℓ encT idOf) [stTy, .bool, .unit] .bool)) rfl
        (fun _ _ _ => by
          simp only [Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW, ite_self, and_self])
        (fun _ _ _ => trivial)
    · simp only [↓reduceIte]
      exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM
        (e := (.var (.succ .zero) :
          Expr (HOps0 C ℓ encT idOf) [stTy, .bool, .unit] .bool)) rfl
        (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hReach : ReachOK2QYT RL_st A (PubQIn Pt ℓ w n_red) (fun _ : Unit => True)
      (HybReach1 ℓ w maxForwardJumps qF Pt) (HybReach2 ℓ w Pt)
      (HybReachP ℓ w maxForwardJumps qF Pt) qF qF () :=
    hyb_reachOK2QYT K hWin hℓ hW (rIn := .unit) trivial
      RL_st.init RL_st.handlePre RL_st.chDone RL_st.resume RL_st.handlePost RL_st.finish
      _ hInitOK hPreOK hResOK (fun _ t s _ _ _ => hPostOK s t)
  exact ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK0, hReach⟩

private theorem s2TwoStage_advCore_budget {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (tI tP tC tR tO tF cI cP cC cR cO cF qP_n qR_n : ℕ)
    (hcI : cI ≤ 5 * (500 + fsQ q) + 50)
    (hcP : cP ≤ 5 * (60000000 + 2000 * fsQ q) + 50)
    (hcC : cC ≤ 100)
    (hcR : cR ≤ 5 * (20000 + 12000000 * fsQ q) + 50)
    (hcO : cO ≤ 150)
    (hcF : cF ≤ 550)
    (hqP_le : qP_n ≤ 5 * (60000000 + 2000 * fsQ q) + 50)
    (hqR_le : qR_n ≤ 5 * (20000 + 12000000 * fsQ q) + 50)
    (htI_le : tI ≤ (fsRatchetCCI ℓ Pt (dynInTy (ℓ := ℓ) (Pt := Pt) .unit) (adm_noTbl _ rfl) w hw0).tD +
      35 * cI + 2 ^ 20 +
      (fsRatchetCCI ℓ Pt (dynInTy (ℓ := ℓ) (Pt := Pt) .unit) (adm_noTbl _ rfl) w hw0).tS + 64)
    (htP_le : tP ≤ (fsRatchetCCP ℓ Pt w hw0 n_red q).tD +
      35 * cP + advXP_tight ℓ n_red q + (fsRatchetCCP ℓ Pt w hw0 n_red q).tS + 64)
    (htC_le : tC ≤ (fsRatchetCCC ℓ Pt w hw0).tD +
      35 * cC + 0 + (fsRatchetCCC ℓ Pt w hw0).tS + 64)
    (htR_le : tR ≤ (fsRatchetCCR ℓ Pt w hw0 q).tD +
      35 * cR + advXR_tight q + (fsRatchetCCR ℓ Pt w hw0 q).tS + 64)
    (htO_le : tO ≤ (fsRatchetCCO ℓ Pt w hw0 n_red q).tD +
      35 * cO + 0 + (fsRatchetCCO ℓ Pt w hw0 n_red q).tS + 64)
    (htF_le : tF ≤ (fsRatchetCCF ℓ Pt w hw0).tD +
      35 * cF + 0 + (fsRatchetCCF ℓ Pt w hw0).tS + 64) :
    let qF := fsQ q
    let c_map := fsRatchetCostBudgetN qF (qep + 1)
    let xP_t := advXP_tight ℓ n_red q
    let xR_t := advXR_tight q
    let Q_zero : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := 0 }
    let Q_pre : PhaseQSpec :=
      { qPrim := qP_n, qGame := 1, bPrimWords := 512, wPrimExtra := xP_t / 1024 }
    let Q_res : PhaseQSpec :=
      if qF = 0 then Q_zero
      else { qPrim := qR_n, qGame := 0, bPrimWords := 512, wPrimExtra := xR_t / 1024 }
    (tI + qF * max tP tO + tR + tC + tF ≤ sessPhaseTimeMulti ℓ q qF c_map n_red) ∧
    (Q_zero.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_zero.qPrim +
      Q_zero.qPrim + Q_zero.qPrim ≤ c_map) ∧
    (Q_zero.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qF * Q_zero.wPrimExtra + Q_zero.wPrimExtra + Q_zero.wPrimExtra ≤
      64 * c_map + 4 * (qF + 1) * (n_red + 1)) := by
  intro qF c_map xP_t xR_t Q_zero Q_pre Q_res
  refine ⟨?_, ?_, ?_⟩
  · have hfsQ : qF ≤ q + 2 := Nat.min_le_right _ _
    have step5 : ∀ {t0 a b c x d : ℕ},
        t0 ≤ a + 35 * b + x + d + 64 → b ≤ c → t0 ≤ a + 35 * c + x + d + 64 :=
      fun h1 h2 => h1.trans (Nat.add_le_add_right
        (Nat.add_le_add_right
          (Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_left 35 h2) _) _) _) 64)
    have hmaxPO : max tP tO ≤
        (fsRatchetCCP ℓ Pt w hw0 n_red q).tD + 35 * (5 * (60000000 + 2000 * qF) + 50) +
        xP_t + (fsRatchetCCP ℓ Pt w hw0 n_red q).tS + 64 := by
      refine max_le (step5 htP_le hcP) ((step5 htO_le hcO).trans ?_)
      dsimp only [fsRatchetCCP, fsRatchetCCO, singlePhaseCodecCode,
        xP_t, advXP_tight, advCapPair, sessQueryMaxFs, fsOtherTD, fsOtherTS, qF]
      clear * -
      omega
    have hSumLe : tI + qF * max tP tO + tR + tC + tF ≤
        ((fsRatchetCCI ℓ Pt (dynInTy (ℓ := ℓ) (Pt := Pt) .unit) (adm_noTbl _ rfl) w hw0).tD +
          35 * (5 * (500 + qF) + 50) + 2 ^ 20 +
          (fsRatchetCCI ℓ Pt (dynInTy (ℓ := ℓ) (Pt := Pt) .unit) (adm_noTbl _ rfl) w hw0).tS + 64) +
        qF * ((fsRatchetCCP ℓ Pt w hw0 n_red q).tD + 35 * (5 * (60000000 + 2000 * qF) + 50) +
          xP_t + (fsRatchetCCP ℓ Pt w hw0 n_red q).tS + 64) +
        ((fsRatchetCCR ℓ Pt w hw0 q).tD + 35 * (5 * (20000 + 12000000 * qF) + 50) +
          xR_t + (fsRatchetCCR ℓ Pt w hw0 q).tS + 64) +
        ((fsRatchetCCC ℓ Pt w hw0).tD + 35 * 100 + 0 + (fsRatchetCCC ℓ Pt w hw0).tS + 64) +
        ((fsRatchetCCF ℓ Pt w hw0).tD + 35 * 550 + 0 + (fsRatchetCCF ℓ Pt w hw0).tS + 64) :=
      Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (step5 htI_le hcI) (Nat.mul_le_mul_left qF hmaxPO))
            (step5 htR_le hcR))
          (step5 htC_le hcC))
        (step5 htF_le hcF)
    refine hSumLe.trans ?_
    dsimp only [fsRatchetCCI, fsRatchetCCP, fsRatchetCCC, fsRatchetCCR, fsRatchetCCF,
      singlePhaseCodecCode, xR_t, advXR_tight, xP_t, advXP_tight, advCapPair,
      sessQueryMaxFs, fsOtherTD, fsOtherTS, sessPhaseTimeMulti, qF] at hfsQ ⊢
    generalize c_map = cm0
    clear * - hfsQ
    generalize fsQ q = qF0 at hfsQ ⊢
    nlinarith
  · have hmfj : maxForwardJumps = 25000 := rfl
    have hlog : 1 ≤ Nat.log 2 (qep + 1) + 1 := by omega
    rcases Nat.eq_zero_or_pos qF with hq0 | hqPos
    · simp [Q_zero, Q_pre, Q_res, hq0]
    · have hqNe : qF ≠ 0 := Nat.ne_of_gt hqPos
      simp only [Q_zero, Q_pre, Q_res, hqNe, ↓reduceIte]
      dsimp only [c_map, fsRatchetCostBudgetN, ratchetCostBudgetN, qF] at hqP_le hqR_le hqPos ⊢
      rw [hmfj]
      clear * - hqP_le hqR_le hlog hqPos
      generalize fsQ q = qF0 at *
      generalize Nat.log 2 (qep + 1) + 1 = lg at *
      refine le_min ?_ ?_
      · have hbase : 2 ^ 12 * (qF0 + 1) ^ 2 * 25001 ≤
            2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · have hbase : 2 ^ 15 * (qF0 + 1) * 25001 ≤
            2 ^ 15 * (qF0 + 1) * (25000 + lg) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
  · have hmfj : maxForwardJumps = 25000 := rfl
    have hlog : 1 ≤ Nat.log 2 (qep + 1) + 1 := by omega
    rcases Nat.eq_zero_or_pos qF with hq0 | hqPos
    · simp [Q_zero, Q_pre, Q_res, hq0]
    · have hqNe : qF ≠ 0 := Nat.ne_of_gt hqPos
      simp only [Q_zero, Q_pre, Q_res, hqNe, ↓reduceIte]
      have hxP_div : xP_t / 1024 ≤ qF * 2 ^ 20 + n_red + 1350000000 := by
        dsimp only [xP_t, advXP_tight, advCapPair, sessQueryMaxFs, qF]; clear * - hℓ; omega
      have hxR_div : xR_t / 1024 ≤ 33000000 * qF + 1025 := by
        dsimp only [xR_t, advXR_tight, qF]; clear * -; omega
      have hmulP := Nat.mul_le_mul_left qF hxP_div
      have h64 : 2 ^ 20 * (qF + 1) ^ 2 + 1400000000 * (qF + 1) ≤ 64 * c_map := by
        dsimp only [c_map, fsRatchetCostBudgetN, ratchetCostBudgetN, qF]
        rw [hmfj]
        clear * - hlog
        generalize fsQ q = qF0
        generalize Nat.log 2 (qep + 1) + 1 = lg at hlog ⊢
        rcases le_total
          (2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg))
          (2 ^ 14 * (qF0 + 1) ^ 2 + 2 ^ 15 * (qF0 + 1) * (25000 + lg))
          with hm1 | hm2
        · rw [min_eq_left hm1]
          have h1 : 2 ^ 12 * (qF0 + 1) ^ 2 * 25001 ≤
              2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg) :=
            Nat.mul_le_mul_left _ (by omega)
          have hsq : qF0 + 1 ≤ (qF0 + 1) ^ 2 := by nlinarith
          nlinarith
        · rw [min_eq_right hm2]
          have h2 : 2 ^ 15 * (qF0 + 1) * 25001 ≤
              2 ^ 15 * (qF0 + 1) * (25000 + lg) :=
            Nat.mul_le_mul_left _ (by omega)
          nlinarith
      generalize xP_t / 1024 = xPd at hxP_div hmulP ⊢
      generalize xR_t / 1024 = xRd at hxR_div ⊢
      generalize c_map = cm_val at h64 ⊢
      clear * - hxP_div hxR_div hmulP h64 hqPos
      generalize qF = qF0 at *
      nlinarith

private def adv2_R_ext {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (q : ℕ) (la isAuth : Bool) :
    TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
  let R_m0 := fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
  let R_a0 := fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
  { R_m0 with finish := if isAuth then R_a0.finish else R_m0.finish }

private def adv2_RL {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (q : ℕ) (la isAuth : Bool) :
    TwoStageCostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (dynInTy (ℓ := ℓ) (Pt := Pt) .unit) .unit .bool .unit .unit .bool :=
  fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (reSampR2 (fsSampFn ℓ Pt w hw0)
      (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) (adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth)))

private theorem adv2_R_ext_eq {ℓ q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (la isAuth : Bool) :
    (if isAuth then
        (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la :
          TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
            (slotOtccaTargetIface ℓ Pt)
            (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
      else
        dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) =
    adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth := by
  cases isAuth
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [dynFsMultiRedExt, guardTwoStageRed, adv2_R_ext]
    exact ite_pos_local hℓ _ _
  · simp only [↓reduceIte]
    dsimp only [dynFsMultiRedAuthExt, guardTwoStageRed, adv2_R_ext]
    exact (ite_pos_local hℓ _ _).trans (fsMultiRedAuthAtomicExt_eq_with_finish C encT (fsQ q) la)

private theorem adv2_structural {ℓ q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (la isAuth : Bool) :
    ExtAdv2Structural (adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth) := by
  rw [← adv2_R_ext_eq hℓ C encT la isAuth]
  cases isAuth
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact extAdv2Structural_multiRed C encT (fsQ q) la
  · simp only [↓reduceIte]
    exact extAdv2Structural_multiRedAuth C encT (fsQ q) la


private abbrev adv2_liftP {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)) Γ t :=
  Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
    (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (reSampC (fsSampFn ℓ Pt w hw0) cm))

private theorem adv2_deltas_of_cost {ℓ w n_red q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (ci cp cc cr co cf : ℕ)
    (hci : ci ≤ 5 * (500 + fsQ q) + 50)
    (hcp : cp ≤ 5 * (60000000 + 2000 * fsQ q) + 50)
    (hcc : cc ≤ 100)
    (hcr : cr ≤ 5 * (20000 + 12000000 * fsQ q) + 50)
    (hco : co ≤ 150)
    (hcf : cf ≤ 550) :
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let Δ := fsRatchetDelta ℓ n_red q
    ccI.tD + (35 * ci + 2 ^ 20) ≤ Δ ∧
    ccP.tD + (35 * cp + advXP_tight ℓ n_red q) + 2 ≤ Δ ∧
    ccC.tD + (35 * cc + 0) ≤ Δ ∧
    ccR.tD + (35 * cr + advXR_tight q) ≤ Δ ∧
    ccO.tD + (35 * co + 0) ≤ Δ ∧
    ccF.tD + (35 * cf + 0) ≤ Δ := by
  intro rIn hrIn ccI ccP ccC ccR ccO ccF Δ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : 2 ^ 20 ≤ fsOtherXMax ℓ n_red q := advXI_tight_le_fsOtherXMax ℓ n_red q
    have htD : ccI.tD = 2 ^ 20 := rfl
    rw [htD]; dsimp only [Δ, fsRatchetDelta, fsOtherTD]
    have h1 : 2 ^ 20 ≤ 2 ^ 32 := by decide
    have h2 : ci ≤ 2 ^ 29 * (fsQ q + 1) :=
      hci.trans (show 5 * (500 + fsQ q) + 50 ≤ 536870912 * (fsQ q + 1) by omega)
    have h3 : 35 * ci ≤ 35 * (2 ^ 29 * (fsQ q + 1)) := Nat.mul_le_mul_left 35 h2
    generalize 2 ^ 20 = a at h1 hx ⊢; generalize 2 ^ 32 = b at h1 ⊢
    generalize 35 * ci = u at h3 ⊢; generalize 35 * (2 ^ 29 * (fsQ q + 1)) = v at h3 ⊢
    generalize fsOtherXMax ℓ n_red q = xm at hx ⊢
    clear * - h1 h3 hx; omega
  · have hx : advXP_tight ℓ n_red q ≤ fsOtherXMax ℓ n_red q := advXP_tight_le_fsOtherXMax ℓ n_red q
    have htD : ccP.tD = fsOtherTD ℓ n_red := rfl
    rw [htD]; dsimp only [Δ, fsRatchetDelta]
    have h2 : cp ≤ 2 ^ 29 * (fsQ q + 1) :=
      hcp.trans (show 5 * (60000000 + 2000 * fsQ q) + 50 ≤ 536870912 * (fsQ q + 1) by omega)
    have h3 : 35 * cp ≤ 35 * (2 ^ 29 * (fsQ q + 1)) := Nat.mul_le_mul_left 35 h2
    generalize fsOtherTD ℓ n_red = td
    generalize 35 * cp = u at h3 ⊢; generalize 35 * (2 ^ 29 * (fsQ q + 1)) = v at h3 ⊢
    generalize advXP_tight ℓ n_red q = xp at hx ⊢; generalize fsOtherXMax ℓ n_red q = xm at hx ⊢
    clear * - h3 hx; omega
  · have htD : ccC.tD = 2 ^ 20 := rfl
    rw [htD]; dsimp only [Δ, fsRatchetDelta, fsOtherTD]
    have h1 : 2 ^ 20 ≤ 2 ^ 32 := by decide
    have h2 : cc ≤ 2 ^ 29 * (fsQ q + 1) :=
      hcc.trans (show 100 ≤ 536870912 * (fsQ q + 1) by omega)
    have h3 : 35 * cc ≤ 35 * (2 ^ 29 * (fsQ q + 1)) := Nat.mul_le_mul_left 35 h2
    generalize 2 ^ 20 = a at h1 ⊢; generalize 2 ^ 32 = b at h1 ⊢
    generalize 35 * cc = u at h3 ⊢; generalize 35 * (2 ^ 29 * (fsQ q + 1)) = v at h3 ⊢
    clear * - h1 h3; omega
  · have hx : advXR_tight q ≤ fsOtherXMax ℓ n_red q := advXR_tight_le_fsOtherXMax ℓ n_red q
    have htD : ccR.tD = 2 ^ 20 := rfl
    rw [htD]; dsimp only [Δ, fsRatchetDelta, fsOtherTD]
    have h1 : 2 ^ 20 ≤ 2 ^ 32 := by decide
    have h2 : cr ≤ 2 ^ 29 * (fsQ q + 1) :=
      hcr.trans (show 5 * (20000 + 12000000 * fsQ q) + 50 ≤ 536870912 * (fsQ q + 1) by omega)
    have h3 : 35 * cr ≤ 35 * (2 ^ 29 * (fsQ q + 1)) := Nat.mul_le_mul_left 35 h2
    generalize 2 ^ 20 = a at h1 ⊢; generalize 2 ^ 32 = b at h1 ⊢
    generalize 35 * cr = u at h3 ⊢; generalize 35 * (2 ^ 29 * (fsQ q + 1)) = v at h3 ⊢
    generalize advXR_tight q = xr at hx ⊢; generalize fsOtherXMax ℓ n_red q = xm at hx ⊢
    clear * - h1 h3 hx; omega
  · have htD : ccO.tD = fsOtherTD ℓ n_red := rfl
    rw [htD]; dsimp only [Δ, fsRatchetDelta]
    have h2 : co ≤ 2 ^ 29 * (fsQ q + 1) :=
      hco.trans (show 150 ≤ 536870912 * (fsQ q + 1) by omega)
    have h3 : 35 * co ≤ 35 * (2 ^ 29 * (fsQ q + 1)) := Nat.mul_le_mul_left 35 h2
    generalize fsOtherTD ℓ n_red = td
    generalize 35 * co = u at h3 ⊢; generalize 35 * (2 ^ 29 * (fsQ q + 1)) = v at h3 ⊢
    clear * - h3; omega
  · have htD : ccF.tD = 2 ^ 20 := rfl
    rw [htD]; dsimp only [Δ, fsRatchetDelta, fsOtherTD]
    have h1 : 2 ^ 20 ≤ 2 ^ 32 := by decide
    have h2 : cf ≤ 2 ^ 29 * (fsQ q + 1) :=
      hcf.trans (show 550 ≤ 536870912 * (fsQ q + 1) by omega)
    have h3 : 35 * cf ≤ 35 * (2 ^ 29 * (fsQ q + 1)) := Nat.mul_le_mul_left 35 h2
    generalize 2 ^ 20 = a at h1 ⊢; generalize 2 ^ 32 = b at h1 ⊢
    generalize 35 * cf = u at h3 ⊢; generalize 35 * (2 ^ 29 * (fsQ q + 1)) = v at h3 ⊢
    clear * - h1 h3; omega

private def advCompiledAt (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool) :
    MainSecurity.TwoStageRAMTransducer :=
  let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
    (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
  let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
  let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
  let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
    fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  let xM := fsOtherXMax ℓ n_red q
  compileRed2B 35 w E EC RL
    (nativeRC2 E EC RL
      (fsRatchetCCI ℓ Pt rIn hrIn w hw0)
      (fsRatchetCCP ℓ Pt w hw0 n_red q)
      (fsRatchetCCC ℓ Pt w hw0)
      (fsRatchetCCR ℓ Pt w hw0 q)
      (fsRatchetCCO ℓ Pt w hw0 n_red q)
      (fsRatchetCCF ℓ Pt w hw0)
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM)

private theorem dynFsCompiledReds_multiRed_eq_at {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (la : Bool)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
    (hR : dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la = R_ext) :
    (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).multiRed la =
      advCompiledAt ℓ w n_red q Pt C encT hw0 R_ext := by
  cases hR
  rfl

private theorem dynFsCompiledReds_multiRedAuth_eq_at {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (la : Bool)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool)
    (hR : dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la = R_ext) :
    (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).multiRedAuth la =
      advCompiledAt ℓ w n_red q Pt C encT hw0 R_ext := by
  cases hR
  rfl

private theorem advCompiledAt_eq_of_RL_eq {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (RL₁ RL₂ : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (dynInTy (ℓ := ℓ) (Pt := Pt) .unit) .unit .bool .unit .unit .bool)
    (h : RL₁ = RL₂) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let xM := fsOtherXMax ℓ n_red q
    compileRed2B 35 w E EC RL₁
        (nativeRC2 E EC RL₁
          (fsRatchetCCI ℓ Pt rIn hrIn w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
          (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q)
          (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
          (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM) =
      compileRed2B 35 w E EC RL₂
        (nativeRC2 E EC RL₂
          (fsRatchetCCI ℓ Pt rIn hrIn w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
          (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q)
          (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
          (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM) := by
  subst h; rfl


private theorem s2TwoStage_AdvPhaseHyps_of_eq {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    {R₁ R₂ : MainSecurity.TwoStageRAMTransducer}
    (h : R₁ = R₂)
    (hp : s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl R₂ bPrim) :
    s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl R₁ bPrim :=
  h ▸ hp

private theorem s2TwoStage_AdvPhaseHyps_of_phases {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (R : MainSecurity.TwoStageRAMTransducer)
    (tInit tPre tRes tPost tCD tFin : ℕ)
    (Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec)
    (InvPre InvPost : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot R.r → Prop)
    (InvFin : ((IdentityKey × IdentityKey) × Unit) → RAMSnapshot R.r → Prop)
    (htInit : tInit ≤ R.tInit)
    (htPre : ∀ gq : (FsPubG Pt ℓ).Domain,
      sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
      tPre ≤ stepFuel w R.tPre R.tPreK (gameOf (FsPubG Pt ℓ)) gq)
    (htRes : tRes ≤ R.tRes)
    (htPost : ∀ gq : (FsPubG Pt ℓ).Domain,
      sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
      tPost ≤ stepFuel w R.tPost R.tPostK (gameOf (FsPubG Pt ℓ)) gq)
    (htCD : tCD ≤ R.tCD)
    (htFin : tFin ≤ R.tFin)
    (hTime : tInit + fsQ q * max tPre tPost + tRes + tCD + tFin ≤
      sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
    (hQPrim : Q_init.qPrim + fsQ q * Q_pre.qPrim + Q_res.qPrim + fsQ q * Q_post.qPrim +
      Q_cd.qPrim + Q_fin.qPrim ≤ fsRatchetCostBudgetN (fsQ q) (qep + 1))
    (hQG_I : Q_init.qGame ≤ 4) (hQG_P : Q_pre.qGame ≤ 2) (hQG_R : Q_res.qGame ≤ 2)
    (hQG_O : Q_post.qGame ≤ 2) (hQG_C : Q_cd.qGame ≤ 4) (hQG_F : Q_fin.qGame ≤ 4)
    (hBW_I : Q_init.bPrimWords ≤ 512) (hBW_P : Q_pre.bPrimWords ≤ 512)
    (hBW_R : Q_res.bPrimWords ≤ 512) (hBW_O : Q_post.bPrimWords ≤ 512)
    (hBW_C : Q_cd.bPrimWords ≤ 512) (hBW_F : Q_fin.bPrimWords ≤ 512)
    (hWEx : Q_init.wPrimExtra + fsQ q * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      fsQ q * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * fsRatchetCostBudgetN (fsQ q) (qep + 1) + 4 * (fsQ q + 1) * (n_red + 1))
    (hQGSum : Q_init.qGame + fsQ q * Q_pre.qGame + Q_res.qGame +
      fsQ q * Q_post.qGame + Q_cd.qGame + Q_fin.qGame ≤ fsQ q)
    (hExec : ∀ x : (IdentityKey × IdentityKey) × Unit, (BitCodec.encode x).length ≤ 4096 →
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R.initP tInit
        Q_init.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap₀ => InvPre x (fsQ q) snap₀) (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
       RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
        (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
        R.initP tInit (ansBudgetSum bPrim ansSlot)
        (RAMSnapshot.empty R.r) (BitCodec.encode x) ∧
       StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
        R.initP tInit Q_init (RAMSnapshot.empty R.r) (BitCodec.encode x)) ∧
      (∀ (fuel₁' : ℕ) (snap : RAMSnapshot R.r), InvPre x (fuel₁' + 1) snap →
        ∀ gq : (FsPubG Pt ℓ).Domain,
          sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R.handlePreP tPre
            Q_pre.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              match outBits with
              | true :: _ =>
                  RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R.resumeP tRes
                    Q_res.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot)
                    (fun s => ∀ a ∈ s, a < bankSz w)
                    (fun respBits snap₁ =>
                      respBits.length ≤ sessPubAnsCap ℓ q gq ∧
                      BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ :
                          Σ q', (FsPubG Pt ℓ).Range q') =
                        BitCodec.encode gq ++ respBits ∧
                      InvPost x (fsQ q) snap₁)
                    snap' [] ∧
                  RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
                    (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
                    R.resumeP tRes (ansBudgetSum bPrim ansSlot) snap' [] ∧
                  StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
                    R.resumeP tRes Q_res snap' []
              | false :: respBits =>
                  respBits.length ≤ sessPubAnsCap ℓ q gq ∧
                  BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ :
                      Σ q', (FsPubG Pt ℓ).Range q') =
                    BitCodec.encode gq ++ respBits ∧
                  InvPre x fuel₁' snap'
              | [] =>
                  ([] : List Bool).length ≤ sessPubAnsCap ℓ q gq ∧
                  BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq []⟩ :
                      Σ q', (FsPubG Pt ℓ).Range q') =
                    BitCodec.encode gq ∧
                  InvPre x fuel₁' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
            R.handlePreP tPre (ansBudgetSum bPrim ansSlot) snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
            R.handlePreP tPre Q_pre snap (BitCodec.encode gq)) ∧
      (∀ (fuel₂' : ℕ) (snap : RAMSnapshot R.r), InvPost x (fuel₂' + 1) snap →
        ∀ gq : (FsPubG Pt ℓ).Domain,
          sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R.handlePostP tPost
            Q_post.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ sessPubAnsCap ℓ q gq ∧
              BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq outBits⟩ :
                  Σ q', (FsPubG Pt ℓ).Range q') =
                BitCodec.encode gq ++ outBits ∧
              InvPost x fuel₂' snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
            R.handlePostP tPost (ansBudgetSum bPrim ansSlot) snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
            R.handlePostP tPost Q_post snap (BitCodec.encode gq)) ∧
      (∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre x fuel₁ snap → ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R.chDoneP tCD
          Q_cd.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ snap' => InvFin x snap') snap [b] ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
          (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
          R.chDoneP tCD (ansBudgetSum bPrim ansSlot) snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
          R.chDoneP tCD Q_cd snap [b]) ∧
      (∀ (fuel₂ : ℕ) (snap : RAMSnapshot R.r), InvPost x fuel₂ snap → InvFin x snap) ∧
      (∀ (snap : RAMSnapshot R.r), InvFin x snap → ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R.finishP tFin
          Q_fin.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap [b] ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
          (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
          R.finishP tFin (ansBudgetSum bPrim ansSlot) snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
          R.finishP tFin Q_fin snap [b])) :
    s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl R bPrim :=
  ⟨sessAdv2Spec_hQOutSem_of_qGame_le
      (Q_init := Q_init) (Q_pre := Q_pre) (Q_res := Q_res)
      (Q_post := Q_post) (Q_cd := Q_cd) (Q_fin := Q_fin)
      htInit htPre htRes htPost htCD htFin hQGSum
      (fun x hx4 => by
        obtain ⟨hI, hPr, hPo, hCD, hPF, hFn⟩ := hExec x hx4
        exact ⟨⟨hI.1, hI.2.2⟩,
          fun f1 sn hinv gq hp hlen =>
            let h := hPr f1 sn hinv gq hp hlen
            ⟨ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
              (fun outBits snap' hout => by
                cases outBits with
                | nil => exact hout
                | cons b rest =>
                    cases b
                    · exact hout
                    · exact ⟨hout.1, hout.2.2⟩) h.1,
             h.2.2⟩,
          fun f2 sn hinv gq hp hlen =>
            let h := hPo f2 sn hinv gq hp hlen
            ⟨h.1, h.2.2⟩,
          fun f1 sn hinv b =>
            let h := hCD f1 sn hinv b
            ⟨h.1, h.2.2⟩,
          hPF,
          fun sn hinv b =>
            let h := hFn sn hinv b
            ⟨h.1, h.2.2⟩⟩),
   ⟨tInit, tPre, tRes, tPost, tCD, tFin,
    Q_init, Q_pre, Q_res, Q_post, Q_cd, Q_fin,
    InvPre, InvPost, InvFin,
    htInit, htPre, htRes, htPost, htCD, htFin,
    hTime, hQPrim, hQG_I, hQG_P, hQG_R, hQG_O, hQG_C, hQG_F,
    hBW_I, hBW_P, hBW_R, hBW_O, hBW_C, hBW_F, hWEx, hExec⟩⟩


private theorem adv2_RL_wrap_phases {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [.unit] (.prod .unit (HybStT ℓ Pt)))
    (cP : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt))
            (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool] .unit)
    (cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool) :
    let R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      { σ := HybStT ℓ Pt, π := .unit,
        init := cI, handlePre := cP, chDone := cC,
        resume := cR, handlePost := cO, finish := cF }
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    RL.init = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren2 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cI)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) ∧
    RL.handlePre = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cP)))
        (.caseSum .v0
          (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
          (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) ∧
    RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cC))))) ∧
    RL.resume = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0
          (Comp.renameM (ren4 (a := HybStT ℓ Pt) (b := .unit) (c := .unit) (d := IdsT ℓ Pt))
            (elimDynComp (pureOpLiftFs ℓ Pt C encT) cR)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) ∧
    RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cO)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ∧
    RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0
        (Comp.renameM (ren4 (a := HybStT ℓ Pt) (b := .bool) (c := .unit) (d := IdsT ℓ Pt))
          (elimDynComp (pureOpLiftFs ℓ Pt C encT) cF)))))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem adv2_liftP_elimDyn_transfer {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w)
    (idA idB : IdentityKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hno : noLIdsC c = true)
    (ρ_st : Env Γ) (ρ_dyn : Env Δ)
    (hren : ∀ ⦃u⦄ (v : Var (Γ ++ [IdsT ℓ Pt]) u),
      ρ_dyn.get (ren v) = (appendEnv ρ_st (.cons (idA, idB) .nil)).get v) :
    (compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) ρ_st →
     compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren (elimDynComp (pureOpLiftFs ℓ Pt C encT) c))) ρ_dyn) ∧
    gsupp (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren (elimDynComp (pureOpLiftFs ℓ Pt C encT) c))) ρ_dyn) =
    gsupp (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) ρ_st) ∧
    exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC
        (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
        (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode)
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren (elimDynComp (pureOpLiftFs ℓ Pt C encT) c))) ρ_dyn ≤
    exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC
        (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
        (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode)
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) ρ_st := by
  have h := fsSlot_lift_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren c hno ρ_st ρ_dyn hren
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem adv2_hQok {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (t : (FsPubG Pt ℓ).Domain) (htQ : sessPubQPred ℓ n_red t) :
    InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
    ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧
    66 * (BitCodec.encode t).length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤
      fsOtherTD ℓ n_red - 108 := by
  have hw192 : w ≤ 192 := hWin.2
  have htP := sessPubQPred_to_pubQIn hWin htQ
  have hbs := sessPubQPred_encode_le htQ
  have hin := inOK_fsHB_of_le hWin hℓ hW hbs
  have hlay_eq : layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt (fsRatchetQL ℓ Pt) (adm_noTbl _ fsRatchetQL_adm))
      (fsRatchetQLOfQ t) = BitCodec.encode t := fsRatchetQL_layEnc t
  have hvf : ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) :=
    valFitsW_of_layEnc_flat (fsRatchetQL ℓ Pt) _ (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt))
      (fsRatchetQLOfQ t) (by rw [hlay_eq]; exact hin.1) (natLeavesFit_fsRatchetQLOfQ t htP.2.2)
  have hdc := flatDesConst_fsRatchetQL_le (ℓ := ℓ) (Pt := Pt)
  refine ⟨hin, hvf, ?_⟩
  dsimp only [sessQueryMaxPub, fsOtherTD] at hbs ⊢
  omega

private theorem adv2_val_rIn {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (idA idB : IdentityKey) (hx_len : (BitCodec.encode ((idA, idB), ())).length ≤ 4096) :
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) ∧
    ValFitsW w (aEnc ℓ Pt) rIn ((idA, idB), ()) ∧
    BitCodec.encode ((idA, idB), ()) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn rfl)) ((idA, idB), ()) ∧
    66 * (BitCodec.encode ((idA, idB), ())).length + flatDesConst rIn + w + 16 ≤ 2 ^ 20 - 4 ∧
    InOK w (fsHB ℓ n_red) (BitCodec.encode ((idA, idB), ())) := by
  intro rIn
  have hw192 : w ≤ 192 := hWin.2
  have hlay_x : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn rfl)) ((idA, idB), ()) =
      BitCodec.encode ((idA, idB), ()) :=
    (sLayPt_layEnc_eq_sLay rIn (adm_noTbl rIn rfl) ((idA, idB), ())).trans
      (sLay_layEnc rIn (adm_noTbl rIn rfl) ((idA, idB), ()))
  have hin_x : InOK w (fsHB ℓ n_red) (BitCodec.encode ((idA, idB), ())) :=
    inOK_fsHB_of_le hWin hℓ hW
      (hx_len.trans (show 4096 ≤ sessQueryMaxPub ℓ n_red by
        clear * -; dsimp only [sessQueryMaxPub]; omega))
  have hlen_split : (BitCodec.encode idA).length + (BitCodec.encode idB).length ≤ 4096 := by
    have hx_len' : ((BitCodec.encode idA ++ BitCodec.encode idB) ++ BitCodec.encode ()).length ≤ 4096 :=
      hx_len
    rw [List.length_append, List.length_append] at hx_len'; omega
  have hfitA : Fits w ((aEnc ℓ Pt) .idKey idA).length :=
    fits_of_lt_2pow64 hWin (by change (BitCodec.encode idA).length < 2 ^ 64; omega)
  have hfitB : Fits w ((aEnc ℓ Pt) .idKey idB).length :=
    fits_of_lt_2pow64 hWin (by change (BitCodec.encode idB).length < 2 ^ 64; omega)
  have hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := ⟨hfitA, hfitB⟩
  have hdc_x : flatDesConst rIn ≤ 1024 := Nat.le_of_ble_eq_true rfl
  exact ⟨hvIds, ⟨hvIds, trivial⟩, hlay_x.symm, by clear * - hx_len hdc_x hw192; omega, hin_x⟩

private theorem adv2_inst_lift_phases {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (idA idB : IdentityKey) (la isAuth : Bool) :
    let R_ext := adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth
    let RL_st := adv2_RL_st (Pt := Pt) (ℓ := ℓ) C encT hw0 idA idB q la isAuth
    Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.init))) = RL_st.init ∧
    Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.handlePre))) = RL_st.handlePre ∧
    Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.chDone))) = RL_st.chDone ∧
    Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.resume))) = RL_st.resume ∧
    Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.handlePost))) = RL_st.handlePost ∧
    Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
      (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB R_ext.finish))) = RL_st.finish := by
  intro R_ext RL_st
  let qF := fsQ q
  let idOf := idsOf idA idB
  let mSlot := if la then qF + (maxForwardJumps + 1) else qF
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  let R_st_atom := adv2_R_st_atom (Pt := Pt) (ℓ := ℓ) C encT idA idB q la isAuth
  have hInstEq : instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext = R_st_atom := by
    dsimp only [R_ext]
    rw [← adv2_R_ext_eq (q := q) hℓ C encT la isAuth]
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte, R_st_atom, adv2_R_st_atom]
      refine (dynFsMultiRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB qF la).trans
        ((ite_pos_local hℓ _ _).trans ?_)
      exact (compilePureTwoStageRed_with_finish _ _ P0 P0.finish).symm
    · simp only [↓reduceIte, R_st_atom, adv2_R_st_atom]
      refine (dynFsMultiRedAuthExt_inst_fs (Pt := Pt) ℓ C encT idA idB qF la).trans
        ((ite_pos_local hℓ _ _).trans ?_)
      exact (fsMultiRedAuthAtomic_eq_with_finish C encT idOf qF la).trans
        (compilePureTwoStageRed_with_finish _ _ P0 Pa.finish).symm
  obtain ⟨hI, hP, hC, hR, hO, hF⟩ :=
    twoStageRed_mk_eq_phases (σ := HybStT ℓ Pt) (π := .unit)
      (i₂ := R_st_atom.init) (p₂ := R_st_atom.handlePre) (cd₂ := R_st_atom.chDone)
      (r₂ := R_st_atom.resume) (po₂ := R_st_atom.handlePost) (f₂ := R_st_atom.finish) hInstEq
  have hPhEqA := fsLiftRest2_reSampR2_phases_eq C encT hw0 R_st_atom
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hI]; exact hPhEqA.1.symm
  · rw [hP]; exact hPhEqA.2.1.symm
  · rw [hC]; exact hPhEqA.2.2.1.symm
  · rw [hR]; exact hPhEqA.2.2.2.1.symm
  · rw [hO]; exact hPhEqA.2.2.2.2.1.symm
  · rw [hF]; exact hPhEqA.2.2.2.2.2.symm


private theorem adv2_staticX_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (hWin : RAMWordWindow w)
    {Δ' u' P' Q' B'}
    (c : Comp (HOps0 C ℓ encT (idsOf idA idB))
      ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Δ' u')
    (hok : hybCompOK (idsOf idA idB) (slotLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red)
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) (pos_of_ramWordWindow hWin))
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) (pos_of_ramWordWindow hWin))
      P' c Q' B')
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ'))
    (hP : P' ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    let hw0 := pos_of_ramWordWindow hWin
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT (idsOf idA idB) K _
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
        (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
        (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode)
      (K.liftC (compilePureComp MB c)) ρ ≤ B' := by
  have hw0 := pos_of_ramWordWindow hWin
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT (idsOf idA idB) K _ sampL queryM
  have hdyn := hok.dyn ρ hP hρ
  obtain ⟨X0, hX0, hle0⟩ := compXB_le_dynX_of_fsOpB hWin.1 K.A K.hfin K.EC
    (K.liftC (compilePureComp MB c))
    (compOps_liftC_slot_local (n_red := n_red) C encT (idsOf idA idB) hw0 c)
  exact (exactXSum_le_of_compXBSum (CompXBSum.of_compXB hX0) ρ).trans ((hle0 ρ).trans hdyn)

private theorem adv2_mkQBound {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    ∀ ⦃Γ t β⦄ (p : RAMProgram numRegs) (fuel : ℕ)
      (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_slot Γ t) (ρ : Env Γ)
      (mapOut : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
      (qs : PhaseQSpec),
      qs.bPrimWords = 512 →
      QueriesIn (fun g : I_slot.Tag => g.isLeft = true) cm →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mapOut Rel →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => wP qy.1) (wireEval cm ρ) qs.qPrim →
      WCost (fun qy y => A qy.1 qy.2 y)
        (fun qy => wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (e.toQ qy))
        (wireEval cm ρ) qs.wPrimExtra →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => wG qy.1) (wireEval cm ρ) qs.qGame →
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot p fuel qs snap bs := by
  intro hI _ _ I_slot e A wP wG Γ t β p fuel snap bs cm ρ mapOut Rel qs hbw hU hOKG hWP hWEx hWG
  let bSum := ansBudgetSum bPrim ansSlot
  let P_short := ShortAnsAt (wireSpec I_slot) (bSum ∘ e.toQ)
  have hPA_left : ∀ g x' y', g.isLeft = true → P_short ⟨g, x'⟩ y' → A g x' y' :=
    slotShortAns_to_fsSlotPadA C encT hw0 hbCap hSlotCap
  unfold StagePhaseQBound
  rw [hbw, splitQWithin_restrictAnsAt_iff_wCost3]
  have hQfit : compQFit A (fun g _ => g.isLeft = true) cm ρ :=
    compQFit_of_queriesIn I_slot cm ρ hU
  refine ⟨?_, ?_, ?_⟩
  · exact wCost_evalRAMPhase_wireIso e bSum wtStagePrim w p fuel snap bs
      (fun qy => wtStagePrim (e.toQ qy)) (fun _ _ => le_rfl) qs.qPrim
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true)
        p fuel snap bs cm ρ mapOut Rel hOKG P_short
        (fun g x' y' hg hp => hPA_left g x' y' hg hp) hQfit _ qs.qPrim
        (by
          have hle : ∀ qy : (wireSpec I_slot).Domain,
              wtStagePrim (Prim := sessPrimSpec ℓ Pt) (G := SlotG Pt ℓ) (e.toQ qy) ≤ wP qy.1 := by
            rintro ⟨(⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r, x'⟩
            · rcases op with _ | (⟨⟩ | symOp)
              · exact nomatch ho
              · exact le_rfl
              · cases symOp <;> exact le_rfl
            · exact nomatch hs
            · exact le_rfl
            · dsimp only [wP, wTagPrim]
              rcases e.toQ ⟨.inr r, x'⟩ with _ | _ <;> (dsimp only [wtStagePrim]; omega)
          generalize wireEval cm ρ = oa at hWP
          generalize qs.qPrim = B0 at hWP
          induction oa using OracleComp.inductionOn generalizing B0 with
          | pure _ => simp [WCost]
          | query_bind t mx ih =>
              simp only [WCost, OracleComp.construct_query_bind] at hWP ⊢
              rcases t with u | qy
              · exact fun v => ih v B0 (hWP v)
              · have h1 := hle qy
                exact ⟨by omega, fun y hy => wCost_mono (ih y (B0 - wP qy.1) (hWP.2 y hy)) (by omega)⟩))
  · exact wCost_evalRAMPhase_wireIso e bSum (wtStageExtra w bPrim 512) w p fuel snap bs
      (fun qy => wtStageExtra w bPrim 512 (e.toQ qy)) (fun _ _ => le_rfl) qs.wPrimExtra
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true)
        p fuel snap bs cm ρ mapOut Rel hOKG P_short
        (fun g x' y' hg hp => hPA_left g x' y' hg hp) hQfit _ qs.wPrimExtra hWEx)
  · exact wCost_evalRAMPhase_wireIso e bSum wtStageGame w p fuel snap bs
      (fun qy => wtStageGame (e.toQ qy)) (fun _ _ => le_rfl) qs.qGame
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true)
        p fuel snap bs cm ρ mapOut Rel hOKG P_short
        (fun g x' y' hg hp => hPA_left g x' y' hg hp) hQfit _ qs.qGame
        (by
          have hle : ∀ qy : (wireSpec I_slot).Domain,
              wtStageGame (Prim := sessPrimSpec ℓ Pt) (G := SlotG Pt ℓ) (e.toQ qy) ≤ wG qy.1 := by
            rintro ⟨(⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r, x'⟩
            · rcases op with _ | (⟨⟩ | symOp)
              · exact nomatch ho
              · exact le_rfl
              · cases symOp <;> exact le_rfl
            · exact nomatch hs
            · exact le_rfl
            · dsimp only [wG, wTagGame]
              rcases e.toQ ⟨.inr r, x'⟩ with _ | _ <;> (dsimp only [wtStageGame]; omega)
          generalize wireEval cm ρ = oa at hWG
          generalize qs.qGame = B0 at hWG
          induction oa using OracleComp.inductionOn generalizing B0 with
          | pure _ => simp [WCost]
          | query_bind t mx ih =>
              simp only [WCost, OracleComp.construct_query_bind] at hWG ⊢
              rcases t with u | qy
              · exact fun v => ih v B0 (hWG v)
              · have h1 := hle qy
                exact ⟨by omega, fun y hy => wCost_mono (ih y (B0 - wG qy.1) (hWG.2 y hy)) (by omega)⟩))

/-- Static-phase bridge returning existential opaque static phases `sI..sF` (mirrors `CoinClose`'s
`s2TwoStage_coin_static_bridge`), so `core_body` and `exec_*` NEVER see `adv2_RL_st` or `multiRedProg`! -/
private theorem s2TwoStage_advCore_staticBridge {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (la isAuth : Bool)
    (cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [.unit] (.prod .unit (HybStT ℓ Pt)))
    (cP : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool] .unit)
    (cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool)
    (hR_ext_dyn :
      ({ σ := HybStT ℓ Pt, π := .unit,
         init := cI, handlePre := cP, chDone := cC,
         resume := cR, handlePost := cO, finish := cF } :
        TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
          (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool) =
      adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth)
    (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let qF := fsQ q
    let xM := fsOtherXMax ℓ n_red q
    let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    ∃ (sI : Comp (atomicFsOps ℓ Pt C encT) I_slot [.unit] (.prod .unit (HybStT ℓ Pt)))
      (sP : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
        (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
      (sC : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, .bool] .unit)
      (sR : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, .unit, .unit]
        (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
      (sO : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
        (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
      (sF : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, .bool, .unit] .bool),
      let RL_st : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
          (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
        { σ := HybStT ℓ Pt, π := .unit,
          init := sI, handlePre := sP, chDone := sC,
          resume := sR, handlePost := sO, finish := sF }
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cI) = sI ∧
       adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cP) = sP ∧
       adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cC) = sC ∧
       adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cR) = sR ∧
       adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cO) = sO ∧
       adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cF) = sF) ∧
      (K.ok (fun ρ => ρ = .cons () .nil) sI
        (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
          HybHsOK ℓ maxForwardJumps qF 0 y.2.1 ∧ HybSlotOK y.2.2) xM ∧
       (∀ k t s, PubQIn Pt ℓ w n_red t → k < qF →
         HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
         K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) sP
           (fun _ y => HybPrePost maxForwardJumps qF k t y)
           (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47))) ∧
       (∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) sC (fun _ _ => True) 0) ∧
       (∀ t pv s y, PubQIn Pt ℓ w n_red t →
         HybReachP ℓ w maxForwardJumps qF Pt t pv s →
         K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) sR
           (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qF v.1) xM) ∧
       (∀ s t, K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) sO
         (fun _ v => v.1 = .inl none) 0) ∧
       (∀ s b y, K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) sF (fun _ _ => True) 0) ∧
       ReachOK2QYT RL_st A (PubQIn Pt ℓ w n_red) (fun _ : Unit => True)
         (HybReach1 ℓ w maxForwardJumps qF Pt) (HybReach2 ℓ w Pt)
         (HybReachP ℓ w maxForwardJumps qF Pt) qF qF ()) ∧
      (exactXSum A E EC sI (.cons () .nil) ≤ 2 ^ 20 ∧
       (∀ k t s, sessPubQPred ℓ n_red t → k < qF →
         HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
         exactXSum A E EC sP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤
           advXP_tight ℓ n_red q ∧
         WireQDom I_slot A Q_dom
           (wireEval sP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)))) ∧
       (∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s →
         exactXSum A E EC sC (.cons s (.cons b .nil)) ≤ 0) ∧
       (∀ t pv s, HybReachP ℓ w maxForwardJumps qF Pt t pv s →
         exactXSum A E EC sR (.cons s (.cons pv (.cons () .nil))) ≤ advXR_tight q) ∧
       (∀ s t, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s → PubQIn Pt ℓ w n_red t →
         exactXSum A E EC sO (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ 0) ∧
       (∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s →
         exactXSum A E EC sF (.cons s (.cons b (.cons () .nil))) ≤ 0)) := by
  intro hw0 I_slot A E EC K qF xM Q_dom
  let RL0 := adv2_RL_st (Pt := Pt) (ℓ := ℓ) C encT hw0 idA idB q la isAuth
  let R_adv := adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth
  obtain ⟨hcI, hcP, hcC, hcR, hcO, hcF⟩ :=
    twoStageRed_mk_eq_phases (σ := HybStT ℓ Pt) (π := .unit)
      (i₂ := R_adv.init) (p₂ := R_adv.handlePre) (cd₂ := R_adv.chDone)
      (r₂ := R_adv.resume) (po₂ := R_adv.handlePost) (f₂ := R_adv.finish) hR_ext_dyn
  have hInst := adv2_inst_lift_phases (q := q) hℓ C encT hw0 idA idB la isAuth
  have hStatic := s2TwoStage_advCore_staticOK (n_red := n_red) (qep := qep) (q := q)
    hWin hPtF hℓ hq32 hW C encT idA idB la isAuth
  have hRL_st_eq := adv2_RL_st_phases (ℓ := ℓ) (n_red := n_red) C encT hw0 idA idB q la isAuth
  let idOf := idsOf idA idB
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let mSlot := if la then qF + (maxForwardJumps + 1) else qF
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  have hqR32 : qF < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  refine ⟨RL0.init, RL0.handlePre, RL0.chDone, RL0.resume, RL0.handlePost, RL0.finish,
    ?_, hStatic, ?_⟩
  · rw [hcI, hcP, hcC, hcR, hcO, hcF]
    exact hInst
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · let ρ_I_st : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ([.unit] : List (Ty (HSig0 Pt ℓ)))) :=
        .cons () .nil
      refine le_of_eq_of_le (congrArg (fun c => exactXSum A E EC c ρ_I_st) hRL_st_eq.1) ?_
      have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
      have hInitX0 : hybCompOK idOf K sampL queryM
          (fun ρ => ρ = ρ_I_st) P0.init (fun _ _ => True) (2 ^ 20) := by
        dsimp only [P0, multiRedProg]
        apply hybCompOK_weaken_B_local idOf K sampL queryM
        · exact liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
            (Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_sampleBool_hyb_ok
              idOf K sampL queryM _)
            (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
              (fun _ _ _ => ⟨trivial,
                ⟨⟨⟨⟨⟨trivial, hFit0⟩, ⟨trivial, hFit0⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
                  ⟨⟨trivial, trivial⟩, ⟨⟨hFit0, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
                  trivial⟩⟩)
              (fun _ _ _ => trivial))
        · decide
      exact adv2_staticX_le (n_red := n_red) C encT idA idB hWin P0.init hInitX0 ρ_I_st rfl
        ⟨trivial, trivial⟩
    · intro k t s htQ hk hR1
      refine ⟨?_, ?_⟩
      · refine le_of_eq_of_le
          (congrArg (fun c => exactXSum A E EC c (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)))
            hRL_st_eq.2.1) ?_
        exact adv2_static_handlePre_exactXSum_le hWin hPtF hℓ hq32 hW C encT idA idB la
          k t s htQ hk hR1
      · refine (congrArg (fun c => WireQDom I_slot A Q_dom
          (wireEval c (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)))) hRL_st_eq.2.1).mpr ?_
        exact adv2_static_handlePre_wireQDom hWin hq32 C encT idA idB la k t s htQ hk hR1
    · intro s b hs_fit
      let ρ_C_st : Env [HybStT ℓ Pt, .bool] := .cons s (.cons b .nil)
      refine le_of_eq_of_le (congrArg (fun c => exactXSum A E EC c ρ_C_st) hRL_st_eq.2.2.1) ?_
      exact adv2_staticX_le (n_red := n_red) C encT idA idB hWin P0.chDone
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM (Q := fun _ _ => True)
          (e := (.unit : Expr (HOps0 C ℓ encT idOf) [stTy, .bool] .unit))
          rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        ρ_C_st rfl ⟨hs_fit, trivial, trivial⟩
    · intro t pv s hReachP
      let ρ_R_st : Env [HybStT ℓ Pt, .unit, .unit] := .cons s (.cons pv (.cons () .nil))
      have hs_fit := hReachP.2.1
      refine le_of_eq_of_le (congrArg (fun c => exactXSum A E EC c ρ_R_st) hRL_st_eq.2.2.2.1) ?_
      obtain ⟨⟨_, rfl⟩, _, hHs, hSl⟩ := hReachP
      have hHsQ : HybHsOK ℓ maxForwardJumps qF qF s.1 := by simpa using hHs
      exact (adv2_staticX_le (n_red := n_red) C encT idA idB hWin P0.resume
        (corruptReceiverResumeBody_ok idOf K sampL queryM hWin hℓ hW maxForwardJumps qF la
          le_rfl hqR32 (Γ := [.unit, .unit]))
        ρ_R_st ⟨hHsQ, hSl⟩ ⟨hs_fit, trivial, trivial, trivial⟩).trans
        (by have hmj : maxForwardJumps = 25000 := rfl; dsimp only [advXR_tight, qF]; rw [hmj]; omega)
    · intro s t hs_fit htP
      let qv := (fsaeadRatchetCodec ℓ Pt).qenc t
      let ρ_O_st : Env [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] := .cons s (.cons qv .nil)
      have hqv_fit : ValFitsW w (aEnc ℓ Pt) (fsaeadRatchetCodec ℓ Pt).Q qv :=
        valFitsW_qenc_of_pubQIn hWin hℓ hW htP
      refine le_of_eq_of_le (congrArg (fun c => exactXSum A E EC c ρ_O_st) hRL_st_eq.2.2.2.2.1) ?_
      exact adv2_staticX_le (n_red := n_red) C encT idA idB hWin P0.handlePost
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM
          (e := (.pair (.inl .none) .v0 :
            Expr (HOps0 C ℓ encT idOf) [stTy, ratchetQ] (.prod ratchetR stTy)))
          rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl))
        ρ_O_st rfl ⟨hs_fit, hqv_fit, trivial⟩
    · intro s b hs_fit
      let ρ_F_st : Env [HybStT ℓ Pt, .bool, .unit] := .cons s (.cons b (.cons () .nil))
      refine le_of_eq_of_le (congrArg (fun c => exactXSum A E EC c ρ_F_st) hRL_st_eq.2.2.2.2.2) ?_
      cases isAuth
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact adv2_staticX_le (n_red := n_red) C encT idA idB hWin P0.finish
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM (Q := fun _ _ => True)
            (e := ((Expr.bool la).ite (hsLf (.fst .v0))
              (orE (beqBoolE (hsB (.fst .v0)) .v1) (hsWin (.fst .v0))) :
              Expr (HOps0 C ℓ encT idOf) [stTy, .bool, .unit] .bool)) rfl
            (fun _ _ _ => by
              simp only [Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW, ite_self, and_self])
            (fun _ _ _ => trivial))
          ρ_F_st rfl ⟨hs_fit, trivial, trivial, trivial⟩
      · simp only [↓reduceIte]
        exact adv2_staticX_le (n_red := n_red) C encT idA idB hWin Pa.finish
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM (Q := fun _ _ => True)
            (e := (.var (.succ .zero) :
              Expr (HOps0 C ℓ encT idOf) [stTy, .bool, .unit] .bool)) rfl
            (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          ρ_F_st rfl ⟨hs_fit, trivial, trivial, trivial⟩

set_option maxHeartbeats 800000 in
/-- Abstract-`RL` Phase 2 (`handlePre` + inline `resume`) per-input closer (zero `adv2_RL` unfolding). -/

private theorem s2TwoStage_advCore_exec_preRes {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotPos : ∀ gq, 1 ≤ ansSlot gq)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (idA idB : IdentityKey)
    (cP : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (rlI : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlP : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))))
    (rlC : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] .unit)
    (rlR : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlO : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlF : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] .bool)
    (sI : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.unit] (.prod .unit (HybStT ℓ Pt)))
    (sP : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (sC : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .bool] .unit)
    (sR : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (sO : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (sF : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .bool, .unit] .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit,
        init := rlI, handlePre := rlP, chDone := rlC,
        resume := rlR, handlePost := rlO, finish := rlF }
    let RL_st : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      { σ := HybStT ℓ Pt, π := .unit,
        init := sI, handlePre := sP, chDone := sC,
        resume := sR, handlePost := sO, finish := sF }
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let xM := fsOtherXMax ℓ n_red q
    let xI_t : ℕ := 2 ^ 20
    let xR_t : ℕ := advXR_tight q
    let xP_t := advXP_tight ℓ n_red q
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    let qF := fsQ q
    let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let Q_zero : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := 0 }
    let Q_pre : PhaseQSpec :=
      { qPrim := RL.handlePre.queries wP (fun _ => 0)
        qGame := 1
        bPrimWords := 512
        wPrimExtra := xP_t / 1024 }
    let Q_res : PhaseQSpec :=
      if qF = 0 then Q_zero
      else
        { qPrim := RL.resume.queries wP (fun _ => 0)
          qGame := 0
          bPrimWords := 512
          wPrimExtra := xR_t / 1024 }
    let Δ := fsRatchetDelta ℓ n_red q
    let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
    let InvPre : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₁ sn =>
        fuel₁ ≤ qF ∧
        ∃ s : (HybStT ℓ Pt).denote,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁ + qF + 1) sn (s, x.1) ∧
          HybReach1 ℓ w maxForwardJumps qF Pt fuel₁ s ∧
          ∀ a ∈ sn.touched, a < B_rc2
    let InvPost : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₂ sn =>
        fuel₂ ≤ qF ∧
        ∃ s : (HybStT ℓ Pt).denote,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ sn (s, x.1) ∧
          HybReach2 ℓ w Pt fuel₂ s ∧
          ∀ a ∈ sn.touched, a < B_rc2
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let P_short := ShortAnsAt (wireSpec I_slot) (ansBudgetSum bPrim ansSlot ∘ e.toQ)
    let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    let qBufOK := stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    (BitCodec.encode ((idA, idB), ())).length ≤ 4096 →
    noLIdsC cP → noLIdsC cR →
    rlP = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cP)))
        (.caseSum .v0
          (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
          (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) →
    rlR = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren4 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cR)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) →
    adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cP) = RL_st.handlePre →
    adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cR) = RL_st.resume →
    ccP.tD + (35 * RL.handlePre.cost + xP_t) + 2 ≤ Δ →
    ccR.tD + (35 * RL.resume.cost + xR_t) ≤ Δ →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre) →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume) →
    RL.handlePre.queries wG (fun _ => 0) ≤ 1 →
    RL.resume.queries wG (fun _ => 0) = 0 →
    RedGenOK2HTSum P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_slot.Tag => g.isLeft = true) RL →
    (∀ k t s, PubQIn Pt ℓ w n_red t → k < qF →
      HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL_st.handlePre
        (fun _ y => HybPrePost maxForwardJumps qF k t y)
        (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47))) →
    (∀ t pv s y, PubQIn Pt ℓ w n_red t →
      HybReachP ℓ w maxForwardJumps qF Pt t pv s →
      K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL_st.resume
        (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qF v.1) xM) →
    ReachOK2QYT RL_st A (PubQIn Pt ℓ w n_red) (fun _ : Unit => True)
      (HybReach1 ℓ w maxForwardJumps qF Pt) (HybReach2 ℓ w Pt)
      (HybReachP ℓ w maxForwardJumps qF Pt) qF qF () →
    (∀ k t s, sessPubQPred ℓ n_red t → k < qF →
      HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
      exactXSum A E EC RL_st.handlePre (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ xP_t ∧
      WireQDom I_slot A Q_dom
        (wireEval RL_st.handlePre (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)))) →
    (∀ t pv s, HybReachP ℓ w maxForwardJumps qF Pt t pv s →
      exactXSum A E EC RL_st.resume (.cons s (.cons pv (.cons () .nil))) ≤ xR_t) →
    ∀ (fuel₁' : ℕ) (snap : RAMSnapshot numRegs), InvPre ((idA, idB), ()) (fuel₁' + 1) snap →
      ∀ gq : (FsPubG Pt ℓ).Domain,
        sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.handlePreP R_tight.tPre
          Q_pre.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            match outBits with
            | true :: _ =>
                RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.resumeP R_tight.tRes
                  Q_res.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot)
                  (fun s => ∀ a ∈ s, a < bankSz w)
                  (fun respBits snap₁ =>
                    respBits.length ≤ sessPubAnsCap ℓ q gq ∧
                    BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ :
                        Σ q', (FsPubG Pt ℓ).Range q') =
                      BitCodec.encode gq ++ respBits ∧
                    InvPost ((idA, idB), ()) qF snap₁)
                  snap' [] ∧
                RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK
                  R_tight.resumeP R_tight.tRes (ansBudgetSum bPrim ansSlot) snap' [] ∧
                StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
                  R_tight.resumeP R_tight.tRes Q_res snap' []
            | false :: respBits =>
                respBits.length ≤ sessPubAnsCap ℓ q gq ∧
                BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ :
                    Σ q', (FsPubG Pt ℓ).Range q') =
                  BitCodec.encode gq ++ respBits ∧
                InvPre ((idA, idB), ()) fuel₁' snap'
            | [] =>
                ([] : List Bool).length ≤ sessPubAnsCap ℓ q gq ∧
                BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq []⟩ :
                    Σ q', (FsPubG Pt ℓ).Range q') =
                  BitCodec.encode gq ∧
                InvPre ((idA, idB), ()) fuel₁' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK
          R_tight.handlePreP R_tight.tPre (ansBudgetSum bPrim ansSlot) snap (BitCodec.encode gq) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
          R_tight.handlePreP R_tight.tPre Q_pre snap (BitCodec.encode gq) := by
  intro hw0 hI _ _ I_slot e A E EC rIn hrIn RL RL_st ccI ccP ccC ccR ccO ccF xM xI_t xR_t xP_t
    rc_tight R_tight qF wP wG Q_zero Q_pre Q_res Δ B_rc2 InvPre InvPost K P_short Q_dom qBufOK
    hx_len hNoLIdsP hNoLIdsR hWrapP hWrapR hStPreEq hStResEq hΔP hΔR hLP hLR hGameQ_pre hGameQ_res
    hGenHT hOpsRL hU_RL hPreOK hResOK hReach hStXP_QD hStXR_all
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW
  have hcapS := fits_fsSlotAnsCap hWin hℓ hW
  let bSum := ansBudgetSum bPrim ansSlot
  have hXPSum := compXBSum_exactXSum K.hfin E EC RL.handlePre
  have hXRSum := compXBSum_exactXSum K.hfin E EC RL.resume
  have hscOK := fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0)
    (qc := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    (ac := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI) (M := RAMMacros.none) hw64 A
  have hqcCanon := s2TwoStage_slotOtccaQC_canonOn (n := n_red) C encT hw0 hw64 hw192 hLaw hPtEq
    hcapP hcapS P_short Q_dom qBufOK (s2TwoStage_slotQDom_qBufOK C encT hw0 (sessSlotQPred ℓ n_red))
  have hCanonP := s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXPSum hOpsRL.2.1 hU_RL.handlePre
  have hCanonR := s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXRSum hOpsRL.2.2.2.1 hU_RL.resume
  have hPA_left := slotShortAns_to_fsSlotPadA (n_red := n_red) C encT hw0 hbCap hSlotCap
  have hNE := shortAnsNonemptyAt_sessPrim_slot_sum
    (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans hk) hbMin hSlotPos
  have hQok := adv2_hQok (Pt := Pt) hWin hℓ hW
  have mkQBound := adv2_mkQBound (n_red := n_red) C encT hw0 ansSlot hSlotCap bPrim hbCap
  have hXQ1024 := mul_1024_wtExtra_le_slotOtccaQC_XQ C encT hw0 hw64 hbCap
  have hvIds := (adv2_val_rIn (Pt := Pt) hWin hℓ hW idA idB hx_len).1
  have hRunResume : ∀ (gq : (FsPubG Pt ℓ).Domain) (_ : PubQIn Pt ℓ w n_red gq) (hqF_ne : qF ≠ 0)
      (snap' : RAMSnapshot numRegs) (pv : Unit) (s' : (HybStT ℓ Pt).denote),
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) (.prod RL.π RL.σ) (qF + 1) snap' (pv, (s', (idA, idB))) →
      HybReachP ℓ w maxForwardJumps qF Pt gq pv s' →
      (∀ a ∈ snap'.touched, a < B_rc2) →
      RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.resumeP R_tight.tRes
        Q_res.qTotal (bankSz w) bSum (fun s => ∀ a ∈ s, a < bankSz w)
        (fun respBits snap₁ =>
          respBits.length ≤ sessPubAnsCap ℓ q gq ∧
          BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
            BitCodec.encode gq ++ respBits ∧
          InvPost ((idA, idB), ()) qF snap₁) snap' [] ∧
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.resumeP R_tight.tRes bSum snap' [] ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.resumeP R_tight.tRes Q_res snap' [] := by
    intro gq htP hqF_ne snap' pv s' hinvR hReachP htchR
    let ρ_R : Env [RL.σ, RL.π, .unit] := .cons (s', (idA, idB)) (.cons pv (.cons () .nil))
    let ρ_R_st : Env [HybStT ℓ Pt, .unit, .unit] := .cons s' (.cons pv (.cons () .nil))
    have hEnvR_st : EnvFitsW w (aEnc ℓ Pt) ρ_R_st := ⟨hReachP.2.1, trivial, trivial, trivial⟩
    have hResOK_at := hResOK gq pv s' () htP hReachP
    let ρ_R_dyn : Env (HybStT ℓ Pt :: .unit :: .unit :: IdsT ℓ Pt :: [RL.σ, RL.π, .unit]) :=
      Env.cons s' (.cons pv (.cons () (.cons (idA, idB) ρ_R)))
    have hTrR := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren4
      cR hNoLIdsR ρ_R_st ρ_R_dyn (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
    rw [hStResEq] at hTrR
    let coreR := adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM (ren4 (Γ := [RL.σ, RL.π, .unit])) (elimDynComp (pureOpLiftFs ℓ Pt C encT) cR))
    have hWr := wrap2_resume (w := w) (A := A) (E := E) (EC := EC) coreR idA idB s' pv hvIds hReachP.2.1 (hTrR.1 (hResOK_at.fits ρ_R_st rfl hEnvR_st))
    have hFitsR : compFitsW w (aEnc ℓ Pt) A RL.resume ρ_R := by dsimp only [RL]; rw [hWrapR]; exact hWr.1
    have hXRLe : exactXSum A E EC RL.resume ρ_R ≤ xR_t := by
      dsimp only [RL]; rw [hWrapR]; exact hWr.2.1.le.trans (hTrR.2.2.trans (hStXR_all gq pv s' hReachP))
    have hGsuppR : ∀ z ∈ gsupp I_slot A (wireEval RL.resume ρ_R),
        ∃ v ∈ gsupp I_slot A (wireEval RL_st.resume ρ_R_st), z = (v.1, (v.2, (idA, idB))) := by
      intro z hz; dsimp only [RL] at hz; rw [hWrapR] at hz
      obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrR.2.1] at hv; exact ⟨v, hv, rfl⟩
    have hQres_tot : Q_res.qTotal = RL.resume.queries wP (fun _ => 0) := by simp [Q_res, PhaseQSpec.qTotal, hqF_ne]
    have hQres_qP : Q_res.qPrim = RL.resume.queries wP (fun _ => 0) := by simp [Q_res, hqF_ne]
    have hQres_bw : Q_res.bPrimWords = 512 := by simp [Q_res, hqF_ne]
    have hQres_wEx : Q_res.wPrimExtra = xR_t / 1024 := by simp [Q_res, hqF_ne]
    have hQres_qG : Q_res.qGame = 0 := by simp [Q_res, hqF_ne]
    have hq1_le_R : RL.resume.queries (fun _ => 1) (fun _ => 0) ≤ Q_res.qTotal := by
      rw [hQres_tot]
      calc RL.resume.queries (fun _ => 1) (fun _ => 0)
          ≤ RL.resume.queries wP (fun _ => 0) + RL.resume.queries wG (fun _ => 0) :=
            comp_queries_le_add_tags (w₀ := fun _ => 1) (w₁ := wP) (w₂ := wG) (fun g => wTag_one_le_add g) RL.resume
        _ = RL.resume.queries wP (fun _ => 0) := by rw [hGameQ_res, Nat.add_zero]
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_res hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      e bSum A Q_dom qBufOK E EC hrIn RL xI_t xP_t xR_t Q_res.qTotal (Nat.pos_of_ne_zero hqF_ne)
      snap' pv (s', (idA, idB)) (fun respBits snap₁ =>
        respBits.length ≤ sessPubAnsCap ℓ q gq ∧
        BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
          BitCodec.encode gq ++ respBits ∧
        InvPost ((idA, idB), ()) qF snap₁) hNE (fun g => g.isLeft = true) hPA_left hU_RL.resume hq1_le_R
      hLR hΔR (hGenHT.resume hXRSum) hCanonR hinvR htchR hFitsR hXRLe
      (wireQDom_of_wTagGame_zero C encT hw0 RL.resume ρ_R hGameQ_res)
      (fun z hz => by obtain ⟨v, hv, rfl⟩ := hGsuppR z hz; exact fsRatchetRTSer_tS_ok (hResOK_at.post ρ_R_st rfl hEnvR_st v hv).2)
      (fun respBits snap₁ z hz hrb hinv₁ htch₁ => by
        obtain ⟨v, hv, rfl⟩ := hGsuppR z hz
        have htag := hResOK_at.post ρ_R_st rfl hEnvR_st v hv
        rw [hrb]
        exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap_local hℓ w [] gq v.1 htag.1 htag.2,
          fsRatchetRTSer_encode_sigma_eq_local w [] gq v.1 htag.1,
          le_rfl, v.2, hinv₁, hReach.rRes gq pv s' htP hReachP () trivial v hv, htch₁⟩)
    exact ⟨hH, hC, mkQBound R_tight.resumeP R_tight.tRes snap' [] RL.resume ρ_R _ _ Q_res hQres_bw
      hU_RL.resume hOKG (hQres_qP ▸ wCost_wireEval_queries_tag A wP RL.resume ρ_R)
      (by rw [hQres_wEx]; exact wCost_mono (wCost_of_compXBSum_div (by decide : 0 < 1024) hXQ1024 hXRSum hU_RL.resume ρ_R) (Nat.div_le_div_right hXRLe))
      (hQres_qG ▸ hGameQ_res ▸ wCost_wireEval_queries_tag A wG RL.resume ρ_R)⟩
  rintro fuel₁' snap ⟨_, s, hinv, hR1, htch⟩ gq htQ _
  have hk_lt : fuel₁' < qF := by omega
  have hqF_ne : qF ≠ 0 := by omega
  have htP := sessPubQPred_to_pubQIn hWin htQ
  let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
  let ρ_P : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
  let ρ_P_st : Env [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] := .cons s (.cons qv .nil)
  have hqv_fit := valFitsW_qenc_of_pubQIn hWin hℓ hW htP
  have hEnvP_st : EnvFitsW w (aEnc ℓ Pt) ρ_P_st := ⟨hR1.1, hqv_fit, trivial⟩
  have hPreOK_at := hPreOK fuel₁' gq s htP hk_lt hR1
  let ρ_P_dyn : Env (HybStT ℓ Pt :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]) :=
    Env.cons s (.cons qv (.cons (idA, idB) ρ_P))
  have hTrP := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren3
    cP hNoLIdsP ρ_P_st ρ_P_dyn (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
  rw [hStPreEq] at hTrP
  let coreP := adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) (elimDynComp (pureOpLiftFs ℓ Pt C encT) cP))
  have hWr := wrap2_handlePre (w := w) (A := A) (E := E) (EC := EC) coreP idA idB s qv hvIds hR1.1 hqv_fit (hTrP.1 (hPreOK_at.fits ρ_P_st rfl hEnvP_st))
  have hFitsP : compFitsW w (aEnc ℓ Pt) A RL.handlePre ρ_P := by dsimp only [RL]; rw [hWrapP]; exact hWr.1
  have hXPLe : exactXSum A E EC RL.handlePre ρ_P ≤ xP_t := by
    dsimp only [RL]; rw [hWrapP]; exact hWr.2.1.le.trans (hTrP.2.2.trans (hStXP_QD fuel₁' gq s htQ hk_lt hR1).1)
  have hGsuppPL : ∀ r sd', .inl (r, sd') ∈ gsupp I_slot A (wireEval RL.handlePre ρ_P) →
      ∃ s', sd' = (s', (idA, idB)) ∧ .inl (r, s') ∈ gsupp I_slot A (wireEval RL_st.handlePre ρ_P_st) := by
    intro r sd' hz; dsimp only [RL] at hz; rw [hWrapP] at hz
    obtain ⟨s', rfl, hv⟩ := hWr.2.2.1 r sd' hz; rw [hTrP.2.1] at hv; exact ⟨s', rfl, hv⟩
  have hGsuppPR : ∀ c pv sd', .inr (c, pv, sd') ∈ gsupp I_slot A (wireEval RL.handlePre ρ_P) →
      ∃ s', sd' = (s', (idA, idB)) ∧ .inr (c, pv, s') ∈ gsupp I_slot A (wireEval RL_st.handlePre ρ_P_st) := by
    intro c pv sd' hz; dsimp only [RL] at hz; rw [hWrapP] at hz
    obtain ⟨s', rfl, hv⟩ := hWr.2.2.2 c pv sd' hz; rw [hTrP.2.1] at hv; exact ⟨s', rfl, hv⟩
  have hWireP : WireQDom I_slot A Q_dom (wireEval RL.handlePre ρ_P) := by
    have hStQD := (hStXP_QD fuel₁' gq s htQ hk_lt hR1).2
    have hDynQD : WireQDom I_slot A Q_dom (wireEval coreP ρ_P_dyn) := by
      rw [← hStPreEq] at hStQD
      dsimp only [coreP, adv2_liftP] at hStQD ⊢
      have h1 := (wireQDom_inlR_iff _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov) A Q_dom _ ρ_P_st).mp hStQD
      refine (wireQDom_inlR_iff _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov) A Q_dom _ ρ_P_dyn).mpr ?_
      have hPostRen := K.tbl_postE_renameM
      rw [reSampC_renameM, reSampC_elimDynComp,
        liftC_noStbl_renameM _ _ _ hPostRen ren3 _,
        wireEval_renameM_eq ren3 _ (ρ₁ := appendEnv ρ_P_st (.cons (idA, idB) .nil))
          (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v),
        wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) _ _ _ _ (fun _ => rfl) idA idB,
        ← reSampC_instDynComp]
      exact h1
    let epiP : Comp (atomicFsOps ℓ Pt C encT) I_slot
        ((.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))) ::
          HybStT ℓ Pt :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])
        (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R RL.σ) (.prod .unit (.prod .unit RL.σ))) :=
      .caseSum (.var .zero)
        (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
        (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))
    have hWE_pre : wireEval RL.handlePre ρ_P =
        wireEval coreP ρ_P_dyn >>= fun z => wireEval epiP (.cons z ρ_P_dyn) := by
      dsimp only [RL]; rw [hWrapP]
      change (pure (idA, idB) >>= fun x1 => pure qv >>= fun x2 => pure s >>= fun x3 =>
        wireEval coreP (.cons x3 (.cons x2 (.cons x1 ρ_P))) >>= fun z =>
          wireEval epiP (.cons z (.cons x3 (.cons x2 (.cons x1 ρ_P))))) = _
      simp only [pure_bind]; rfl
    rw [hWE_pre]
    exact (wireQDom_bind_iff _ _ _).mpr ⟨hDynQD,
      fun z _ => wireQDom_of_wTagGame_zero C encT hw0 epiP (.cons z ρ_P_dyn) rfl⟩
  have hq1_le_P : RL.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ Q_pre.qTotal := by
    dsimp only [Q_pre, PhaseQSpec.qTotal]
    calc RL.handlePre.queries (fun _ => 1) (fun _ => 0)
        ≤ RL.handlePre.queries wP (fun _ => 0) + RL.handlePre.queries wG (fun _ => 0) :=
          comp_queries_le_add_tags (w₀ := fun _ => 1) (w₁ := wP) (w₂ := wG) (fun g => wTag_one_le_add g) RL.handlePre
      _ ≤ RL.handlePre.queries wP (fun _ => 0) + 1 := Nat.add_le_add_left hGameQ_pre _
  obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_pre hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
    e bSum A Q_dom qBufOK E EC hrIn RL xI_t xP_t xR_t Q_pre.qTotal fuel₁' hk_lt
    snap (s, (idA, idB)) gq htQ (fun outBits snap' =>
      match outBits with
      | true :: _ =>
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.resumeP R_tight.tRes Q_res.qTotal
            (bankSz w) bSum (fun s => ∀ a ∈ s, a < bankSz w)
            (fun respBits snap₁ =>
              respBits.length ≤ sessPubAnsCap ℓ q gq ∧
              BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
                BitCodec.encode gq ++ respBits ∧
              InvPost ((idA, idB), ()) qF snap₁) snap' [] ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.resumeP R_tight.tRes bSum snap' [] ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.resumeP R_tight.tRes Q_res snap' []
      | false :: respBits =>
          respBits.length ≤ sessPubAnsCap ℓ q gq ∧
          BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
            BitCodec.encode gq ++ respBits ∧
          InvPre ((idA, idB), ()) fuel₁' snap'
      | [] =>
          ([] : List Bool).length ≤ sessPubAnsCap ℓ q gq ∧
          BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq []⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
            BitCodec.encode gq ∧
          InvPre ((idA, idB), ()) fuel₁' snap') hNE (fun g => g.isLeft = true) hPA_left hU_RL.handlePre hq1_le_P
    hLP hΔP (hGenHT.handlePre hXPSum) hCanonP hQok hinv htch hFitsP hXPLe hWireP
    (fun r sd' hz => by
      obtain ⟨s', _, hv⟩ := hGsuppPL r sd' hz
      exact fsRatchetPreBitTSer_tS_ok (q := q) (v := .inl r) (hPreOK_at.post ρ_P_st rfl hEnvP_st (.inl (r, s')) hv).1.2)
    (fun resp r sd' snap' hz hresp hinv' htch' => by
      obtain ⟨s', rfl, hv⟩ := hGsuppPL r sd' hz
      have hpost := hPreOK_at.post ρ_P_st rfl hEnvP_st (.inl (r, s')) hv
      rw [hresp]
      exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap_local hℓ w [true] gq r hpost.1.1 hpost.1.2,
        fsRatchetRTSer_encode_sigma_eq_local w [true] gq r hpost.1.1,
        by omega, s', hinv', hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inl (r, s')) hv, htch'⟩)
    (fun _ c pv sd' snap' hz hinv' htch' => by
      obtain ⟨s', rfl, hv⟩ := hGsuppPR c pv sd' hz
      exact hRunResume gq htP hqF_ne snap' pv s' hinv'
        (hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inr (c, pv, s')) hv) htch')
  exact ⟨hH, hC, mkQBound R_tight.handlePreP R_tight.tPre snap (BitCodec.encode gq) RL.handlePre
    ρ_P _ _ Q_pre rfl hU_RL.handlePre hOKG (wCost_wireEval_queries_tag A wP RL.handlePre ρ_P)
    (wCost_mono (wCost_of_compXBSum_div (I := I_slot) (by decide : 0 < 1024) hXQ1024 hXPSum hU_RL.handlePre ρ_P) (Nat.div_le_div_right hXPLe))
    (wCost_mono (wCost_wireEval_queries_tag A wG RL.handlePre ρ_P) hGameQ_pre)⟩

private theorem s2TwoStage_advCore_exec_init {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotPos : ∀ gq, 1 ≤ ansSlot gq)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (idA idB : IdentityKey)
    (cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [.unit] (.prod .unit (HybStT ℓ Pt)))
    (rlI : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlP : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))))
    (rlC : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] .unit)
    (rlR : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlO : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlF : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] .bool)
    (sI : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.unit] (.prod .unit (HybStT ℓ Pt)))
    (sP : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (sC : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .bool] .unit)
    (sR : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (sO : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (sF : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .bool, .unit] .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit,
        init := rlI, handlePre := rlP, chDone := rlC,
        resume := rlR, handlePost := rlO, finish := rlF }
    let RL_st : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      { σ := HybStT ℓ Pt, π := .unit,
        init := sI, handlePre := sP, chDone := sC,
        resume := sR, handlePost := sO, finish := sF }
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let xM := fsOtherXMax ℓ n_red q
    let xI_t : ℕ := 2 ^ 20
    let xR_t : ℕ := advXR_tight q
    let xP_t := advXP_tight ℓ n_red q
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    let qF := fsQ q
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let Q_zero : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := 0 }
    let Δ := fsRatchetDelta ℓ n_red q
    let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
    let InvPre : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₁ sn =>
        fuel₁ ≤ qF ∧
        ∃ s : (HybStT ℓ Pt).denote,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁ + qF + 1) sn (s, x.1) ∧
          HybReach1 ℓ w maxForwardJumps qF Pt fuel₁ s ∧
          ∀ a ∈ sn.touched, a < B_rc2
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let P_short := ShortAnsAt (wireSpec I_slot) (ansBudgetSum bPrim ansSlot ∘ e.toQ)
    let qBufOK := stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    (BitCodec.encode ((idA, idB), ())).length ≤ 4096 →
    noLIdsC cI →
    rlI = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren2 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cI)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) →
    adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cI) = RL_st.init →
    ccI.tD + (35 * RL.init.cost + xI_t) ≤ Δ →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init) →
    RL.init.queries (fun _ => 1) (fun _ => 0) = 0 →
    RL.init.queries wG (fun _ => 0) = 0 →
    RedGenOK2HTSum P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_slot.Tag => g.isLeft = true) RL →
    K.ok (fun ρ => ρ = .cons () .nil) RL_st.init
      (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
        HybHsOK ℓ maxForwardJumps qF 0 y.2.1 ∧ HybSlotOK y.2.2) xM →
    ReachOK2QYT RL_st A (PubQIn Pt ℓ w n_red) (fun _ : Unit => True)
      (HybReach1 ℓ w maxForwardJumps qF Pt) (HybReach2 ℓ w Pt)
      (HybReachP ℓ w maxForwardJumps qF Pt) qF qF () →
    exactXSum A E EC RL_st.init (.cons () .nil) ≤ xI_t →
    RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.initP R_tight.tInit
      Q_zero.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
      (fun _ snap₀ => InvPre ((idA, idB), ()) qF snap₀)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ((idA, idB), ())) ∧
    RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK
      R_tight.initP R_tight.tInit (ansBudgetSum bPrim ansSlot)
      (RAMSnapshot.empty numRegs) (BitCodec.encode ((idA, idB), ())) ∧
    StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
      R_tight.initP R_tight.tInit Q_zero
      (RAMSnapshot.empty numRegs) (BitCodec.encode ((idA, idB), ())) := by
  intro hw0 hI _ _ I_slot e A E EC rIn hrIn RL RL_st ccI ccP ccC ccR ccO ccF xM xI_t xR_t xP_t
    rc_tight R_tight qF wG Q_zero Δ B_rc2 InvPre K P_short qBufOK
    hx_len hNoLIdsI hWrapI hStInitEq hΔI hLI hZeroQ_init hGameQ_init hGenHT hOpsRL hU_RL hInitOK hReach hStXI
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW; have hcapS := fits_fsSlotAnsCap hWin hℓ hW
  let bSum := ansBudgetSum bPrim ansSlot
  have hXISum := compXBSum_exactXSum K.hfin E EC RL.init
  have hscOK := fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0)
    (qc := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    (ac := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI) (M := RAMMacros.none) hw64 A
  have hqcCanon := s2TwoStage_slotOtccaQC_canonOn (n := n_red) C encT hw0 hw64 hw192 hLaw hPtEq
    hcapP hcapS P_short Q_dom qBufOK (s2TwoStage_slotQDom_qBufOK C encT hw0 (sessSlotQPred ℓ n_red))
  have hCanonI := s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXISum hOpsRL.1 hU_RL.init
  have hPA_left := slotShortAns_to_fsSlotPadA (n_red := n_red) C encT hw0 hbCap hSlotCap
  have hNE := shortAnsNonemptyAt_sessPrim_slot_sum
    (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans hk) hbMin hSlotPos
  have mkQBound := adv2_mkQBound (n_red := n_red) C encT hw0 ansSlot hSlotCap bPrim hbCap
  obtain ⟨hvIds, hvf_x, hlay_x, htd_x, hin_x⟩ := adv2_val_rIn (Pt := Pt) hWin hℓ hW idA idB hx_len
  let ρ_I : Env [rIn] := .cons ((idA, idB), ()) .nil
  let ρ_I_st : Env (S := atomicSig ℓ Pt) [.unit] := .cons () .nil
  let ρ_I_dyn : Env (.unit :: IdsT ℓ Pt :: [rIn]) := Env.cons () (.cons (idA, idB) ρ_I)
  have hTrI := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren2
    cI hNoLIdsI ρ_I_st ρ_I_dyn (fun _ v => by rcases v with _ | _ | v <;> first | rfl | nomatch v)
  rw [hStInitEq] at hTrI
  let coreI := adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM (ren2 (Γ := [rIn])) (elimDynComp (pureOpLiftFs ℓ Pt C encT) cI))
  have hWr := wrap2_init (w := w) (A := A) (E := E) (EC := EC) coreI idA idB () hvIds trivial (hTrI.1 (hInitOK.fits ρ_I_st rfl ⟨trivial, trivial⟩))
  have hFitsI : compFitsW w (aEnc ℓ Pt) A RL.init ρ_I := by dsimp only [RL]; rw [hWrapI]; exact hWr.1
  have hXILe : exactXSum A E EC RL.init ρ_I ≤ xI_t := by dsimp only [RL]; rw [hWrapI]; exact hWr.2.1.le.trans (hTrI.2.2.trans hStXI)
  have hGsuppI : ∀ z ∈ gsupp I_slot A (wireEval RL.init ρ_I),
      ∃ v ∈ gsupp I_slot A (wireEval RL_st.init ρ_I_st), z = (v.1, (v.2, (idA, idB))) := by
    intro z hz; dsimp only [RL] at hz; rw [hWrapI] at hz
    obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrI.2.1] at hv; exact ⟨v, hv, rfl⟩
  obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_init hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
    e bSum A Q_dom qBufOK E EC (rIn := rIn) rfl rfl RL xI_t xP_t xR_t Q_zero.qTotal
    (BitCodec.encode ((idA, idB), ())) ((idA, idB), ()) (fun _ snap₀ => InvPre ((idA, idB), ()) qF snap₀) hNE (fun g => g.isLeft = true) hPA_left
    hU_RL.init (by rw [hZeroQ_init]; exact Nat.zero_le _) hLI hΔI (hGenHT.init hXISum) hCanonI
    hin_x hlay_x hvf_x htd_x hFitsI hXILe (wireQDom_of_wTagGame_zero C encT hw0 RL.init ρ_I hGameQ_init)
    (fun _ snap₀ z hz hinv₀ htch₀ => by
      obtain ⟨v, hv, rfl⟩ := hGsuppI z hz
      exact ⟨le_rfl, v.2, hinv₀, hReach.rInit v hv, htch₀⟩)
  have hW1I : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.init ρ_I) 0 :=
    hZeroQ_init ▸ wCost_wireEval_queries_tag A (fun _ => 1) RL.init ρ_I
  exact ⟨hH, hC, mkQBound R_tight.initP R_tight.tInit (RAMSnapshot.empty numRegs)
    (BitCodec.encode ((idA, idB), ())) RL.init ρ_I _ _ Q_zero rfl hU_RL.init hOKG
    (wCost_zero_of_one_zero _ _ hW1I) (wCost_zero_of_one_zero _ _ hW1I) (wCost_zero_of_one_zero _ _ hW1I)⟩

private theorem s2TwoStage_advCore_exec_post {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotPos : ∀ gq, 1 ≤ ansSlot gq)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (idA idB : IdentityKey)
    (cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (rlI : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlP : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))))
    (rlC : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] .unit)
    (rlR : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlO : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlF : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] .bool)
    (sI : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.unit] (.prod .unit (HybStT ℓ Pt)))
    (sP : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (sC : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .bool] .unit)
    (sR : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (sO : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (sF : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .bool, .unit] .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit,
        init := rlI, handlePre := rlP, chDone := rlC,
        resume := rlR, handlePost := rlO, finish := rlF }
    let RL_st : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      { σ := HybStT ℓ Pt, π := .unit,
        init := sI, handlePre := sP, chDone := sC,
        resume := sR, handlePost := sO, finish := sF }
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let xI_t : ℕ := 2 ^ 20
    let xR_t : ℕ := advXR_tight q
    let xP_t := advXP_tight ℓ n_red q
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    let qF := fsQ q
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let Q_zero : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := 0 }
    let Δ := fsRatchetDelta ℓ n_red q
    let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
    let InvPost : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₂ sn =>
        fuel₂ ≤ qF ∧
        ∃ s : (HybStT ℓ Pt).denote,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ sn (s, x.1) ∧
          HybReach2 ℓ w Pt fuel₂ s ∧
          ∀ a ∈ sn.touched, a < B_rc2
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let P_short := ShortAnsAt (wireSpec I_slot) (ansBudgetSum bPrim ansSlot ∘ e.toQ)
    let qBufOK := stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    (BitCodec.encode ((idA, idB), ())).length ≤ 4096 →
    noLIdsC cO →
    rlO = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cO)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) →
    adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cO) = RL_st.handlePost →
    ccO.tD + (35 * RL.handlePost.cost + 0) ≤ Δ →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) →
    RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 →
    RL.handlePost.queries wG (fun _ => 0) = 0 →
    RedGenOK2HTSum P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_slot.Tag => g.isLeft = true) RL →
    (∀ s t, K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL_st.handlePost
      (fun _ v => v.1 = .inl none) 0) →
    ReachOK2QYT RL_st A (PubQIn Pt ℓ w n_red) (fun _ : Unit => True)
      (HybReach1 ℓ w maxForwardJumps qF Pt) (HybReach2 ℓ w Pt)
      (HybReachP ℓ w maxForwardJumps qF Pt) qF qF () →
    (∀ s t, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s → PubQIn Pt ℓ w n_red t →
      exactXSum A E EC RL_st.handlePost (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ 0) →
    ∀ (fuel₂' : ℕ) (snap : RAMSnapshot numRegs), InvPost ((idA, idB), ()) (fuel₂' + 1) snap →
      ∀ gq : (FsPubG Pt ℓ).Domain,
        sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.handlePostP R_tight.tPost
          Q_zero.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq outBits⟩ :
                Σ q', (FsPubG Pt ℓ).Range q') =
              BitCodec.encode gq ++ outBits ∧
            InvPost ((idA, idB), ()) fuel₂' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK
          R_tight.handlePostP R_tight.tPost (ansBudgetSum bPrim ansSlot) snap (BitCodec.encode gq) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
          R_tight.handlePostP R_tight.tPost Q_zero snap (BitCodec.encode gq) := by
  intro hw0 hI _ _ I_slot e A E EC rIn hrIn RL RL_st ccI ccP ccC ccR ccO ccF xI_t xR_t xP_t
    rc_tight R_tight qF wG Q_zero Δ B_rc2 InvPost K P_short qBufOK
    hx_len hNoLIdsO hWrapO hStPostEq hΔO hLO hZeroQ_post hGameQ_post hGenHT hOpsRL hU_RL
    hPostOK hReach hStXO_all
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW; have hcapS := fits_fsSlotAnsCap hWin hℓ hW
  let bSum := ansBudgetSum bPrim ansSlot
  have hXOSum := compXBSum_exactXSum K.hfin E EC RL.handlePost
  have hscOK := fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0)
    (qc := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    (ac := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI) (M := RAMMacros.none) hw64 A
  have hqcCanon := s2TwoStage_slotOtccaQC_canonOn (n := n_red) C encT hw0 hw64 hw192 hLaw hPtEq
    hcapP hcapS P_short Q_dom qBufOK (s2TwoStage_slotQDom_qBufOK C encT hw0 (sessSlotQPred ℓ n_red))
  have hCanonO := s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXOSum hOpsRL.2.2.2.2.1 hU_RL.handlePost
  have hPA_left := slotShortAns_to_fsSlotPadA (n_red := n_red) C encT hw0 hbCap hSlotCap
  have hNE := shortAnsNonemptyAt_sessPrim_slot_sum
    (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans hk) hbMin hSlotPos
  have hQok := adv2_hQok (Pt := Pt) hWin hℓ hW
  have mkQBound := adv2_mkQBound (n_red := n_red) C encT hw0 ansSlot hSlotCap bPrim hbCap
  have hvIds := (adv2_val_rIn (Pt := Pt) hWin hℓ hW idA idB hx_len).1
  rintro fuel₂' snap ⟨_, s, hinv, hR2, htch⟩ gq htQ _
  have hk_lt : fuel₂' < qF := by omega
  have htP := sessPubQPred_to_pubQIn hWin htQ
  let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
  let ρ_O : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
  let ρ_O_st : Env [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] := .cons s (.cons qv .nil)
  have hqv_fit := valFitsW_qenc_of_pubQIn hWin hℓ hW htP
  have hEnvO_st : EnvFitsW w (aEnc ℓ Pt) ρ_O_st := ⟨hR2, hqv_fit, trivial⟩
  have hPostOK_at := hPostOK s gq
  let ρ_O_dyn : Env (HybStT ℓ Pt :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]) :=
    Env.cons s (.cons qv (.cons (idA, idB) ρ_O))
  have hTrO := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren3
    cO hNoLIdsO ρ_O_st ρ_O_dyn (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
  rw [hStPostEq] at hTrO
  let coreO := adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) (elimDynComp (pureOpLiftFs ℓ Pt C encT) cO))
  have hWr := wrap2_handlePost (w := w) (A := A) (E := E) (EC := EC) coreO idA idB s qv hvIds hR2 hqv_fit (hTrO.1 (hPostOK_at.fits ρ_O_st rfl hEnvO_st))
  have hFitsO : compFitsW w (aEnc ℓ Pt) A RL.handlePost ρ_O := by dsimp only [RL]; rw [hWrapO]; exact hWr.1
  have hXOLe : exactXSum A E EC RL.handlePost ρ_O ≤ 0 := by
    dsimp only [RL]; rw [hWrapO]; exact hWr.2.1.le.trans (hTrO.2.2.trans (hStXO_all s gq hR2 htP))
  have hGsuppO : ∀ z ∈ gsupp I_slot A (wireEval RL.handlePost ρ_O),
      ∃ v ∈ gsupp I_slot A (wireEval RL_st.handlePost ρ_O_st), z = (v.1, (v.2, (idA, idB))) := by
    intro z hz; dsimp only [RL] at hz; rw [hWrapO] at hz
    obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrO.2.1] at hv; exact ⟨v, hv, rfl⟩
  obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_post hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
    e bSum A Q_dom qBufOK E EC hrIn RL xI_t xP_t xR_t Q_zero.qTotal fuel₂' hk_lt
    snap (s, (idA, idB)) gq htQ (fun outBits snap' =>
      outBits.length ≤ sessPubAnsCap ℓ q gq ∧
      BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq outBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
        BitCodec.encode gq ++ outBits ∧
      InvPost ((idA, idB), ()) fuel₂' snap') hNE (fun g => g.isLeft = true) hPA_left hU_RL.handlePost
    (by rw [hZeroQ_post]; exact Nat.zero_le _) hLO hΔO (hGenHT.handlePost hXOSum) hCanonO hQok
    hinv htch hFitsO hXOLe (wireQDom_of_wTagGame_zero C encT hw0 RL.handlePost ρ_O hGameQ_post)
    (fun z hz => by
      obtain ⟨v, hv, rfl⟩ := hGsuppO z hz
      rw [hPostOK_at.post ρ_O_st rfl hEnvO_st v hv]
      exact fsRatchetRTSer_tS_ok (q := q) (r := .inl none) trivial)
    (fun outBits snap' z hz hob hinv' htch' => by
      obtain ⟨v, hv, rfl⟩ := hGsuppO z hz
      have hv1 : v.1 = .inl none := hPostOK_at.post ρ_O_st rfl hEnvO_st v hv
      rw [hob, hv1]
      exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap_local hℓ w [] gq (.inl none) (Or.inl rfl) trivial,
        fsRatchetRTSer_encode_sigma_eq_local w [] gq (.inl none) (Or.inl rfl),
        by omega, v.2, hinv', hReach.rPost fuel₂' s hk_lt hR2 gq htP v hv, htch'⟩)
  have hW1O : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.handlePost ρ_O) 0 :=
    hZeroQ_post ▸ wCost_wireEval_queries_tag A (fun _ => 1) RL.handlePost ρ_O
  exact ⟨hH, hC, mkQBound R_tight.handlePostP R_tight.tPost snap (BitCodec.encode gq) RL.handlePost ρ_O
    _ _ Q_zero rfl hU_RL.handlePost hOKG (wCost_zero_of_one_zero _ _ hW1O) (wCost_zero_of_one_zero _ _ hW1O) (wCost_zero_of_one_zero _ _ hW1O)⟩

private theorem s2TwoStage_advCore_exec_cdFin {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotPos : ∀ gq, 1 ≤ ansSlot gq)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (idA idB : IdentityKey)
    (cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool] .unit)
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool)
    (rlI : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlP : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))))
    (rlC : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] .unit)
    (rlR : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlO : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlF : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] .bool)
    (sC : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .bool] .unit)
    (sF : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [HybStT ℓ Pt, .bool, .unit] .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit,
        init := rlI, handlePre := rlP, chDone := rlC,
        resume := rlR, handlePost := rlO, finish := rlF }
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let xI_t : ℕ := 2 ^ 20
    let xR_t : ℕ := advXR_tight q
    let xP_t := advXP_tight ℓ n_red q
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    let qF := fsQ q
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let Q_zero : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := 0 }
    let Δ := fsRatchetDelta ℓ n_red q
    let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
    let InvPre : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₁ sn =>
        fuel₁ ≤ qF ∧
        ∃ s : (HybStT ℓ Pt).denote,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁ + qF + 1) sn (s, x.1) ∧
          HybReach1 ℓ w maxForwardJumps qF Pt fuel₁ s ∧
          ∀ a ∈ sn.touched, a < B_rc2
    let InvPost : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₂ sn =>
        fuel₂ ≤ qF ∧
        ∃ s : (HybStT ℓ Pt).denote,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ sn (s, x.1) ∧
          HybReach2 ℓ w Pt fuel₂ s ∧
          ∀ a ∈ sn.touched, a < B_rc2
    let InvFin : ((IdentityKey × IdentityKey) × Unit) → RAMSnapshot numRegs → Prop :=
      fun x sn =>
        ∃ (k : ℕ) (s : (HybStT ℓ Pt).denote),
          k ≤ qF ∧
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k sn (s, x.1) ∧
          ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s ∧
          ∀ a ∈ sn.touched, a < B_rc2
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let P_short := ShortAnsAt (wireSpec I_slot) (ansBudgetSum bPrim ansSlot ∘ e.toQ)
    let qBufOK := stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    (BitCodec.encode ((idA, idB), ())).length ≤ 4096 →
    noLIdsC cC → noLIdsC cF →
    rlC = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cC))))) →
    rlF = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren4 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cF)))))) →
    adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cC) = sC →
    adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cF) = sF →
    ccC.tD + (35 * RL.chDone.cost + 0) ≤ Δ →
    ccF.tD + (35 * RL.finish.cost + 0) ≤ Δ →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish) →
    RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 →
    RL.finish.queries (fun _ => 1) (fun _ => 0) = 0 →
    RL.chDone.queries wG (fun _ => 0) = 0 →
    RL.finish.queries wG (fun _ => 0) = 0 →
    RedGenOK2HTSum P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_slot.Tag => g.isLeft = true) RL →
    (∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) sC (fun _ _ => True) 0) →
    (∀ s b y, K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) sF (fun _ _ => True) 0) →
    (∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s → exactXSum A E EC sC (.cons s (.cons b .nil)) ≤ 0) →
    (∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s → exactXSum A E EC sF (.cons s (.cons b (.cons () .nil))) ≤ 0) →
    (∀ (fuel₁ : ℕ) (snap : RAMSnapshot numRegs), InvPre ((idA, idB), ()) fuel₁ snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.chDoneP R_tight.tCD
        Q_zero.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap' => InvFin ((idA, idB), ()) snap') snap [b] ∧
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK
        R_tight.chDoneP R_tight.tCD (ansBudgetSum bPrim ansSlot) snap [b] ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
        R_tight.chDoneP R_tight.tCD Q_zero snap [b]) ∧
    (∀ (fuel₂ : ℕ) (snap : RAMSnapshot numRegs),
      InvPost ((idA, idB), ()) fuel₂ snap → InvFin ((idA, idB), ()) snap) ∧
    (∀ (snap : RAMSnapshot numRegs), InvFin ((idA, idB), ()) snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.finishP R_tight.tFin
        Q_zero.qTotal (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ _ => True) snap [b] ∧
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK
        R_tight.finishP R_tight.tFin (ansBudgetSum bPrim ansSlot) snap [b] ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot
        R_tight.finishP R_tight.tFin Q_zero snap [b]) := by
  intro hw0 hI _ _ I_slot e A E EC rIn hrIn RL ccI ccP ccC ccR ccO ccF xI_t xR_t xP_t
    rc_tight R_tight qF wG Q_zero Δ B_rc2 InvPre InvPost InvFin K P_short qBufOK
    hx_len hNoLIdsC hNoLIdsF hWrapC hWrapF hStCDEq hStFinEq hΔC hΔF hLC hLF
    hZeroQ_cd hZeroQ_fin hGameQ_cd hGameQ_fin hGenHT hOpsRL hU_RL hCDOK hFinOK0 hStXC_all hStXF_all
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW; have hcapS := fits_fsSlotAnsCap hWin hℓ hW
  let bSum := ansBudgetSum bPrim ansSlot
  have hXCSum := compXBSum_exactXSum K.hfin E EC RL.chDone
  have hXFSum := compXBSum_exactXSum K.hfin E EC RL.finish
  have hscOK := fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0)
    (qc := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    (ac := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI) (M := RAMMacros.none) hw64 A
  have hqcCanon := s2TwoStage_slotOtccaQC_canonOn (n := n_red) C encT hw0 hw64 hw192 hLaw hPtEq
    hcapP hcapS P_short Q_dom qBufOK (s2TwoStage_slotQDom_qBufOK C encT hw0 (sessSlotQPred ℓ n_red))
  have hCanonC := s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXCSum hOpsRL.2.2.1 hU_RL.chDone
  have hCanonF := s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXFSum hOpsRL.2.2.2.2.2 hU_RL.finish
  have hPA_left := slotShortAns_to_fsSlotPadA (n_red := n_red) C encT hw0 hbCap hSlotCap
  have hNE := shortAnsNonemptyAt_sessPrim_slot_sum
    (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans hk) hbMin hSlotPos
  have mkQBound := adv2_mkQBound (n_red := n_red) C encT hw0 ansSlot hSlotCap bPrim hbCap
  have hvIds := (adv2_val_rIn (Pt := Pt) hWin hℓ hW idA idB hx_len).1
  refine ⟨?_, ?_, ?_⟩
  · rintro fuel₁ snap ⟨hfuel1, s, hinv, hR1, htch⟩ b
    let ρ_C : Env [RL.σ, .bool] := .cons (s, (idA, idB)) (.cons b .nil)
    let ρ_C_st : Env [HybStT ℓ Pt, .bool] := .cons s (.cons b .nil)
    let ρ_C_dyn : Env (HybStT ℓ Pt :: .bool :: IdsT ℓ Pt :: [RL.σ, .bool]) := Env.cons s (.cons b (.cons (idA, idB) ρ_C))
    have hTrC := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren3
      cC hNoLIdsC ρ_C_st ρ_C_dyn (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
    rw [hStCDEq] at hTrC
    let coreC := adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM (ren3 (Γ := [RL.σ, .bool])) (elimDynComp (pureOpLiftFs ℓ Pt C encT) cC))
    have hWr := wrap2_chDone (w := w) (A := A) (E := E) (EC := EC) coreC idA idB s b hvIds hR1.1 (hTrC.1 ((hCDOK s b).fits ρ_C_st rfl ⟨hR1.1, trivial, trivial⟩))
    have hFitsC : compFitsW w (aEnc ℓ Pt) A RL.chDone ρ_C := by dsimp only [RL]; rw [hWrapC]; exact hWr.1
    have hXCLe : exactXSum A E EC RL.chDone ρ_C ≤ 0 := by dsimp only [RL]; rw [hWrapC]; exact hWr.2.le.trans (hTrC.2.2.trans (hStXC_all s b hR1.1))
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_cd hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      e bSum A Q_dom qBufOK E EC hrIn RL xI_t xP_t xR_t Q_zero.qTotal fuel₁ hfuel1 snap (s, (idA, idB)) b (fun _ snap' => InvFin ((idA, idB), ()) snap')
      hNE (fun g => g.isLeft = true) hPA_left hU_RL.chDone (by rw [hZeroQ_cd]; exact Nat.zero_le _) hLC hΔC
      (hGenHT.chDone hXCSum) hCanonC hinv htch hFitsC hXCLe
      (wireQDom_of_wTagGame_zero C encT hw0 RL.chDone ρ_C hGameQ_cd)
      (fun _ snap' hinv' htch' => ⟨qF, s, le_rfl, hinv', hR1.1, htch'⟩)
    have hW1C : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.chDone ρ_C) 0 :=
      hZeroQ_cd ▸ wCost_wireEval_queries_tag A (fun _ => 1) RL.chDone ρ_C
    exact ⟨hH, hC, mkQBound R_tight.chDoneP R_tight.tCD snap [b] RL.chDone ρ_C _ _ Q_zero rfl
      hU_RL.chDone hOKG (wCost_zero_of_one_zero _ _ hW1C) (wCost_zero_of_one_zero _ _ hW1C) (wCost_zero_of_one_zero _ _ hW1C)⟩
  · rintro k _ ⟨hf, s, hi, hr, ht⟩; exact ⟨k, s, hf, hi, hr, ht⟩
  · rintro snap ⟨k, s, hk, hinv, hs_fit, htch⟩ b
    let ρ_F : Env [RL.σ, .bool, .unit] := .cons (s, (idA, idB)) (.cons b (.cons () .nil))
    let ρ_F_st : Env [HybStT ℓ Pt, .bool, .unit] := .cons s (.cons b (.cons () .nil))
    let ρ_F_dyn : Env (HybStT ℓ Pt :: .bool :: .unit :: IdsT ℓ Pt :: [RL.σ, .bool, .unit]) :=
      Env.cons s (.cons b (.cons () (.cons (idA, idB) ρ_F)))
    have hTrF := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren4
      cF hNoLIdsF ρ_F_st ρ_F_dyn (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
    rw [hStFinEq] at hTrF
    let coreF := adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM (ren4 (a := HybStT ℓ Pt) (b := .bool) (c := .unit) (d := IdsT ℓ Pt) (Γ := [RL.σ, .bool, .unit])) (elimDynComp (pureOpLiftFs ℓ Pt C encT) cF))
    have hWr := wrap2_finish (w := w) (A := A) (E := E) (EC := EC) coreF idA idB s b hvIds hs_fit (hTrF.1 ((hFinOK0 s b ()).fits ρ_F_st rfl ⟨hs_fit, trivial, trivial, trivial⟩))
    have hFitsF : compFitsW w (aEnc ℓ Pt) A RL.finish ρ_F := by dsimp only [RL]; rw [hWrapF]; exact hWr.1
    have hXFLe : exactXSum A E EC RL.finish ρ_F ≤ 0 := by dsimp only [RL]; rw [hWrapF]; exact hWr.2.le.trans (hTrF.2.2.trans (hStXF_all s b hs_fit))
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_fin hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      e bSum A Q_dom qBufOK E EC hrIn RL xI_t xP_t xR_t Q_zero.qTotal k hk snap (s, (idA, idB)) b
      hNE (fun g => g.isLeft = true) hPA_left hU_RL.finish (by rw [hZeroQ_fin]; exact Nat.zero_le _) hLF hΔF
      (hGenHT.finish hXFSum) hCanonF hinv htch hFitsF hXFLe
      (wireQDom_of_wTagGame_zero C encT hw0 RL.finish ρ_F hGameQ_fin)
    have hW1F : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.finish ρ_F) 0 :=
      hZeroQ_fin ▸ wCost_wireEval_queries_tag A (fun _ => 1) RL.finish ρ_F
    exact ⟨hH, hC, mkQBound R_tight.finishP R_tight.tFin snap [b] RL.finish ρ_F _ _ Q_zero rfl
      hU_RL.finish hOKG (wCost_zero_of_one_zero _ _ hW1F) (wCost_zero_of_one_zero _ _ hW1F) (wCost_zero_of_one_zero _ _ hW1F)⟩

private theorem s2TwoStage_advPhaseHyps_core_body {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotPos : ∀ gq, 1 ≤ ansSlot gq)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [.unit] (.prod .unit (HybStT ℓ Pt)))
    (cP : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool] .unit)
    (cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool)
    (rlI : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlP : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))))
    (rlC : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] .unit)
    (rlR : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlO : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (rlF : Comp (atomicFsOps ℓ Pt C encT)
      (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin)))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit,
        init := rlI, handlePre := rlP, chDone := rlC,
        resume := rlR, handlePost := rlO, finish := rlF }
    let P_short := ShortAnsAt (wireSpec I_slot) (ansBudgetSum bPrim ansSlot ∘ e.toQ)
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let xM := fsOtherXMax ℓ n_red q
    (noLIdsC cI ∧ noLIdsC cP ∧ noLIdsC cC ∧ noLIdsC cR ∧ noLIdsC cO ∧ noLIdsC cF) →
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish)) →
    (RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧
     RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
     RL.chDone.cost ≤ 100 ∧
     RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
     RL.handlePost.cost ≤ 150 ∧
     RL.finish.cost ≤ 550) →
    (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) →
    (RL.init.queries wG (fun _ => 0) = 0 ∧
     RL.handlePre.queries wG (fun _ => 0) ≤ 1 ∧
     RL.chDone.queries wG (fun _ => 0) = 0 ∧
     RL.resume.queries wG (fun _ => 0) = 0 ∧
     RL.handlePost.queries wG (fun _ => 0) = 0 ∧
     RL.finish.queries wG (fun _ => 0) = 0) →
    RedGenOK2HTSum P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_slot.Tag => g.isLeft = true) RL →
    (rlI = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren2 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cI)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) ∧
     rlP = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cP)))
        (.caseSum .v0
          (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
          (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) ∧
     rlC = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cC))))) ∧
     rlR = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren4 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cR)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) ∧
     rlO = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cO)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ∧
     rlF = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren4 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cF))))))) →
    (∀ idA idB,
      let K := slotLiftKit ℓ Pt C encT w hw0 n_red
      let qF := fsQ q
      let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
      ∃ (sI : Comp (atomicFsOps ℓ Pt C encT) I_slot [.unit] (.prod .unit (HybStT ℓ Pt)))
        (sP : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
          (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
        (sC : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, .bool] .unit)
        (sR : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, .unit, .unit]
          (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
        (sO : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
          (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
        (sF : Comp (atomicFsOps ℓ Pt C encT) I_slot [HybStT ℓ Pt, .bool, .unit] .bool),
        let RL_st : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
            (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
          { σ := HybStT ℓ Pt, π := .unit,
            init := sI, handlePre := sP, chDone := sC,
            resume := sR, handlePost := sO, finish := sF }
        (adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cI) = sI ∧
         adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cP) = sP ∧
         adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cC) = sC ∧
         adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cR) = sR ∧
         adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cO) = sO ∧
         adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cF) = sF) ∧
        (K.ok (fun ρ => ρ = .cons () .nil) sI
          (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
            HybHsOK ℓ maxForwardJumps qF 0 y.2.1 ∧ HybSlotOK y.2.2) xM ∧
         (∀ k t s, PubQIn Pt ℓ w n_red t → k < qF →
           HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
           K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) sP
             (fun _ y => HybPrePost maxForwardJumps qF k t y)
             (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47))) ∧
         (∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) sC (fun _ _ => True) 0) ∧
         (∀ t pv s y, PubQIn Pt ℓ w n_red t →
           HybReachP ℓ w maxForwardJumps qF Pt t pv s →
           K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) sR
             (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qF v.1) xM) ∧
         (∀ s t, K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) sO
           (fun _ v => v.1 = .inl none) 0) ∧
         (∀ s b y, K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) sF (fun _ _ => True) 0) ∧
         ReachOK2QYT RL_st A (PubQIn Pt ℓ w n_red) (fun _ : Unit => True)
           (HybReach1 ℓ w maxForwardJumps qF Pt) (HybReach2 ℓ w Pt)
           (HybReachP ℓ w maxForwardJumps qF Pt) qF qF ()) ∧
        (exactXSum A E EC sI (.cons () .nil) ≤ 2 ^ 20 ∧
         (∀ k t s, sessPubQPred ℓ n_red t → k < qF →
           HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
           exactXSum A E EC sP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤
             advXP_tight ℓ n_red q ∧
           WireQDom I_slot A Q_dom
             (wireEval sP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)))) ∧
         (∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s →
           exactXSum A E EC sC (.cons s (.cons b .nil)) ≤ 0) ∧
         (∀ t pv s, HybReachP ℓ w maxForwardJumps qF Pt t pv s →
           exactXSum A E EC sR (.cons s (.cons pv (.cons () .nil))) ≤ advXR_tight q) ∧
         (∀ s t, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s → PubQIn Pt ℓ w n_red t →
           exactXSum A E EC sO (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ 0) ∧
         (∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s →
           exactXSum A E EC sF (.cons s (.cons b (.cons () .nil))) ≤ 0))) →
    s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl
      (compileRed2B 35 w E EC RL
        (nativeRC2 E EC RL
          (fsRatchetCCI ℓ Pt rIn hrIn w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
          (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q)
          (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
          (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM))
      bPrim := by
  intro hw0 hI _ _ I_slot e A E EC rIn hrIn RL P_short wG xM
  rintro ⟨hNoI, hNoP, hNoC, hNoR, hNoO, hNoF⟩ ⟨hLI, hLP, hLC, hLR, hLO, hLF⟩
    hDynCost hZeroQ hGameQ hGenHT hOpsRL hU_RL ⟨hWrapI, hWrapP, hWrapC, hWrapR, hWrapO, hWrapF⟩ hBridge
  let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
  let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
  let ccC := fsRatchetCCC ℓ Pt w hw0
  let ccR := fsRatchetCCR ℓ Pt w hw0 q
  let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
  let ccF := fsRatchetCCF ℓ Pt w hw0
  let xI_t : ℕ := 2 ^ 20
  let xR_t : ℕ := advXR_tight q
  let xP_t := advXP_tight ℓ n_red q
  let rc_orig := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM
  let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xI_t xP_t 0 xR_t 0 0
  let R_orig := compileRed2B 35 w E EC RL rc_orig
  let R_tight := compileRed2B 35 w E EC RL rc_tight
  have hR_orig_eq : R_orig =
      { r := numRegs,
        initP := R_tight.initP, handlePreP := R_tight.handlePreP,
        chDoneP := R_tight.chDoneP, resumeP := R_tight.resumeP,
        handlePostP := R_tight.handlePostP, finishP := R_tight.finishP,
        tInit := R_orig.tInit, tPre := R_orig.tPre, tCD := R_orig.tCD,
        tRes := R_orig.tRes, tPost := R_orig.tPost, tFin := R_orig.tFin,
        tPreK := R_orig.tPreK, tPostK := R_orig.tPostK } :=
    compileRed2B_nativeRC2_eq_mk w E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM xI_t xP_t 0 xR_t 0 0
  refine s2TwoStage_AdvPhaseHyps_of_eq ansSlot primImpl bPrim hR_orig_eq ?_
  let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
  let qF := fsQ q
  let Q_zero : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := 0 }
  let Q_pre : PhaseQSpec :=
    { qPrim := RL.handlePre.queries wP (fun _ => 0)
      qGame := 1
      bPrimWords := 512
      wPrimExtra := xP_t / 1024 }
  let Q_res : PhaseQSpec :=
    if qF = 0 then Q_zero
    else
      { qPrim := RL.resume.queries wP (fun _ => 0)
        qGame := 0
        bPrimWords := 512
        wPrimExtra := xR_t / 1024 }
  let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  let InvPre : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
    fun x fuel₁ sn =>
      fuel₁ ≤ qF ∧
      ∃ s : (HybStT ℓ Pt).denote,
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁ + qF + 1) sn (s, x.1) ∧
        HybReach1 ℓ w maxForwardJumps qF Pt fuel₁ s ∧
        ∀ a ∈ sn.touched, a < B_rc2
  let InvPost : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
    fun x fuel₂ sn =>
      fuel₂ ≤ qF ∧
      ∃ s : (HybStT ℓ Pt).denote,
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ sn (s, x.1) ∧
        HybReach2 ℓ w Pt fuel₂ s ∧
        ∀ a ∈ sn.touched, a < B_rc2
  let InvFin : ((IdentityKey × IdentityKey) × Unit) → RAMSnapshot numRegs → Prop :=
    fun x sn =>
      ∃ (k : ℕ) (s : (HybStT ℓ Pt).denote),
        k ≤ qF ∧
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k sn (s, x.1) ∧
        ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s ∧
        ∀ a ∈ sn.touched, a < B_rc2
  obtain ⟨hΔI, hΔP, hΔC, hΔR, hΔO, hΔF⟩ :=
    adv2_deltas_of_cost (ℓ := ℓ) (Pt := Pt) (n_red := n_red) (q := q) hw0
      RL.init.cost RL.handlePre.cost RL.chDone.cost RL.resume.cost RL.handlePost.cost RL.finish.cost
      hDynCost.1 hDynCost.2.1 hDynCost.2.2.1 hDynCost.2.2.2.1 hDynCost.2.2.2.2.1 hDynCost.2.2.2.2.2
  have hRC_all := nativeRC2_compilePhase_and_fuel (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
    xI_t xP_t 0 xR_t 0 0 xM xM xM xM xM xM
    (advXI_tight_le_fsOtherXMax ℓ n_red q) (advXP_tight_le_fsOtherXMax ℓ n_red q)
    (Nat.zero_le _) (advXR_tight_le_fsOtherXMax ℓ n_red q) (Nat.zero_le _) (Nat.zero_le _)
  have hle_one : ∀ g : I_slot.Tag, wP g ≤ 1 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _)
    · dsimp only [wP, wTagPrim]; omega
    · exact nomatch hs
    · dsimp only [wP, wTagPrim]; omega
    · dsimp only [wP, wTagPrim]; omega
  have hqP_le : RL.handlePre.queries wP (fun _ => 0) ≤ 5 * (60000000 + 2000 * qF) + 50 :=
    ((comp_queries_mono_tags hle_one RL.handlePre).trans
      (comp_queries_one_le_cost RL.handlePre)).trans hDynCost.2.1
  have hqR_le : RL.resume.queries wP (fun _ => 0) ≤ 5 * (20000 + 12000000 * qF) + 50 :=
    ((comp_queries_mono_tags hle_one RL.resume).trans
      (comp_queries_one_le_cost RL.resume)).trans hDynCost.2.2.2.1
  obtain ⟨htI_le, htP_le, htC_le, htR_le, htO_le, htF_le⟩ := hRC_all.2.2
  have hBud := s2TwoStage_advCore_budget (ℓ := ℓ) (Pt := Pt) (n_red := n_red) (qep := qep) (q := q)
    hw0 hℓ R_tight.tInit R_tight.tPre R_tight.tCD R_tight.tRes R_tight.tPost R_tight.tFin
    RL.init.cost RL.handlePre.cost RL.chDone.cost RL.resume.cost RL.handlePost.cost RL.finish.cost
    (RL.handlePre.queries wP (fun _ => 0)) (RL.resume.queries wP (fun _ => 0))
    hDynCost.1 hDynCost.2.1 hDynCost.2.2.1 hDynCost.2.2.2.1 hDynCost.2.2.2.2.1 hDynCost.2.2.2.2.2
    hqP_le hqR_le htI_le htP_le htC_le htR_le htO_le htF_le
  exact s2TwoStage_AdvPhaseHyps_of_phases (qep := qep) (q := q) ansSlot primImpl bPrim _
    R_tight.tInit R_tight.tPre R_tight.tRes R_tight.tPost R_tight.tCD R_tight.tFin
    Q_zero Q_pre Q_res Q_zero Q_zero Q_zero
    InvPre InvPost InvFin
    hRC_all.2.1.1 (fun gq _ _ => hRC_all.2.1.2.1 gq) hRC_all.2.1.2.2.1
    (fun gq _ _ => hRC_all.2.1.2.2.2.1 gq) hRC_all.2.1.2.2.2.2.1 hRC_all.2.1.2.2.2.2.2
    hBud.1 hBud.2.1
    (Nat.zero_le 4) (Nat.le_succ 1)
    (by dsimp only [Q_res]; split_ifs <;> exact Nat.zero_le 2)
    (Nat.zero_le 2) (Nat.zero_le 4) (Nat.zero_le 4)
    le_rfl le_rfl (by dsimp only [Q_res]; split_ifs <;> exact le_rfl)
    le_rfl le_rfl le_rfl
    hBud.2.2
    (by dsimp only [Q_zero, Q_pre, Q_res]; split_ifs <;> simp)
    (fun ⟨⟨idA, idB⟩, ⟨⟩⟩ hx_len => by
      obtain ⟨sI, sP, sC, sR, sO, sF,
        ⟨hStI, hStP, hStC, hStR, hStO, hStF⟩,
        ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK0, hReach⟩,
        ⟨hStXI, hStXP_QD, hStXC, hStXR, hStXO, hStXF⟩⟩ := hBridge idA idB
      have hCDFin := s2TwoStage_advCore_exec_cdFin hWin hLaw hPtF hℓ hW C encT ansSlot hSlotPos hSlotCap
        bPrim hbMin hbCap idA idB cC cF rlI rlP rlC rlR rlO rlF sC sF
        hx_len hNoC hNoF hWrapC hWrapF hStC hStF hΔC hΔF
        hLC hLF hZeroQ.2.1 hZeroQ.2.2.2 hGameQ.2.2.1 hGameQ.2.2.2.2.2
        hGenHT hOpsRL hU_RL hCDOK hFinOK0 hStXC hStXF
      exact ⟨
        s2TwoStage_advCore_exec_init hWin hLaw hPtF hℓ hW C encT ansSlot hSlotPos hSlotCap
          bPrim hbMin hbCap idA idB cI rlI rlP rlC rlR rlO rlF sI sP sC sR sO sF
          hx_len hNoI hWrapI hStI hΔI hLI hZeroQ.1 hGameQ.1 hGenHT hOpsRL hU_RL hInitOK hReach hStXI,
        s2TwoStage_advCore_exec_preRes hWin hLaw hPtF hℓ hW C encT ansSlot hSlotPos hSlotCap
          bPrim hbMin hbCap idA idB cP cR rlI rlP rlC rlR rlO rlF sI sP sC sR sO sF
          hx_len hNoP hNoR hWrapP hWrapR hStP hStR hΔP hΔR hLP hLR hGameQ.2.1 hGameQ.2.2.2.1
          hGenHT hOpsRL hU_RL hPreOK hResOK hReach hStXP_QD hStXR,
        s2TwoStage_advCore_exec_post hWin hLaw hPtF hℓ hW C encT ansSlot hSlotPos hSlotCap
          bPrim hbMin hbCap idA idB cO rlI rlP rlC rlR rlO rlF sI sP sC sR sO sF
          hx_len hNoO hWrapO hStO hΔO hLO hZeroQ.2.2.1 hGameQ.2.2.2.2.1
          hGenHT hOpsRL hU_RL hPostOK hReach hStXO,
        hCDFin.1, hCDFin.2.1, hCDFin.2.2⟩)

/-- Abstract-phase top wrapper (mirrors `CoinClose`'s `s2TwoStage_coinPhaseHyps_core`):
zero unfolding of `fsMultiRedAtomicExt` anywhere in `compileRed2B` or `hWrapP`! -/
private theorem s2TwoStage_advPhaseHyps_core {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotPos : ∀ gq, 1 ≤ ansSlot gq)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (la isAuth : Bool)
    (cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [.unit] (.prod .unit (HybStT ℓ Pt)))
    (cP : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool] .unit)
    (cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool)
    (hR_ext_dyn :
      ({ σ := HybStT ℓ Pt, π := .unit,
         init := cI, handlePre := cP, chDone := cC,
         resume := cR, handlePost := cO, finish := cF } :
        TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
          (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool) =
      adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth) :
    s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl
      (advCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin)
        { σ := HybStT ℓ Pt, π := .unit,
          init := cI, handlePre := cP, chDone := cC,
          resume := cR, handlePost := cO, finish := cF })
      bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hW
  have hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀) := fits_fsSlotAnsCap hWin hℓ hW
  let hI := slotOtccaWireSurjR ℓ Pt w hw0
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI
  let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
  let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) hI)
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
    (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
  let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) .unit
  let R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
    { σ := HybStT ℓ Pt, π := .unit,
      init := cI, handlePre := cP, chDone := cC,
      resume := cR, handlePost := cO, finish := cF }
  let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
    fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  have hRL_eq_adv : RL = adv2_RL (Pt := Pt) (ℓ := ℓ) C encT hw0 q la isAuth :=
    congrArg (fun R => fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))) hR_ext_dyn
  have hStr : ExtAdv2Structural R_ext := by
    dsimp only [R_ext]; rw [hR_ext_dyn]; exact adv2_structural (q := q) hℓ C encT la isAuth
  have hLay := (layoutOK_of_extAdv2Structural (n_red := n_red) C encT hw0 hw64 R_ext hStr).2
  have hDynCost :
      RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧
      RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
      RL.chDone.cost ≤ 100 ∧
      RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
      RL.handlePost.cost ≤ 150 ∧
      RL.finish.cost ≤ 550 := by
    rw [hRL_eq_adv]
    exact s2TwoStage_advCore_dynCost (Pt := Pt) (n_red := n_red) (q := q) hWin hℓ C encT la isAuth
  have hQAll :
      (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
       RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
       RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧
       RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) ∧
      (RL.init.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0) = 0 ∧
       RL.handlePre.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0) ≤ 1 ∧
       RL.chDone.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0) = 0 ∧
       RL.resume.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0) = 0 ∧
       RL.handlePost.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0) = 0 ∧
       RL.finish.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0) = 0) := by
    rw [hRL_eq_adv]
    exact s2TwoStage_advCore_dynQueries (Pt := Pt) (n_red := n_red) (q := q) hWin hℓ C encT la isAuth
  have hWrapP := adv2_RL_wrap_phases C encT hw0 cI cP cC cR cO cF
  let P_short := ShortAnsAt (wireSpec I_slot) (ansBudgetSum bPrim ansSlot ∘ e.toQ)
  have hPA_left : ∀ g x' y', g.isLeft = true → P_short ⟨g, x'⟩ y' → A g x' y' :=
    slotShortAns_to_fsSlotPadA C encT hw0 hbCap hSlotCap
  have hPA_prim : ∀ o x' y', P_short ⟨.inl (.inl o), x'⟩ y' → A (.inl (.inl o)) x' y' :=
    fun o x' y' hp => hPA_left (.inl (.inl o)) x' y' rfl hp
  have hPA_slot : ∀ g₀ x' y',
      P_short ⟨.inl (.inr (.inr g₀)), x'⟩ y' → A (.inl (.inr (.inr g₀))) x' y' :=
    fun g₀ x' y' hp => hPA_left (.inl (.inr (.inr g₀))) x' y' rfl hp
  have hR_ext_eq := adv2_R_ext_eq (q := q) hℓ C encT la isAuth
  have hGenHT : RedGenOK2HTSum P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL := by
    rw [hRL_eq_adv]
    dsimp only [adv2_RL]
    rw [← hR_ext_eq]
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa only [E, EC, dynFsCompileCodeInst, dynFsMultiRed] using
        dynMultiRed_genHTSum (q := q) C encT hw0 hw64 hw192 hLaw hPtEq hcapP hcapS la
          P_short hPA_prim hPA_slot
    · simp only [↓reduceIte]
      simpa only [E, EC, dynFsCompileCodeInst, dynFsMultiRedAuth] using
        dynMultiRedAuth_genHTSum (q := q) C encT hw0 hw64 hw192 hLaw hPtEq hcapP hcapS la
          P_short hPA_prim hPA_slot
  have hOpsRL : Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL := by
    rw [hRL_eq_adv]
    dsimp only [adv2_RL]
    rw [← hR_ext_eq]
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact dynFsMultiRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la
    · simp only [↓reduceIte]
      exact dynFsMultiRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la
  have hU_RL := redQueriesIn2_liftRestRed2_isLeft
    (I := slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
    (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  have hRL_mk : RL =
      ({ σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit,
         init := RL.init, handlePre := RL.handlePre, chDone := RL.chDone,
         resume := RL.resume, handlePost := RL.handlePost, finish := RL.finish } :
       TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_slot (FsPubG Pt ℓ)
         (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) := rfl
  exact s2TwoStage_AdvPhaseHyps_of_eq ansSlot primImpl bPrim
    (advCompiledAt_eq_of_RL_eq (n_red := n_red) (q := q) C encT hw0 RL _ hRL_mk)
    (s2TwoStage_advPhaseHyps_core_body hWin hLaw hPtF hℓ hW C encT primImpl
      ansSlot hSlotPos hSlotCap bPrim hbMin hbCap
      cI cP cC cR cO cF
      RL.init RL.handlePre RL.chDone RL.resume RL.handlePost RL.finish
      hStr.1 hLay hDynCost hQAll.1 hQAll.2 hGenHT hOpsRL hU_RL hWrapP
      (fun idA idB => s2TwoStage_advCore_staticBridge (n_red := n_red) (qep := qep) (q := q)
        hWin hPtF hℓ hq32 hW C encT la isAuth cI cP cC cR cO cF hR_ext_dyn idA idB))

private theorem sessSlotAnsCap_le_fsSlotAnsCap {ℓ : ℕ} {Pt : Type}
    (g₀ : (slotOtccaTargetIface ℓ Pt).Tag)
    (x : ((slotOtccaTargetIface ℓ Pt).dom g₀).denote) :
    sessSlotAnsCap ℓ ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀ := by
  rcases g₀ with _ | _ <;> rcases x with ⟨_, _⟩ <;> exact Nat.le_refl _

end AdvPhaseClose

public section

/-! ## §6. Exported `s2TwoStage_AdvPhaseHyps` Discharges, Closed `SessAdv2Spec` Theorems, & Ground `X25519Pt` + `realPEParams` Regime A/B Witnesses -/

/-- Parameterized unconditional `s2TwoStage_AdvPhaseHyps` discharge for `multiRed la`. -/

private theorem s2TwoStage_multiRed_advPhaseHyps_std {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (isAuth la : Bool) :
    s2TwoStage_AdvPhaseHyps ℓ Pt (sessSlotAnsCap ℓ) w n_red qep q primImpl
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  let ansSlot := sessSlotAnsCap (Pt := Pt) ℓ
  let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  have hSlotPos : ∀ gq, 1 ≤ ansSlot gq := fun gq => sessSlotAnsCap_pos ℓ gq
  have hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀ :=
    fun g₀ x => sessSlotAnsCap_le_fsSlotAnsCap g₀ x
  have hbMin : ∀ pq, 1024 ≤ bPrim pq := fun pq => sessAllPrimCap_ge_1024 ℓ pq.1
  have hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o :=
    fun o _ ho => s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho
  cases isAuth
  · let R1 := fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
    exact s2TwoStage_AdvPhaseHyps_of_eq ansSlot primImpl bPrim
      (dynFsCompiledReds_multiRed_eq_at C encT (pos_of_ramWordWindow hWin) la R1 (ite_pos_local hℓ _ _))
      (s2TwoStage_advPhaseHyps_core hWin hLaw hPtF hℓ hq32 hW C encT primImpl
        ansSlot hSlotPos hSlotCap bPrim hbMin hbCap la false
        R1.init R1.handlePre R1.chDone R1.resume R1.handlePost R1.finish rfl)
  · let R1 := fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
    exact s2TwoStage_AdvPhaseHyps_of_eq ansSlot primImpl bPrim
      (dynFsCompiledReds_multiRedAuth_eq_at C encT (pos_of_ramWordWindow hWin) la R1 (ite_pos_local hℓ _ _))
      (s2TwoStage_advPhaseHyps_core hWin hLaw hPtF hℓ hq32 hW C encT primImpl
        ansSlot hSlotPos hSlotCap bPrim hbMin hbCap la true
        R1.init R1.handlePre R1.chDone R1.resume R1.handlePost R1.finish rfl)

/-- **Closed `SessAdv2Spec` for `(dynFsCompiledReds …).multiRed la`** at `sessSlotAnsCap ℓ` and
`sessAllPrimCap ℓ`. -/
theorem s2TwoStage_multiRed_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (la : Bool) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_multiRed hWin hℓ hW hPtF C encT primImpl la
    (s2TwoStage_multiRed_advPhaseHyps_std hWin hLaw hPtF hℓ hq32 hW C encT primImpl false la)

/-- **Closed `SessAdv2Spec` for `(dynFsCompiledReds …).multiRedAuth la`** at `sessSlotAnsCap ℓ` and
`sessAllPrimCap ℓ`. -/
theorem s2TwoStage_multiRedAuth_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (la : Bool) :
    SessAdv2Spec ℓ Pt (FsPubG Pt ℓ) (SlotG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit)
      w n_red (fsQ q) (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeMulti ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la)
      (sessPubQPred ℓ n_red) (sessSlotQPred ℓ n_red)
      (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_multiRedAuth hWin hℓ hW hPtF C encT primImpl la
    (s2TwoStage_multiRed_advPhaseHyps_std hWin hLaw hPtF hℓ hq32 hW C encT primImpl true la)

end

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStageAdvClose
