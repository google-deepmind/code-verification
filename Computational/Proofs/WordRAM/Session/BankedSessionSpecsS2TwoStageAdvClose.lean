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
  flatDesConst_fsRatchetQL_le fs2Kit_compOps_liftC_hyb fs2Kit_cost_elimDyn_le
  fs2Kit_elimDynRed2_wrappers fs2Kit_elimDyn_transfer fs2Kit_hyb_callPair_exactXSum_le
  fs2Kit_hyb_caseStep_exactXSum_eq fs2Kit_hyb_cr_hybCompOK fs2Kit_hyb_hOK_le
  fs2Kit_layoutOK_of_elimDyn2 fs2Kit_lift_twoStage_phases fs2Kit_queries_elimDyn_eq
  fsRatchetQL_flat fsRatchetRTSer_bits_len_le_sessPubAnsCap_local
  fsRatchetRTSer_encode_sigma_eq_local guardQ_queries_zero hybHandlePreC_cDepth_cBranches_le
  hybResumeC_cDepth_cBranches_le ite_neg_local ite_pos_local mul_1024_wtExtra_le_slotOtccaQC_XQ
  natLeavesFit_fsRatchetQLOfQ nat_encode_len_le_130 nativeRC2_compilePhase_and_fuel
  ovE_sampleIdeal_ret_le_2500 sessPubQPred_to_pubQIn ts2_hQok ts2_phase_cd ts2_phase_fin
  ts2_phase_init ts2_phase_post ts2_phase_pre ts2_phase_res twoStageRed_mk_eq_phases
  valFitsW_of_layEnc_flat wrap2_chDone wrap2_finish wrap2_handlePost wrap2_handlePre wrap2_init
  wrap2_resume)


/-! ## Local Abbreviations & Shared Builders -/

private abbrev A2I0 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw0 : 0 < w) :=
  slotOtccaTargetIfaceR ℓ Pt w hw0

private abbrev A2I (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :=
  fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0)

private abbrev A2ExtRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :=
  TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
    (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool

private abbrev A2AtomRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :=
  TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
    (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool

private abbrev A2RIn (ℓ : ℕ) (Pt : Type) := dynInTy (ℓ := ℓ) (Pt := Pt) .unit

private abbrev A2E (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) :=
  fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)

private abbrev A2EC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n_red : ℕ) :=
  asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
    (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w hw0) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode

private abbrev adv2_liftP {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) Γ t :=
  Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
    (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (reSampC (fsSampFn ℓ Pt w hw0) cm))

private abbrev A2RL (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w)
    (R_ext : A2ExtRed ℓ Pt C encT) :
    TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (A2RIn ℓ Pt) .unit .bool .unit .unit .bool :=
  fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))

private abbrev A2IOt0 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :=
  otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1

private abbrev A2IOt (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :=
  (A2IOt0 ℓ Pt C encT).withSamp
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))

private abbrev A2TrQ (ℓ : ℕ) (Pt : Type) : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.base FSort.msg)
private abbrev A2ChQ (ℓ : ℕ) (Pt : Type) : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
private abbrev A2DlQ (ℓ : ℕ) (Pt : Type) : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
private abbrev A2R4 (ℓ : ℕ) (Pt : Type) : Ty (HSig0 Pt ℓ) := .sum (A2DlQ ℓ Pt) (A2DlQ ℓ Pt)
private abbrev A2R3 (ℓ : ℕ) (Pt : Type) : Ty (HSig0 Pt ℓ) := .sum .unit (A2R4 ℓ Pt)
private abbrev A2R2 (ℓ : ℕ) (Pt : Type) : Ty (HSig0 Pt ℓ) := .sum .unit (A2R3 ℓ Pt)
private abbrev A2R1 (ℓ : ℕ) (Pt : Type) : Ty (HSig0 Pt ℓ) := .sum (A2ChQ ℓ Pt) (A2R2 ℓ Pt)
private abbrev A2PreOut (ℓ : ℕ) (Pt : Type) : Ty (HSig0 Pt ℓ) :=
  .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))

private abbrev A2SDecTy {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι} (I₀_hyb : Iface (HSig0 Pt ℓ) T) :=
  Option (∀ {Δ},
    Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps0 C ℓ encT idOf)
        (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        Δ (.opt (.base .msg)))

private abbrev A2SDecOK {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n_red) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    (cap : ℕ) (specialDec : A2SDecTy C encT idOf I₀_hyb) : Prop :=
  ∀ sDec, specialDec = some sDec →
    ∀ {Δ : List (Ty (HSig0 Pt ℓ))}
      (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
      noOpE iae = true →
      ∀ {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop},
        (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
          exprFitsW w (aEnc ℓ Pt)
            (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae) ρ ∧
          ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.1 < 2 ^ 60 ∧
          (BitCodec.encode (fig8PubAdOfV
            ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).1.2)).length ≤ cap ∧
          WireSaltCtBound cap
            ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) iae).eval ρ).2) →
        hybCompOK idOf K sampL queryM P (sDec iae) (fun _ _ => True)
          (200 * cap + 1000 * ℓ + 2 ^ 24)

/-! ## §1. `SlotG` `ShortAnsNonemptyAt` & `slotShortAns_to_fsSlotPadA` -/

private theorem shortAnsNonemptyAt_sessPrim_slot_sum {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    {ansSlot : (SlotG Pt ℓ).Domain → ℕ} (hSlotPos : ∀ gq, 1 ≤ ansSlot gq) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) (ansBudgetSum bPrim ansSlot) := by
  have hPrim := shortAnsNonemptyAt_sessPrim_of_ge_1024 hPt hbMin
  rintro (pq | gq)
  · obtain ⟨y, hy⟩ := hPrim pq
    refine ⟨y, ?_⟩
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt at hy ⊢
    have hsp := sessPrimAdd_encode_inl (W := SlotG Pt ℓ) pq y
    have hsp0 : BitCodec.encode (⟨pq, y⟩ : Σ q : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q) =
        BitCodec.encode pq ++ (instBitCodecSessCod ℓ Pt pq.1).encode y := rfl
    rw [hsp, List.length_append]; rw [hsp0, List.length_append] at hy
    dsimp only [ansBudgetSum]
    change (false :: BitCodec.encode pq).length + _ ≤ (false :: BitCodec.encode pq).length + bPrim pq; omega
  · rcases gq with gEnc | gDec
    · refine ⟨none, ?_⟩
      unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
      rw [sessPrimAdd_encode_inr (ℓ := ℓ) (Pt := Pt) (W := SlotG Pt ℓ) (.inl gEnc) none _ (slotG_sigma_split (.inl gEnc) none),
        List.length_append]
      have hpos := hSlotPos (.inl gEnc)
      have hn : ((OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inl gEnc)).encode none).length = 1 := rfl
      rw [hn]; dsimp only [ansBudgetSum]; omega
    · refine ⟨none, ?_⟩
      unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
      rw [sessPrimAdd_encode_inr (ℓ := ℓ) (Pt := Pt) (W := SlotG Pt ℓ) (.inr gDec) none _ (slotG_sigma_split (.inr gDec) none),
        List.length_append]
      have hpos := hSlotPos (.inr gDec)
      have hn : ((OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inr gDec)).encode none).length = 1 := rfl
      rw [hn]; dsimp only [ansBudgetSum]; omega

private theorem slotShortAns_to_fsSlotPadA {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    {ansSlot : (SlotG Pt ℓ).Domain → ℕ}
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
    let I_slot := A2I ℓ Pt C encT w hw0
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI)
    ∀ (g : I_slot.Tag) (x : (I_slot.dom g).denote) (y : (I_slot.cod g).denote),
      g.isLeft = true →
      ShortAnsAt (wireSpec I_slot) ((ansBudgetSum bPrim ansSlot) ∘ e.toQ) ⟨g, x⟩ y →
      fsSlotPadA ℓ Pt C encT w hw0 n_red g x y := by
  intro hI _ _ I_slot e g x y hU hS
  let B := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
  rcases g with (⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r
  · rcases op with _ | (⟨⟩ | symOp)
    · exact nomatch ho
    · let gTag : I_slot.Tag := .inl (.inl ⟨.inr (.inl .ptEncPk), ho⟩)
      unfold ShortAnsAt at hS
      have hsp : BitCodec.encode (⟨⟨gTag, x⟩, y⟩ : Σ q : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q) =
          BitCodec.encode (B.toQ gTag x) ++ (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) := rfl
      have hdom : BitCodec.encode (⟨gTag, x⟩ : (wireSpec I_slot).Domain) = BitCodec.encode (B.toQ gTag x) := rfl
      rw [hsp, hdom, List.length_append] at hS
      change _ ≤ (BitCodec.encode (B.toQ gTag x)).length + bPrim ⟨.ptEnc, sessDomIn ℓ Pt .ptEnc x⟩ at hS
      exact (show ((instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y)).length ≤
        bPrim ⟨.ptEnc, sessDomIn ℓ Pt .ptEnc x⟩ by omega).trans (hbCap .ptEnc _ rfl)
    · let gTag : I_slot.Tag := .inl (.inl ⟨.inr (.inr symOp), ho⟩)
      unfold ShortAnsAt at hS
      have hsp : BitCodec.encode (⟨⟨gTag, x⟩, y⟩ : Σ q : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q) =
          BitCodec.encode (B.toQ gTag x) ++ (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
        cases symOp <;> rfl
      have hdom : BitCodec.encode (⟨gTag, x⟩ : (wireSpec I_slot).Domain) = BitCodec.encode (B.toQ gTag x) := rfl
      have htoQ : B.toQ gTag x = .inl ⟨.sym symOp, sessDomIn ℓ Pt (.sym symOp) x⟩ := by cases symOp <;> rfl
      rw [hsp, hdom, List.length_append] at hS
      change _ ≤ (BitCodec.encode (B.toQ gTag x)).length + ansBudgetSum bPrim ansSlot (B.toQ gTag x) at hS
      rw [htoQ] at hS; dsimp only [ansBudgetSum] at hS
      exact (show ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y)).length ≤
        bPrim ⟨.sym symOp, sessDomIn ℓ Pt (.sym symOp) x⟩ by omega).trans (hbCap (.sym symOp) _ rfl)
  · exact nomatch hs
  · let gTag : I_slot.Tag := .inl (.inr (.inr g₀))
    let tCod := (slotOtccaTargetIface ℓ Pt).cod g₀
    let hnt := adm_noTbl tCod (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)
    unfold ShortAnsAt at hS
    have hsp := sessPrimAdd_encode_inr (ℓ := ℓ) (Pt := Pt) (W := SlotG Pt ℓ)
      ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ((slotOtccaWireBij ℓ Pt).ansFwd g₀ x y) _
      (slotG_sigma_split _ _)
    have hpair : BitCodec.encode (⟨⟨gTag, x⟩, y⟩ : Σ q : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q) =
        BitCodec.encode (B.toQ gTag x) ++ layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y :=
      hsp.trans (congrArg (BitCodec.encode (B.toQ gTag x) ++ ·) (slotOtcca_ans_layEnc g₀ x y).symm)
    have hdom : BitCodec.encode (⟨gTag, x⟩ : (wireSpec I_slot).Domain) = BitCodec.encode (B.toQ gTag x) := rfl
    rw [hpair, hdom, List.length_append] at hS
    change _ ≤ (BitCodec.encode (B.toQ gTag x)).length + ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) at hS
    exact (show (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tCod hnt) y).length ≤
      ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) by omega).trans (hSlotCap g₀ x)
  · exact Bool.noConfusion hU

/-! ## §2. Structural Depth, `LayoutOK`, `elimDyn` Transfer, & Phase Cost/Query Bounds -/

private theorem compOps_liftC_slot_local {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Γ t) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (K.liftC (compilePureComp MB c)) :=
  fs2Kit_compOps_liftC_hyb idOf (slotLiftKit ℓ Pt C encT w hw0 n_red)
    (slotSampL (n := n_red) hw0) (slotQueryM (n := n_red) hw0)
    (slotSampOps hw0) (slotQueryOps hw0) c

private theorem slot2_lift_phases {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w)
    (pInit : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) [.unit] (.prod .unit stTy))
    (pPre : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) [stTy, ratchetQ] (A2PreOut ℓ Pt))
    (pCD : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) [stTy, .bool] .unit)
    (pRes : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) [stTy, .unit, .unit] (.prod ratchetR stTy))
    (pPost : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) [stTy, ratchetQ] (.prod ratchetR stTy))
    (pFin : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) [stTy, .bool, .unit] .bool) :
    let K := slotLiftKit ℓ Pt C encT w hw n
    let MB := mkHybMacroBundle C encT idOf K _
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit)
          (fsaeadRatchetCodec ℓ Pt) (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
          { σ := stTy, π := .unit, init := pInit, handlePre := pPre,
            chDone := pCD, resume := pRes, handlePost := pPost, finish := pFin }))
    RL.init = K.liftC (compilePureComp MB pInit) ∧
    RL.handlePre = K.liftC (compilePureComp MB pPre) ∧
    RL.chDone = K.liftC (compilePureComp MB pCD) ∧
    RL.resume = K.liftC (compilePureComp MB pRes) ∧
    RL.handlePost = K.liftC (compilePureComp MB pPost) ∧
    RL.finish = K.liftC (compilePureComp MB pFin) :=
  fs2Kit_lift_twoStage_phases idOf (slotLiftKit ℓ Pt C encT w hw n)
    (slotSampL (n := n) hw) (slotQueryM (n := n) hw)
    (multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro
    (fun s => by rcases s with ⟨⟩ | (_ | _ | ⟨_ | _⟩) <;> rfl)
    (fun g => by cases g <;> rfl) pInit pPre pCD pRes pPost pFin

private theorem multiSampMacro_cDepth_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (s) :
    cDepth ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ 35 := by
  rcases s with ⟨⟨⟩⟩ | (_ | _ | b)
  · dsimp only [multiMacroBundle, sampleIdealComp, sampleU64Comp, signalEncodeSerOnlyExpr,
      exprWkTop1, Expr.renameM, lHeaderExpr, saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr,
      opPure, opPtEncPk, opSym, cDepth, eDepth]; decide
  · dsimp only [multiMacroBundle, cDepth, eDepth]; decide
  · dsimp only [multiMacroBundle, cDepth, eDepth]; decide
  · cases b <;> (dsimp only [multiMacroBundle, cDepth, eDepth]; decide)

private theorem multiQueryMacro_cDepth_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (g) :
    cDepth ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) ≤ 35 := by
  cases g <;> (dsimp only [multiMacroBundle, cDepth, eDepth]; decide)

private theorem static_multiRed_cDepth_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool) :
    let Rz := fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf qR la
    let Ra := fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la
    cDepth Rz.init ≤ 450 ∧ cDepth Rz.handlePre ≤ 450 ∧ cDepth Rz.chDone ≤ 450 ∧
    cDepth Rz.resume ≤ 450 ∧ cDepth Rz.handlePost ≤ 450 ∧ cDepth Rz.finish ≤ 450 ∧
    cDepth Ra.finish ≤ 450 := by
  intro Rz Ra
  let M := multiMacroBundle (Pt := Pt) C ℓ encT idOf
  have hM : ∀ {Γ t} (c : Comp _ _ Γ t), cDepth (compilePureComp M c) ≤ 2 * cDepth c + 35 * cBranches c :=
    cDepth_compilePureComp_le_branches M (hybOpMacro_eDepth_le_local C encT idOf)
      (multiSampMacro_cDepth_le_local C encT idOf) (multiQueryMacro_cDepth_le_local C encT idOf)
  let I₀' := otccaIface (S := Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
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
  let sEncOpt : Option (∀ {Δ}, Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)) →
      Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT) Δ (CryptoGames.FSAEAD.Costed.bt .ct)) :=
    some (fun {Δ} => otSpecialEncC (Γ := Δ) ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let sDecOpt : Option (∀ {Δ}, Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)) →
      Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT) Δ (.opt (CryptoGames.FSAEAD.Costed.bt .msg))) :=
    some (fun {Δ} => otSpecialDecC (Γ := Δ) ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  have hPreDB := hybHandlePreC_cDepth_cBranches_le (I₀ := I₀') ae G 1 1 maxForwardJumps qR N N la sampId sEncOpt sDecOpt
    (dE := 40) (bE := 3) (dD := 40) (bD := 3) (by decide) (by decide)
    (fun {Δ} => by
      change cDepth (encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 N sampId sEncOpt (Γ := Δ)) ≤ 40 ∧
        cBranches (encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 N sampId sEncOpt (Γ := Δ)) ≤ 3
      dsimp only [encIdxBody, sampId, sEncOpt, otSpecialEncC, hsKeysT, isCompromisedE, isCompromisedBody,
        hsCorrAt, aeadEncE, callE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        cDepth, eDepth, cBranches, eBranches]; exact ⟨by omega, by omega⟩)
    (fun {Δ} => by
      change cDepth (decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 N sDecOpt (Γ := Δ)) ≤ 40 ∧
        cBranches (decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        ae G 1 1 N sDecOpt (Γ := Δ)) ≤ 3
      dsimp only [decIdxBody, sDecOpt, otSpecialDecC, hsKeysT, isCompromisedE, isCompromisedBody,
        hsCorrAt, aeadDecE, callE, callC, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        cDepth, eDepth, cBranches, eBranches]; exact ⟨by omega, by omega⟩)
  have hResDB := hybResumeC_cDepth_cBranches_le (I₀ := I₀') ae G 1 1 maxForwardJumps qR la
  let Pz := multiRedProg ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps N la
  let Pa := multiRedAuthProg ae G 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps N la
  have hRz_eq : Rz.init = compilePureComp M Pz.init ∧ Rz.handlePre = compilePureComp M Pz.handlePre ∧
      Rz.chDone = compilePureComp M Pz.chDone ∧ Rz.resume = compilePureComp M Pz.resume ∧
      Rz.handlePost = compilePureComp M Pz.handlePost ∧ Rz.finish = compilePureComp M Pz.finish ∧
      Ra.finish = compilePureComp M Pa.finish := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hRz_eq.1, hRz_eq.2.1, hRz_eq.2.2.1, hRz_eq.2.2.2.1, hRz_eq.2.2.2.2.1,
    hRz_eq.2.2.2.2.2.1, hRz_eq.2.2.2.2.2.2]
  have hPz_init : cDepth Pz.init = 10 ∧ cBranches Pz.init = 1 := ⟨rfl, rfl⟩
  have hPz_cd : cDepth Pz.chDone = 2 ∧ cBranches Pz.chDone = 1 := ⟨rfl, rfl⟩
  have hPz_post : cDepth Pz.handlePost = 4 ∧ cBranches Pz.handlePost = 1 := ⟨rfl, rfl⟩
  have hPa_fin : cDepth Pa.finish = 2 ∧ cBranches Pa.finish = 1 := ⟨rfl, rfl⟩
  have hPz_fin : cDepth Pz.finish ≤ 15 ∧ cBranches Pz.finish ≤ 1 := by
    change cDepth (hybFinishC ae G 1 1 la) ≤ 15 ∧ cBranches (hybFinishC ae G 1 1 la) ≤ 1
    cases la <;> exact ⟨by dsimp only [hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE,
        Expr.v0, Expr.v1, cDepth, eDepth]; omega,
      by dsimp only [hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE,
        Expr.v0, Expr.v1, cBranches, eBranches]; omega⟩
  exact ⟨(hM Pz.init).trans (by clear * - hPz_init; omega),
    (hM Pz.handlePre).trans ((Nat.add_le_add (Nat.mul_le_mul_left 2 hPreDB.1) (Nat.mul_le_mul_left 35 hPreDB.2)).trans (by decide)),
    (hM Pz.chDone).trans (by clear * - hPz_cd; omega),
    (hM Pz.resume).trans ((Nat.add_le_add (Nat.mul_le_mul_left 2 hResDB.1) (Nat.mul_le_mul_left 35 hResDB.2)).trans (by decide)),
    (hM Pz.handlePost).trans (by clear * - hPz_post; omega),
    (hM Pz.finish).trans (by clear * - hPz_fin; omega),
    (hM Pa.finish).trans (by clear * - hPa_fin; omega)⟩

private def ExtAdv2Structural {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (R_ext : A2ExtRed ℓ Pt C encT) : Prop :=
  let R0 := instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext
  (noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handlePre = true ∧
   noLIdsC R_ext.chDone = true ∧ noLIdsC R_ext.resume = true ∧
   noLIdsC R_ext.handlePost = true ∧ noLIdsC R_ext.finish = true) ∧
  (cDepth R0.init ≤ 450 ∧ cDepth R0.handlePre ≤ 450 ∧
   cDepth R0.chDone ≤ 450 ∧ cDepth R0.resume ≤ 450 ∧
   cDepth R0.handlePost ≤ 450 ∧ cDepth R0.finish ≤ 450)

private theorem extAdv2Structural_multiRed {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) (la isAuth : Bool) :
    ExtAdv2Structural
      (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la : A2ExtRed ℓ Pt C encT)
       else dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la) := by
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    noLIdsC_compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (noLIdsC_multiSampMacroExt C encT) (noLIdsC_multiQueryMacroExt C encT)
  have hSt := static_multiRed_cDepth_le (Pt := Pt) (ℓ := ℓ) C encT (idsOf defaultIdKey defaultIdKey) qR la
  by_cases hG : ℓ < 10 ^ 6
  · cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp (config := { proj := false }) only [ExtAdv2Structural]
      rw [dynFsMultiRedExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey qR la]
      have h1 : dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la = fsMultiRedAtomicExt (Pt := Pt) ℓ C encT qR la := ite_pos_local hG _ _
      have h2 : (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf defaultIdKey defaultIdKey) qR).multiRed la =
          fsMultiRedAtomic C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la := ite_pos_local hG _ _
      rw [h1, h2]
      dsimp only [fsMultiRedAtomicExt, compilePureTwoStageRed]
      exact ⟨⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩,
        ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1⟩⟩
    · simp only [↓reduceIte]; dsimp (config := { proj := false }) only [ExtAdv2Structural]
      rw [dynFsMultiRedAuthExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey qR la]
      have h1 : dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la = fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT qR la := ite_pos_local hG _ _
      have h2 : (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf defaultIdKey defaultIdKey) qR).multiRedAuth la =
          fsMultiRedAuthAtomic C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la := ite_pos_local hG _ _
      rw [h1, h2]
      dsimp only [fsMultiRedAuthAtomicExt, compilePureTwoStageRed]
      have hAE : (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR la).init =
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
      rw [hAE.1, hAE.2.1, hAE.2.2.1, hAE.2.2.2.1, hAE.2.2.2.2]
      exact ⟨⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩,
        ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.2⟩⟩
  · cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp (config := { proj := false }) only [ExtAdv2Structural]
      rw [dynFsMultiRedExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey qR la]
      have h1 : dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la = dummyTwoStageRed .unit (.inl .none) .unit (.bool false) := ite_neg_local hG _ _
      have h2 : (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf defaultIdKey defaultIdKey) qR).multiRed la =
          dummyTwoStageRed .unit (.inl .none) .unit (.bool false) := ite_neg_local hG _ _
      rw [h1, h2]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]; decide⟩
    · simp only [↓reduceIte]; dsimp (config := { proj := false }) only [ExtAdv2Structural]
      rw [dynFsMultiRedAuthExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey qR la]
      have h1 : dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la = dummyTwoStageRed .unit (.inl .none) .unit (.bool false) := ite_neg_local hG _ _
      have h2 : (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf defaultIdKey defaultIdKey) qR).multiRedAuth la =
          dummyTwoStageRed .unit (.inl .none) .unit (.bool false) := ite_neg_local hG _ _
      rw [h1, h2]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]; decide⟩

private theorem layoutOK_of_extAdv2Structural {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (R_ext : A2ExtRed ℓ Pt C encT) (hStr : ExtAdv2Structural R_ext) :
    let E := A2E ℓ Pt C encT w
    let EC := A2EC ℓ Pt C encT w hw0 n_red
    let RL := A2RL ℓ Pt C encT w hw0 R_ext
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish) := by
  have hExtR : ExtR 7 (A2E ℓ Pt C encT w) := by
    dsimp only [A2E]; rw [fsEMF_eq_fsEMF0 C encT]; exact fsEMF0_extR ℓ Pt C encT w hw64
  have hqcR : ∀ g, (slotOtccaQC ℓ Pt C encT w hw0 n_red).rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _)
    · exact show 1 ≤ 5 by decide
    · exact nomatch hs
    · exact show 1 ≤ 5 by decide
    · exact show 1 ≤ 5 by decide
  exact fs2Kit_layoutOK_of_elimDyn2 (slotLiftKit ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w)
    (compReq_asm_le_cDepth _ hExtR (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w hw0) w hw0)
      (slotOtccaQC ℓ Pt C encT w hw0 n_red) (fun _ => show 1 ≤ 5 by decide) hqcR) R_ext hStr.1 hStr.2

private theorem adv2_liftP_elimDyn_transfer {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w)
    (idA idB : IdentityKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hno : noLIdsC c = true) (ρ_st : Env Γ) (ρ_dyn : Env Δ)
    (hren : ∀ ⦃u⦄ (v : Var (Γ ++ [IdsT ℓ Pt]) u),
      ρ_dyn.get (ren v) = (appendEnv ρ_st (.cons (idA, idB) .nil)).get v) :
    let c_dyn := adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM ren (elimDynComp (pureOpLiftFs ℓ Pt C encT) c))
    let c_st := adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)
    (compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) c_st ρ_st →
     compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) c_dyn ρ_dyn) ∧
    gsupp (A2I ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red) (wireEval c_dyn ρ_dyn) =
      gsupp (A2I ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red) (wireEval c_st ρ_st) ∧
    exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) c_dyn ρ_dyn ≤
      exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) c_st ρ_st :=
  fs2Kit_elimDyn_transfer (slotLiftKit ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) hWin idA idB ren c hno ρ_st ρ_dyn hren

/-! ## §3. Static Phase Costs, Wrapper Bounds, & `wTagGame` Query Equalities -/

private theorem multiSampMacro_lift_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * multiSC s := by
  have hc := multiSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt) (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (stbl := noStbl _) ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with u | (_ | N | (_ | _))
  · cases u
    have hov : ovC (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (.inl ())) ≤ 2500 := by
      dsimp only [multiMacroBundle, fsTblAdv, sampleIdealComp, sampleU64Comp]
      simp only [ovC, ovG, qFree, opPure, fsTbl, OpQTbl.sum, OpQTbl.none', ↓reduceIte, Nat.zero_add]
      exact ovE_sampleIdeal_ret_le_2500 C encT (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    have := hl.trans (Nat.add_le_add_left hov _); dsimp only [multiSC] at hc ⊢; omega
  all_goals (change _ ≤ _ + 0 at hl; dsimp only [multiSC] at hc ⊢; omega)

private theorem multiQueryMacro_lift_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (g) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)).cost + 2 ≤ 5 * multiQC g := by
  have hc := multiQueryMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ g
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt) (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (stbl := noStbl _) ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)
  cases g <;> (change _ ≤ _ + 0 at hl; dsimp only [multiQC] at hc ⊢; omega)

private theorem adv2_static_phase_costs {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool) :
    let RLm := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) la))
    let RLa := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) la))
    (RLm.init.cost ≤ 5 * (500 + fsQ q) ∧ RLm.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
     RLm.chDone.cost ≤ 50 ∧ RLm.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
     RLm.handlePost.cost ≤ 100 ∧ RLm.finish.cost ≤ 500) ∧
    (RLa.init.cost ≤ 5 * (500 + fsQ q) ∧ RLa.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
     RLa.chDone.cost ≤ 50 ∧ RLa.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
     RLa.handlePost.cost ≤ 100 ∧ RLa.finish.cost ≤ 500) := by
  intro RLm RLa
  have hmfj : maxForwardJumps = 25000 := rfl
  let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
  have hN : mSlot ≤ fsQ q + 25002 := by dsimp only [mSlot]; split_ifs <;> omega
  have hb0 : bits 0 = 1 := rfl
  let I₀' := otccaIface (S := Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := multiSC) (qC := multiQC)
    (by dsimp [multiSC]; omega) (by dsimp [multiSC]; omega) hN hN la
    (fun {Δ} ia => Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT) (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun {Δ} ia => by change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    (fun {Δ} x => by
      dsimp only [I₀', otSpecialEncC, callC, Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps',
        Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface', Ops.sum, CryptoGames.PRG.Costed.prgOps,
        CryptoGames.OTCCA.Costed.otccaOps, otccaIface, Iface.withSamp, Expr.v0, Expr.v1,
        Computational.Proofs.ReductionDsl.FsAtomicBounds.compCostBoundUB, exprCostBoundUB, multiSC, multiQC]; omega)
    (fun {Δ} x => by change exprCostBoundUB hybOpCU x + 63000 ≤ exprCostBoundUB hybOpCU x + 70000; omega)
  have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf (I₀ := I₀') (sC := multiSC) (qC := multiQC)
    (by dsimp [multiSC]; omega) (fsQ q) la
  have h5 : ∀ {Γ t} (c : Comp _ _ Γ t), cleanC c = true →
      (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤
        5 * compCostBound hybOpCU multiSC multiQC c := fun c hc =>
    liftC_compilePureComp_cost_le5 _ _ _ _ _ _ (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le_local C encT idOf _ (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) hℓ)
      (multiSampMacro_lift_le_local C encT idOf hℓ) (multiQueryMacro_lift_le_local C encT idOf hℓ) hc
  have hRsEq : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t),
      (Comp.inlR _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
        (liftC (reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) c))).cost =
      (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt)) c).cost :=
    fun c => (cost_inlR _ _ _).trans (liftC_reSampC_cost (fsSampFn ℓ Pt w hw0) _ _ c)
  have hcI : RLm.init.cost ≤ 5 * (500 + fsQ q) := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5
      (by dsimp only [multiRedProg, initHSE, mkHS, Expr.v0, compCostBound, exprCostBound, multiSC]; simp only [hb0]; omega))
  have hcP : RLm.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5 hh)
  have hcC : RLm.chDone.cost ≤ 50 := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (by dsimp only [multiRedProg, hybChDoneC, compCostBound, exprCostBound]; omega)
  have hcR : RLm.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5 hr)
  have hcO : RLm.handlePost.cost ≤ 100 := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (by dsimp only [multiRedProg, hybHandlePostC, Expr.v0, compCostBound, exprCostBound]; omega)
  have hcFm : RLm.finish.cost ≤ 500 := by
    dsimp only [RLm, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (by dsimp only [multiRedProg, hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE, Expr.v0, Expr.v1, compCostBound, exprCostBound]; omega)
  have hcFa : RLa.finish.cost ≤ 500 := by
    dsimp only [RLa, fsLiftRest2, liftRestRed2, reSampR2, fsMultiRedAuthAtomic, compilePureTwoStageRed]
    rw [hRsEq]; exact (h5 _ rfl).trans (by dsimp only [multiRedAuthProg, hybFinishAuthC, compCostBound, exprCostBound]; omega)
  exact ⟨⟨hcI, hcP, hcC, hcR, hcO, hcFm⟩, ⟨hcI, hcP, hcC, hcR, hcO, hcFa⟩⟩

private theorem liftE_queries_zero_of_inl_zero {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T')
    (tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O T')
    (stbl : Computational.Proofs.ReductionDsl.OpQuery.SampQTbl I T')
    (wQ : (withOpQ I Emb tbl stbl).Tag → ℕ)
    (hw : ∀ g : {o : O.Op // (tbl o).isSome = true}, wQ (.inl g) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      (liftE I Emb tbl stbl e).queries wQ (fun _ => 0) = 0 := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    dsimp only [liftE]; split_ifs with h
    · dsimp only [Comp.queries]; rw [ih, hw ⟨o, h⟩]
    · exact guardQ_queries_zero tbl wQ _ _ (by dsimp only [Comp.queries]; rw [ih])
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    exact guardQ_queries_zero tbl wQ _ _ (by dsimp only [Comp.queries]; rw [ih])
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    exact guardQ_queries_zero tbl wQ _ _ (by dsimp only [Comp.queries, Comp.wk1]; simp only [queries_renameM_eq, ih1, ih2])
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
    exact guardQ_queries_zero tbl wQ _ _ (by dsimp only [Comp.queries]; simp only [queries_renameM_eq, ih1, ih2, Nat.mul_zero, Nat.add_zero])
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact guardQ_queries_zero tbl wQ _ _ (by dsimp only [Comp.queries, Comp.wk1, Comp.wk2]; simp only [queries_renameM_eq, ih1, ih2, ih3, max_self, Nat.mul_zero, Nat.add_zero])

private theorem queries_wTagGame_liftC_compilePureComp {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Γ t) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    (K.liftC (compilePureComp MB c)).queries
        (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) := by
  intro K MB
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  let wG₀ : I_wq.Tag → ℕ := fun g => wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0) (.inl g)
  have hLiftE0 : ∀ {Δ' u'} (e : Expr (atomicFsOps ℓ Pt C encT) Δ' u'),
      (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).queries wG₀ (fun _ => 0) = 0 :=
    fun e => liftE_queries_zero_of_inl_zero K.I₀R K.Emb K.tbl (noStbl K.I₀R) wG₀ (fun _ => rfl) e
  have hLiftC1 : ∀ {Δ' u'} (c1 : Comp (atomicFsOps ℓ Pt C encT) K.I₀R Δ' u'),
      (liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R) c1).queries wG₀ (fun _ => 0) = c1.queries (fun _ => 1) (fun _ => 0) := by
    intro _ _ c1
    induction c1 with
    | ret e => exact hLiftE0 e
    | sample s e =>
      change Comp.queries wG₀ (fun _ => 0)
        (if qFree K.tbl e = true then Comp.sample (I := I_wq) s e
         else (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).bind (Comp.sample (I := I_wq) s (.var .zero))) = 0
      cases hq : qFree K.tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).queries wG₀ (fun _ => 0) + 0 = 0; rw [hLiftE0]
      · simp only [↓reduceIte]; rfl
    | query g₀ e =>
      change Comp.queries wG₀ (fun _ => 0)
        (if qFree K.tbl e = true then Comp.query (I := I_wq) (.inr (.inr g₀)) e
         else (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).bind (Comp.query (I := I_wq) (.inr (.inr g₀)) (.var .zero))) = 1
      cases hq : qFree K.tbl e
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e).queries wG₀ (fun _ => 0) + 1 = 1; rw [hLiftE0, Nat.zero_add]
      · simp only [↓reduceIte]; rfl
    | bind _ _ ih1 ih2 => dsimp only [liftC, Comp.queries]; rw [ih1, ih2]
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [liftC]; split_ifs <;> simp only [Comp.queries, Comp.wk1, queries_renameM_eq, hLiftE0, ih1, ih2, Nat.zero_add]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [liftC]; split_ifs <;> simp only [Comp.queries, Comp.wk1, queries_renameM_eq, hLiftE0, ih, Nat.zero_add, Nat.add_zero, Nat.mul_zero]
  have hReS : (reSampC (fsSampFn ℓ Pt w hw0) (compilePureComp MB c)).queries (fun _ => 1) (fun _ => 0) =
      (compilePureComp MB c).queries (I := slotOtccaTargetIface ℓ Pt) (fun _ => 1) (fun _ => 0) :=
    queries_reSampC (I := slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) (compilePureComp MB c)
  dsimp only [Fs2LiftKit.liftC]
  refine (queries_inlR_zero_samp I_wq K.Rt wTagGame _).trans ((hLiftC1 _).trans (hReS.trans ?_))
  clear hReS
  induction c with
  | ret _ => rfl
  | sample s _ =>
    dsimp only [compilePureComp, mkHybMacroBundle, Comp.queries, compWkTop1]
    rw [queries_renameM_eq (fun _ => 1) (fun _ => 0)]; rcases s with ⟨⟨⟩⟩ | (_ | _ | (_ | _)) <;> rfl
  | query g₀ _ =>
    dsimp only [compilePureComp, mkHybMacroBundle, Comp.queries, compWkTop1]
    rw [queries_renameM_eq (fun _ => 1) (fun _ => 0)]; cases g₀ <;> rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact congrArg₂ max ih1 ih2
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih => exact congrArg (n * ·) ih

/-! ## §4. Tight `cap`-Parameterized `hybCompOK` (`otSpecialDecC`, `decIdxBody`, `receiveBody`) -/

section AdvPhaseClose

private def advCapPair (ℓ n_red : ℕ) : ℕ := sessQueryMaxFs ℓ n_red + 2 ^ 15

private theorem advCapPair_le_slot (ℓ n_red : ℕ) : advCapPair ℓ n_red ≤ sessQueryMaxSlot ℓ n_red := by
  dsimp only [advCapPair, sessQueryMaxFs, sessQueryMaxSlot]; omega

private def advXP_tight (ℓ n_red q : ℕ) : ℕ :=
  fsQ q * 2 ^ 30 + 360 * advCapPair ℓ n_red + 1220000 * ℓ + (2 ^ 36 + 2 ^ 35)

private theorem advXP_tight_le_fsOtherXMax (ℓ n_red q : ℕ) : advXP_tight ℓ n_red q ≤ fsOtherXMax ℓ n_red q := by
  dsimp only [advXP_tight, advCapPair, sessQueryMaxFs, fsOtherXMax]; omega

private def advXR_tight (q : ℕ) : ℕ := 33000000000 * fsQ q + 2 ^ 20

private theorem advXR_tight_le_fsOtherXMax (ℓ n_red q : ℕ) : advXR_tight q ≤ fsOtherXMax ℓ n_red q := by
  dsimp only [advXR_tight, fsOtherXMax]; omega

private theorem advXI_tight_le_fsOtherXMax (ℓ n_red q : ℕ) : 2 ^ 20 ≤ fsOtherXMax ℓ n_red q := by
  dsimp only [fsOtherXMax]; omega

private theorem ite_true_left {c : Bool} {P : Prop} (h : c = false → P) :
    (if c = true then True else P) := by cases c <;> [exact h rfl; exact trivial]

private theorem otSpecialDecC_cap_ok {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) (hw : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (_hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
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
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae).eval ρ).1.2)).length ≤ cap ∧
      WireSaltCtBound cap
        ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n_red) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae).eval ρ).2) :
    hybCompOK idOf (slotLiftKit ℓ Pt C encT w hw n_red)
      (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw) P
      (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae)
      (fun _ _ => True) (200 * cap + 1000 * ℓ + 2 ^ 24) := by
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
    liftE_noOpE_hyb_ok idOf K sampL queryM hno (fun ρ hp hρ => (hiae ρ hp hρ).1) (fun ρ hp hρ => by
      obtain ⟨_, hi0, had, hct0⟩ := hiae ρ hp hρ
      rcases h : (compilePureExpr MB iae).eval ρ with ⟨⟨idx, ad⟩, ct⟩; rw [h] at hi0 had hct0
      have hi : (idx : ℕ) < 2 ^ 60 := hi0; have hct : 9 * ct.1.1.length + 1 ≤ cap := hct0
      dsimp only at had ⊢
      exact ⟨lt_trans hi (by omega : (2 : ℕ) ^ 60 < 2 ^ 64), had, (Nat.le_div_iff_mul_le (by omega : 0 < 9)).mpr (by omega)⟩)
  exact (slotLiftKit_queryDec_ok (n := n_red) (Lad := cap) (Lser := cap / 9) hWin hℓ hW C encT hw heArg).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial)
    (by have hdiv : 9 * (cap / 9) ≤ cap := Nat.mul_div_le _ 9; generalize cap / 9 = D at hdiv ⊢; omega)

private def ReceiveInP0 {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (cap maxSkip qR u : ℕ) {Γ : List (Ty (HSig0 Pt ℓ))} :
    Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      (.prod (.prod (.opt (Ty.base FSort.msg))
        (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)) → Prop :=
  fun ρ => (envHd ρ).1.2.2.1 < 2 ^ 60 ∧
    (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ cap ∧
    WireSaltCtBound cap (envHd ρ).1.2.2.2 ∧
    HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2

section CapOKShared
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
  (K : Fs2LiftKit ℓ Pt C encT w hw n_red) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
  (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
    [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
  (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
    [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))

private theorem decIdxBody_cap_ok
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red) (mSlot : ℕ) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : A2SDecTy C encT idOf I₀_hyb) (hsDec : A2SDecOK idOf K sampL queryM cap specialDec)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          (.prod (.prod (.opt (Ty.base FSort.msg))
            (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ)) =>
        (envHd ρ).1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.2.1)).length ≤ cap ∧
        WireSaltCtBound cap (envHd ρ).1.2.2.2)
      (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (Γ := Γ) mSlot specialDec)
      (fun _ _ => True) (360 * cap + 4000 * ℓ + 2 ^ 28) := by
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hFitM : Fits w mSlot := fits_of_lt_2pow64 hWin (by omega)
  have hFitM1 : Fits w (mSlot + 1) := fits_of_lt_2pow64 hWin (by omega)
  let P0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      (.prod (.prod (.opt (Ty.base FSort.msg))
        (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ)) → Prop :=
    fun ρ => (envHd ρ).1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.2.1)).length ≤ cap ∧
      WireSaltCtBound cap (envHd ρ).1.2.2.2
  let realArm : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      (.prod (.prod (.opt (Ty.base FSort.msg))
        (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ) (.opt (.base .msg)) :=
    .ret (.caseOpt (.tget (hsKeysT (.snd (.var .zero))) (.sub (.fst (.snd (.fst (.var .zero)))) (.nat 1))) .none
      (.op (O := HOps0 C ℓ encT idOf) (.inr .dec)
        (.pair (.var .zero) (.pair (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
          (.fst (.snd (.snd (.fst (.var (.succ .zero))))))) (.snd (.snd (.snd (.fst (.var (.succ .zero))))))))))
  have hReal : ∀ {P' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        (.prod (.prod (.opt (Ty.base FSort.msg))
          (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ)) → Prop},
      (∀ ρ, P' ρ → P0 ρ) → hybCompOK idOf K sampL queryM P' realArm (fun _ _ => True) (350 * cap + 2000 * ℓ + 2 ^ 27) := by
    intro P' hP'
    apply hybCompOK.weaken_B
    · exact liftC_ret_hyb_ok idOf K sampL queryM
        (liftE_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
          (by dsimp only [HOps0, Ops.sum, CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
                Sum.elim, hsKeysT, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
              rw [qFree_renameM]; rfl)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial, hFit1⟩) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (liftE_compileOp_ok (Pa := fun x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2) idOf K sampL queryM (.inr .dec) _
            (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩)
              (fun ρ1 hp1 _ => by
                cases ρ1 with | cons _ ρ0 =>
                  have hp0 := hP' ρ0 hp1.1; cases ρ0 with | cons x _ =>
                    dsimp only [P0, envHd, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar] at hp0 ⊢
                    simp only [env_get_zero, env_get_succ]; exact ⟨fig8PubAdBound_of_enc_len _ hp0.2.1, hp0.2.2⟩))
            (op_aeadDec_ok idOf K hWin hPtF hℓ hW cap hcap)))
    · omega
  dsimp only [decIdxBody]
  apply hybCompOK.weaken_B
  · exact liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
      (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨⟨trivial, hFit0⟩, exprFitsW_isCompromisedE_local idOf K sampL queryM trivial trivial⟩)
          (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (match hSpec : specialDec with
         | none => hReal (fun _ h => h.1.1)
         | some sDec => by
           apply hybCompOK.weaken_B
           · exact liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
               (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
                 (fun _ _ _ => ⟨⟨trivial, hFitM, hFit1, hFitM1⟩, exprFitsW_isCompromisedE_local idOf K sampL queryM trivial trivial⟩)
                 (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
               (hsDec sDec hSpec _ rfl (fun ρ hp _ => by
                 have hp0 := hp.1.1.1; cases ρ with | cons x _ =>
                   dsimp only [P0, envHd, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hp0 ⊢
                   exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hp0.1, hp0.2.1, hp0.2.2⟩))
               (hReal (fun _ h => h.1.1.1))
           · omega))
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
  · omega

private theorem hybCompOK_weaken_B_local {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {c : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {B B' : ℕ} (h : hybCompOK idOf K sampL queryM P c Q B) (hle : B ≤ B') :
    hybCompOK idOf K sampL queryM P c Q B' := h.weaken_B hle

private theorem hybCompOK_conseq_local {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {P P' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {c : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    {Q Q' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {B B' : ℕ} (h : hybCompOK idOf K sampL queryM P c Q B)
    (hP : ∀ ρ, P' ρ → P ρ) (hQ : ∀ ρ y, P' ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    hybCompOK idOf K sampL queryM P' c Q' B' := h.conseq hP hQ hB

section IrredHybCapOK
attribute [local irreducible] hybCompOK

private theorem receiveSkipBr_cap_ok
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
    (maxSkip qR u mSlot : ℕ) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : A2SDecTy C encT idOf I₀_hyb) (hsDec : A2SDecOK idOf K sampL queryM cap specialDec)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ => ReceiveInP0 cap maxSkip qR u (Γ := Γ) ρ ∧ True)
      (Comp.bind (callC (.pair (.pair (.fst (.fst .v0))
          (.pair (.fst (.snd (.snd (.fst .v0)))) (.pair (.fst (.snd (.fst .v0))) (.snd (.snd (.snd (.fst .v0))))))) (.fst (.snd .v0)))
          (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot specialDec))
        (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
          (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v2)))) .v0))
            (.pair (skippedRemoveE (.fst (.snd .v2)) (.fst (.snd (.snd (.fst .v2))))) (.snd (.snd .v2)))))))
      (fun _ _ => True) (360 * cap + 4000 * ℓ + 2 ^ 29) :=
  hybCompOK_weaken_B_local idOf K sampL queryM (B := (0 + (360 * cap + 4000 * ℓ + 2 ^ 28)) + (0 + max 0 0))
    (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
      (liftC_callC_noOpE_ok idOf K sampL queryM rfl
        (Qa := fun _ (arg : (Option (Plain ℓ) × ℕ × fig8PubAdT.denote × wireSaltCtT.denote) × _) =>
          arg.1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV arg.1.2.2.1)).length ≤ cap ∧ WireSaltCtBound cap arg.1.2.2.2)
        (fun ρ hp _ => by cases ρ with | cons x _ => dsimp only [ReceiveInP0, envHd] at hp; exact ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩, hp.1.1, hp.1.2.1, hp.1.2.2.1⟩)
        (hybCompOK_conseq_local idOf K sampL queryM
          (decIdxBody_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap mSlot hmSlot specialDec hsDec)
          (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl))
      (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
          (fun _ _ _ => trivial))))
    (by omega)

private theorem receiveAfterMsg_cap_ok (hWin : RAMWordWindow w)
    (cap maxSkip qR u : ℕ) (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (Γ := Ty.base FSort.msg :: .opt (Ty.base FSort.msg) :: stTy ::
        .prod (.prod (.opt (Ty.base FSort.msg)) (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)
      (t := .prod (.opt (.prod .nat (Ty.base FSort.msg))) stTy)
      (fun ρ3 => (((((ReceiveInP0 cap maxSkip qR u (Γ := Γ) (envTl (envTl (envTl ρ3))) ∧ True) ∧ True) ∧ True) ∧
          (envHd (envTl (envTl ρ3))).1.2.2.2 = (envHd (envTl (envTl (envTl ρ3)))).2.1.2.2.2) ∧ True) ∧ True)
      (Comp.bind (callC (.pair (hsRecvIdx (.fst (.snd .v3))) (.pair (.fst (.snd (.snd (.fst .v3)))) (hsSkipped (.fst .v2))))
          (prependNewSkippedBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxSkip))
        (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v4)))) .v1)) (.pair (withSkippedE (.fst .v3) .v0) (.snd .v3)))))
      (fun _ _ => True) ((0 + ((maxSkip + 1) * 512 + 2 ^ 16)) + 0) :=
  have hBu : (maxSkip + 1) * u < 2 ^ 60 := by nlinarith
  liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
    (liftC_callC_noOpE_ok idOf K sampL queryM rfl
      (Qa := fun _ (arg : ℕ × ℕ × (ℕ → Bool)) =>
        arg.1 ≤ (maxSkip + 1) * u ∧ (∀ idx, arg.2.2 idx = true → idx ≤ (maxSkip + 1) * u + (maxSkip + 1)))
      (fun ρ3 hp3 _ => by
        cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ =>
          dsimp only [ReceiveInP0] at hp3; simp only [envHd_cons, envTl_cons] at hp3
          have hst0 : HybHsOK ℓ maxSkip qR u x.2.1 := hp3.1.1.1.1.1.1.2.2.2.1
          dsimp only [hsRecvIdx, hsSkipped, Expr.v2, Expr.v3, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]
          simp only [env_get_zero, env_get_succ]
          refine ⟨⟨trivial, ⟨trivial, trivial⟩⟩, hst0.2.2.1, fun idx hidx => ?_⟩
          rw [hp3.1.1.2] at hidx; exact (hst0.2.2.2.2.2.2.2.2 idx hidx).trans (Nat.le_add_right _ _))
      (hybCompOK_conseq_local idOf K sampL queryM
        (prependNewSkippedBody_ok idOf K sampL queryM hWin maxSkip ((maxSkip + 1) * u) hSkip hBu)
        (fun _ h => h.2) (fun _ _ _ _ => trivial) (by omega)))
    (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩) (fun _ _ _ => trivial))

private theorem receiveGenBr_cap_ok
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
    (maxSkip qR u jPos mSlot : ℕ) (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : A2SDecTy C encT idOf I₀_hyb) (hsDec : A2SDecOK idOf K sampL queryM cap specialDec)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (Γ := .prod (.prod (.opt (Ty.base FSort.msg)) (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)
      (t := .prod (.opt (.prod .nat (Ty.base FSort.msg))) stTy)
      (fun ρ => ((ReceiveInP0 cap maxSkip qR u (Γ := Γ) ρ ∧ True) ∧ True) ∧ True)
      (Comp.bind (genUpToC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          maxSkip jPos (.fst (.snd (.snd (.fst .v0)))) (.snd .v0))
        (Comp.bind (callC (.pair (.pair (.fst (.fst .v1))
            (.pair (.fst (.snd (.snd (.fst .v1)))) (.pair (.fst (.snd (.fst .v1))) (.snd (.snd (.snd (.fst .v1))))))) (.fst .v0))
            (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot specialDec))
          (.caseOpt .v0 (.ret (.pair .none .v1))
            (Comp.bind (callC (.pair (hsRecvIdx (.fst (.snd .v3))) (.pair (.fst (.snd (.snd (.fst .v3)))) (hsSkipped (.fst .v2))))
                (prependNewSkippedBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxSkip))
              (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v4)))) .v1)) (.pair (withSkippedE (.fst .v3) .v0) (.snd .v3))))))))
      (fun _ _ => True) (360 * cap + 4000 * ℓ + 2 ^ 35) :=
  have hNu : (maxSkip + 1) * u + (maxSkip + 1) < 2 ^ 60 := by nlinarith
  hybCompOK_weaken_B_local idOf K sampL queryM
    (B := ((maxSkip + 1) * 1300000 + 2 ^ 20) + ((0 + (360 * cap + 4000 * ℓ + 2 ^ 28)) + (0 + max 0 ((0 + ((maxSkip + 1) * 512 + 2 ^ 16)) + 0))))
    (liftC_bind_hyb_ok idOf K sampL queryM
      (Γ := .prod (.prod (.opt (Ty.base FSort.msg)) (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ)
      (Qa := fun ρ (s' : (HybStT ℓ Pt).denote) => s'.1.2.2.2 = (envHd ρ).2.1.2.2.2)
      (hybCompOK_conseq_local idOf K sampL queryM
        (genUpToC_ok idOf K sampL queryM hWin hℓ hW maxSkip jPos hSkip hjPos (N := (maxSkip + 1) * u) hNu
          (.fst (.snd (.snd (.fst .v0)))) rfl (.snd .v0) rfl
          (fun ρ hp _ => by cases ρ with | cons x _ => dsimp only [ReceiveInP0, envHd] at hp; exact ⟨trivial, trivial, hp.1.1.1.2.2.2.1.2.2.2.2.2.2.2.1, hp.1.1.1.2.2.2.2⟩))
        (fun _ h => h)
        (fun ρ s' _ hs' => by cases ρ with | cons x _ => dsimp only [envHd]; dsimp only [Expr.v0, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hs'; exact hs'.2.2.1)
        (by omega))
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
        (liftC_callC_noOpE_ok idOf K sampL queryM rfl
          (Qa := fun _ (arg : (Option (Plain ℓ) × ℕ × fig8PubAdT.denote × wireSaltCtT.denote) × _) =>
            arg.1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV arg.1.2.2.1)).length ≤ cap ∧ WireSaltCtBound cap arg.1.2.2.2)
          (fun ρ1 hp1 _ => by
            cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ =>
              simp only [envTl_cons] at hp1; dsimp only [ReceiveInP0, envHd] at hp1
              exact ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩, hp1.1.1.1.1.1, hp1.1.1.1.1.2.1, hp1.1.1.1.1.2.2.1⟩)
          (hybCompOK_conseq_local idOf K sampL queryM
            (decIdxBody_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap mSlot hmSlot specialDec hsDec)
            (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl))
        (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
          (receiveAfterMsg_cap_ok idOf K sampL queryM hWin cap maxSkip qR u hSkip hu hqR))))
    (by omega)

private theorem receiveBody_cap_ok
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n_red)
    (maxSkip qR u jPos mSlot : ℕ) (la : Bool)
    (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : A2SDecTy C encT idOf I₀_hyb) (hsDec : A2SDecOK idOf K sampL queryM cap specialDec)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM (ReceiveInP0 cap maxSkip qR u (Γ := Γ))
      (receiveBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot la specialDec)
      (fun _ _ => True) (360 * cap + 4000 * ℓ + (2 ^ 35 + 2 ^ 28)) := by
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hFitSkip : Fits w maxSkip := fits_of_lt_2pow64 hWin (lt_of_le_of_lt hSkip (by decide))
  dsimp only [receiveBody]
  refine hybCompOK_weaken_B_local idOf K sampL queryM
    (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
      (receiveSkipBr_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap maxSkip qR u mSlot hmSlot specialDec hsDec)
      (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun ρ hp _ => by
            cases ρ with | cons x _ =>
              dsimp only [ReceiveInP0, envHd] at hp
              have hmul : (maxSkip + 1) * u < 25001 * 2 ^ 32 :=
                Nat.mul_lt_mul_of_le_of_lt (Nat.succ_le_succ hSkip) (lt_trans hu hqR) (by decide)
              have hr1 : x.2.1.1.1.2.2 + 1 < 2 ^ 64 :=
                lt_of_le_of_lt (Nat.add_le_add_right hp.1.2.2.2.1.2.2.1 1) (lt_trans (Nat.add_lt_add_right hmul 1) (by decide : 25001 * 2 ^ 32 + 1 < 2 ^ 64))
              exact ⟨⟨trivial, ⟨trivial, hFit1, fits_of_lt_2pow64 hWin hr1⟩⟩, ite_true_left fun _ => ⟨hFitSkip, ⟨⟨trivial, trivial⟩, hFit1⟩⟩⟩)
          (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
        (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, exprFitsW_isCompromisedE_local idOf K sampL queryM trivial trivial⟩)
            (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
          (receiveGenBr_cap_ok idOf K sampL queryM hWin hPtF hℓ hW cap hcap maxSkip qR u jPos mSlot hSkip hu hqR hjPos hmSlot specialDec hsDec))))
    (by
      simp only [Nat.zero_add]
      exact max_le (Nat.add_le_add_left (by decide) _)
        (max_le (Nat.zero_le _) (max_le (Nat.zero_le _) (Nat.add_le_add_left (by decide) _))))

end IrredHybCapOK
end CapOKShared

/-! ## §5. Tight `exactXSum` on `handlePre` Across All 6 `FsPubG` Arms -/

private theorem exprExtra_zero_of_noOp {S : Sig} {O : Ops S} (E : ExtCode O)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : noOpE e = true) (ρ : Env Γ) :
    exprExtra E e ρ = 0 := Computational.Proofs.WordRAM.Session.FsSim2Inst.exprExtra_of_noOpE E ρ h

private theorem noOpE_compilePureExpr_local {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t}
    (h : noOpE e = true) : noOpE (compilePureExpr M e) = true :=
  Computational.Proofs.WordRAM.Session.FsSim2Inst.noOpE_compilePureExpr M h

private theorem qFree_of_noOpE_pure {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t} (h : noOpE e = true) :
    qFree tbl (compilePureExpr M e) = true :=
  Computational.Proofs.WordRAM.Session.FsSim2Base.qFree_of_noOpE tbl (noOpE_compilePureExpr_local M h)

private theorem pubPairFit_to_advCapPair {ℓ n_red : ℕ} {Pt : Type} [BitCodec Pt]
    {a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart}
    {c : ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32}
    (ha : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hc : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    (BitCodec.encode (fig8PubAdOfV (fig8PubAdV (ℓ := ℓ) (Pt := Pt) a))).length ≤ advCapPair ℓ n_red ∧
    WireSaltCtBound (advCapPair ℓ n_red) (lctV (ℓ := ℓ) (Pt := Pt) c).2 := by
  rw [fig8PubAdOfV_fig8PubAdV]
  have hc2 : (BitCodec.encode c.2).length ≤ sessQueryMaxFs ℓ n_red := by
    have hsp : (BitCodec.encode c).length = (BitCodec.encode c.1).length + (BitCodec.encode c.2).length := List.length_append
    omega
  have hlct : (lctV (ℓ := ℓ) (Pt := Pt) c).2 = wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2 := rfl
  have hlen := Computational.Proofs.WordRAM.Session.FsSim2Ops.encode_wireSaltCtOfV_len (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c.2)
  rw [wireSaltCtOfV_wireSaltCtV] at hlen
  refine ⟨ha, ?_⟩; rw [hlct]; dsimp only [WireSaltCtBound, advCapPair]; omega

private theorem gsupp_liftE_some_valFitsW_elim {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw0 : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw0 n_red) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    {Δ : List (Ty (HSig0 Pt ℓ))} {a : Ty (HSig0 Pt ℓ)}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop}
    (e : Expr (HOps0 C ℓ encT idOf) Δ (.opt a))
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (.opt a)).denote → Prop}
    {B : ℕ} (hok : hybExprOK idOf K sampL queryM P e Q B)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    (Goal : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote → Prop)
    (hGoal : ∀ x, ValFitsW w (aEnc ℓ Pt) (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) x → Goal x) :
    ∀ x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote,
      some x ∈ gsupp K.padI K.A (wireEval (K.liftE (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) e)) ρ) →
      Goal x :=
  fun x hx => hGoal x (compFitsW_val w (aEnc ℓ Pt) K.A _ ρ hρ (hok.fits ρ hp hρ) (some x) hx)

section AdvHandlePreX
variable {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)

private abbrev A2K (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) :=
  slotLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red
private abbrev A2SL (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) :=
  slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) (pos_of_ramWordWindow hWin)
private abbrev A2QM (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) :=
  slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) (pos_of_ramWordWindow hWin)
private abbrev A2MB (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :=
  mkHybMacroBundle C encT (idsOf idA idB) (A2K (ℓ := ℓ) (Pt := Pt) (n_red := n_red) hWin C encT) _
    (A2SL (ℓ := ℓ) (Pt := Pt) (n_red := n_red) hWin C encT) (A2QM (ℓ := ℓ) (Pt := Pt) (n_red := n_red) hWin C encT)

private theorem adv2_hOK_le {Δ u P Q B} (c : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) Δ u)
    (hok : hybCompOK (idsOf idA idB) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT) (A2SL (ℓ := ℓ) (n_red := n_red) hWin C encT) (A2QM (ℓ := ℓ) (n_red := n_red) hWin C encT) P c Q B)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) (hP : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) c)) ρ ≤ B :=
  fs2Kit_hyb_hOK_le (idsOf idA idB) hWin (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT)
    (A2SL (ℓ := ℓ) (n_red := n_red) hWin C encT) (A2QM (ℓ := ℓ) (n_red := n_red) hWin C encT)
    (slotSampOps (pos_of_ramWordWindow hWin)) (slotQueryOps (pos_of_ramWordWindow hWin)) c hok ρ hP hρ

private theorem adv2_ret_noOp_exactXSum_zero {Δ u} (e : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ u)
    (he : noOpE e = true) (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) (.ret e))) ρ = 0 := by
  let K := A2K (ℓ := ℓ) (n_red := n_red) hWin C encT; let MB := A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).trans ?_
  dsimp only [compilePureComp, reSampC, liftC]
  rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure MB K.tbl he)]
  exact exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB he) ρ

private theorem exactXSum_liftC_caseOpt_qFree_false {Δ a u}
    (e : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ (.opt a))
    (cn : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) Δ u)
    (cs : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {B_e B_br : ℕ}
    (hqf : qFree (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).tbl (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) e) = false)
    (he : exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftE (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) e)) ρ ≤ B_e)
    (hcn : exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) cn)) ρ ≤ B_br)
    (hcs : ∀ x, some x ∈ gsupp (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).padI (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A
        (wireEval ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftE (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) e)) ρ) →
      exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
        ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) cs)) (.cons x ρ) ≤ B_br) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) (.caseOpt e cn cs))) ρ ≤ B_e + B_br := by
  let K := A2K (ℓ := ℓ) (n_red := n_red) hWin C encT; let MB := A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  have he0 := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le he
  have hcn0 := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le hcn
  refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).trans_le ?_
  dsimp only [compilePureComp, reSampC, liftC]; rw [hqf]; simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [exactXSum]; refine Nat.add_le_add he0 (nat_sSup_le ?_)
  rintro _ ⟨optR, hoptR, rfl⟩; dsimp only [exprExtra]; rw [Nat.zero_add]
  rcases optR with _ | x
  · simp only [Expr.eval, env_get_zero, Option.elim, Comp.wk1]
    let ρ_none : Env (.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) :: mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) := .cons none ρ
    exact (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) _ (unpadEC I_wq K.Rt K.EC)
      (fun ⦃_⦄ v => v.succ) _ (ρ₁ := ρ) (ρ₂ := ρ_none) (fun _ _ => rfl)).trans_le hcn0
  · simp only [Expr.eval, env_get_zero, Option.elim]
    let ρ_opt : Env (.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) :: mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) := .cons (some x) ρ
    refine (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) _ (unpadEC I_wq K.Rt K.EC)
      (liftRen fun ⦃_⦄ v => v.succ) _ (ρ₁ := (.cons x ρ : Env (_ :: _))) (ρ₂ := (.cons x ρ_opt : Env (_ :: _ :: _)))
      (fun _ v => by cases v <;> rfl)).trans_le ?_
    exact (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ (.cons x ρ)).symm.trans_le
      (hcs x ((gsupp_inlR_eq I_wq K.Rt K.A _ ρ).symm ▸ hoptR))

private theorem exactXSum_liftC_ite_qFree_false {Δ u}
    (b : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ .bool)
    (ct cf : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {B_b B_br : ℕ}
    (hqf : qFree (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).tbl (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) b) = false)
    (hb : exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftE (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) b)) ρ ≤ B_b)
    (hct : exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) ct)) ρ ≤ B_br)
    (hcf : exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) cf)) ρ ≤ B_br) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) (.ite b ct cf))) ρ ≤ B_b + B_br := by
  let K := A2K (ℓ := ℓ) (n_red := n_red) hWin C encT; let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  have hb0 := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le hb
  have hct0 := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le hct
  have hcf0 := (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm.trans_le hcf
  refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).trans_le ?_
  dsimp only [compilePureComp, reSampC, liftC]; rw [hqf]; simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [exactXSum]; refine Nat.add_le_add hb0 (nat_sSup_le ?_)
  rintro _ ⟨bv, _, rfl⟩; dsimp only [exprExtra]; rw [Nat.zero_add]
  cases bv <;> {
    simp only [Expr.eval, env_get_zero, Bool.false_eq_true, ↓reduceIte, Comp.wk1]
    exact (exactXSum_renameM_eq (I := I_wq) (fun g x y => K.A (.inl g) x y) _ (unpadEC I_wq K.Rt K.EC)
      (fun ⦃_⦄ v => v.succ) _ (ρ₁ := ρ) (ρ₂ := (.cons _ ρ : Env (Ty.bool :: _))) (fun _ _ => rfl)).trans_le ‹_›
  }

private theorem adv2_iteQFree_exactXSum_eq {Δ u}
    (b : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ .bool)
    (c1 c2 : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) Δ u)
    (hb0 : noOpE b = true) (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) (.ite b c1 c2))) ρ =
    if (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) b).eval ρ = true then
      exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
        ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) c1)) ρ
    else
      exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
        ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) c2)) ρ := by
  let K := A2K (ℓ := ℓ) (n_red := n_red) hWin C encT; let MB := A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  have hqf := qFree_of_noOpE_pure MB K.tbl hb0
  refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).trans ?_
  dsimp only [compilePureComp, reSampC, liftC]; rw [hqf]; simp only [↓reduceIte]
  dsimp only [exactXSum]; rw [exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB hb0) ρ, Nat.zero_add]
  split_ifs <;> exact (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).symm

private theorem adv2_qFree_recMatchesE_false {Ξ : List (Ty (HSig0 Pt ℓ))} :
    qFree (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).tbl (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB)
      (recMatchesE (CK := BitVec 256) (MK := BitVec 256)
        (AD := CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
        (M := Plain ℓ) (C := CryptoVerification.LibsignalSession.LCt)
        (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1 (Γ := Ξ))) = false := by
  have hGen : ∀ (K' : Fs2LiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) {I₀_h : Iface (HSig0 Pt ℓ) K'.T}
      (sL : (s : I₀_h.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K'.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_h.smp.sDom s)] (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_h.smp.sTy s)))
      (qM : (g : I₀_h.Tag) → Comp (atomicFsOps ℓ Pt C encT) K'.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_h.dom g)] (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_h.cod g))),
      qFree K'.tbl (compilePureExpr (mkHybMacroBundle C encT (idsOf idA idB) K' I₀_h sL qM)
        (recMatchesE (CK := BitVec 256) (MK := BitVec 256)
          (AD := CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
          (M := Plain ℓ) (C := CryptoVerification.LibsignalSession.LCt)
          (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1 (Γ := Ξ))) = false := by
    intro K' I₀_h sL qM
    dsimp only [recMatchesE, CryptoGames.FSAEAD.Thm5.Costed.eqAdE, CryptoGames.FSAEAD.Thm5.Costed.eqCE,
      HOps0, Ops.sum, CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps, Sum.elim,
      recAd, recCt, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
    rw [qFree_renameM]; rfl
  exact hGen _ _ _

private theorem adv2_qFree_eqME_true {Δ} (e : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ (.prod (.base .msg) (.base .msg)))
    (he : noOpE e = true) :
    qFree (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).tbl (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB)
      (eqME (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1 e)) = true := by
  let K := A2K (ℓ := ℓ) (n_red := n_red) hWin C encT; let MB := A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB
  dsimp only [eqME, compilePureExpr, qFree, MB, mkHybMacroBundle]
  have h1 := qFree_of_noOpE_pure MB K.tbl he
  have h2 : qFree K.tbl (Expr.wkTop1 (Γ := mapPureCtx MB.baseTy Δ) (hybOpMacro C ℓ encT (idsOf idA idB)
      (Sum.inr SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp.eqM))) = true := by
    dsimp only [hybOpMacro, eqPlainExpr, opPure, Expr.wkTop1]; exact (qFree_renameM K.tbl _ _).trans rfl
  exact congrArg₂ (· && ·) h1 h2

private theorem adv2_exprExtra_eqME_le {qep q : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {Δ} (e : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ (.prod (.base .msg) (.base .msg)))
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) (he : noOpE e = true) :
    exprExtra (A2E ℓ Pt C encT w) (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB)
      (eqME (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB)) (lChainPRG C.F) 1 1 e)) ρ ≤ 200 * ℓ + 2 ^ 16 := by
  let MB := A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB; let E := A2E ℓ Pt C encT w
  dsimp only [eqME, compilePureExpr, exprExtra]
  have h0 := exprExtra_zero_of_noOp E _ (noOpE_compilePureExpr_local MB he) ρ
  rcases hzv : (compilePureExpr MB e).eval ρ with ⟨m1, m2⟩
  have h1 : E.opX (.inl .plainEq) (m1, m2) ≤
      Computational.Proofs.WordRAM.Session.FsSim2Ops.fsSiteOpX ℓ Pt C encT w (.inl .plainEq) (m1, m2) := by
    dsimp only [E, A2E]; rw [Computational.Proofs.WordRAM.Session.FsSim2Base.fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
    exact Computational.Proofs.WordRAM.Session.FsExtCode.fsEMF0_opTableOKSize ℓ Pt C encT w hWin.1 (.inl .plainEq)
      (Computational.Proofs.WordRAM.Session.FsSim2Base.fsOpB_imp_covers hWin.1 (.inl .plainEq) (show fsPureOpB .plainEq = true from rfl)) _
  have h3 := (Computational.Proofs.WordRAM.Session.FsSim2Ops.plainEq_op_ok hWin hℓ hW C encT m1 m2).2
  have hExEq : exprExtra E (hybOpMacro C ℓ encT (idsOf idA idB)
      (Sum.inr SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp.eqM)).wkTop1 (.cons (m1, m2) ρ) =
      E.opX (.inl .plainEq) (m1, m2) := by
    dsimp only [hybOpMacro, eqPlainExpr, opPure, Expr.wkTop1, Expr.renameM, exprExtra, Expr.eval, Env.get, mapPureVar, hybBaseTy, mapTy, PlainT]
    simp only [Nat.zero_add]; rfl
  have h2 : exprExtra E (hybOpMacro C ℓ encT (idsOf idA idB)
      (Sum.inr SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp.eqM)).wkTop1
      (.cons ((compilePureExpr MB e).eval ρ) ρ) ≤ 200 * ℓ + 2 ^ 16 := by
    rw [hzv]; exact hExEq.le.trans (h1.trans h3)
  exact (Nat.add_le_add h0.le h2).trans (by omega)

private theorem adv2_callReceive_caseOpt_exactXSum_le {u v outTy : Ty (HSig0 Pt ℓ)} {Δ : List (Ty (HSig0 Pt ℓ))}
    (argE : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ u)
    (body : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) (u :: Δ) (.prod (.opt v) stTy))
    (eNone : Expr (HOps0 C ℓ encT (idsOf idA idB)) (.prod (.opt v) stTy :: Δ) outTy)
    (eSome : Expr (HOps0 C ℓ encT (idsOf idA idB)) (v :: .prod (.opt v) stTy :: Δ) outTy)
    (hArgNoOp : noOpE argE = true)
    (hqNone : qFree (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).tbl (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) eNone) = true)
    (hqSome : qFree (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).tbl (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) eSome) = true)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {B_recv B_cont : ℕ}
    (hRecv : exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) body))
      (.cons ((compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) argE).eval ρ) ρ) ≤ B_recv)
    (hNone : ∀ res, exprExtra (A2E ℓ Pt C encT w) (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) eNone) (.cons res ρ) ≤ B_cont)
    (hSome : ∀ res im, exprExtra (A2E ℓ Pt C encT w) (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) eSome) (.cons im (.cons res ρ)) ≤ B_cont) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB)
        (.bind (callC argE body) (.caseOpt (.fst .v0) (.ret eNone) (.ret eSome))))) ρ ≤ B_recv + B_cont := by
  let K := A2K (ℓ := ℓ) (n_red := n_red) hWin C encT; let MB := A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB
  let I_wq := withOpQ K.I₀R K.Emb K.tbl (noStbl K.I₀R)
  let A_sub : AnsPred I_wq := fun g x y => K.A (.inl g) x y
  have hRecv0 : exactXSum A_sub (A2E ℓ Pt C encT w) (unpadEC I_wq K.Rt K.EC) _ _ ≤ B_recv :=
    (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ _).symm.trans_le hRecv
  refine (exactXSum_inlR_eq I_wq K.Rt K.A _ K.EC _ ρ).trans_le ?_
  dsimp only [callC, compilePureComp, reSampC, liftC, exactXSum]
  rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure MB K.tbl hArgNoOp)]
  dsimp only [exactXSum, wireEval]
  have hgsA : gsupp _ A_sub (pure ((compilePureExpr MB argE).eval ρ)) = {(compilePureExpr MB argE).eval ρ} := by
    ext z; simp [gsupp, OptionT.run_pure]
  rw [hgsA, Set.image_singleton, csSup_singleton, exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB hArgNoOp) ρ, Nat.zero_add]
  refine Nat.add_le_add hRecv0 (nat_sSup_le (M := B_cont) ?_)
  rintro _ ⟨res, _, rfl⟩
  rw [ite_pos_local (qFree_of_noOpE_pure MB K.tbl rfl)]
  dsimp only [exactXSum]; rw [exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB rfl), Nat.zero_add]
  change (Option.elim res.1 _ _) ≤ B_cont
  rcases res.1 with _ | im
  · dsimp only [Option.elim]; rw [liftE_of_qFree _ _ _ _ _ hqNone]; exact hNone res
  · dsimp only [Option.elim]; rw [liftE_of_qFree _ _ _ _ _ hqSome]; exact hSome res im

private theorem adv2_deliver_or_inject_exactXSum_le {qep q : ℕ}
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (la isInject : Bool) (k : ℕ) (hk : k < fsQ q) {Γ_dl : List (Ty (HSig0 Pt ℓ))}
    (ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (.prod (A2DlQ ℓ Pt) stTy :: Γ_dl)))
    (hp0 : (envHd ρ0).1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ0).1.1)).length ≤ advCapPair ℓ n_red ∧
      WireSaltCtBound (advCapPair ℓ n_red) (envHd ρ0).1.2.2 ∧
      HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (envHd ρ0).2.1 ∧ HybSlotOK (envHd ρ0).2.2)
    (hρ0 : EnvFitsW w (aEnc ℓ Pt) ρ0) :
    let idOf := idsOf idA idB; let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let sDec : A2SDecTy C encT idOf (A2IOt0 ℓ Pt C encT) :=
      some (fun {Δ} => otSpecialDecC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let body := if isInject then
        injectBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I₀ := _) (Γ := Γ_dl)
          maxForwardJumps (fsQ q) mSlot mSlot la sDec
      else
        deliverBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I₀ := _) (Γ := Γ_dl)
          maxForwardJumps (fsQ q) mSlot mSlot la sDec
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) body)) ρ0 ≤
      fsQ q * 2 ^ 30 + (360 * advCapPair ℓ n_red + 5000 * ℓ + 2 ^ 36) := by
  intro idOf mSlot sDec body
  let hw0 := pos_of_ramWordWindow hWin; let K := A2K (ℓ := ℓ) (n_red := n_red) hWin C encT
  let sampL := A2SL (ℓ := ℓ) (n_red := n_red) hWin C encT; let queryM := A2QM (ℓ := ℓ) (n_red := n_red) hWin C encT
  let MB := A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB; let cap := advCapPair ℓ n_red
  let inDlTy : Ty (HSig0 Pt ℓ) := .prod (A2DlQ ℓ Pt) stTy
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hqR64 : fsQ q < 2 ^ 64 := by omega
  have hmSlot60 : mSlot < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; dsimp only [mSlot]; split_ifs <;> omega
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  have hCapSlot := advCapPair_le_slot ℓ n_red
  let P_dl_in : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (inDlTy :: Γ_dl)) → Prop := fun ρ =>
    (envHd ρ).1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ cap ∧
    WireSaltCtBound cap (envHd ρ).1.2.2 ∧ HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2
  have hsDecOK : A2SDecOK idOf K sampL queryM cap sDec := fun f hf {Δ} iae hno _ hiae => by
    injection hf with hf'; subst hf'; exact otSpecialDecC_cap_ok idOf hw0 hWin hℓ hW cap hCapSlot iae hno hiae
  have hArgIn : ∀ ρ, P_dl_in ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (.fst (.snd (.var .zero)))) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (.fst (.var .zero))) ρ ∧
      (∀ r ∈ ((compilePureExpr MB (.fst (.snd (.var .zero)))).eval ρ).2.1.1, Computational.Proofs.WordRAM.Session.FsSim2Inst.HybRecOK ℓ (fsQ q) r) ∧
      Fig8PubAdBound (sessQueryMaxSlot ℓ n_red) ((compilePureExpr MB (.fst (.var .zero))).eval ρ).1 ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n_red) ((compilePureExpr MB (.fst (.var .zero))).eval ρ).2.2 := fun ρ hp _ => by
    cases ρ with | cons x _ =>
      dsimp only [P_dl_in, envHd] at hp
      exact ⟨trivial, trivial, hp.2.2.2.1.2.2.2.2.1, fig8PubAdBound_mono hCapSlot (fig8PubAdBound_of_enc_len _ hp.2.1),
        wireSaltCtBound_mono hCapSlot hp.2.2.1⟩
  cases isInject
  · dsimp only [body, Bool.false_eq_true, ↓reduceIte, deliverBody]
    refine (adv2_iteQFree_exactXSum_eq (n_red := n_red) hWin C encT idA idB _ _ _ rfl ρ0).trans_le ?_
    split_ifs
    · rw [adv2_ret_noOp_exactXSum_zero (n_red := n_red) hWin C encT idA idB _ rfl ρ0]; exact Nat.zero_le _
    · have hFindOK := findInTransitE_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM hWin hPtF hℓ hW (fsQ q) hqR64
        (Γ := inDlTy :: Γ_dl) (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl (P := P_dl_in) hArgIn
      let findE : Expr (HOps0 C ℓ encT idOf) (inDlTy :: Γ_dl) _ :=
        findInTransitE (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (fsQ q) (.fst (.snd (.var .zero))) (.fst (.var .zero))
      have hqFind : qFree K.tbl (compilePureExpr MB findE) = false := by
        dsimp only [findE, findInTransitE, callE, findInTransitBody, hsInTransit, Expr.v0, Expr.v1, compilePureExpr, qFree]
        rw [adv2_qFree_recMatchesE_false (n_red := n_red) hWin C encT idA idB]; rfl
      have hFindX := adv2_hOK_le (n_red := n_red) hWin C encT idA idB (Comp.ret (I := A2IOt ℓ Pt C encT) findE) hFindOK ρ0 hp0 hρ0
      refine (exactXSum_liftC_caseOpt_qFree_false (n_red := n_red) hWin C encT idA idB (B_e := fsQ q * 2 ^ 30)
        (B_br := 360 * cap + 5000 * ℓ + 2 ^ 36) findE _ _ ρ0 hqFind hFindX ?_ ?_).trans (by omega)
      · rw [adv2_ret_noOp_exactXSum_zero (n_red := n_red) hWin C encT idA idB _ rfl ρ0]; exact Nat.zero_le _
      · refine gsupp_liftE_some_valFitsW_elim idOf K sampL queryM findE hFindOK ρ0 hp0 hρ0 _ (fun rRec hoptFit => ?_)
        let ρ1 := Env.cons rRec ρ0; have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 := ⟨hoptFit, hρ0⟩
        have hRecvOK := receiveBody_cap_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW
          cap hCapSlot maxForwardJumps (fsQ q) (fsQ q - (k + 1)) mSlot mSlot la le_rfl hu hqR32 hmSlot60 hmSlot60 sDec hsDecOK
          (Γ := CryptoGames.FSAEAD.Thm5.Costed.recTy :: inDlTy :: Γ_dl)
        let argE : Expr (HOps0 C ℓ encT idOf) (CryptoGames.FSAEAD.Thm5.Costed.recTy :: inDlTy :: Γ_dl) _ :=
          .pair (.pair (.some (recMsg .v0)) (.fst .v1)) (.snd .v1)
        have hArgFit := exprFitsW_val w (aEnc ℓ Pt) (compilePureExpr MB argE) ρ1 hρ1 ⟨⟨trivial, trivial⟩, trivial⟩
        have hRecvX := adv2_hOK_le (n_red := n_red) hWin C encT idA idB _ hRecvOK (.cons ((compilePureExpr MB argE).eval ρ1) ρ1)
          (by cases ρ0 with | cons x _ => dsimp only [P_dl_in, ReceiveInP0, envHd] at hp0 ⊢; exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2⟩)
          ⟨hArgFit, hρ1⟩
        refine (adv2_callReceive_caseOpt_exactXSum_le (n_red := n_red) hWin C encT idA idB argE _ _ _ rfl
          (qFree_of_noOpE_pure MB K.tbl rfl) ?_ ρ1 (B_cont := 200 * ℓ + 2 ^ 16) hRecvX
          (fun _ => (exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB rfl) _).le.trans (Nat.zero_le _)) ?_).trans (by clear * - hℓ; omega)
        · have hQl : ∀ {Ξ a b} {x : Expr (HOps0 C ℓ encT idOf) Ξ a} {y : Expr (HOps0 C ℓ encT idOf) Ξ b},
              noOpE y = true → qFree K.tbl (compilePureExpr MB x) = true → qFree K.tbl (compilePureExpr MB (.pair x y)) = true :=
            fun hy hx => by dsimp only [compilePureExpr, qFree]; rw [hx, qFree_of_noOpE_pure MB K.tbl hy]; rfl
          have hQr : ∀ {Ξ a b} {x : Expr (HOps0 C ℓ encT idOf) Ξ a} {y : Expr (HOps0 C ℓ encT idOf) Ξ b},
              noOpE x = true → qFree K.tbl (compilePureExpr MB y) = true → qFree K.tbl (compilePureExpr MB (.pair x y)) = true :=
            fun hx hy => by dsimp only [compilePureExpr, qFree]; rw [qFree_of_noOpE_pure MB K.tbl hx, hy]; rfl
          have hQlet : ∀ {Ξ a b} {x : Expr (HOps0 C ℓ encT idOf) Ξ a} {y : Expr (HOps0 C ℓ encT idOf) (a :: Ξ) b},
              noOpE y = true → qFree K.tbl (compilePureExpr MB x) = true → qFree K.tbl (compilePureExpr MB (.letE x y)) = true :=
            fun hy hx => by dsimp only [compilePureExpr, qFree]; rw [hx, qFree_of_noOpE_pure MB K.tbl hy]; rfl
          have hQite : ∀ {Ξ a} {c : Expr (HOps0 C ℓ encT idOf) Ξ .bool} {x y : Expr (HOps0 C ℓ encT idOf) Ξ a},
              noOpE c = true → noOpE x = true → qFree K.tbl (compilePureExpr MB y) = true → qFree K.tbl (compilePureExpr MB (.ite c x y)) = true :=
            fun hc hx hy => by dsimp only [compilePureExpr, qFree]; rw [qFree_of_noOpE_pure MB K.tbl hc, qFree_of_noOpE_pure MB K.tbl hx, hy]; rfl
          have hQand : ∀ {Ξ} {x y : Expr (HOps0 C ℓ encT idOf) Ξ .bool},
              noOpE x = true → qFree K.tbl (compilePureExpr MB y) = true → qFree K.tbl (compilePureExpr MB (.and x y)) = true :=
            fun hx hy => by dsimp only [compilePureExpr, qFree]; rw [qFree_of_noOpE_pure MB K.tbl hx, hy]; rfl
          have hQnot : ∀ {Ξ} {x : Expr (HOps0 C ℓ encT idOf) Ξ .bool},
              qFree K.tbl (compilePureExpr MB x) = true → qFree K.tbl (compilePureExpr MB (.not x)) = true := fun hx => hx
          dsimp only [removeFromTransitE, callE, mkHS, orE]
          refine hQr rfl ?_; refine hQl rfl ?_; refine hQlet rfl ?_; refine hQl rfl ?_; refine hQl rfl ?_
          refine hQr rfl ?_; refine hQr rfl ?_; refine hQl rfl ?_; refine hQite rfl rfl ?_; refine hQand rfl ?_
          refine hQite rfl rfl ?_; refine hQnot ?_
          exact adv2_qFree_eqME_true (n_red := n_red) hWin C encT idA idB _ rfl
        · intro res im
          have hXl : ∀ {Ξ a b} {x : Expr (HOps0 C ℓ encT idOf) Ξ a} {y : Expr (HOps0 C ℓ encT idOf) Ξ b} {ρ'} {B},
              noOpE y = true → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB x) ρ' ≤ B → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB (.pair x y)) ρ' ≤ B :=
            fun hy hx => by dsimp only [compilePureExpr, exprExtra]; rw [exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB hy) _, Nat.add_zero]; exact hx
          have hXr : ∀ {Ξ a b} {x : Expr (HOps0 C ℓ encT idOf) Ξ a} {y : Expr (HOps0 C ℓ encT idOf) Ξ b} {ρ'} {B},
              noOpE x = true → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB y) ρ' ≤ B → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB (.pair x y)) ρ' ≤ B :=
            fun hx hy => by dsimp only [compilePureExpr, exprExtra]; rw [exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB hx) _, Nat.zero_add]; exact hy
          have hXlet : ∀ {Ξ a b} {x : Expr (HOps0 C ℓ encT idOf) Ξ a} {y : Expr (HOps0 C ℓ encT idOf) (a :: Ξ) b} {ρ'} {B},
              noOpE y = true → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB x) ρ' ≤ B → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB (.letE x y)) ρ' ≤ B :=
            fun hy hx => by dsimp only [compilePureExpr, exprExtra]; rw [exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB hy) _, Nat.add_zero]; exact hx
          have hXite : ∀ {Ξ a} {c : Expr (HOps0 C ℓ encT idOf) Ξ .bool} {x y : Expr (HOps0 C ℓ encT idOf) Ξ a} {ρ'} {B},
              noOpE c = true → noOpE x = true → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB y) ρ' ≤ B → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB (.ite c x y)) ρ' ≤ B :=
            fun hc hx hy => by dsimp only [compilePureExpr, exprExtra]; rw [exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB hc) _, exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB hx) _, Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]; exact hy
          have hXand : ∀ {Ξ} {x y : Expr (HOps0 C ℓ encT idOf) Ξ .bool} {ρ'} {B},
              noOpE x = true → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB y) ρ' ≤ B → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB (.and x y)) ρ' ≤ B :=
            fun hx hy => by dsimp only [compilePureExpr, exprExtra]; rw [exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB hx) _, Nat.zero_add]; exact hy
          have hXnot : ∀ {Ξ} {x : Expr (HOps0 C ℓ encT idOf) Ξ .bool} {ρ'} {B},
              exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB x) ρ' ≤ B → exprExtra (A2E ℓ Pt C encT w) (compilePureExpr MB (.not x)) ρ' ≤ B := fun hx => hx
          dsimp only [removeFromTransitE, callE, mkHS, orE]
          refine hXr rfl ?_; refine hXl rfl ?_; refine hXlet rfl ?_; refine hXl rfl ?_; refine hXl rfl ?_
          refine hXr rfl ?_; refine hXr rfl ?_; refine hXl rfl ?_; refine hXite rfl rfl ?_; refine hXand rfl ?_
          refine hXite rfl rfl ?_; refine hXnot ?_
          exact adv2_exprExtra_eqME_le (n_red := n_red) (qep := qep) (q := q) hWin C encT idA idB hℓ hW _ _ rfl
  · dsimp only [body, ↓reduceIte, injectBody]
    have hAnyOK := anyInTransitE_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM hWin hPtF hℓ hW (fsQ q) hqR64
      (Γ := inDlTy :: Γ_dl) (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl (P := P_dl_in) hArgIn
    let guardE : Expr (HOps0 C ℓ encT idOf) (inDlTy :: Γ_dl) .bool :=
      orE (hsEnded (.fst (.snd (.var .zero))))
        (anyInTransitE (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (fsQ q) (.fst (.snd (.var .zero))) (.fst (.var .zero)))
    have hqGuard : qFree K.tbl (compilePureExpr MB guardE) = false := by
      dsimp only [guardE, orE, hsEnded, anyInTransitE, callE, anyInTransitBody, hsInTransit, Expr.v0, Expr.v1, compilePureExpr, qFree]
      rw [adv2_qFree_recMatchesE_false (n_red := n_red) hWin C encT idA idB]; rfl
    have hGuardOK : K.ok P_dl_in (K.liftE (compilePureExpr MB guardE)) (fun _ _ => True) (0 + (0 + max 0 (fsQ q * 2 ^ 30))) :=
      Computational.Proofs.WordRAM.Session.FsSim2Inst.liftE_ite_hyb_ok idOf K sampL queryM
        (Pt_t := fun _ => True) (Pt_f := fun _ => True) hqGuard
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (hAnyOK.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
    have hGuardX : exactXSum K.A (A2E ℓ Pt C encT w) K.EC (K.liftE (compilePureExpr MB guardE)) ρ0 ≤ fsQ q * 2 ^ 30 :=
      (adv2_hOK_le (n_red := n_red) hWin C encT idA idB (Comp.ret (I := A2IOt ℓ Pt C encT) guardE) hGuardOK ρ0 hp0 hρ0).trans (by simp)
    refine (exactXSum_liftC_ite_qFree_false (n_red := n_red) hWin C encT idA idB (B_b := fsQ q * 2 ^ 30)
      (B_br := 360 * cap + 5000 * ℓ + 2 ^ 36) guardE _ _ ρ0 hqGuard hGuardX ?_ ?_).trans (by omega)
    · rw [adv2_ret_noOp_exactXSum_zero (n_red := n_red) hWin C encT idA idB _ rfl ρ0]; exact Nat.zero_le _
    · have hRecvOK := receiveBody_cap_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW
        cap hCapSlot maxForwardJumps (fsQ q) (fsQ q - (k + 1)) mSlot mSlot la le_rfl hu hqR32 hmSlot60 hmSlot60 sDec hsDecOK (Γ := inDlTy :: Γ_dl)
      let argE : Expr (HOps0 C ℓ encT idOf) (inDlTy :: Γ_dl) _ := .pair (.pair (.none (t := .base FSort.msg)) (.fst .v0)) (.snd .v0)
      have hArgFit := exprFitsW_val w (aEnc ℓ Pt) (compilePureExpr MB argE) ρ0 hρ0 ⟨⟨trivial, trivial⟩, trivial⟩
      have hRecvX := adv2_hOK_le (n_red := n_red) hWin C encT idA idB _ hRecvOK (.cons ((compilePureExpr MB argE).eval ρ0) ρ0)
        (by cases ρ0 with | cons x _ => dsimp only [P_dl_in, ReceiveInP0, envHd] at hp0 ⊢; exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2⟩)
        ⟨hArgFit, hρ0⟩
      refine (adv2_callReceive_caseOpt_exactXSum_le (n_red := n_red) hWin C encT idA idB argE _ _ _ rfl
        (qFree_of_noOpE_pure MB K.tbl rfl) (qFree_of_noOpE_pure MB K.tbl rfl) ρ0 (B_cont := 0) hRecvX
        (fun _ => (exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB rfl) _).le)
        (fun _ _ => (exprExtra_zero_of_noOp _ _ (noOpE_compilePureExpr_local MB rfl) _).le)).trans (by clear * - hℓ; omega)

private theorem adv2_callPair_exactXSum_le {Δ u v}
    (arg : Expr (HOps0 C ℓ encT (idsOf idA idB)) Δ u)
    (body : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) (u :: Δ) v)
    (retE : Expr (HOps0 C ℓ encT (idsOf idA idB)) (v :: Δ) (A2PreOut ℓ Pt))
    (hqArg : qFree (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).tbl (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) arg) = true)
    (hArgEx : ∀ ρ, exprExtra (A2E ℓ Pt C encT w) (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) arg) ρ = 0)
    (hqRet : qFree (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).tbl (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) retE) = true)
    (hRetEx : ∀ ρ, exprExtra (A2E ℓ Pt C encT w) (compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) retE) ρ = 0)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) {B_arm : ℕ}
    (hBody : exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) body))
      (.cons ((compilePureExpr (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) arg).eval ρ) ρ) ≤ B_arm) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB)
        (.bind (callC arg body) (.ret retE)))) ρ ≤ B_arm :=
  fs2Kit_hyb_callPair_exactXSum_le (idsOf idA idB) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT) (A2E ℓ Pt C encT w)
    (A2SL (ℓ := ℓ) (n_red := n_red) hWin C encT) (A2QM (ℓ := ℓ) (n_red := n_red) hWin C encT)
    arg body retE hqArg hArgEx hqRet hRetEx ρ hBody

private theorem adv2_caseStep_exactXSum_eq {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) (.caseSum (.var v) l r))) ρ =
    Sum.elim
      (fun x => exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
        ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) l)) (.cons x ρ))
      (fun y => exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
        ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) r)) (.cons y ρ))
      (ρ.get (mapPureVar _ v)) :=
  fs2Kit_hyb_caseStep_exactXSum_eq (idsOf idA idB) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT) (A2E ℓ Pt C encT w)
    (A2SL (ℓ := ℓ) (n_red := n_red) hWin C encT) (A2QM (ℓ := ℓ) (n_red := n_red) hWin C encT) v l r ρ

private theorem adv2_caseStep_inl_exactXSum_eq {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    {x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote}
    (hv : ρ.get (mapPureVar (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v) = Sum.inl x) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) (.caseSum (.var v) l r))) ρ =
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) l)) (.cons x ρ) :=
  (adv2_caseStep_exactXSum_eq (n_red := n_red) hWin C encT idA idB v l r ρ).trans
    ((congrArg (Sum.elim _ _) hv).trans (Sum.elim_inl _ _ x))

private theorem adv2_caseStep_inr_exactXSum_eq {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT (idsOf idA idB)) (A2IOt ℓ Pt C encT) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    {y : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) b).denote}
    (hv : ρ.get (mapPureVar (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v) = Sum.inr y) :
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) (.caseSum (.var v) l r))) ρ =
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) r)) (.cons y ρ) :=
  (adv2_caseStep_exactXSum_eq (n_red := n_red) hWin C encT idA idB v l r ρ).trans
    ((congrArg (Sum.elim _ _) hv).trans (Sum.elim_inr _ _ y))

private theorem adv2_cr_hybCompOK {q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let idOf := idsOf idA idB; let K := A2K (ℓ := ℓ) (n_red := n_red) hWin C encT
    let sampL := A2SL (ℓ := ℓ) (n_red := n_red) hWin C encT; let queryM := A2QM (ℓ := ℓ) (n_red := n_red) hWin C encT
    hybCompOK idOf K sampL queryM (fun _ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        [.unit, A2R3 ℓ Pt, A2R2 ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ]) => True)
      ((.ite (orE (hsEnded (.fst .v4)) (orE (.lt (.nat 0) (.len (hsChalls (.fst .v4)))) (anyUncompInTransitE (fsQ q) (.fst .v4))))
        (.ret (.inl (.pair (.inl .none) .v4))) (.ret (.inr (.pair .unit (.pair .unit .v4))))) :
          Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) [.unit, A2R3 ℓ Pt, A2R2 ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ] (A2PreOut ℓ Pt))
      (fun _ _ => True) 64 :=
  fs2Kit_hyb_cr_hybCompOK (idsOf idA idB) hWin (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT)
    (A2SL (ℓ := ℓ) (n_red := n_red) hWin C encT) (A2QM (ℓ := ℓ) (n_red := n_red) hWin C encT) hq32

private theorem adv2_static_handlePre_exactXSum_le {qep q : ℕ}
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (la : Bool) (k : ℕ) (t : (FsPubG Pt ℓ).Domain) (s : (HybStT ℓ Pt).denote)
    (htQ : sessPubQPred ℓ n_red t) (hk : k < fsQ q)
    (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB))
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot la
    exactXSum (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).A (A2E ℓ Pt C encT w) (A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).EC
      ((A2K (ℓ := ℓ) (n_red := n_red) hWin C encT).liftC (compilePureComp (A2MB (ℓ := ℓ) (n_red := n_red) hWin C encT idA idB) P0.handlePre))
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ advXP_tight ℓ n_red q := by
  intro mSlot P0
  let hw0 := pos_of_ramWordWindow hWin; let idOf := idsOf idA idB
  let K := A2K (ℓ := ℓ) (n_red := n_red) hWin C encT; let sampL := A2SL (ℓ := ℓ) (n_red := n_red) hWin C encT
  let queryM := A2QM (ℓ := ℓ) (n_red := n_red) hWin C encT
  have ht := sessPubQPred_to_pubQIn hWin htQ
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hmSlot60 : mSlot < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; dsimp only [mSlot]; split_ifs <;> omega
  have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ ((fsaeadRatchetCodec ℓ Pt).qenc t) := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  dsimp only [P0, multiRedProg, hybHandlePreC, Expr.v0, Expr.v1]
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · refine (adv2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
    obtain ⟨Xtr, hTrSum, hTrLe⟩ := transmitBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
      (slotSampOps hw0) (slotQueryOps hw0) maxForwardJumps (fsQ q) mSlot mSlot le_rfl hqR32 hmSlot60
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT) (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
      (some (fun {Δ} => otSpecialEncC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (fun {Δ} ia hno P hia => slotSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia)
      (fun f hf {Δ} iam hno P hiam => by injection hf with hf'; subst hf'; exact otSpecialEncC_sum idOf hw0 hWin hPtF hℓ hW iam hno P hiam)
      (Γ := [A2TrQ ℓ Pt, stTy, ratchetQ])
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [A2TrQ ℓ Pt, stTy, ratchetQ]) :=
      .cons (fig8PubAdV a, m_pt) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inl (a, m_pt))))))) .nil))
    let ρ1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.prod (A2TrQ ℓ Pt) stTy, A2TrQ ℓ Pt, stTy, ratchetQ]) := .cons ((fig8PubAdV a, m_pt), s) ρ0
    exact (adv2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB (.pair .v0 .v1) _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0
      ((exactXSum_le_of_compXBSum hTrSum ρ1).trans (hTrLe ρ1 ⟨(pubQIn_transmit ht).1, hHs1, hs.2.2⟩ ⟨⟨hq0_fit, hs.1⟩, hq0_fit, hs.1, hq0_fit, trivial⟩))).trans
      (by clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega)
  · refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    obtain ⟨Xch, hChSum, hChLe⟩ := challengeBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
      (slotSampOps hw0) (slotQueryOps hw0) maxForwardJumps (fsQ q) mSlot mSlot le_rfl hqR32 hmSlot60
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT) (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
      (some (fun {Δ} => otSpecialEncC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (fun {Δ} ia hno P hia => slotSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia)
      (fun f hf {Δ} iam hno P hiam => by injection hf with hf'; subst hf'; exact otSpecialEncC_sum idOf hw0 hWin hPtF hℓ hW iam hno P hiam)
      (Γ := [A2ChQ ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ])
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [A2ChQ ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ]) :=
      .cons (fig8PubAdV a, (m0, m1)) (.cons (.inl (fig8PubAdV a, (m0, m1))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inl (.inr (a, m0, m1))))))) .nil)))
    let ρ1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.prod (A2ChQ ℓ Pt) stTy, A2ChQ ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ]) := .cons ((fig8PubAdV a, (m0, m1)), s) ρ0
    exact (adv2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB (.pair .v0 .v2) _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0
      ((exactXSum_le_of_compXBSum hChSum ρ1).trans (hChLe ρ1 ⟨(pubQIn_challenge ht).1, hHs1, hs.2.2⟩ ⟨⟨hq0_fit, hs.1⟩, hq0_fit, hq0_fit, hs.1, hq0_fit, trivial⟩))).trans
      (by clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega)
  · refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    have hCsOK := corruptSenderBody_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM hWin hℓ hW
      maxForwardJumps (fsQ q) (fsQ q - (k + 1)) la (by omega) hqR32 (Γ := [.unit, A2R2 ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ])
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.unit, A2R2 ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ]) :=
      .cons () (.cons (.inl ()) (.cons (.inr (.inl ())) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inl (.inr ()))))) .nil))))
    exact (adv2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB .v3 _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0
      (adv2_hOK_le (n_red := n_red) hWin C encT idA idB _ hCsOK (.cons s ρ0) ⟨hs.2.1, hs.2.2⟩ ⟨hs.1, trivial, trivial, trivial, hs.1, trivial, trivial⟩)).trans
      (by clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega)
  · refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.unit, A2R3 ℓ Pt, A2R2 ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ]) :=
      .cons () (.cons (.inl ()) (.cons (.inr (.inl ())) (.cons (.inr (.inr (.inl ()))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inl (.inr ())))) .nil)))))
    exact (adv2_hOK_le (n_red := n_red) hWin C encT idA idB _ (adv2_cr_hybCompOK (n_red := n_red) hWin C encT idA idB hq32) ρ0 trivial ⟨trivial, trivial, trivial, trivial, hs.1, trivial, trivial⟩).trans
      (by clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega)
  · refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inl_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    have hpair := pubPairFit_to_advCapPair htQ.2.2.1 htQ.2.2.2
    let vDl := (@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c)
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [A2DlQ ℓ Pt, A2R4 ℓ Pt, A2R3 ℓ Pt, A2R2 ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ]) :=
      .cons vDl (.cons (.inl vDl) (.cons (.inr (.inl vDl)) (.cons (.inr (.inr (.inl vDl))) (.cons (.inr (.inr (.inr (.inl vDl)))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inl (.inr (a, c)))) .nil))))))
    have h1 := adv2_deliver_or_inject_exactXSum_le (n_red := n_red) (qep := qep) (q := q) hWin C encT idA idB
      hPtF hℓ hq32 hW la false k hk (Γ_dl := [A2DlQ ℓ Pt, A2R4 ℓ Pt, A2R3 ℓ Pt, A2R2 ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ]) (.cons (vDl, s) ρ0)
      ⟨htQ.2.1.2, hpair.1, hpair.2, hs.2.1, hs.2.2⟩ ⟨⟨hq0_fit, hs.1⟩, hq0_fit, hq0_fit, hq0_fit, hq0_fit, hq0_fit, hs.1, hq0_fit, trivial⟩
    dsimp only [Bool.false_eq_true, ↓reduceIte] at h1
    exact (adv2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB (.pair .v0 .v5) _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0 h1).trans
      (by clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega)
  · refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB (.succ .zero) _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    refine (adv2_caseStep_inr_exactXSum_eq (n_red := n_red) hWin C encT idA idB .zero _ _ _ rfl).trans_le ?_
    have hpair := pubPairFit_to_advCapPair htQ.2.2.1 htQ.2.2.2
    let vIj := (@fig8PubAdV ℓ Pt a, @lctV ℓ Pt c)
    let ρ0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [A2DlQ ℓ Pt, A2R4 ℓ Pt, A2R3 ℓ Pt, A2R2 ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ]) :=
      .cons vIj (.cons (.inr vIj) (.cons (.inr (.inr vIj)) (.cons (.inr (.inr (.inr vIj))) (.cons (.inr (.inr (.inr (.inr vIj)))) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc (.inr (a, c))) .nil))))))
    have h1 := adv2_deliver_or_inject_exactXSum_le (n_red := n_red) (qep := qep) (q := q) hWin C encT idA idB
      hPtF hℓ hq32 hW la true k hk (Γ_dl := [A2DlQ ℓ Pt, A2R4 ℓ Pt, A2R3 ℓ Pt, A2R2 ℓ Pt, A2R1 ℓ Pt, stTy, ratchetQ]) (.cons (vIj, s) ρ0)
      ⟨htQ.2.1.2, hpair.1, hpair.2, hs.2.1, hs.2.2⟩ ⟨⟨hq0_fit, hs.1⟩, hq0_fit, hq0_fit, hq0_fit, hq0_fit, hq0_fit, hs.1, hq0_fit, trivial⟩
    dsimp only [↓reduceIte] at h1
    exact (adv2_callPair_exactXSum_le (n_red := n_red) hWin C encT idA idB (.pair .v0 .v5) _ _ rfl (fun _ => rfl) rfl (fun _ => rfl) ρ0 h1).trans
      (by clear * - hℓ; dsimp only [advXP_tight, advCapPair, sessQueryMaxFs]; omega)

end AdvHandlePreX

/-! ## §6. `WireQDom` (`s2TwoStage_slotQDom`) Combinators & `handlePre` Query-Domain Proof -/

private theorem wireQDom_of_wCost_game_zero {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (A2I ℓ Pt C encT w hw0)) α)
    (h0 : WCost (fun qy y => fsSlotPadA ℓ Pt C encT w hw0 n_red qy.1 qy.2 y)
      (fun qy => wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0) qy.1) oa 0) :
    WireQDom (A2I ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t mx ih =>
    simp only [WCost, WireQDom, OracleComp.construct_query_bind] at h0 ⊢
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v (h0 v)
    · rcases g with (_ | ⟨_, hs⟩ | _) | _
      · exact ⟨trivial, fun y hy => ih y (h0.2 y hy)⟩
      · exact nomatch hs
      · exact absurd h0.1 (by dsimp [wTagGame] at h0; omega)
      · exact absurd h0.1 (by dsimp [wTagGame] at h0; omega)

private theorem wireQDom_of_wTagGame_zero {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) Γ t) (ρ : Env Γ)
    (hq : cm.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0) = 0) :
    WireQDom (A2I ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval cm ρ) :=
  wireQDom_of_wCost_game_zero C encT hw0 _ (hq ▸ wCost_wireEval_queries_tag (fsSlotPadA ℓ Pt C encT w hw0 n_red) _ cm ρ)

private theorem wireQDom_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T) (A : AnsPred (Iface.addRest I Rt))
    (Q : ∀ g : (Iface.addRest I Rt).Tag, ((Iface.addRest I Rt).dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      WireQDom (Iface.addRest I Rt) A Q (wireEval (Comp.inlR I Rt cm) ρ) ↔
        WireQDom I (fun g x y => A (.inl g) x y) (fun g x => Q (.inl g) x) (wireEval cm ρ) := by
  let so : QueryImpl (unifSpec + wireSpec I) (OracleComp (unifSpec + wireSpec (Iface.addRest I Rt)))
    | .inl u => query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inl u)
    | .inr ⟨g, x⟩ => query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inr ⟨.inl g, x⟩)
  have hcoins : ∀ {α : Type} (c : ProbComp α),
      simulateQ so (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins I) c) =
        simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins (Iface.addRest I Rt)) c := by
    intro α c; rw [← QueryImpl.simulateQ_compose]; congr 1
  have hsim : ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      wireEval (Comp.inlR I Rt cm) ρ = simulateQ so (wireEval cm ρ) := by
    intro Γ t cm; induction cm with
    | ret _ => intro _; simp [Comp.inlR, wireEval]
    | sample _ _ => intro _; exact (hcoins _).symm
    | query g e =>
      intro ρ; simp only [Comp.inlR, wireEval]
      exact (simulateQ_HasQuery_query (impl := so) (Sum.inr ⟨g, e.eval ρ⟩)).symm
    | bind _ _ ih1 ih2 => intro ρ; simp [Comp.inlR, wireEval, ih1, ih2]
    | ite _ _ _ ih1 ih2 => intro ρ; dsimp only [Comp.inlR, wireEval]; split_ifs <;> [exact ih1 ρ; exact ih2 ρ]
    | caseOpt e _ _ ih1 ih2 => intro ρ; dsimp only [Comp.inlR, wireEval]; cases e.eval ρ <;> [exact ih1 ρ; exact ih2 _]
    | caseSum e _ _ ih1 ih2 => intro ρ; dsimp only [Comp.inlR, wireEval]; cases e.eval ρ <;> [exact ih1 _; exact ih2 _]
    | iter _ _ _ ih => intro ρ; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_iterM, ih]
    | findM _ _ _ ih => intro ρ; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_findML, ih]
    | anyM _ _ _ ih => intro ρ; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_anyML, ih]
    | mapM _ _ _ ih => intro ρ; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_mapML, ih]
    | consumeFirstM _ _ _ _ ih => intro ρ; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_consumeFirstML, ih]
    | foldM _ _ _ _ ih => intro ρ; simp only [Comp.inlR, wireEval, Computational.Proofs.ReductionDsl.OpQuery.simulateQ_foldML, ih]
  have hqd_sim : ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α),
      WireQDom (Iface.addRest I Rt) A Q (simulateQ so oa) ↔
        WireQDom I (fun g x y => A (.inl g) x y) (fun g x => Q (.inl g) x) oa := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => simp [WireQDom]
    | query_bind t mx ih =>
      rcases t with u | ⟨g, x⟩
      · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        change WireQDom (Iface.addRest I Rt) A Q (query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inl u) >>= fun v => simulateQ so (mx v)) ↔ _
        simp only [WireQDom, OracleComp.construct_query_bind] at ih ⊢
        exact forall_congr' fun v => ih v
      · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        change WireQDom (Iface.addRest I Rt) A Q (query (spec := unifSpec + wireSpec (Iface.addRest I Rt)) (.inr ⟨.inl g, x⟩) >>= fun v => simulateQ so (mx v)) ↔ _
        simp only [WireQDom, OracleComp.construct_query_bind] at ih ⊢
        exact and_congr_right' (forall_congr' fun a => imp_congr_right fun _ => ih a)
  intro Γ t cm ρ; rw [hsim, hqd_sim]

private theorem slotQDom_enc_of_send {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (idx : ℕ) (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (msg : Plain ℓ) (hidx : idx < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ) :
    s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
      (.inl (.inr (.inr .enc))) ((idx, fig8PubAdV a), msg) := by
  dsimp only [s2TwoStage_slotQDom, slotOtccaWireBij, slotAdOfV]; rw [fig8PubAdOfV_fig8PubAdV]
  have hSend : (BitCodec.encode (.inl ((idx, a), msg) : (SlotG Pt ℓ).Domain)).length ≤ sessSendMaxSlot ℓ := by
    change (false :: ((BitCodec.encode idx ++ BitCodec.encode a) ++ BitCodec.encode msg)).length ≤ _
    rw [List.length_cons, List.length_append, List.length_append, Computational.Proofs.WordRAM.Compile.CompMFTable.encode_plain_length]
    have := nat_encode_len_le_130 (lt_trans hidx (by decide : 2 ^ 60 < 2 ^ 64))
    dsimp only [sessSendMaxPub, sessSendMaxSlot] at haLen ⊢; omega
  exact ⟨sessSlotQPred_encode_le ⟨hSend, ⟨hidx, ha60⟩, trivial⟩, ⟨hSend, ⟨hidx, ha60⟩, trivial⟩⟩

private theorem slotQDom_dec_of_recv {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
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
    have : (BitCodec.encode c).length = (BitCodec.encode c.1).length + (BitCodec.encode c.2).length := List.length_append
    omega
  have hPair1 : (BitCodec.encode (c.1, a)).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 16 := by
    change (BitCodec.encode c.1 ++ BitCodec.encode a).length ≤ _; rw [List.length_append]; omega
  have hSlotL : (BitCodec.encode (.inr ((c.1, a), c.2) : (SlotG Pt ℓ).Domain)).length ≤ sessQueryMaxSlot ℓ n_red := by
    change (true :: (BitCodec.encode (c.1, a) ++ BitCodec.encode c.2)).length ≤ _
    rw [List.length_cons, List.length_append]; dsimp only [sessQueryMaxFs, sessQueryMaxSlot] at hPair1 hc2L ⊢; omega
  exact ⟨hSlotL, hSlotL, ⟨hc60, ha60⟩, hPair1, hc2L⟩

section AdvWireQDom
variable {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)

private structure WireQDomComp {Δ : List (Ty (HSig0 Pt ℓ))} {u : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) : Prop where
  out :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    WireQDom (A2I ℓ Pt C encT w hw0) K.A
      (s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval (K.liftC (compilePureComp MB c)) ρ)

private theorem wireQDomComp_zero {Δ u} (c : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 c ρ :=
  ⟨wireQDom_of_wTagGame_zero C encT hw0 _ ρ ((queries_wTagGame_liftC_compilePureComp C encT idOf hw0 c).trans hq)⟩

omit [DecidableEq Pt] in
private theorem wireQDomComp_liftE {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u) (ρ : Env Δ) :
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    WireQDom (A2I ℓ Pt C encT w hw0) K.A
      (s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval (Comp.inlR _ K.Rt (liftE K.I₀R K.Emb K.tbl (noStbl K.I₀R) e)) ρ) := by
  intro K
  refine wireQDom_of_wTagGame_zero C encT hw0 _ ρ ((queries_inlR_zero_samp _ K.Rt wTagGame _).trans ?_)
  exact liftE_queries_zero_of_inl_zero K.I₀R K.Emb K.tbl (noStbl K.I₀R)
    (fun g => wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0) (.inl g)) (fun _ => rfl) e

private theorem wireQDomComp_bind {Δ u v} (m : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u)
    (f : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (u :: Δ) v)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (hm : WireQDomComp (n_red := n_red) C encT idOf hw0 m ρ)
    (hf : ∀ z, WireQDomComp (n_red := n_red) C encT idOf hw0 f (.cons z ρ)) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.bind m f) ρ :=
  ⟨(wireQDom_bind_iff _ _ _).mpr ⟨hm.out, fun z _ => (hf z).out⟩⟩

private theorem wireQDomComp_callC {Δ u v} (arg : Expr (HOps0 C ℓ encT idOf) Δ u)
    (body : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (u :: Δ) v)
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
  refine ⟨?_⟩; dsimp only [callC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  rw [liftE_of_qFree _ _ _ _ _ hqf]; simpa [Comp.inlR, wireEval] using hb.out

private theorem wireQDomComp_ite {Δ u} (b : Expr (HOps0 C ℓ encT idOf) Δ .bool)
    (c1 c2 : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (h1 : WireQDomComp (n_red := n_red) C encT idOf hw0 c1 ρ)
    (h2 : WireQDomComp (n_red := n_red) C encT idOf hw0 c2 ρ) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.ite b c1 c2) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  refine ⟨?_⟩; dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  split_ifs with hqf
  · dsimp only [Comp.inlR, wireEval]; split_ifs <;> [exact h1.out; exact h2.out]
  · dsimp only [Comp.inlR, wireEval]
    refine (wireQDom_bind_iff _ _ _).mpr ⟨wireQDomComp_liftE (n_red := n_red) C encT hw0 _ ρ, fun bv _ => ?_⟩
    simp only [Expr.eval, env_get_zero]
    cases bv
    · simp only [Bool.false_eq_true, ↓reduceIte, Comp.wk1]; rw [inlR_renameM_comm]
      exact (congrArg (WireQDom (A2I ℓ Pt C encT w hw0) K.A Q_dom)
        (wireEval_renameM_eq (fun ⦃_⦄ v => v.succ) _ (ρ₁ := ρ) (ρ₂ := (.cons false ρ : Env (Ty.bool :: _))) (fun _ _ => rfl))).mpr h2.out
    · simp only [↓reduceIte, Comp.wk1]; rw [inlR_renameM_comm]
      exact (congrArg (WireQDom (A2I ℓ Pt C encT w hw0) K.A Q_dom)
        (wireEval_renameM_eq (fun ⦃_⦄ v => v.succ) _ (ρ₁ := ρ) (ρ₂ := (.cons true ρ : Env (Ty.bool :: _))) (fun _ _ => rfl))).mpr h1.out

private theorem wireQDomComp_caseOpt {Δ a u} (e : Expr (HOps0 C ℓ encT idOf) Δ (.opt a))
    (cn : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ u)
    (cs : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (hn : WireQDomComp (n_red := n_red) C encT idOf hw0 cn ρ)
    (hs_all : ∀ x, WireQDomComp (n_red := n_red) C encT idOf hw0 cs (.cons x ρ)) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.caseOpt e cn cs) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let MB := mkHybMacroBundle C encT idOf K _
    (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  refine ⟨?_⟩; dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
  split_ifs with hqf
  · dsimp only [Comp.inlR, wireEval]; cases (compilePureExpr MB e).eval ρ <;> [exact hn.out; exact (hs_all _).out]
  · dsimp only [Comp.inlR, wireEval]
    refine (wireQDom_bind_iff _ _ _).mpr ⟨wireQDomComp_liftE (n_red := n_red) C encT hw0 _ ρ, fun ov _ => ?_⟩
    simp only [Expr.eval, env_get_zero]
    cases ov with
    | none =>
      dsimp only [Option.elim, Comp.wk1]; rw [inlR_renameM_comm]
      exact (congrArg (WireQDom (A2I ℓ Pt C encT w hw0) K.A Q_dom)
        (wireEval_renameM_eq (fun ⦃_⦄ v => v.succ) _ (ρ₁ := ρ)
          (ρ₂ := (.cons (none : Option (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote) ρ : Env (.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) :: _)))
          (fun _ _ => rfl))).mpr hn.out
    | some x =>
      dsimp only [Option.elim]; rw [inlR_renameM_comm]
      let ρ_opt : Env (.opt (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a) :: mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) := .cons (some x) ρ
      exact (congrArg (WireQDom (A2I ℓ Pt C encT w hw0) K.A Q_dom)
        (wireEval_renameM_eq (liftRen fun ⦃_⦄ v => v.succ) _ (ρ₁ := (.cons x ρ : Env (_ :: _)))
          (ρ₂ := (.cons x ρ_opt : Env (_ :: _ :: _))) (fun _ v => by cases v <;> rfl))).mpr (hs_all x).out

private theorem wireQDomComp_caseSum_var {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.caseSum (.var v) l r) ρ =
      Sum.elim (fun x => WireQDomComp (n_red := n_red) C encT idOf hw0 l (.cons x ρ))
        (fun y => WireQDomComp (n_red := n_red) C encT idOf hw0 r (.cons y ρ)) (ρ.get (mapPureVar _ v)) := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let MB := mkHybMacroBundle C encT idOf K _
    (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  have hW : WireQDom (A2I ℓ Pt C encT w hw0) K.A Q_dom (wireEval (K.liftC (compilePureComp MB (.caseSum (.var v) l r))) ρ) =
      Sum.elim (fun x => WireQDom (A2I ℓ Pt C encT w hw0) K.A Q_dom (wireEval (K.liftC (compilePureComp MB l)) (.cons x ρ)))
        (fun y => WireQDom (A2I ℓ Pt C encT w hw0) K.A Q_dom (wireEval (K.liftC (compilePureComp MB r)) (.cons y ρ)))
        (ρ.get (mapPureVar _ v)) := by
    simp (config := { zeta := false }) only [Fs2LiftKit.liftC, compilePureComp, compilePureExpr,
      reSampC, liftC, qFree, ↓reduceIte, Comp.inlR, wireEval, Expr.eval]
    rcases ρ.get (mapPureVar MB.baseTy v) with x | y <;> rfl
  rcases hget : ρ.get (mapPureVar (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v) with x | y <;>
    (rw [hget] at hW ⊢; dsimp only [Sum.elim] at hW ⊢; exact propext ⟨fun h => ⟨hW ▸ h.out⟩, fun h => ⟨hW.symm ▸ h.out⟩⟩)

private theorem wireQDomComp_caseSum_var_inl {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    {x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote}
    (hv : ρ.get (mapPureVar (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v) = Sum.inl x) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.caseSum (.var v) l r) ρ =
      WireQDomComp (n_red := n_red) C encT idOf hw0 l (.cons x ρ) :=
  (wireQDomComp_caseSum_var (n_red := n_red) C encT idOf hw0 v l r ρ).trans
    ((congrArg (Sum.elim _ _) hv).trans (Sum.elim_inl _ _ x))

private theorem wireQDomComp_caseSum_var_inr {Δ a b u} (v : Var Δ (.sum a b))
    (l : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (a :: Δ) u)
    (r : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (b :: Δ) u)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    {y : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) b).denote}
    (hv : ρ.get (mapPureVar (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v) = Sum.inr y) :
    WireQDomComp (n_red := n_red) C encT idOf hw0 (.caseSum (.var v) l r) ρ =
      WireQDomComp (n_red := n_red) C encT idOf hw0 r (.cons y ρ) :=
  (wireQDomComp_caseSum_var (n_red := n_red) C encT idOf hw0 v l r ρ).trans
    ((congrArg (Sum.elim _ _) hv).trans (Sum.elim_inr _ _ y))

private theorem wireQDomComp_sEnc {Δ} (iam : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)))
    (hqf : qFree (slotLiftKit ℓ Pt C encT w hw0 n_red).tbl
      (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) iam) = true)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (idx : ℕ) (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (msg : Plain ℓ)
    (hev : (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) iam).eval ρ = ((idx, fig8PubAdV a), msg))
    (hidx : idx < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60) (haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ) :
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iam) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let MB := mkHybMacroBundle C encT idOf K _
    (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  let cCont : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) (.opt (.base FSort.ct) :: .prod (.prod .nat (.base FSort.ad)) (.base FSort.msg) :: Δ) (.base FSort.ct) :=
    Comp.caseOpt .v0 (Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT) (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) (.fst .v1))
      (Comp.ret (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT) .v0)
  have hwe : wireEval (K.liftC (compilePureComp MB (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iam))) ρ =
      (query (spec := unifSpec + wireSpec K.padI) (.inr ⟨.inl (.inr (.inr OTCCATag.enc)), ((idx, fig8PubAdV a), msg)⟩) >>=
        fun oc => wireEval (K.liftC (compilePureComp MB cCont))
          (Env.cons oc (Env.cons ((idx, fig8PubAdV a), msg) ρ) : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
            (.opt (.base FSort.ct) :: .prod (.prod .nat (.base FSort.ad)) (.base FSort.msg) :: Δ)))) := by
    dsimp only [otSpecialEncC, callC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ hqf]; dsimp only [Comp.inlR, wireEval]; rw [pure_bind, hev]; congr 1
  refine ⟨(congrArg (WireQDom K.padI K.A Q_dom) hwe).mpr ((wireQDom_bind_iff _ _ _).mpr ⟨?_, fun oc _ =>
    (wireQDomComp_zero (n_red := n_red) C encT idOf hw0 cCont
      (Env.cons oc (Env.cons ((idx, fig8PubAdV a), msg) ρ) : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        (.opt (.base FSort.ct) :: .prod (.prod .nat (.base FSort.ad)) (.base FSort.msg) :: Δ))) rfl).out⟩)⟩
  have hq : (query (spec := unifSpec + wireSpec K.padI) (.inr ⟨.inl (.inr (.inr OTCCATag.enc)), ((idx, fig8PubAdV a), msg)⟩) :
      OracleComp (unifSpec + wireSpec K.padI) _) = (liftM ((unifSpec + wireSpec K.padI).query _) >>= pure) := by simp
  rw [hq]; simp only [WireQDom, OracleComp.construct_query_bind]
  exact ⟨slotQDom_enc_of_send C encT hw0 idx a msg hidx ha60 haLen, fun _ _ => trivial⟩

private theorem wireQDomComp_sDec {Δ} (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)))
    (hqf : qFree (slotLiftKit ℓ Pt C encT w hw0 n_red).tbl
      (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) iae) = true)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ))
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt)
    (hev : (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw0 n_red) _
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)) iae).eval ρ = ((c.1, fig8PubAdV a), (lctV c).2))
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae) ρ := by
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let MB := mkHybMacroBundle C encT idOf K _
    (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  have hwe : wireEval (K.liftC (compilePureComp MB (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae))) ρ =
      query (spec := unifSpec + wireSpec K.padI) (.inr ⟨.inl (.inr (.inr OTCCATag.dec)), ((c.1, fig8PubAdV a), (lctV c).2)⟩) := by
    dsimp only [otSpecialDecC, callC, Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]
    let kDec := liftC K.I₀R K.Emb K.tbl (noStbl K.I₀R) (reSampC (fsSampFn ℓ Pt w hw0)
      (compWkTop1 (Γ := mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)
        (MB.queryMacro SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaTag.dec)))
    refine (congrArg (fun cm => wireEval (Comp.inlR _ K.Rt (cm.bind kDec)) ρ)
      (liftE_of_qFree K.I₀R K.Emb K.tbl (noStbl K.I₀R) (compilePureExpr MB iae) hqf)).trans ?_
    dsimp only [kDec, Comp.inlR, wireEval]; rw [pure_bind, hev]; rfl
  refine ⟨(congrArg (WireQDom K.padI K.A Q_dom) hwe).mpr ?_⟩
  have hq : (query (spec := unifSpec + wireSpec K.padI) (.inr ⟨.inl (.inr (.inr OTCCATag.dec)), ((c.1, fig8PubAdV a), (lctV c).2)⟩) :
      OracleComp (unifSpec + wireSpec K.padI) _) = (liftM ((unifSpec + wireSpec K.padI).query _) >>= pure) := by simp
  rw [hq]; simp only [WireQDom]; exact ⟨slotQDom_dec_of_recv C encT hw0 a c hc60 ha60 haLen hcLen, fun _ _ => trivial⟩

private theorem wireQDomComp_encIdx (mSlot : ℕ) {Γ'} (idx : ℕ)
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (msg : Plain ℓ) (hsV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hsTy).denote)
    (ρt : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ'))
    (hidx : idx < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60) (haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ) :
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (encIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I := A2IOt ℓ Pt C encT) (Γ := Γ') mSlot
        (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT) (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
        (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
      (.cons ((idx, (fig8PubAdV a, msg)), hsV) ρt) :=
  wireQDomComp_ite C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
    (wireQDomComp_ite C encT idOf hw0 _ _ _ _
      (wireQDomComp_sEnc C encT idOf hw0 _ rfl _ idx a msg rfl hidx ha60 haLen)
      (wireQDomComp_zero C encT idOf hw0 _ _ rfl))

private theorem wireQDomComp_decIdx (mSlot : ℕ) {Γ'} (om : Option (Plain ℓ))
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt) (hsV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) hsTy).denote)
    (ρt : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ'))
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (decIdxBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I := A2IOt ℓ Pt C encT) (Γ := Γ') mSlot
        (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
      (.cons ((om, (c.1, (fig8PubAdV a, (lctV c).2))), hsV) ρt) :=
  wireQDomComp_caseOpt C encT idOf hw0 _ _ _ _
    (wireQDomComp_ite C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
      (wireQDomComp_ite C encT idOf hw0 _ _ _ _
        (wireQDomComp_sDec C encT idOf hw0 _ rfl _ a c rfl hc60 ha60 haLen hcLen)
        (wireQDomComp_zero C encT idOf hw0 _ _ rfl)))
    (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)

private theorem wireQDomComp_recv (mSlot : ℕ) (la : Bool) {Γ'} (om : Option (Plain ℓ))
    (a : CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : ℕ × CryptoVerification.LibsignalSession.LCt) (stV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) stTy).denote)
    (ρt : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ'))
    (hc60 : c.1 < 2 ^ 60) (ha60 : a.1.1 < 2 ^ 60)
    (haLen : (BitCodec.encode a).length ≤ sessQueryMaxFs ℓ n_red + 2 ^ 15)
    (hcLen : (BitCodec.encode c).length ≤ sessQueryMaxFs ℓ n_red) :
    WireQDomComp (n_red := n_red) C encT idOf hw0
      (receiveBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (I₀ := _) (Γ := Γ')
        maxForwardJumps mSlot mSlot la
        (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1)))
      (.cons ((om, (fig8PubAdV a, (c.1, (lctV c).2))), stV) ρt) :=
  wireQDomComp_ite C encT idOf hw0 _ _ _ _
    (wireQDomComp_bind C encT idOf hw0 _ _ _
      (wireQDomComp_callC C encT idOf hw0 _ _ rfl _ (wireQDomComp_decIdx C encT idOf hw0 mSlot om a c stV.1 _ hc60 ha60 haLen hcLen))
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl))
    (wireQDomComp_ite C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
      (wireQDomComp_ite C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
        (wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl) fun s' =>
          wireQDomComp_bind C encT idOf hw0 _ _ _
            (wireQDomComp_callC C encT idOf hw0 _ _ rfl _ (wireQDomComp_decIdx C encT idOf hw0 mSlot om a c s'.1 _ hc60 ha60 haLen hcLen))
            fun _ => wireQDomComp_caseOpt C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl) fun _ =>
              wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl) fun _ =>
                wireQDomComp_zero C encT idOf hw0 _ _ rfl)))

end AdvWireQDom

private theorem adv2_static_handlePre_wireQDom {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la : Bool)
    (k : ℕ) (t : (FsPubG Pt ℓ).Domain) (s : (HybStT ℓ Pt).denote)
    (htQ : sessPubQPred ℓ n_red t) (_hk : k < fsQ q)
    (hs : HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s) :
    let hw0 := pos_of_ramWordWindow hWin; let idOf := idsOf idA idB
    let K := slotLiftKit ℓ Pt C encT w hw0 n_red
    let MB := mkHybMacroBundle C encT idOf K _
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot la
    WireQDom (A2I ℓ Pt C encT w hw0) K.A
      (s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval (K.liftC (compilePureComp MB P0.handlePre)) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) := by
  intro hw0 idOf K MB mSlot P0
  suffices hMain : WireQDomComp (n_red := n_red) C encT idOf hw0 P0.handlePre
      (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) from hMain.out
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hls60 : s.1.1.1.1.2 + 1 < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (hs.2.1.1.trans (Nat.sub_le _ _)) 1)
      (Nat.lt_trans (Nat.add_lt_add_right hqR32 1) (by clear * -; omega))
  dsimp only [P0, multiRedProg, hybHandlePreC, Expr.v0, Expr.v1]
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · refine (wireQDomComp_caseSum_var_inl C encT idOf hw0 (.succ .zero) _ _ _ rfl).mpr ?_
    have haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ := by
      have hfit := htQ.1; change (false :: false :: false :: false :: false :: (BitCodec.encode a ++ BitCodec.encode m_pt)).length ≤ _ at hfit
      simp only [List.length_cons, List.length_append, Computational.Proofs.WordRAM.Compile.CompMFTable.encode_plain_length] at hfit; omega
    exact wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
      (wireQDomComp_ite C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
        (wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl) fun s' =>
          wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
            (wireQDomComp_encIdx C encT idOf hw0 mSlot (s.1.1.1.1.2 + 1) a m_pt s'.1 _ hls60 htQ.2.1 haLen))
            fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)))
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
  · refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 (.succ .zero) _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inl C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    have haLen : (BitCodec.encode a).length + 8 * ℓ ≤ sessSendMaxPub ℓ := by
      have hfit := htQ.1; change (false :: false :: false :: false :: true :: (BitCodec.encode a ++ (BitCodec.encode m0 ++ BitCodec.encode m1))).length ≤ _ at hfit
      simp only [List.length_cons, List.length_append, Computational.Proofs.WordRAM.Compile.CompMFTable.encode_plain_length] at hfit; omega
    exact wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
      (wireQDomComp_ite C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
        (wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl) fun s' =>
          wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
            (wireQDomComp_encIdx C encT idOf hw0 mSlot (s.1.1.1.1.2 + 1) a (if s.1.1.1.1.1 then m1 else m0) s'.1 _ hls60 htQ.2.1 haLen))
            fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)))
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
  · refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 (.succ .zero) _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inl C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    exact wireQDomComp_zero C encT idOf hw0 _ _ rfl
  · refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 (.succ .zero) _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inl C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    exact wireQDomComp_zero C encT idOf hw0 _ _ rfl
  · refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 (.succ .zero) _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inl C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    exact wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
      (wireQDomComp_ite C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
        (wireQDomComp_caseOpt C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl) fun rRec =>
          wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
            (wireQDomComp_recv C encT idOf hw0 mSlot la (some rRec.2.2.1) a c s _ htQ.2.1.2 htQ.2.1.1 htQ.2.2.1 htQ.2.2.2))
            fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)))
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)
  · refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 (.succ .zero) _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    refine (wireQDomComp_caseSum_var_inr C encT idOf hw0 .zero _ _ _ rfl).mpr ?_
    exact wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
      (wireQDomComp_ite C encT idOf hw0 _ _ _ _ (wireQDomComp_zero C encT idOf hw0 _ _ rfl)
        (wireQDomComp_bind C encT idOf hw0 _ _ _ (wireQDomComp_callC C encT idOf hw0 _ _ rfl _
          (wireQDomComp_recv C encT idOf hw0 mSlot la none a c s _ htQ.2.1.2 htQ.2.1.1 htQ.2.2.1 htQ.2.2.2))
          fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)))
      (fun _ => wireQDomComp_zero C encT idOf hw0 _ _ rfl)

/-! ## §7. Core Parameterized `s2TwoStage_AdvPhaseHyps` Closure (`multiRed` & `multiRedAuth`) -/

private theorem compilePureTwoStageRed_with_finish {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : TwoStageCostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .unit .unit .bool)
    (f : Comp O₁ I₁ [R.σ, .bool, .unit] .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q := by rfl) (hR : mapTy M.baseTy C₁.R = C₂.R := by rfl) :
    compilePureTwoStageRed C₂ M { R with finish := f } hQ hR =
      { compilePureTwoStageRed C₂ M R hQ hR with finish := compilePureComp M f } := rfl

private theorem fsMultiRedAuthAtomicExt_eq_with_finish {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR : ℕ) (la : Bool) :
    fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT qR la =
      { fsMultiRedAtomicExt (Pt := Pt) ℓ C encT qR la with finish := (fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT qR la).finish } := by
  let mSlot := if la then qR + (maxForwardJumps + 1) else qR
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps mSlot la
  have hP : Pa = { P0 with finish := Pa.finish } := rfl
  exact (congrArg (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit) (fsaeadRatchetCodec ℓ Pt) (multiMacroBundleExt ℓ C encT)) hP).trans
    (compilePureTwoStageRed_with_finish _ _ P0 Pa.finish)

private theorem fsMultiRedAuthAtomic_eq_with_finish {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool) :
    fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la =
      { fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf qR la with finish := (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la).finish } := by
  let mSlot := if la then qR + (maxForwardJumps + 1) else qR
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qR maxForwardJumps mSlot la
  have hP : Pa = { P0 with finish := Pa.finish } := rfl
  exact (congrArg (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit) (fsaeadRatchetCodec ℓ Pt) (multiMacroBundle (Pt := Pt) C ℓ encT idOf)) hP).trans
    (compilePureTwoStageRed_with_finish _ _ P0 Pa.finish)

private def adv2_R_ext {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (q : ℕ) (la isAuth : Bool) : A2ExtRed ℓ Pt C encT :=
  let Rm := fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
  { Rm with finish := if isAuth then (fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la).finish else Rm.finish }

private def adv2_RL {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (q : ℕ) (la isAuth : Bool) :=
  A2RL ℓ Pt C encT w hw0 (adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth)

private theorem adv2_R_ext_eq {ℓ q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (la isAuth : Bool) :
    (if isAuth then (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la : A2ExtRed ℓ Pt C encT)
     else dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la) =
      adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth := by
  cases isAuth
  · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [dynFsMultiRedExt, guardTwoStageRed, adv2_R_ext]; exact ite_pos_local hℓ _ _
  · simp only [↓reduceIte]; dsimp only [dynFsMultiRedAuthExt, guardTwoStageRed, adv2_R_ext]
    exact (ite_pos_local hℓ _ _).trans (fsMultiRedAuthAtomicExt_eq_with_finish C encT (fsQ q) la)

private def adv2_R_st_atom {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (q : ℕ) (la isAuth : Bool) : A2AtomRed ℓ Pt C encT :=
  let idOf := idsOf idA idB; let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot la
  compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit) (fsaeadRatchetCodec ℓ Pt) (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
    { σ := stTy, π := .unit, init := P0.init, handlePre := P0.handlePre, chDone := P0.chDone,
      resume := P0.resume, handlePost := P0.handlePost, finish := if isAuth then Pa.finish else P0.finish }

private def adv2_RL_st {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (idA idB : IdentityKey) (q : ℕ) (la isAuth : Bool) :=
  fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (adv2_R_st_atom (Pt := Pt) (ℓ := ℓ) C encT idA idB q la isAuth))

private theorem adv2_inst_R_ext_eq {ℓ q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) (la isAuth : Bool) :
    instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB (adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth) =
      adv2_R_st_atom (Pt := Pt) (ℓ := ℓ) C encT idA idB q la isAuth := by
  rw [← adv2_R_ext_eq (q := q) hℓ C encT la isAuth]
  let idOf := idsOf idA idB; let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot la
  cases isAuth
  · simp only [Bool.false_eq_true, ↓reduceIte, adv2_R_st_atom]
    exact (dynFsMultiRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB (fsQ q) la).trans
      ((ite_pos_local hℓ _ _).trans (compilePureTwoStageRed_with_finish _ _ P0 P0.finish).symm)
  · simp only [↓reduceIte, adv2_R_st_atom]
    exact (dynFsMultiRedAuthExt_inst_fs (Pt := Pt) ℓ C encT idA idB (fsQ q) la).trans
      ((ite_pos_local hℓ _ _).trans ((fsMultiRedAuthAtomic_eq_with_finish C encT idOf (fsQ q) la).trans
        (compilePureTwoStageRed_with_finish _ _ P0 Pa.finish)))

private theorem adv2_hG_pre {ℓ q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool) :
    (multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1
      (fsQ q) maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).handlePre.queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  dsimp only [multiRedProg, hybHandlePreC, transmitBody, challengeBody, encIdxBody, otSpecialEncC,
    corruptSenderBody, senderKeyBody, revealBody, chainFromC, chainFromBody, deliverBody, injectBody,
    receiveBody, decIdxBody, otSpecialDecC, genUpToC, genUpToBody, genStepKcBody, prependNewSkippedBody,
    callC, Comp.queries]; clear * -; simp

private theorem s2TwoStage_advCore_dynCost {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (la isAuth : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL := adv2_RL (Pt := Pt) (ℓ := ℓ) C encT hw0 q la isAuth
    RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
    RL.chDone.cost ≤ 100 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
    RL.handlePost.cost ≤ 150 ∧ RL.finish.cost ≤ 550 := by
  intro hw0 RL
  let R_ext := adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth
  let id0 := defaultIdKey; let idOf0 := idsOf id0 id0
  let R0_atom := adv2_R_st_atom (Pt := Pt) (ℓ := ℓ) C encT id0 id0 q la isAuth
  have hStr : ExtAdv2Structural R_ext := by
    dsimp only [R_ext]; rw [← adv2_R_ext_eq (q := q) hℓ C encT la isAuth]; exact extAdv2Structural_multiRed C encT (fsQ q) la isAuth
  have hWrap := (fs2Kit_elimDynRed2_wrappers (slotLiftKit ℓ Pt C encT w hw0 n_red) R_ext).1
  have hC0 : ∀ (R1 : A2ExtRed ℓ Pt C encT) (R2 : A2AtomRed ℓ Pt C encT),
      instDynRed2 (pureOpLiftFs ℓ Pt C encT) id0 id0 R1 = R2 →
      let RL2 := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R2)
      let liftI := fun {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t) =>
        adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c)
      (liftI R1.init).cost = RL2.init.cost ∧ (liftI R1.handlePre).cost = RL2.handlePre.cost ∧
      (liftI R1.chDone).cost = RL2.chDone.cost ∧ (liftI R1.resume).cost = RL2.resume.cost ∧
      (liftI R1.handlePost).cost = RL2.handlePost.cost ∧ (liftI R1.finish).cost = RL2.finish.cost := by
    intro R1 R2 h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hC := hC0 R_ext R0_atom (adv2_inst_R_ext_eq (q := q) hℓ C encT id0 id0 la isAuth)
  have hCostPh := fun {Γ Δ t} (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t) (hno : noLIdsC c = true) =>
    fs2Kit_cost_elimDyn_le (slotLiftKit ℓ Pt C encT w hw0 n_red) id0 id0 ren c hno
  have hR0_eq : R0_atom = if isAuth then fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la
      else fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf0 (fsQ q) la := by
    let mSlot0 := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
    let P0_0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot0 la
    let Pa_0 := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps mSlot0 la
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte, R0_atom, adv2_R_st_atom]; exact compilePureTwoStageRed_with_finish _ _ P0_0 P0_0.finish
    · simp only [↓reduceIte, R0_atom, adv2_R_st_atom]; exact compilePureTwoStageRed_with_finish _ _ P0_0 Pa_0.finish
  have hStC : let RL_st0 := adv2_RL_st (Pt := Pt) (ℓ := ℓ) C encT hw0 id0 id0 q la isAuth
      RL_st0.init.cost ≤ 5 * (500 + fsQ q) ∧ RL_st0.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
      RL_st0.chDone.cost ≤ 50 ∧ RL_st0.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
      RL_st0.handlePost.cost ≤ 100 ∧ RL_st0.finish.cost ≤ 500 := by
    intro RL_st0; dsimp only [R0_atom] at hR0_eq; dsimp only [RL_st0, adv2_RL_st]
    have hBoth := adv2_static_phase_costs (q := q) C encT idOf0 hw0 hℓ la
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte] at hR0_eq; rw [hR0_eq]; exact hBoth.1
    · simp only [↓reduceIte] at hR0_eq; rw [hR0_eq]; exact hBoth.2
  exact ⟨hWrap.1.trans (Nat.add_le_add_right ((hCostPh _ _ hStr.1.1).trans (hC.1.le.trans hStC.1)) 50),
    hWrap.2.1.trans (Nat.add_le_add_right ((hCostPh _ _ hStr.1.2.1).trans (hC.2.1.le.trans hStC.2.1)) 50),
    (hWrap.2.2.1.trans (Nat.add_le_add_right ((hCostPh _ _ hStr.1.2.2.1).trans (hC.2.2.1.le.trans hStC.2.2.1)) 50)).trans (Nat.le_of_sub_eq_zero rfl),
    hWrap.2.2.2.1.trans (Nat.add_le_add_right ((hCostPh _ _ hStr.1.2.2.2.1).trans (hC.2.2.2.1.le.trans hStC.2.2.2.1)) 50),
    (hWrap.2.2.2.2.1.trans (Nat.add_le_add_right ((hCostPh _ _ hStr.1.2.2.2.2.1).trans (hC.2.2.2.2.1.le.trans hStC.2.2.2.2.1)) 50)).trans (Nat.le_of_sub_eq_zero rfl),
    (hWrap.2.2.2.2.2.trans (Nat.add_le_add_right ((hCostPh _ _ hStr.1.2.2.2.2.2).trans (hC.2.2.2.2.2.le.trans hStC.2.2.2.2.2)) 50)).trans (Nat.le_of_sub_eq_zero rfl)⟩

private theorem adv2_qWrap_bridge {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey)
    (R1 : A2ExtRed ℓ Pt C encT) (R2 : A2AtomRed ℓ Pt C encT)
    (hInst : instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R1 = R2)
    (wTag : (A2I ℓ Pt C encT w (pos_of_ramWordWindow hWin)).Tag → ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL := A2RL ℓ Pt C encT w hw0 R1
    let RL2 := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) (reSampR2 (fsSampFn ℓ Pt w hw0) R2)
    RL.init.queries wTag (fun _ => 0) = RL2.init.queries wTag (fun _ => 0) ∧
    RL.handlePre.queries wTag (fun _ => 0) = RL2.handlePre.queries wTag (fun _ => 0) ∧
    RL.chDone.queries wTag (fun _ => 0) = RL2.chDone.queries wTag (fun _ => 0) ∧
    RL.resume.queries wTag (fun _ => 0) = RL2.resume.queries wTag (fun _ => 0) ∧
    RL.handlePost.queries wTag (fun _ => 0) = RL2.handlePost.queries wTag (fun _ => 0) ∧
    RL.finish.queries wTag (fun _ => 0) = RL2.finish.queries wTag (fun _ => 0) := by
  subst hInst
  intro hw0 RL RL2
  have hWrap := (fs2Kit_elimDynRed2_wrappers (slotLiftKit ℓ Pt C encT w hw0 n_red) R1).2 wTag
  have hQPh := fun {Γ Δ t} (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t) =>
    fs2Kit_queries_elimDyn_eq (slotLiftKit ℓ Pt C encT w hw0 n_red) defaultIdKey defaultIdKey wTag ren c
  exact ⟨hWrap.1.trans (hQPh _ R1.init), hWrap.2.1.trans (hQPh _ R1.handlePre),
    hWrap.2.2.1.trans (hQPh _ R1.chDone), hWrap.2.2.2.1.trans (hQPh _ R1.resume),
    hWrap.2.2.2.2.1.trans (hQPh _ R1.handlePost), hWrap.2.2.2.2.2.trans (hQPh _ R1.finish)⟩

private theorem s2TwoStage_advCore_queries_z1 {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (la isAuth : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL := adv2_RL (Pt := Pt) (ℓ := ℓ) C encT hw0 q la isAuth
    RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro hw0 RL
  let idOf0 := idsOf defaultIdKey defaultIdKey
  let P0_0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
  let Pa_0 := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
  have hBr := adv2_qWrap_bridge (n_red := n_red) hWin C encT (adv2_R_ext C encT q la isAuth) (adv2_R_st_atom C encT defaultIdKey defaultIdKey q la isAuth) (adv2_inst_R_ext_eq hℓ C encT defaultIdKey defaultIdKey la isAuth) (fun _ => 1)
  have hPh0 := slot2_lift_phases (w := w) (n := n_red) C encT idOf0 hw0 P0_0.init P0_0.handlePre P0_0.chDone P0_0.resume P0_0.handlePost (if isAuth then Pa_0.finish else P0_0.finish)
  let K0 := slotLiftKit ℓ Pt C encT w hw0 n_red
  let MB0 := mkHybMacroBundle C encT idOf0 K0 _ (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
    (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0)
  have h1_ret : ∀ {Δ u} (e0 : Expr (HOps0 C ℓ encT idOf0) Δ u), noOpE e0 = true →
      (K0.liftC (compilePureComp MB0 (.ret e0))).queries (fun _ => 1) (fun _ => 0) = 0 := fun e0 hno => by
    dsimp only [Fs2LiftKit.liftC, compilePureComp, reSampC, liftC]; rw [liftE_of_qFree _ _ _ _ _ (qFree_of_noOpE_pure MB0 K0.tbl hno)]; rfl
  have h1_init : (K0.liftC (compilePureComp MB0 P0_0.init)).queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [Fs2LiftKit.liftC, P0_0, multiRedProg, initHSE, mkHS, compilePureComp, MB0, mkHybMacroBundle,
      slotSampL, compWkTop1, reSampC, liftC, noStbl, guardQ, qFree, ↓reduceIte, Comp.inlR, Comp.queries]; rfl
  have h1_fin : (K0.liftC (compilePureComp MB0 (if isAuth then Pa_0.finish else P0_0.finish))).queries (fun _ => 1) (fun _ => 0) = 0 := by
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [P0_0, multiRedProg, hybFinishC]; cases la <;> exact h1_ret _ rfl
    · simp only [↓reduceIte]; exact h1_ret _ rfl
  exact ⟨hBr.1.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hPh0.1).trans h1_init),
    hBr.2.2.1.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hPh0.2.2.1).trans (h1_ret _ rfl)),
    hBr.2.2.2.2.1.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hPh0.2.2.2.2.1).trans (h1_ret _ rfl)),
    hBr.2.2.2.2.2.trans ((congrArg (Comp.queries (fun _ => 1) (fun _ => 0)) hPh0.2.2.2.2.2).trans h1_fin)⟩

private theorem s2TwoStage_advCore_queries_wG {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (la isAuth : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL := adv2_RL (Pt := Pt) (ℓ := ℓ) C encT hw0 q la isAuth
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    RL.init.queries wG (fun _ => 0) = 0 ∧ RL.handlePre.queries wG (fun _ => 0) ≤ 1 ∧
    RL.chDone.queries wG (fun _ => 0) = 0 ∧ RL.resume.queries wG (fun _ => 0) = 0 ∧
    RL.handlePost.queries wG (fun _ => 0) = 0 ∧ RL.finish.queries wG (fun _ => 0) = 0 := by
  intro hw0 RL wG
  let idOf0 := idsOf defaultIdKey defaultIdKey
  let P0_0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
  let Pa_0 := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf0) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
  have hBr := adv2_qWrap_bridge (n_red := n_red) hWin C encT (adv2_R_ext C encT q la isAuth) (adv2_R_st_atom C encT defaultIdKey defaultIdKey q la isAuth) (adv2_inst_R_ext_eq hℓ C encT defaultIdKey defaultIdKey la isAuth) wG
  have hPh0 := slot2_lift_phases (w := w) (n := n_red) C encT idOf0 hw0 P0_0.init P0_0.handlePre P0_0.chDone P0_0.resume P0_0.handlePost (if isAuth then Pa_0.finish else P0_0.finish)
  have hG_pre := adv2_hG_pre (Pt := Pt) (ℓ := ℓ) (q := q) C encT idOf0 la
  have hG_res : P0_0.resume.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [P0_0, multiRedProg, hybResumeC, corruptReceiverResumeBody, corruptReceiverDBody, senderKeyBody,
      revealBody, chainFromC, chainFromBody, callC, Comp.queries]; rfl
  exact ⟨hBr.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.1).trans ((queries_wTagGame_liftC_compilePureComp (n_red := n_red) C encT idOf0 hw0 _).trans rfl)),
    (hBr.2.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.1).trans (queries_wTagGame_liftC_compilePureComp (n_red := n_red) C encT idOf0 hw0 _))).le.trans hG_pre,
    hBr.2.2.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.2.1).trans ((queries_wTagGame_liftC_compilePureComp (n_red := n_red) C encT idOf0 hw0 _).trans rfl)),
    hBr.2.2.2.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.2.2.1).trans ((queries_wTagGame_liftC_compilePureComp (n_red := n_red) C encT idOf0 hw0 _).trans hG_res)),
    hBr.2.2.2.2.1.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.2.2.2.1).trans ((queries_wTagGame_liftC_compilePureComp (n_red := n_red) C encT idOf0 hw0 _).trans rfl)),
    hBr.2.2.2.2.2.trans ((congrArg (Comp.queries wG (fun _ => 0)) hPh0.2.2.2.2.2).trans ((queries_wTagGame_liftC_compilePureComp (n_red := n_red) C encT idOf0 hw0 _).trans (by cases isAuth <;> rfl)))⟩

private theorem s2TwoStage_advCore_queries {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (la isAuth : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL := adv2_RL (Pt := Pt) (ℓ := ℓ) C encT hw0 q la isAuth
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) ∧
    (RL.init.queries wG (fun _ => 0) = 0 ∧ RL.handlePre.queries wG (fun _ => 0) ≤ 1 ∧
     RL.chDone.queries wG (fun _ => 0) = 0 ∧ RL.resume.queries wG (fun _ => 0) = 0 ∧
     RL.handlePost.queries wG (fun _ => 0) = 0 ∧ RL.finish.queries wG (fun _ => 0) = 0) :=
  ⟨s2TwoStage_advCore_queries_z1 (n_red := n_red) hWin hℓ C encT la isAuth,
   s2TwoStage_advCore_queries_wG (n_red := n_red) hWin hℓ C encT la isAuth⟩

private theorem s2TwoStage_advCore_dynCost_and_queries {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (la isAuth : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL := adv2_RL (Pt := Pt) (ℓ := ℓ) C encT hw0 q la isAuth
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    (RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧ RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
     RL.chDone.cost ≤ 100 ∧ RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
     RL.handlePost.cost ≤ 150 ∧ RL.finish.cost ≤ 550) ∧
    (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧ RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) ∧
    (RL.init.queries wG (fun _ => 0) = 0 ∧ RL.handlePre.queries wG (fun _ => 0) ≤ 1 ∧
     RL.chDone.queries wG (fun _ => 0) = 0 ∧ RL.resume.queries wG (fun _ => 0) = 0 ∧
     RL.handlePost.queries wG (fun _ => 0) = 0 ∧ RL.finish.queries wG (fun _ => 0) = 0) :=
  ⟨s2TwoStage_advCore_dynCost (n_red := n_red) hWin hℓ C encT la isAuth,
   s2TwoStage_advCore_queries (n_red := n_red) hWin hℓ C encT la isAuth⟩

private theorem s2TwoStage_advCore_budget_and_deltas {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (tI tP tC tR tO tF cI cP cC cR cO cF qP_n qR_n : ℕ)
    (hcI : cI ≤ 5 * (500 + fsQ q) + 50) (hcP : cP ≤ 5 * (60000000 + 2000 * fsQ q) + 50)
    (hcC : cC ≤ 100) (hcR : cR ≤ 5 * (20000 + 12000000 * fsQ q) + 50)
    (hcO : cO ≤ 150) (hcF : cF ≤ 550)
    (hqP_le : qP_n ≤ 5 * (60000000 + 2000 * fsQ q) + 50) (hqR_le : qR_n ≤ 5 * (20000 + 12000000 * fsQ q) + 50)
    (htI_le : tI ≤ (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0).tD + 35 * cI + 2 ^ 20 + (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0).tS + 64)
    (htP_le : tP ≤ (fsRatchetCCP ℓ Pt w hw0 n_red q).tD + 35 * cP + advXP_tight ℓ n_red q + (fsRatchetCCP ℓ Pt w hw0 n_red q).tS + 64)
    (htC_le : tC ≤ (fsRatchetCCC ℓ Pt w hw0).tD + 35 * cC + 0 + (fsRatchetCCC ℓ Pt w hw0).tS + 64)
    (htR_le : tR ≤ (fsRatchetCCR ℓ Pt w hw0 q).tD + 35 * cR + advXR_tight q + (fsRatchetCCR ℓ Pt w hw0 q).tS + 64)
    (htO_le : tO ≤ (fsRatchetCCO ℓ Pt w hw0 n_red q).tD + 35 * cO + 0 + (fsRatchetCCO ℓ Pt w hw0 n_red q).tS + 64)
    (htF_le : tF ≤ (fsRatchetCCF ℓ Pt w hw0).tD + 35 * cF + 0 + (fsRatchetCCF ℓ Pt w hw0).tS + 64) :
    let qF := fsQ q; let c_map := fsRatchetCostBudgetN qF (qep + 1); let Δ := fsRatchetDelta ℓ n_red q
    let Q_zero : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := 0 }
    let Q_pre : PhaseQSpec := { qPrim := qP_n, qGame := 1, bPrimWords := 512, wPrimExtra := advXP_tight ℓ n_red q / 1024 }
    let Q_res : PhaseQSpec := if qF = 0 then Q_zero else { qPrim := qR_n, qGame := 0, bPrimWords := 512, wPrimExtra := advXR_tight q / 1024 }
    ((tI + qF * max tP tO + tR + tC + tF ≤ sessPhaseTimeMulti ℓ q qF c_map n_red) ∧
     (Q_zero.qPrim + qF * Q_pre.qPrim + Q_res.qPrim + qF * Q_zero.qPrim + Q_zero.qPrim + Q_zero.qPrim ≤ c_map) ∧
     (Q_zero.wPrimExtra + qF * Q_pre.wPrimExtra + Q_res.wPrimExtra + qF * Q_zero.wPrimExtra + Q_zero.wPrimExtra + Q_zero.wPrimExtra ≤
        64 * c_map + 4 * (qF + 1) * (n_red + 1))) ∧
    ((fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0).tD + (35 * cI + 2 ^ 20) ≤ Δ ∧
     (fsRatchetCCP ℓ Pt w hw0 n_red q).tD + (35 * cP + advXP_tight ℓ n_red q) + 2 ≤ Δ ∧
     (fsRatchetCCC ℓ Pt w hw0).tD + (35 * cC + 0) ≤ Δ ∧
     (fsRatchetCCR ℓ Pt w hw0 q).tD + (35 * cR + advXR_tight q) ≤ Δ ∧
     (fsRatchetCCO ℓ Pt w hw0 n_red q).tD + (35 * cO + 0) ≤ Δ ∧
     (fsRatchetCCF ℓ Pt w hw0).tD + (35 * cF + 0) ≤ Δ) := by
  intro qF c_map Δ Q_zero Q_pre Q_res
  have hmfj : maxForwardJumps = 25000 := rfl
  have hlog : 1 ≤ Nat.log 2 (qep + 1) + 1 := by omega
  have hΔ_small : ∀ {c x : ℕ}, c ≤ 2 ^ 29 * (qF + 1) → x ≤ fsOtherXMax ℓ n_red q →
      2 ^ 20 + (35 * c + x) ≤ Δ := fun {c x} hc hx => by
    dsimp only [Δ, fsRatchetDelta, fsOtherTD]
    have h1 : 2 ^ 20 ≤ 2 ^ 32 := by decide
    have h3 : 35 * c ≤ 35 * (2 ^ 29 * (qF + 1)) := Nat.mul_le_mul_left 35 hc
    generalize 2 ^ 20 = a at h1 ⊢; generalize 2 ^ 32 = b at h1 ⊢
    generalize 35 * c = u at h3 ⊢; generalize 35 * (2 ^ 29 * (qF + 1)) = v at h3 ⊢
    generalize fsOtherXMax ℓ n_red q = xm at hx ⊢; clear * - h1 h3 hx; omega
  have hΔ_td : ∀ {c x : ℕ}, c ≤ 2 ^ 29 * (qF + 1) → x ≤ fsOtherXMax ℓ n_red q →
      fsOtherTD ℓ n_red + (35 * c + x) + 2 ≤ Δ := fun {c x} hc hx => by
    dsimp only [Δ, fsRatchetDelta]
    have h3 : 35 * c ≤ 35 * (2 ^ 29 * (qF + 1)) := Nat.mul_le_mul_left 35 hc
    generalize fsOtherTD ℓ n_red = td
    generalize 35 * c = u at h3 ⊢; generalize 35 * (2 ^ 29 * (qF + 1)) = v at h3 ⊢
    generalize fsOtherXMax ℓ n_red q = xm at hx ⊢; clear * - h3 hx; omega
  refine ⟨⟨?_, ?_, ?_⟩,
    ⟨hΔ_small (hcI.trans (by omega)) (advXI_tight_le_fsOtherXMax ℓ n_red q),
     hΔ_td (hcP.trans (by omega)) (advXP_tight_le_fsOtherXMax ℓ n_red q),
     hΔ_small (hcC.trans (by omega)) (Nat.zero_le _),
     hΔ_small (hcR.trans (by omega)) (advXR_tight_le_fsOtherXMax ℓ n_red q),
     (Nat.le_add_right _ 2).trans (hΔ_td (hcO.trans (by omega)) (Nat.zero_le _)),
     hΔ_small (hcF.trans (by omega)) (Nat.zero_le _)⟩⟩
  · have hfsQ : qF ≤ q + 2 := Nat.min_le_right _ _
    have step5 : ∀ {t0 a b c x d : ℕ}, t0 ≤ a + 35 * b + x + d + 64 → b ≤ c → t0 ≤ a + 35 * c + x + d + 64 :=
      fun h1 h2 => h1.trans (by have := Nat.mul_le_mul_left 35 h2; omega)
    have hmaxPO : max tP tO ≤ (fsRatchetCCP ℓ Pt w hw0 n_red q).tD + 35 * (5 * (60000000 + 2000 * qF) + 50) +
        advXP_tight ℓ n_red q + (fsRatchetCCP ℓ Pt w hw0 n_red q).tS + 64 :=
      max_le (step5 htP_le hcP) ((step5 htO_le hcO).trans (by
        dsimp only [fsRatchetCCP, fsRatchetCCO, singlePhaseCodecCode, advXP_tight, advCapPair, sessQueryMaxFs, fsOtherTD, fsOtherTS, qF]; clear * -; omega))
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (step5 htI_le hcI)
      (Nat.mul_le_mul_left qF hmaxPO)) (step5 htR_le hcR)) (step5 htC_le hcC)) (step5 htF_le hcF)).trans ?_
    dsimp only [fsRatchetCCI, fsRatchetCCP, fsRatchetCCC, fsRatchetCCR, fsRatchetCCF, singlePhaseCodecCode,
      advXR_tight, advXP_tight, advCapPair, sessQueryMaxFs, fsOtherTD, fsOtherTS, sessPhaseTimeMulti, qF] at hfsQ ⊢
    generalize c_map = cm0; clear * - hfsQ; generalize fsQ q = qF0 at hfsQ ⊢; nlinarith
  · rcases Nat.eq_zero_or_pos qF with hq0 | hqPos
    · simp [Q_zero, Q_pre, Q_res, hq0]
    · simp only [Q_zero, Q_pre, Q_res, Nat.ne_of_gt hqPos, ↓reduceIte]
      dsimp only [c_map, fsRatchetCostBudgetN, ratchetCostBudgetN, qF] at hqP_le hqR_le hqPos ⊢; rw [hmfj]
      clear * - hqP_le hqR_le hlog hqPos; generalize fsQ q = qF0 at *; generalize Nat.log 2 (qep + 1) + 1 = lg at *
      refine le_min ?_ ?_
      · have : 2 ^ 12 * (qF0 + 1) ^ 2 * 25001 ≤ 2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg) := Nat.mul_le_mul_left _ (by omega); nlinarith
      · have : 2 ^ 15 * (qF0 + 1) * 25001 ≤ 2 ^ 15 * (qF0 + 1) * (25000 + lg) := Nat.mul_le_mul_left _ (by omega); nlinarith
  · rcases Nat.eq_zero_or_pos qF with hq0 | hqPos
    · simp [Q_zero, Q_pre, Q_res, hq0]
    · simp only [Q_zero, Q_pre, Q_res, Nat.ne_of_gt hqPos, ↓reduceIte]
      have hxP_div : advXP_tight ℓ n_red q / 1024 ≤ qF * 2 ^ 20 + n_red + 1350000000 := by
        dsimp only [advXP_tight, advCapPair, sessQueryMaxFs, qF]; clear * - hℓ; omega
      have hxR_div : advXR_tight q / 1024 ≤ 33000000 * qF + 1025 := by dsimp only [advXR_tight, qF]; clear * -; omega
      have hmulP := Nat.mul_le_mul_left qF hxP_div
      have h64 : 2 ^ 20 * (qF + 1) ^ 2 + 1400000000 * (qF + 1) ≤ 64 * c_map := by
        dsimp only [c_map, fsRatchetCostBudgetN, ratchetCostBudgetN, qF]; rw [hmfj]; clear * - hlog
        generalize fsQ q = qF0; generalize Nat.log 2 (qep + 1) + 1 = lg at hlog ⊢
        rcases le_total (2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg)) (2 ^ 14 * (qF0 + 1) ^ 2 + 2 ^ 15 * (qF0 + 1) * (25000 + lg)) with hm | hm
        · rw [min_eq_left hm]; have := Nat.mul_le_mul_left (2 ^ 12 * (qF0 + 1) ^ 2) (by omega : 25001 ≤ 25000 + lg); have : qF0 + 1 ≤ (qF0 + 1) ^ 2 := (by nlinarith); nlinarith
        · rw [min_eq_right hm]; have := Nat.mul_le_mul_left (2 ^ 15 * (qF0 + 1)) (by omega : 25001 ≤ 25000 + lg); nlinarith
      generalize advXP_tight ℓ n_red q / 1024 = xPd at hxP_div hmulP ⊢; generalize advXR_tight q / 1024 = xRd at hxR_div ⊢
      generalize c_map = cm_val at h64 ⊢; clear * - hxP_div hxR_div hmulP h64 hqPos; generalize qF = qF0 at *; nlinarith

private def advCompiledAt (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (R_ext : A2ExtRed ℓ Pt C encT) :
    MainSecurity.TwoStageRAMTransducer :=
  let RL := A2RL ℓ Pt C encT w hw0 R_ext; let xM := fsOtherXMax ℓ n_red q
  compileRed2B 35 w (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) RL
    (nativeRC2 (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) RL
      (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
      (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q)
      (fsRatchetCCF ℓ Pt w hw0) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM)

private theorem s2TwoStage_AdvPhaseHyps_of_eq {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) {R₁ R₂ : MainSecurity.TwoStageRAMTransducer} (h : R₁ = R₂)
    (hp : s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl R₂ bPrim) :
    s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl R₁ bPrim := h ▸ hp

private theorem adv2_val_rIn {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (idA idB : IdentityKey) (hx_len : (BitCodec.encode ((idA, idB), ())).length ≤ 4096) :
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) ∧
    ValFitsW w (aEnc ℓ Pt) (A2RIn ℓ Pt) ((idA, idB), ()) ∧
    BitCodec.encode ((idA, idB), ()) = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl)) ((idA, idB), ()) ∧
    66 * (BitCodec.encode ((idA, idB), ())).length + flatDesConst (A2RIn ℓ Pt) + w + 16 ≤ 2 ^ 20 - 4 ∧
    InOK w (fsHB ℓ n_red) (BitCodec.encode ((idA, idB), ())) := by
  have hw192 : w ≤ 192 := hWin.2
  have hlay_x := (sLayPt_layEnc_eq_sLay (A2RIn ℓ Pt) (adm_noTbl _ rfl) ((idA, idB), ())).trans (sLay_layEnc (A2RIn ℓ Pt) (adm_noTbl _ rfl) ((idA, idB), ()))
  have hin_x := inOK_fsHB_of_le hWin hℓ hW (hx_len.trans (by clear * -; change 4096 ≤ sessQueryMaxPub ℓ n_red; dsimp only [sessQueryMaxPub, sessQueryMaxFs]; omega))
  have hlen_split : (BitCodec.encode idA).length + (BitCodec.encode idB).length ≤ 4096 := by
    have h' : ((BitCodec.encode idA ++ BitCodec.encode idB) ++ BitCodec.encode ()).length ≤ 4096 := hx_len
    rw [List.length_append, List.length_append] at h'; omega
  have hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) :=
    ⟨fits_of_lt_2pow64 hWin (by change (BitCodec.encode idA).length < 2 ^ 64; omega),
     fits_of_lt_2pow64 hWin (by change (BitCodec.encode idB).length < 2 ^ 64; omega)⟩
  have hdc_x : flatDesConst (A2RIn ℓ Pt) ≤ 1024 := Nat.le_of_ble_eq_true rfl
  exact ⟨hvIds, ⟨hvIds, trivial⟩, hlay_x.symm, by clear * - hx_len hdc_x hw192; omega, hin_x⟩

private theorem adv2_mkQBound {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (ansSlot : (SlotG Pt ℓ).Domain → ℕ)
    (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
    let I_slot := A2I ℓ Pt C encT w hw0
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
    ∀ ⦃Γ t β⦄ (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_slot Γ t) (ρ : Env Γ)
      (mapOut : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (qs : PhaseQSpec),
      qs.bPrimWords = 512 → QueriesIn (fun g : I_slot.Tag => g.isLeft = true) cm →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mapOut Rel →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => wP qy.1) (wireEval cm ρ) qs.qPrim →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (e.toQ qy)) (wireEval cm ρ) qs.wPrimExtra →
      WCost (fun qy y => A qy.1 qy.2 y) (fun qy => wG qy.1) (wireEval cm ρ) qs.qGame →
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot p fuel qs snap bs := by
  intro hI _ _ I_slot e A wP wG Γ t β p fuel snap bs cm ρ mapOut Rel qs hbw hU hOKG hWP hWEx hWG
  let bSum := ansBudgetSum bPrim ansSlot; let P_short := ShortAnsAt (wireSpec I_slot) (bSum ∘ e.toQ)
  have hPA_left := slotShortAns_to_fsSlotPadA (n_red := n_red) C encT hw0 hbCap hSlotCap
  have hQfit := compQFit_of_queriesIn (A := A) I_slot cm ρ hU
  have hWC_mono : ∀ {α : Type} {f1 f2 : (wireSpec I_slot).Domain → ℕ} {oa : OracleComp (unifSpec + wireSpec I_slot) α} (B0 : ℕ),
      (∀ qy, f1 qy ≤ f2 qy) → WCost (fun qy y => A qy.1 qy.2 y) f2 oa B0 → WCost (fun qy y => A qy.1 qy.2 y) f1 oa B0 := by
    intro α f1 f2 oa B0 hle hW
    induction oa using OracleComp.inductionOn generalizing B0 with
    | pure _ => simp [WCost]
    | query_bind t mx ih =>
      simp only [WCost, OracleComp.construct_query_bind] at hW ⊢
      rcases t with u | qy; · exact fun v => ih v B0 (hW v)
      · have := hle qy; exact ⟨by omega, fun y hy => wCost_mono (ih y (B0 - f2 qy) (hW.2 y hy)) (by omega)⟩
  have hW_ram := fun (wtOut : (sessPrimSpec ℓ Pt + SlotG Pt ℓ).Domain → ℕ) (wtIn : (wireSpec I_slot).Domain → ℕ) (hle : ∀ qy, wtOut (e.toQ qy) ≤ wtIn qy) {B0} hW =>
    wCost_evalRAMPhase_wireIso e bSum wtOut w p fuel snap bs (fun qy => wtOut (e.toQ qy)) (fun _ _ => le_rfl) B0
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true) p fuel snap bs cm ρ mapOut Rel hOKG
        P_short hPA_left hQfit _ B0 (hWC_mono B0 hle hW))
  unfold StagePhaseQBound; rw [hbw, splitQWithin_restrictAnsAt_iff_wCost3]
  refine ⟨hW_ram wtStagePrim (fun qy => wP qy.1) ?_ hWP,
    hW_ram (wtStageExtra w bPrim 512) (fun qy => wtStageExtra w bPrim 512 (e.toQ qy)) (fun _ => le_rfl) hWEx,
    hW_ram wtStageGame (fun qy => wG qy.1) ?_ hWG⟩
  · rintro ⟨(⟨_ | ⟨⟩ | symOp, ho⟩ | ⟨_, hs⟩ | _) | r, x'⟩
    · exact nomatch ho
    · exact le_rfl
    · cases symOp <;> exact le_rfl
    · exact nomatch hs
    · exact le_rfl
    · dsimp only [wP, wTagPrim]; rcases e.toQ ⟨.inr r, x'⟩ with _ | _ <;> (dsimp only [wtStagePrim]; omega)
  · rintro ⟨(⟨_ | ⟨⟩ | symOp, ho⟩ | ⟨_, hs⟩ | _) | r, x'⟩
    · exact nomatch ho
    · exact le_rfl
    · cases symOp <;> exact le_rfl
    · exact nomatch hs
    · exact le_rfl
    · dsimp only [wG, wTagGame]; rcases e.toQ ⟨.inr r, x'⟩ with _ | _ <;> (dsimp only [wtStageGame]; omega)

section AdvExecCore
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
  (C : Crypto) (encT : Pt → PublicKey)
  (ansSlot : (SlotG Pt ℓ).Domain → ℕ) (hSlotPos : ∀ gq, 1 ≤ ansSlot gq)
  (hSlotCap : ∀ g₀ x, ansSlot ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀)
  (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (hbMin : ∀ pq, 1024 ≤ bPrim pq)
  (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)

private abbrev A2DynPhases (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :=
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [A2RIn ℓ Pt] (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))) ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
    (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))) (.prod .unit (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))) ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] .unit ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit]
    (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))) ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
    (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))) ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] .bool

private abbrev A2StPhases (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :=
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [.unit] (.prod .unit (HybStT ℓ Pt)) ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
    (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))) ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [HybStT ℓ Pt, .bool] .unit ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) ×
  Comp (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) [HybStT ℓ Pt, .bool, .unit] .bool

private abbrev A2ExtPhases (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) :=
  Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) [.unit] (.prod .unit (HybStT ℓ Pt)) ×
  Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
    (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))) ×
  Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) [HybStT ℓ Pt, .bool] .unit ×
  Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) ×
  Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) ×
  Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) [HybStT ℓ Pt, .bool, .unit] .bool

private abbrev A2RLOf {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (rl : A2DynPhases ℓ w Pt C encT hw0) :
    TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (A2RIn ℓ Pt) .unit .bool .unit .unit .bool :=
  { σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit,
    init := rl.1, handlePre := rl.2.1, chDone := rl.2.2.1,
    resume := rl.2.2.2.1, handlePost := rl.2.2.2.2.1, finish := rl.2.2.2.2.2 }

private abbrev A2RLStOf {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (st : A2StPhases ℓ w Pt C encT hw0) :
    TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (A2I ℓ Pt C encT w hw0) (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      .unit .unit .bool .unit .unit .bool :=
  { σ := HybStT ℓ Pt, π := .unit,
    init := st.1, handlePre := st.2.1, chDone := st.2.2.1,
    resume := st.2.2.2.1, handlePost := st.2.2.2.2.1, finish := st.2.2.2.2.2 }

private abbrev A2RTightOf (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (rl : A2DynPhases ℓ w Pt C encT hw0) :=
  compileRed2B 35 w (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) (A2RLOf rl)
    (nativeRC2 (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) (A2RLOf rl)
      (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
      (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q)
      (fsRatchetCCF ℓ Pt w hw0) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
      (2 ^ 20) (advXP_tight ℓ n_red q) 0 (advXR_tight q) 0 0)

private abbrev A2InvPre (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
  fun x fuel₁ sn =>
    fuel₁ ≤ fsQ q ∧ ∃ s : (HybStT ℓ Pt).denote,
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
        (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)) (fuel₁ + fsQ q + 1) sn (s, x.1) ∧
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt fuel₁ s ∧
      ∀ a ∈ sn.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q

private abbrev A2InvPost (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop :=
  fun x fuel₂ sn =>
    fuel₂ ≤ fsQ q ∧ ∃ s : (HybStT ℓ Pt).denote,
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
        (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)) fuel₂ sn (s, x.1) ∧
      HybReach2 ℓ w Pt fuel₂ s ∧
      ∀ a ∈ sn.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q

private abbrev A2InvFin (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] :
    ((IdentityKey × IdentityKey) × Unit) → RAMSnapshot numRegs → Prop :=
  fun x sn =>
    ∃ (k : ℕ) (s : (HybStT ℓ Pt).denote), k ≤ fsQ q ∧
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
        (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)) k sn (s, x.1) ∧
      ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s ∧
      ∀ a ∈ sn.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q

private abbrev A2QZero : PhaseQSpec := { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := 0 }
private abbrev A2QPre (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (rl : A2DynPhases ℓ w Pt C encT hw0) : PhaseQSpec :=
  { qPrim := rl.2.1.queries (wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0)
    qGame := 1, bPrimWords := 512, wPrimExtra := advXP_tight ℓ n_red q / 1024 }
private abbrev A2QRes (ℓ w q : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (rl : A2DynPhases ℓ w Pt C encT hw0) : PhaseQSpec :=
  if fsQ q = 0 then A2QZero
  else { qPrim := rl.2.2.2.1.queries (wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)) (fun _ => 0)
         qGame := 0, bPrimWords := 512, wPrimExtra := advXR_tight q / 1024 }

private structure A2StaticBridge (hw0 : 0 < w) (cs : A2ExtPhases ℓ Pt C encT) (idA idB : IdentityKey)
    (st : A2StPhases ℓ w Pt C encT hw0) : Prop where
  hInstI : adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cs.1) = st.1
  hInstP : adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cs.2.1) = st.2.1
  hInstC : adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cs.2.2.1) = st.2.2.1
  hInstR : adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cs.2.2.2.1) = st.2.2.2.1
  hInstO : adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cs.2.2.2.2.1) = st.2.2.2.2.1
  hInstF : adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cs.2.2.2.2.2) = st.2.2.2.2.2
  hInitOK : (slotLiftKit ℓ Pt C encT w hw0 n_red).ok (fun ρ => ρ = .cons () .nil) st.1
    (fun _ (y : Unit × (HybStT ℓ Pt).denote) => HybHsOK ℓ maxForwardJumps (fsQ q) 0 y.2.1 ∧ HybSlotOK y.2.2) (fsOtherXMax ℓ n_red q)
  hPreOK : ∀ k t s, PubQIn Pt ℓ w n_red t → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
    (slotLiftKit ℓ Pt C encT w hw0 n_red).ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) st.2.1
      (fun _ y => HybPrePost maxForwardJumps (fsQ q) k t y) (fsQ q * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47))
  hCDOK : ∀ s b, (slotLiftKit ℓ Pt C encT w hw0 n_red).ok (fun ρ => ρ = .cons s (.cons b .nil)) st.2.2.1 (fun _ _ => True) 0
  hResOK : ∀ t pv s y, PubQIn Pt ℓ w n_red t → HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s →
    (slotLiftKit ℓ Pt C encT w hw0 n_red).ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) st.2.2.2.1
      (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1) (fsOtherXMax ℓ n_red q)
  hPostOK : ∀ s t, (slotLiftKit ℓ Pt C encT w hw0 n_red).ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))
    st.2.2.2.2.1 (fun _ v => v.1 = .inl none) 0
  hFinOK : ∀ s b y, (slotLiftKit ℓ Pt C encT w hw0 n_red).ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) st.2.2.2.2.2 (fun _ _ => True) 0
  hReach : ReachOK2QYT (A2RLStOf st) (fsSlotPadA ℓ Pt C encT w hw0 n_red) (PubQIn Pt ℓ w n_red) (fun _ : Unit => True)
    (HybReach1 ℓ w maxForwardJumps (fsQ q) Pt) (HybReach2 ℓ w Pt) (HybReachP ℓ w maxForwardJumps (fsQ q) Pt) (fsQ q) (fsQ q) ()
  hXI : exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) st.1 (.cons () .nil) ≤ 2 ^ 20
  hXP : ∀ k t s, sessPubQPred ℓ n_red t → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
    exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) st.2.1 (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ advXP_tight ℓ n_red q ∧
    WireQDom (A2I ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
      (wireEval st.2.1 (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)))
  hXC : ∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s →
    exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) st.2.2.1 (.cons s (.cons b .nil)) ≤ 0
  hXR : ∀ t pv s, HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s →
    exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) st.2.2.2.1 (.cons s (.cons pv (.cons () .nil))) ≤ advXR_tight q
  hXO : ∀ s t, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s → PubQIn Pt ℓ w n_red t →
    exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) st.2.2.2.2.1 (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ 0
  hXF : ∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s →
    exactXSum (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) st.2.2.2.2.2 (.cons s (.cons b (.cons () .nil))) ≤ 0

private structure A2DynHyps (cs : A2ExtPhases ℓ Pt C encT) (rl : A2DynPhases ℓ w Pt C encT (pos_of_ramWordWindow hWin)) : Prop where
  hNoI : noLIdsC cs.1 = true
  hNoP : noLIdsC cs.2.1 = true
  hNoC : noLIdsC cs.2.2.1 = true
  hNoR : noLIdsC cs.2.2.2.1 = true
  hNoO : noLIdsC cs.2.2.2.2.1 = true
  hNoF : noLIdsC cs.2.2.2.2.2 = true
  hLI : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) rl.1)
  hLP : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) rl.2.1)
  hLC : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) rl.2.2.1)
  hLR : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) rl.2.2.2.1)
  hLO : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) rl.2.2.2.2.1)
  hLF : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) rl.2.2.2.2.2)
  hΔI : (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w (pos_of_ramWordWindow hWin)).tD + (35 * rl.1.cost + 2 ^ 20) ≤ fsRatchetDelta ℓ n_red q
  hΔP : (fsRatchetCCP ℓ Pt w (pos_of_ramWordWindow hWin) n_red q).tD + (35 * rl.2.1.cost + advXP_tight ℓ n_red q) + 2 ≤ fsRatchetDelta ℓ n_red q
  hΔC : (fsRatchetCCC ℓ Pt w (pos_of_ramWordWindow hWin)).tD + (35 * rl.2.2.1.cost + 0) ≤ fsRatchetDelta ℓ n_red q
  hΔR : (fsRatchetCCR ℓ Pt w (pos_of_ramWordWindow hWin) q).tD + (35 * rl.2.2.2.1.cost + advXR_tight q) ≤ fsRatchetDelta ℓ n_red q
  hΔO : (fsRatchetCCO ℓ Pt w (pos_of_ramWordWindow hWin) n_red q).tD + (35 * rl.2.2.2.2.1.cost + 0) ≤ fsRatchetDelta ℓ n_red q
  hΔF : (fsRatchetCCF ℓ Pt w (pos_of_ramWordWindow hWin)).tD + (35 * rl.2.2.2.2.2.cost + 0) ≤ fsRatchetDelta ℓ n_red q
  hZ1I : rl.1.queries (fun _ => 1) (fun _ => 0) = 0
  hZ1C : rl.2.2.1.queries (fun _ => 1) (fun _ => 0) = 0
  hZ1O : rl.2.2.2.2.1.queries (fun _ => 1) (fun _ => 0) = 0
  hZ1F : rl.2.2.2.2.2.queries (fun _ => 1) (fun _ => 0) = 0
  hGI : rl.1.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := pos_of_ramWordWindow hWin)) (fun _ => 0) = 0
  hGP : rl.2.1.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := pos_of_ramWordWindow hWin)) (fun _ => 0) ≤ 1
  hGC : rl.2.2.1.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := pos_of_ramWordWindow hWin)) (fun _ => 0) = 0
  hGR : rl.2.2.2.1.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := pos_of_ramWordWindow hWin)) (fun _ => 0) = 0
  hGO : rl.2.2.2.2.1.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := pos_of_ramWordWindow hWin)) (fun _ => 0) = 0
  hGF : rl.2.2.2.2.2.queries (wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := pos_of_ramWordWindow hWin)) (fun _ => 0) = 0
  hGenHT :
    let hw0 := pos_of_ramWordWindow hWin; let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
    let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI)
    RedGenOK2HTSum (ShortAnsAt (wireSpec (A2I ℓ Pt C encT w hw0)) (ansBudgetSum bPrim ansSlot ∘ e.toQ))
      35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) (A2RLOf rl)
  hOpsRL : Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (A2RLOf rl)
  hU_RL : Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2 (fun g : (A2I ℓ Pt C encT w (pos_of_ramWordWindow hWin)).Tag => g.isLeft = true) (A2RLOf rl)
  hWrapI : rl.1 = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
    (.bind (adv2_liftP C encT (pos_of_ramWordWindow hWin) (Comp.renameM ren2 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cs.1)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))
  hWrapP : rl.2.1 = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (.bind (adv2_liftP C encT (pos_of_ramWordWindow hWin) (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cs.2.1)))
      (.caseSum .v0 (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
        (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))))))
  hWrapC : rl.2.2.1 = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (adv2_liftP C encT (pos_of_ramWordWindow hWin) (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cs.2.2.1)))))
  hWrapR : rl.2.2.2.1 = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
    (.bind (adv2_liftP C encT (pos_of_ramWordWindow hWin) (Comp.renameM ren4 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cs.2.2.2.1)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4)))))))
  hWrapO : rl.2.2.2.2.1 = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (.bind (adv2_liftP C encT (pos_of_ramWordWindow hWin) (Comp.renameM ren3 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cs.2.2.2.2.1)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
  hWrapF : rl.2.2.2.2.2 = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
    (adv2_liftP C encT (pos_of_ramWordWindow hWin) (Comp.renameM ren4 (elimDynComp (pureOpLiftFs ℓ Pt C encT) cs.2.2.2.2.2))))))

include hLaw hPtF hℓ hW hSlotPos hSlotCap hbMin hbCap

omit [Inhabited Pt] hLaw ansSlot hSlotPos hSlotCap bPrim hbMin hbCap in
private theorem s2TwoStage_advCore_staticBridge_X (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (la isAuth : Bool) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin; let RL0 := adv2_RL_st (Pt := Pt) (ℓ := ℓ) C encT hw0 idA idB q la isAuth
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red; let E := A2E ℓ Pt C encT w; let EC := A2EC ℓ Pt C encT w hw0 n_red
    exactXSum A E EC RL0.init (.cons () .nil) ≤ 2 ^ 20 ∧
    (∀ k t s, sessPubQPred ℓ n_red t → k < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      exactXSum A E EC RL0.handlePre (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ advXP_tight ℓ n_red q ∧
      WireQDom (A2I ℓ Pt C encT w hw0) A (s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
        (wireEval RL0.handlePre (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)))) ∧
    (∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s → exactXSum A E EC RL0.chDone (.cons s (.cons b .nil)) ≤ 0) ∧
    (∀ t pv s, HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s → exactXSum A E EC RL0.resume (.cons s (.cons pv (.cons () .nil))) ≤ advXR_tight q) ∧
    (∀ s t, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s → PubQIn Pt ℓ w n_red t → exactXSum A E EC RL0.handlePost (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ 0) ∧
    (∀ s b, ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s → exactXSum A E EC RL0.finish (.cons s (.cons b (.cons () .nil))) ≤ 0) := by
  intro hw0 RL0 A E EC
  let idOf := idsOf idA idB; let qF := fsQ q
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red; let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let mSlot := if la then qF + (maxForwardJumps + 1) else qF
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  have hRL_st_eq := slot2_lift_phases (w := w) (n := n_red) C encT idOf hw0 P0.init P0.handlePre P0.chDone P0.resume P0.handlePost (if isAuth then Pa.finish else P0.finish)
  have hqR32 : qF < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hStX := fun {Δ' u' P' Q' B'} (c : Comp (HOps0 C ℓ encT idOf) (A2IOt ℓ Pt C encT) Δ' u')
      (hok : hybCompOK idOf K sampL queryM P' c Q' B') ρ hP hρ =>
    adv2_hOK_le (n_red := n_red) hWin C encT idA idB c hok ρ hP hρ
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hInitXOK : hybCompOK (Γ := [.unit]) idOf K sampL queryM (fun ρ => ρ = .cons () .nil) P0.init (fun _ _ => True) (2 ^ 20) := by
    apply hybCompOK.weaken_B
    · exact liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
        (Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_sampleBool_hyb_ok idOf K sampL queryM _)
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨trivial, ⟨⟨⟨⟨⟨trivial, hFit0⟩, ⟨trivial, hFit0⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
            ⟨⟨trivial, trivial⟩, ⟨⟨hFit0, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩) (fun _ _ _ => trivial))
    · decide
  refine ⟨
    le_of_eq_of_le (congrArg (fun c => exactXSum _ _ _ c _) hRL_st_eq.1) (hStX P0.init hInitXOK (.cons () .nil) rfl ⟨trivial, trivial⟩),
    fun k t s htQ hk hR1 =>
      ⟨le_of_eq_of_le (congrArg (fun c => exactXSum _ _ _ c _) hRL_st_eq.2.1) (adv2_static_handlePre_exactXSum_le (n_red := n_red) (qep := qep) (q := q) hWin C encT idA idB hPtF hℓ hq32 hW la k t s htQ hk hR1),
       (congrArg (fun c => WireQDom _ _ _ (wireEval c _)) hRL_st_eq.2.1).mpr (adv2_static_handlePre_wireQDom hWin hq32 C encT idA idB la k t s htQ hk hR1)⟩,
    fun s b hs_fit => le_of_eq_of_le (congrArg (fun c => exactXSum _ _ _ c _) hRL_st_eq.2.2.1)
      (hStX P0.chDone (liftC_ret_noOpE_hyb_ok idOf K sampL queryM (Q := fun _ _ => True) (e := (.unit : Expr (HOps0 C ℓ encT idOf) [stTy, .bool] .unit)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (.cons s (.cons b .nil)) rfl ⟨hs_fit, trivial, trivial⟩),
    fun t pv s hReachP => le_of_eq_of_le (congrArg (fun c => exactXSum _ _ _ c _) hRL_st_eq.2.2.2.1) <| by
      obtain ⟨⟨_, rfl⟩, hs_fit, hHs, hSl⟩ := hReachP
      exact (hStX P0.resume (corruptReceiverResumeBody_ok idOf K sampL queryM hWin hℓ hW maxForwardJumps qF la le_rfl hqR32 (Γ := [.unit, .unit]))
        (.cons s (.cons pv (.cons () .nil))) ⟨hHs, hSl⟩ ⟨hs_fit, trivial, trivial, trivial⟩).trans
        (by have : maxForwardJumps = 25000 := rfl; dsimp only [advXR_tight, qF]; rw [this]; omega),
    fun s t hs_fit htP => le_of_eq_of_le (congrArg (fun c => exactXSum _ _ _ c _) hRL_st_eq.2.2.2.2.1)
      (hStX P0.handlePost (liftC_ret_noOpE_hyb_ok idOf K sampL queryM (e := (.pair (.inl .none) .v0 : Expr (HOps0 C ℓ encT idOf) [stTy, ratchetQ] (.prod ratchetR stTy))) rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) rfl ⟨hs_fit, valFitsW_qenc_of_pubQIn hWin hℓ hW htP, trivial⟩),
    fun s b hs_fit => le_of_eq_of_le (congrArg (fun c => exactXSum _ _ _ c _) hRL_st_eq.2.2.2.2.2) <| by
      cases isAuth
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hStX P0.finish (liftC_ret_noOpE_hyb_ok idOf K sampL queryM (Q := fun _ _ => True)
          (e := ((Expr.bool la).ite (hsLf (.fst .v0)) (orE (beqBoolE (hsB (.fst .v0)) .v1) (hsWin (.fst .v0))) : Expr (HOps0 C ℓ encT idOf) [stTy, .bool, .unit] .bool)) rfl
          (fun _ _ _ => by simp only [Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW, ite_self, and_self]) (fun _ _ _ => trivial))
          (.cons s (.cons b (.cons () .nil))) rfl ⟨hs_fit, trivial, trivial, trivial⟩
      · simp only [↓reduceIte]
        exact hStX Pa.finish (liftC_ret_noOpE_hyb_ok idOf K sampL queryM (Q := fun _ _ => True)
          (e := (.var (.succ .zero) : Expr (HOps0 C ℓ encT idOf) [stTy, .bool, .unit] .bool)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (.cons s (.cons b (.cons () .nil))) rfl ⟨hs_fit, trivial, trivial, trivial⟩⟩

omit [Inhabited Pt] hLaw ansSlot hSlotPos hSlotCap bPrim hbMin hbCap in
private theorem s2TwoStage_advCore_staticBridge (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (la isAuth : Bool) (cs : A2ExtPhases ℓ Pt C encT)
    (hR_ext_dyn :
      ({ σ := HybStT ℓ Pt, π := .unit, init := cs.1, handlePre := cs.2.1, chDone := cs.2.2.1,
         resume := cs.2.2.2.1, handlePost := cs.2.2.2.2.1, finish := cs.2.2.2.2.2 } : A2ExtRed ℓ Pt C encT) =
      adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth)
    (idA idB : IdentityKey) :
    ∃ st : A2StPhases ℓ w Pt C encT (pos_of_ramWordWindow hWin),
      A2StaticBridge (n_red := n_red) (q := q) C encT (pos_of_ramWordWindow hWin) cs idA idB st := by
  let hw0 := pos_of_ramWordWindow hWin; let idOf := idsOf idA idB; let qF := fsQ q
  let K := slotLiftKit ℓ Pt C encT w hw0 n_red; let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let mSlot := if la then qF + (maxForwardJumps + 1) else qF
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  let Pa := multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps mSlot la
  let RL0 := adv2_RL_st (Pt := Pt) (ℓ := ℓ) C encT hw0 idA idB q la isAuth
  let R_adv := adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth
  let R_st_atom := adv2_R_st_atom (Pt := Pt) (ℓ := ℓ) C encT idA idB q la isAuth
  obtain ⟨hcI, hcP, hcC, hcR, hcO, hcF⟩ := twoStageRed_mk_eq_phases (σ := HybStT ℓ Pt) (π := .unit)
    (i₂ := R_adv.init) (p₂ := R_adv.handlePre) (cd₂ := R_adv.chDone) (r₂ := R_adv.resume) (po₂ := R_adv.handlePost) (f₂ := R_adv.finish) hR_ext_dyn
  obtain ⟨hI0, hP0, hC0, hR0, hO0, hF0⟩ := twoStageRed_mk_eq_phases (σ := HybStT ℓ Pt) (π := .unit)
    (i₂ := R_st_atom.init) (p₂ := R_st_atom.handlePre) (cd₂ := R_st_atom.chDone) (r₂ := R_st_atom.resume) (po₂ := R_st_atom.handlePost) (f₂ := R_st_atom.finish)
    (adv2_inst_R_ext_eq (q := q) hℓ C encT idA idB la isAuth)
  have hRL_st_eq := slot2_lift_phases (w := w) (n := n_red) C encT idOf hw0 P0.init P0.handlePre P0.chDone P0.resume P0.handlePost (if isAuth then Pa.finish else P0.finish)
  have hqR32 : qF < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hmSlot60 : mSlot < 2 ^ 60 := by have : maxForwardJumps = 25000 := rfl; dsimp only [mSlot]; split_ifs <;> omega
  have hInitOK : K.ok (fun ρ => ρ = .cons () .nil) RL0.init
      (fun _ (y : Unit × (HybStT ℓ Pt).denote) => HybHsOK ℓ maxForwardJumps qF 0 y.2.1 ∧ HybSlotOK y.2.2) (fsOtherXMax ℓ n_red q) :=
    hRL_st_eq.1.symm ▸ multiInit_ok (n := n_red) (q := q) idOf K sampL queryM hWin maxForwardJumps qF
  have hPreOK : ∀ k t s, PubQIn Pt ℓ w n_red t → k < qF → HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL0.handlePre
        (fun _ y => HybPrePost maxForwardJumps qF k t y) (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47)) :=
    fun k t s ht hk hs => hRL_st_eq.2.1.symm ▸ hybHandlePreC_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW
      maxForwardJumps qF k mSlot mSlot la le_rfl hk hqR32 hmSlot60 hmSlot60
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := A2IOt ℓ Pt C encT) (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
      (some (fun {Δ} => otSpecialEncC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (some (fun {Δ} => otSpecialDecC (Γ := Δ) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (fun ia hno _ hia => slotSampleIdeal_ok idOf hw0 hWin hPtF hℓ hW ia hno hia)
      (fun f hf {Δ} iam hno _ hiam => by injection hf with hf'; subst hf'; exact otSpecialEncC_ok idOf hw0 hWin hPtF hℓ hW iam hno hiam)
      (fun f hf {Δ} iae hno _ hiae => by injection hf with hf'; subst hf'; exact otSpecialDecC_ok idOf hw0 hWin hℓ hW iae hno hiae)
      t ht s ⟨hs.2.1, hs.2.2⟩
  have hCDOK : ∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) RL0.chDone (fun _ _ => True) 0 := fun s b =>
    hRL_st_eq.2.2.1.symm ▸ liftC_ret_noOpE_hyb_ok idOf K sampL queryM (e := (.unit : Expr (HOps0 C ℓ encT idOf) [stTy, .bool] .unit)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hResOK : ∀ t pv s y, PubQIn Pt ℓ w n_red t → HybReachP ℓ w maxForwardJumps qF Pt t pv s →
      K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL0.resume (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qF v.1) (fsOtherXMax ℓ n_red q) :=
    fun t pv s y _ hp => hRL_st_eq.2.2.2.1.symm ▸ hybResumeC_ok (n := n_red) (qep := qep) (q := q) idOf K sampL queryM hWin hℓ hq32 hW la t pv y s hp
  have hPostOK : ∀ s t, K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL0.handlePost (fun _ v => v.1 = .inl none) 0 := fun s t =>
    hRL_st_eq.2.2.2.2.1.symm ▸ liftC_ret_noOpE_hyb_ok idOf K sampL queryM
      (e := (.pair (.inl .none) .v0 : Expr (HOps0 C ℓ encT idOf) [stTy, ratchetQ] (.prod ratchetR stTy))) rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl)
  have hFinOK : ∀ s b y, K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) RL0.finish (fun _ _ => True) 0 := fun s b y =>
    hRL_st_eq.2.2.2.2.2.symm ▸ by
    cases isAuth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM
        (e := ((Expr.bool la).ite (hsLf (.fst .v0)) (orE (beqBoolE (hsB (.fst .v0)) .v1) (hsWin (.fst .v0))) : Expr (HOps0 C ℓ encT idOf) [stTy, .bool, .unit] .bool)) rfl
        (fun _ _ _ => by simp only [Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW, ite_self, and_self]) (fun _ _ _ => trivial)
    · simp only [↓reduceIte]
      exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM (e := (.var (.succ .zero) : Expr (HOps0 C ℓ encT idOf) [stTy, .bool, .unit] .bool)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hXAll := s2TwoStage_advCore_staticBridge_X hWin hPtF hℓ hW C encT hq32 la isAuth idA idB
  refine ⟨⟨RL0.init, RL0.handlePre, RL0.chDone, RL0.resume, RL0.handlePost, RL0.finish⟩,
    { hInstI := (congrArg (fun c => adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) hcI).trans (congrArg (adv2_liftP C encT hw0) hI0),
      hInstP := (congrArg (fun c => adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) hcP).trans (congrArg (adv2_liftP C encT hw0) hP0),
      hInstC := (congrArg (fun c => adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) hcC).trans (congrArg (adv2_liftP C encT hw0) hC0),
      hInstR := (congrArg (fun c => adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) hcR).trans (congrArg (adv2_liftP C encT hw0) hR0),
      hInstO := (congrArg (fun c => adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) hcO).trans (congrArg (adv2_liftP C encT hw0) hO0),
      hInstF := (congrArg (fun c => adv2_liftP C encT hw0 (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) hcF).trans (congrArg (adv2_liftP C encT hw0) hF0),
      hInitOK := hInitOK, hPreOK := hPreOK, hCDOK := hCDOK, hResOK := hResOK, hPostOK := hPostOK, hFinOK := hFinOK,
      hReach := hyb_reachOK2QYT K hWin hℓ hW (rIn := .unit) trivial RL0.init RL0.handlePre RL0.chDone RL0.resume RL0.handlePost RL0.finish _ hInitOK hPreOK hResOK (fun _ t s _ _ _ => hPostOK s t),
      hXI := hXAll.1, hXP := hXAll.2.1, hXC := hXAll.2.2.1, hXR := hXAll.2.2.2.1, hXO := hXAll.2.2.2.2.1, hXF := hXAll.2.2.2.2.2 }⟩

private theorem s2TwoStage_advCore_exec_res
    (idA idB : IdentityKey) (hx_len : (BitCodec.encode ((idA, idB), ())).length ≤ 4096)
    (cs : A2ExtPhases ℓ Pt C encT) (rl : A2DynPhases ℓ w Pt C encT (pos_of_ramWordWindow hWin))
    (st : A2StPhases ℓ w Pt C encT (pos_of_ramWordWindow hWin))
    (hD : A2DynHyps (n_red := n_red) (q := q) hWin C encT ansSlot bPrim cs rl)
    (hS : A2StaticBridge (n_red := n_red) (q := q) C encT (pos_of_ramWordWindow hWin) cs idA idB st)
    (gq : (FsPubG Pt ℓ).Domain) (htP : PubQIn Pt ℓ w n_red gq) (hqF_ne : fsQ q ≠ 0)
    (snap' : RAMSnapshot numRegs) (pv : Unit) (s' : (HybStT ℓ Pt).denote)
    (hinvR : InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1)
      (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))) (fsQ q + 1) snap' (pv, (s', (idA, idB))))
    (hReachP : HybReachP ℓ w maxForwardJumps (fsQ q) Pt gq pv s')
    (htchR : ∀ a ∈ snap'.touched, a < Hmax (fsHB ℓ n_red) (fsRatchetDelta ℓ n_red q) (fsQ q + fsQ q + 1) + fsOtherTS ℓ q) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_tight := A2RTightOf ℓ w n_red q Pt C encT hw0 rl
    let Q_res := A2QRes ℓ w q Pt C encT hw0 rl
    let qBufOK := stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.resumeP R_tight.tRes Q_res.qTotal
      (bankSz w) (ansBudgetSum bPrim ansSlot) (fun s => ∀ a ∈ s, a < bankSz w)
      (fun respBits snap₁ => respBits.length ≤ sessPubAnsCap ℓ q gq ∧
        BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
          BitCodec.encode gq ++ respBits ∧ A2InvPost ℓ w n_red q Pt ((idA, idB), ()) (fsQ q) snap₁)
      snap' [] ∧
    RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.resumeP R_tight.tRes (ansBudgetSum bPrim ansSlot) snap' [] ∧
    StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.resumeP R_tight.tRes Q_res snap' [] := by
  intro hw0 R_tight Q_res qBufOK
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
  let I_slot := A2I ℓ Pt C encT w hw0; let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI)
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red; let E := A2E ℓ Pt C encT w; let EC := A2EC ℓ Pt C encT w hw0 n_red
  let RL := A2RLOf rl; let K := slotLiftKit ℓ Pt C encT w hw0 n_red; let bSum := ansBudgetSum bPrim ansSlot
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
  let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hXRSum := compXBSum_exactXSum K.hfin E EC RL.resume
  let P_short := ShortAnsAt (wireSpec I_slot) (bSum ∘ e.toQ)
  have hCanonR := s2TwoStage_compileComp_fsEMF_canonSum hWin.1 hWin.2 (P := P_short) _ _
    (fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w hw0) (qc := padDomCodec _ _ _ _ _ _ hI) (ac := padPairCodec _ _ _ _ _ _ hI) (M := RAMMacros.none) hWin.1 A)
    (s2TwoStage_slotOtccaQC_canonOn (n := n_red) C encT hw0 hWin.1 hWin.2 hLaw hPtEq (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW) P_short Q_dom qBufOK (s2TwoStage_slotQDom_qBufOK C encT hw0 (sessSlotQPred ℓ n_red)))
    hXRSum hD.hOpsRL.2.2.2.1 hD.hU_RL.resume
  have hNE := shortAnsNonemptyAt_sessPrim_slot_sum (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans hk) hbMin hSlotPos
  have hPA_left := slotShortAns_to_fsSlotPadA (n_red := n_red) C encT hw0 hbCap hSlotCap
  have hvIds := (adv2_val_rIn (Pt := Pt) hWin hℓ hW idA idB hx_len).1
  let ρ_R : Env [RL.σ, RL.π, .unit] := .cons (s', (idA, idB)) (.cons pv (.cons () .nil))
  let ρ_R_st : Env [HybStT ℓ Pt, .unit, .unit] := .cons s' (.cons pv (.cons () .nil))
  let ρ_R_dyn : Env (HybStT ℓ Pt :: .unit :: .unit :: IdsT ℓ Pt :: [RL.σ, RL.π, .unit]) := .cons s' (.cons pv (.cons () (.cons (idA, idB) ρ_R)))
  have hTrR := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren4 cs.2.2.2.1 hD.hNoR ρ_R_st ρ_R_dyn
    (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
  rw [hS.hInstR] at hTrR
  have hResOK_at := hS.hResOK gq pv s' () htP hReachP
  have hWr := wrap2_resume (w := w) (A := A) (E := E) (EC := EC) _ idA idB s' pv hvIds hReachP.2.1 (hTrR.1 (hResOK_at.fits ρ_R_st rfl ⟨hReachP.2.1, trivial, trivial, trivial⟩))
  have hFitsR : compFitsW w (aEnc ℓ Pt) A RL.resume ρ_R := by dsimp only [RL]; rw [hD.hWrapR]; exact hWr.1
  have hXRLe : exactXSum A E EC RL.resume ρ_R ≤ advXR_tight q := by dsimp only [RL]; rw [hD.hWrapR]; exact hWr.2.1.le.trans (hTrR.2.2.trans (hS.hXR gq pv s' hReachP))
  have hGsuppR : ∀ z ∈ gsupp I_slot A (wireEval RL.resume ρ_R), ∃ v ∈ gsupp I_slot A (wireEval st.2.2.2.1 ρ_R_st), z = (v.1, (v.2, (idA, idB))) := by
    intro z hz; dsimp only [RL] at hz; rw [hD.hWrapR] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrR.2.1] at hv; exact ⟨v, hv, rfl⟩
  have hq1_le_R : RL.resume.queries (fun _ => 1) (fun _ => 0) ≤ Q_res.qTotal := by
    have hqt : Q_res.qTotal = RL.resume.queries wP (fun _ => 0) := by dsimp only [Q_res, A2QRes, PhaseQSpec.qTotal]; simp only [hqF_ne, ↓reduceIte, Nat.add_zero]; rfl
    rw [hqt]; exact (comp_queries_le_add_tags (w₀ := fun _ => 1) (w₁ := wP) (w₂ := wG) (fun g => wTag_one_le_add g) RL.resume).trans (by rw [hD.hGR, Nat.add_zero])
  obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_res hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
    e bSum A Q_dom qBufOK E EC (adm_noTbl (A2RIn ℓ Pt) rfl) RL (2 ^ 20) (advXP_tight ℓ n_red q) (advXR_tight q) Q_res.qTotal
    (Nat.pos_of_ne_zero hqF_ne) snap' pv (s', (idA, idB))
    (fun respBits snap₁ => respBits.length ≤ sessPubAnsCap ℓ q gq ∧
      BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits ∧
      A2InvPost ℓ w n_red q Pt ((idA, idB), ()) (fsQ q) snap₁)
    hNE (fun g => g.isLeft = true) hPA_left hD.hU_RL.resume hq1_le_R
    hD.hLR hD.hΔR (hD.hGenHT.resume hXRSum) hCanonR hinvR htchR hFitsR hXRLe (wireQDom_of_wTagGame_zero C encT hw0 RL.resume ρ_R hD.hGR)
    (fun z hz => by obtain ⟨v, hv, rfl⟩ := hGsuppR z hz; exact fsRatchetRTSer_tS_ok (hResOK_at.post ρ_R_st rfl ⟨hReachP.2.1, trivial, trivial, trivial⟩ v hv).2)
    (fun respBits snap₁ z hz hrb hinv₁ htch₁ => by
      obtain ⟨v, hv, rfl⟩ := hGsuppR z hz; have htag := hResOK_at.post ρ_R_st rfl ⟨hReachP.2.1, trivial, trivial, trivial⟩ v hv; rw [hrb]
      exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap_local hℓ w [] gq v.1 htag.1 htag.2,
        fsRatchetRTSer_encode_sigma_eq_local w [] gq v.1 htag.1, le_rfl, v.2, hinv₁, hS.hReach.rRes gq pv s' htP hReachP () trivial v hv, htch₁⟩)
  exact ⟨hH, hC, adv2_mkQBound (n_red := n_red) C encT hw0 ansSlot hSlotCap bPrim hbCap
    R_tight.resumeP R_tight.tRes snap' [] RL.resume ρ_R _ _ Q_res (by simp [Q_res, A2QRes, hqF_ne]) hD.hU_RL.resume hOKG
    (by simp only [Q_res, A2QRes, hqF_ne, ↓reduceIte]; exact wCost_wireEval_queries_tag A wP RL.resume ρ_R)
    (by simp only [Q_res, A2QRes, hqF_ne, ↓reduceIte]; exact wCost_mono (wCost_of_compXBSum_div (by decide : 0 < 1024) (mul_1024_wtExtra_le_slotOtccaQC_XQ C encT hw0 hWin.1 hbCap) hXRSum hD.hU_RL.resume ρ_R) (Nat.div_le_div_right hXRLe))
    (by simp only [Q_res, A2QRes, hqF_ne, ↓reduceIte]; exact hD.hGR ▸ wCost_wireEval_queries_tag A wG RL.resume ρ_R)⟩

private theorem s2TwoStage_advCore_exec_all
    (idA idB : IdentityKey) (hx_len : (BitCodec.encode ((idA, idB), ())).length ≤ 4096)
    (cs : A2ExtPhases ℓ Pt C encT) (rl : A2DynPhases ℓ w Pt C encT (pos_of_ramWordWindow hWin))
    (st : A2StPhases ℓ w Pt C encT (pos_of_ramWordWindow hWin))
    (hD : A2DynHyps (n_red := n_red) (q := q) hWin C encT ansSlot bPrim cs rl)
    (hS : A2StaticBridge (n_red := n_red) (q := q) C encT (pos_of_ramWordWindow hWin) cs idA idB st) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_tight := A2RTightOf ℓ w n_red q Pt C encT hw0 rl
    let Q_pre := A2QPre ℓ w n_red q Pt C encT hw0 rl
    let Q_res := A2QRes ℓ w q Pt C encT hw0 rl
    let InvPre := A2InvPre ℓ w n_red q Pt; let InvPost := A2InvPost ℓ w n_red q Pt; let InvFin := A2InvFin ℓ w n_red q Pt
    let bSum := ansBudgetSum bPrim ansSlot
    let qBufOK := stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.initP R_tight.tInit A2QZero.qTotal (bankSz w) bSum
      (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap₀ => InvPre ((idA, idB), ()) (fsQ q) snap₀) (RAMSnapshot.empty numRegs) (BitCodec.encode ((idA, idB), ())) ∧
     RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.initP R_tight.tInit bSum (RAMSnapshot.empty numRegs) (BitCodec.encode ((idA, idB), ())) ∧
     StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.initP R_tight.tInit A2QZero (RAMSnapshot.empty numRegs) (BitCodec.encode ((idA, idB), ()))) ∧
    (∀ fuel₁' snap, InvPre ((idA, idB), ()) (fuel₁' + 1) snap →
      ∀ gq : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.handlePreP R_tight.tPre Q_pre.qTotal (bankSz w) bSum
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' => match outBits with
            | true :: _ =>
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.resumeP R_tight.tRes Q_res.qTotal (bankSz w) bSum
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun respBits snap₁ => respBits.length ≤ sessPubAnsCap ℓ q gq ∧
                  BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits ∧
                  InvPost ((idA, idB), ()) (fsQ q) snap₁) snap' [] ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.resumeP R_tight.tRes bSum snap' [] ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.resumeP R_tight.tRes Q_res snap' []
            | false :: respBits => respBits.length ≤ sessPubAnsCap ℓ q gq ∧
              BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits ∧
              InvPre ((idA, idB), ()) fuel₁' snap'
            | [] => ([] : List Bool).length ≤ sessPubAnsCap ℓ q gq ∧
              BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq []⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ∧
              InvPre ((idA, idB), ()) fuel₁' snap') snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.handlePreP R_tight.tPre bSum snap (BitCodec.encode gq) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.handlePreP R_tight.tPre Q_pre snap (BitCodec.encode gq)) ∧
    (∀ fuel₂' snap, InvPost ((idA, idB), ()) (fuel₂' + 1) snap →
      ∀ gq : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red gq → (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.handlePostP R_tight.tPost A2QZero.qTotal (bankSz w) bSum
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' => outBits.length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq outBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
            InvPost ((idA, idB), ()) fuel₂' snap') snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.handlePostP R_tight.tPost bSum snap (BitCodec.encode gq) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.handlePostP R_tight.tPost A2QZero snap (BitCodec.encode gq)) ∧
    (∀ fuel₁ snap, InvPre ((idA, idB), ()) fuel₁ snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.chDoneP R_tight.tCD A2QZero.qTotal (bankSz w) bSum
        (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap' => InvFin ((idA, idB), ()) snap') snap [b] ∧
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.chDoneP R_tight.tCD bSum snap [b] ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.chDoneP R_tight.tCD A2QZero snap [b]) ∧
    (∀ fuel₂ snap, InvPost ((idA, idB), ()) fuel₂ snap → InvFin ((idA, idB), ()) snap) ∧
    (∀ snap, InvFin ((idA, idB), ()) snap → ∀ b : Bool,
      RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.finishP R_tight.tFin A2QZero.qTotal (bankSz w) bSum
        (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.finishP R_tight.tFin bSum snap [b] ∧
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.finishP R_tight.tFin A2QZero snap [b]) := by
  intro hw0 R_tight Q_pre Q_res InvPre InvPost InvFin bSum qBufOK
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
  let I_slot := A2I ℓ Pt C encT w hw0; let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI)
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red; let E := A2E ℓ Pt C encT w; let EC := A2EC ℓ Pt C encT w hw0 n_red
  let RL := A2RLOf rl; let K := slotLiftKit ℓ Pt C encT w hw0 n_red
  let Q_dom := s2TwoStage_slotQDom ℓ Pt C encT w hw0 (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
  let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
  let wG := wTagGame (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hscOK := fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) (J := A2I0 ℓ Pt w hw0) (qc := padDomCodec _ _ _ _ _ _ hI) (ac := padPairCodec _ _ _ _ _ _ hI) (M := RAMMacros.none) hWin.1 A
  let P_short := ShortAnsAt (wireSpec I_slot) (bSum ∘ e.toQ)
  have hqcCanon := s2TwoStage_slotOtccaQC_canonOn (n := n_red) C encT hw0 hWin.1 hWin.2 hLaw hPtEq (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW) P_short Q_dom qBufOK (s2TwoStage_slotQDom_qBufOK C encT hw0 (sessSlotQPred ℓ n_red))
  have hPA_left := slotShortAns_to_fsSlotPadA (n_red := n_red) C encT hw0 hbCap hSlotCap
  have hNE := shortAnsNonemptyAt_sessPrim_slot_sum (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans hk) hbMin hSlotPos
  have hQok := ts2_hQok (Pt := Pt) hWin hℓ hW
  have mkQBound := adv2_mkQBound (n_red := n_red) C encT hw0 ansSlot hSlotCap bPrim hbCap
  obtain ⟨hvIds, hvf_x, hlay_x, htd_x, hin_x⟩ := adv2_val_rIn (Pt := Pt) hWin hℓ hW idA idB hx_len
  have mkZeroQB : ∀ {Γ t β} (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_slot Γ t) (ρ : Env Γ) (mO : t.denote → β) (Rel : _ → β → Prop),
      QueriesIn (fun g : I_slot.Tag => g.isLeft = true) cm → cm.queries (fun _ => 1) (fun _ => 0) = 0 →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mO Rel →
      StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot p fuel A2QZero snap bs := by
    intro Γ t β p fuel snap bs cm ρ mO Rel hU hZ hOKG
    have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval cm ρ) 0 := hZ ▸ wCost_wireEval_queries_tag A (fun _ => 1) cm ρ
    exact mkQBound p fuel snap bs cm ρ mO Rel A2QZero rfl hU hOKG (wCost_zero_of_one_zero _ _ hW1) (wCost_zero_of_one_zero _ _ hW1) (wCost_zero_of_one_zero _ _ hW1)
  refine ⟨?_, ?_, ?_, ?_, fun k _ h => by rcases h with ⟨hf, s, hi, hr, ht⟩; exact ⟨k, s, hf, hi, hr, ht⟩, ?_⟩
  · -- init
    have hXISum := compXBSum_exactXSum K.hfin E EC RL.init
    have hCanonI := s2TwoStage_compileComp_fsEMF_canonSum hWin.1 hWin.2 _ _ hscOK hqcCanon hXISum hD.hOpsRL.1 hD.hU_RL.init
    let ρ_I : Env [A2RIn ℓ Pt] := .cons ((idA, idB), ()) .nil; let ρ_I_st : Env (S := atomicSig ℓ Pt) [.unit] := .cons () .nil
    let ρ_I_dyn : Env (.unit :: IdsT ℓ Pt :: [A2RIn ℓ Pt]) := .cons () (.cons (idA, idB) ρ_I)
    have hTrI := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren2 cs.1 hD.hNoI ρ_I_st ρ_I_dyn (fun _ v => by rcases v with _ | _ | v <;> first | rfl | nomatch v)
    rw [hS.hInstI] at hTrI
    let coreI := adv2_liftP (Pt := Pt) (ℓ := ℓ) C encT hw0 (Comp.renameM (ren2 (Γ := [A2RIn ℓ Pt])) (elimDynComp (pureOpLiftFs ℓ Pt C encT) cs.1))
    have hWr := wrap2_init (w := w) (A := A) (E := E) (EC := EC) coreI idA idB () hvIds trivial (hTrI.1 (hS.hInitOK.fits ρ_I_st rfl ⟨trivial, trivial⟩))
    have hFitsI : compFitsW w (aEnc ℓ Pt) A RL.init ρ_I := by dsimp only [RL]; rw [hD.hWrapI]; exact hWr.1
    have hXILe : exactXSum A E EC RL.init ρ_I ≤ 2 ^ 20 := by dsimp only [RL]; rw [hD.hWrapI]; exact hWr.2.1.le.trans (hTrI.2.2.trans hS.hXI)
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_init hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      e bSum A Q_dom qBufOK E EC (rIn := A2RIn ℓ Pt) rfl rfl RL (2 ^ 20) (advXP_tight ℓ n_red q) (advXR_tight q) A2QZero.qTotal
      (BitCodec.encode ((idA, idB), ())) ((idA, idB), ()) (fun _ snap₀ => InvPre ((idA, idB), ()) (fsQ q) snap₀) hNE (fun g => g.isLeft = true) hPA_left hD.hU_RL.init (by rw [hD.hZ1I]; exact Nat.zero_le _)
      hD.hLI hD.hΔI (hD.hGenHT.init hXISum) hCanonI hin_x hlay_x hvf_x htd_x hFitsI hXILe (wireQDom_of_wTagGame_zero C encT hw0 RL.init ρ_I hD.hGI)
      (fun _ snap₀ z hz hinv₀ htch₀ => by
        dsimp only [RL] at hz; rw [hD.hWrapI] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrI.2.1] at hv
        exact ⟨le_rfl, v.2, hinv₀, hS.hReach.rInit v hv, htch₀⟩)
    exact ⟨hH, hC, mkZeroQB R_tight.initP R_tight.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode ((idA, idB), ())) RL.init ρ_I _ _ hD.hU_RL.init hD.hZ1I hOKG⟩
  · -- handlePre (+ inline resume via exec_res)
    have hXPSum := compXBSum_exactXSum K.hfin E EC RL.handlePre
    have hCanonP := s2TwoStage_compileComp_fsEMF_canonSum hWin.1 hWin.2 _ _ hscOK hqcCanon hXPSum hD.hOpsRL.2.1 hD.hU_RL.handlePre
    rintro fuel₁' snap ⟨_, s, hinv, hR1, htch⟩ gq htQ _
    have hk_lt : fuel₁' < fsQ q := by omega
    have htP := sessPubQPred_to_pubQIn hWin htQ; let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
    let ρ_P : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
    let ρ_P_st : Env [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] := .cons s (.cons qv .nil)
    have hqv_fit := valFitsW_qenc_of_pubQIn hWin hℓ hW htP
    let ρ_P_dyn : Env (HybStT ℓ Pt :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]) := .cons s (.cons qv (.cons (idA, idB) ρ_P))
    have hTrP := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren3 cs.2.1 hD.hNoP ρ_P_st ρ_P_dyn (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
    rw [hS.hInstP] at hTrP
    have hPreOK_at := hS.hPreOK fuel₁' gq s htP hk_lt hR1
    let coreP := adv2_liftP C encT hw0 (Comp.renameM (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) (elimDynComp (pureOpLiftFs ℓ Pt C encT) cs.2.1))
    have hWr := wrap2_handlePre (w := w) (A := A) (E := E) (EC := EC) coreP idA idB s qv hvIds hR1.1 hqv_fit (hTrP.1 (hPreOK_at.fits ρ_P_st rfl ⟨hR1.1, hqv_fit, trivial⟩))
    have hFitsP : compFitsW w (aEnc ℓ Pt) A RL.handlePre ρ_P := by dsimp only [RL]; rw [hD.hWrapP]; exact hWr.1
    have hXPLe : exactXSum A E EC RL.handlePre ρ_P ≤ advXP_tight ℓ n_red q := by
      dsimp only [RL]; rw [hD.hWrapP]; exact hWr.2.1.le.trans (hTrP.2.2.trans (hS.hXP fuel₁' gq s htQ hk_lt hR1).1)
    have hWireP : WireQDom I_slot A Q_dom (wireEval RL.handlePre ρ_P) := by
      have hStQD := (hS.hXP fuel₁' gq s htQ hk_lt hR1).2
      have hDynQD : WireQDom I_slot A Q_dom (wireEval coreP ρ_P_dyn) := by
        rw [← hS.hInstP] at hStQD; dsimp only [coreP, adv2_liftP] at hStQD ⊢
        refine (wireQDom_inlR_iff _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov) A Q_dom _ ρ_P_dyn).mpr ?_
        rw [reSampC_renameM, reSampC_elimDynComp, liftC_noStbl_renameM _ _ _ K.tbl_postE_renameM ren3 _,
          wireEval_renameM_eq ren3 _ (ρ₁ := appendEnv ρ_P_st (.cons (idA, idB) .nil)) (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v),
          wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) _ _ _ _ (fun _ => rfl) idA idB, ← reSampC_instDynComp]
        exact (wireQDom_inlR_iff _ (padRestL ℓ Pt (SlotG Pt ℓ) fsCov) A Q_dom _ ρ_P_st).mp hStQD
      let epiP : Comp (atomicFsOps ℓ Pt C encT) I_slot ((.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)) (.prod .unit (.prod .unit (HybStT ℓ Pt)))) ::
          HybStT ℓ Pt :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])
          (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R RL.σ) (.prod .unit (.prod .unit RL.σ))) :=
        .caseSum (.var .zero) (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
          (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))
      have hWE : wireEval RL.handlePre ρ_P = wireEval coreP ρ_P_dyn >>= fun z => wireEval epiP (.cons z ρ_P_dyn) := by
        dsimp only [RL]; rw [hD.hWrapP]
        change (pure (idA, idB) >>= fun x1 => pure qv >>= fun x2 => pure s >>= fun x3 =>
          wireEval coreP (.cons x3 (.cons x2 (.cons x1 ρ_P))) >>= fun z => wireEval epiP (.cons z (.cons x3 (.cons x2 (.cons x1 ρ_P))))) = _
        simp only [pure_bind]; rfl
      rw [hWE]; exact (wireQDom_bind_iff _ _ _).mpr ⟨hDynQD, fun z _ => wireQDom_of_wTagGame_zero C encT hw0 epiP (.cons z ρ_P_dyn) rfl⟩
    have hq1_le_P : RL.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ Q_pre.qTotal :=
      (comp_queries_le_add_tags (w₀ := fun _ => 1) (w₁ := wP) (w₂ := wG) (fun g => wTag_one_le_add g) RL.handlePre).trans (Nat.add_le_add_left hD.hGP _)
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_pre hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      e bSum A Q_dom qBufOK E EC (adm_noTbl (A2RIn ℓ Pt) rfl) RL (2 ^ 20) (advXP_tight ℓ n_red q) (advXR_tight q) Q_pre.qTotal
      fuel₁' hk_lt snap (s, (idA, idB)) gq htQ
      (fun outBits snap' => match outBits with
        | true :: _ =>
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w R_tight.resumeP R_tight.tRes Q_res.qTotal (bankSz w) bSum
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun respBits snap₁ => respBits.length ≤ sessPubAnsCap ℓ q gq ∧
                BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits ∧
                InvPost ((idA, idB), ()) (fsQ q) snap₁) snap' [] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w qBufOK R_tight.resumeP R_tight.tRes bSum snap' [] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim ansSlot R_tight.resumeP R_tight.tRes Q_res snap' []
        | false :: respBits => respBits.length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits ∧
            InvPre ((idA, idB), ()) fuel₁' snap'
        | [] => ([] : List Bool).length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq []⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ∧
            InvPre ((idA, idB), ()) fuel₁' snap')
      hNE (fun g => g.isLeft = true) hPA_left hD.hU_RL.handlePre hq1_le_P
      hD.hLP hD.hΔP (hD.hGenHT.handlePre hXPSum) hCanonP hQok hinv htch hFitsP hXPLe hWireP
      (fun r sd' hz => by
        dsimp only [RL] at hz; rw [hD.hWrapP] at hz; obtain ⟨s', _, hv⟩ := hWr.2.2.1 r sd' hz; rw [hTrP.2.1] at hv
        exact fsRatchetPreBitTSer_tS_ok (q := q) (v := .inl r) (hPreOK_at.post ρ_P_st rfl ⟨hR1.1, hqv_fit, trivial⟩ (.inl (r, s')) hv).1.2)
      (fun resp r sd' snap' hz hresp hinv' htch' => by
        dsimp only [RL] at hz; rw [hD.hWrapP] at hz; obtain ⟨s', rfl, hv⟩ := hWr.2.2.1 r sd' hz; rw [hTrP.2.1] at hv
        have hpost := hPreOK_at.post ρ_P_st rfl ⟨hR1.1, hqv_fit, trivial⟩ (.inl (r, s')) hv; rw [hresp]
        exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap_local hℓ w [true] gq r hpost.1.1 hpost.1.2,
          fsRatchetRTSer_encode_sigma_eq_local w [true] gq r hpost.1.1, by omega, s', hinv',
          hS.hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inl (r, s')) hv, htch'⟩)
      (fun _ c pv sd' snap' hz hinv' htch' => by
        dsimp only [RL] at hz; rw [hD.hWrapP] at hz; obtain ⟨s', rfl, hv⟩ := hWr.2.2.2 c pv sd' hz; rw [hTrP.2.1] at hv
        exact s2TwoStage_advCore_exec_res hWin hLaw hPtF hℓ hW C encT ansSlot hSlotPos hSlotCap bPrim hbMin hbCap
          idA idB hx_len cs rl st hD hS gq htP (by omega) snap' pv s' hinv'
          (hS.hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inr (c, pv, s')) hv) htch')
    exact ⟨hH, hC, mkQBound R_tight.handlePreP R_tight.tPre snap (BitCodec.encode gq) RL.handlePre ρ_P _ _ Q_pre rfl
      hD.hU_RL.handlePre hOKG (wCost_wireEval_queries_tag A wP RL.handlePre ρ_P)
      (wCost_mono (wCost_of_compXBSum_div (I := I_slot) (by decide : 0 < 1024) (mul_1024_wtExtra_le_slotOtccaQC_XQ C encT hw0 hWin.1 hbCap) hXPSum hD.hU_RL.handlePre ρ_P) (Nat.div_le_div_right hXPLe))
      (wCost_mono (wCost_wireEval_queries_tag A wG RL.handlePre ρ_P) hD.hGP)⟩
  · -- handlePost
    have hXOSum := compXBSum_exactXSum K.hfin E EC RL.handlePost
    have hCanonO := s2TwoStage_compileComp_fsEMF_canonSum hWin.1 hWin.2 _ _ hscOK hqcCanon hXOSum hD.hOpsRL.2.2.2.2.1 hD.hU_RL.handlePost
    rintro fuel₂' snap ⟨_, s, hinv, hR2, htch⟩ gq htQ _
    have hk_lt : fuel₂' < fsQ q := by omega
    have htP := sessPubQPred_to_pubQIn hWin htQ; let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
    let ρ_O : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons (s, (idA, idB)) (.cons qv .nil)
    let ρ_O_st : Env [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] := .cons s (.cons qv .nil)
    have hqv_fit := valFitsW_qenc_of_pubQIn hWin hℓ hW htP
    let ρ_O_dyn : Env (HybStT ℓ Pt :: (fsaeadRatchetCodec ℓ Pt).Q :: IdsT ℓ Pt :: [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]) := .cons s (.cons qv (.cons (idA, idB) ρ_O))
    have hTrO := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren3 cs.2.2.2.2.1 hD.hNoO ρ_O_st ρ_O_dyn (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
    rw [hS.hInstO] at hTrO
    have hWr := wrap2_handlePost (w := w) (A := A) (E := E) (EC := EC) _ idA idB s qv hvIds hR2 hqv_fit (hTrO.1 ((hS.hPostOK s gq).fits ρ_O_st rfl ⟨hR2, hqv_fit, trivial⟩))
    have hFitsO : compFitsW w (aEnc ℓ Pt) A RL.handlePost ρ_O := by dsimp only [RL]; rw [hD.hWrapO]; exact hWr.1
    have hXOLe : exactXSum A E EC RL.handlePost ρ_O ≤ 0 := by dsimp only [RL]; rw [hD.hWrapO]; exact hWr.2.1.le.trans (hTrO.2.2.trans (hS.hXO s gq hR2 htP))
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_post hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      e bSum A Q_dom qBufOK E EC (adm_noTbl (A2RIn ℓ Pt) rfl) RL (2 ^ 20) (advXP_tight ℓ n_red q) (advXR_tight q) A2QZero.qTotal
      fuel₂' hk_lt snap (s, (idA, idB)) gq htQ
      (fun respBits snap' => respBits.length ≤ sessPubAnsCap ℓ q gq ∧
        BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') = BitCodec.encode gq ++ respBits ∧
        InvPost ((idA, idB), ()) fuel₂' snap')
      hNE (fun g => g.isLeft = true) hPA_left hD.hU_RL.handlePost (by rw [hD.hZ1O]; exact Nat.zero_le _)
      hD.hLO hD.hΔO (hD.hGenHT.handlePost hXOSum) hCanonO hQok hinv htch hFitsO hXOLe (wireQDom_of_wTagGame_zero C encT hw0 RL.handlePost ρ_O hD.hGO)
      (fun z hz => by
        dsimp only [RL] at hz; rw [hD.hWrapO] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrO.2.1] at hv
        rw [(hS.hPostOK s gq).post ρ_O_st rfl ⟨hR2, hqv_fit, trivial⟩ v hv]; exact fsRatchetRTSer_tS_ok (q := q) (r := .inl none) trivial)
      (fun outBits snap' z hz hob hinv' htch' => by
        dsimp only [RL] at hz; rw [hD.hWrapO] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrO.2.1] at hv
        have hv1 : v.1 = .inl none := (hS.hPostOK s gq).post ρ_O_st rfl ⟨hR2, hqv_fit, trivial⟩ v hv; rw [hob, hv1]
        exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap_local hℓ w [] gq (.inl none) (Or.inl rfl) trivial,
          fsRatchetRTSer_encode_sigma_eq_local w [] gq (.inl none) (Or.inl rfl), by omega, v.2, hinv',
          hS.hReach.rPost fuel₂' s hk_lt hR2 gq htP v hv, htch'⟩)
    exact ⟨hH, hC, mkZeroQB R_tight.handlePostP R_tight.tPost snap (BitCodec.encode gq) RL.handlePost ρ_O _ _ hD.hU_RL.handlePost hD.hZ1O hOKG⟩
  · -- chDone
    have hXCSum := compXBSum_exactXSum K.hfin E EC RL.chDone
    have hCanonC := s2TwoStage_compileComp_fsEMF_canonSum hWin.1 hWin.2 _ _ hscOK hqcCanon hXCSum hD.hOpsRL.2.2.1 hD.hU_RL.chDone
    rintro fuel₁ snap ⟨hfuel1, s, hinv, hR1, htch⟩ b
    let ρ_C : Env [RL.σ, .bool] := .cons (s, (idA, idB)) (.cons b .nil); let ρ_C_st : Env [HybStT ℓ Pt, .bool] := .cons s (.cons b .nil)
    let ρ_C_dyn : Env (HybStT ℓ Pt :: .bool :: IdsT ℓ Pt :: [RL.σ, .bool]) := .cons s (.cons b (.cons (idA, idB) ρ_C))
    have hTrC := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren3 cs.2.2.1 hD.hNoC ρ_C_st ρ_C_dyn (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
    rw [hS.hInstC] at hTrC
    have hWr := wrap2_chDone (w := w) (A := A) (E := E) (EC := EC) _ idA idB s b hvIds hR1.1 (hTrC.1 ((hS.hCDOK s b).fits ρ_C_st rfl ⟨hR1.1, trivial, trivial⟩))
    have hFitsC : compFitsW w (aEnc ℓ Pt) A RL.chDone ρ_C := by dsimp only [RL]; rw [hD.hWrapC]; exact hWr.1
    have hXCLe : exactXSum A E EC RL.chDone ρ_C ≤ 0 := by dsimp only [RL]; rw [hD.hWrapC]; exact hWr.2.le.trans (hTrC.2.2.trans (hS.hXC s b hR1.1))
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_cd hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      e bSum A Q_dom qBufOK E EC (adm_noTbl (A2RIn ℓ Pt) rfl) RL (2 ^ 20) (advXP_tight ℓ n_red q) (advXR_tight q) A2QZero.qTotal
      fuel₁ hfuel1 snap (s, (idA, idB)) b (fun _ snap' => InvFin ((idA, idB), ()) snap') hNE (fun g => g.isLeft = true) hPA_left hD.hU_RL.chDone (by rw [hD.hZ1C]; exact Nat.zero_le _)
      hD.hLC hD.hΔC (hD.hGenHT.chDone hXCSum) hCanonC hinv htch hFitsC hXCLe (wireQDom_of_wTagGame_zero C encT hw0 RL.chDone ρ_C hD.hGC)
      (fun _ snap' hinv' htch' => ⟨fsQ q, s, le_rfl, hinv', hR1.1, htch'⟩)
    exact ⟨hH, hC, mkZeroQB R_tight.chDoneP R_tight.tCD snap [b] RL.chDone ρ_C _ _ hD.hU_RL.chDone hD.hZ1C hOKG⟩
  · -- finish
    have hXFSum := compXBSum_exactXSum K.hfin E EC RL.finish
    have hCanonF := s2TwoStage_compileComp_fsEMF_canonSum hWin.1 hWin.2 _ _ hscOK hqcCanon hXFSum hD.hOpsRL.2.2.2.2.2 hD.hU_RL.finish
    rintro snap ⟨k, s, hk, hinv, hs_fit, htch⟩ b
    let ρ_F : Env [RL.σ, .bool, .unit] := .cons (s, (idA, idB)) (.cons b (.cons () .nil))
    let ρ_F_st : Env [HybStT ℓ Pt, .bool, .unit] := .cons s (.cons b (.cons () .nil))
    let ρ_F_dyn : Env (HybStT ℓ Pt :: .bool :: .unit :: IdsT ℓ Pt :: [RL.σ, .bool, .unit]) := .cons s (.cons b (.cons () (.cons (idA, idB) ρ_F)))
    have hTrF := adv2_liftP_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren4 cs.2.2.2.2.2 hD.hNoF ρ_F_st ρ_F_dyn (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
    rw [hS.hInstF] at hTrF
    have hWr := wrap2_finish (w := w) (A := A) (E := E) (EC := EC) _ idA idB s b hvIds hs_fit (hTrF.1 ((hS.hFinOK s b ()).fits ρ_F_st rfl ⟨hs_fit, trivial, trivial, trivial⟩))
    have hFitsF : compFitsW w (aEnc ℓ Pt) A RL.finish ρ_F := by dsimp only [RL]; rw [hD.hWrapF]; exact hWr.1
    have hXFLe : exactXSum A E EC RL.finish ρ_F ≤ 0 := by dsimp only [RL]; rw [hD.hWrapF]; exact hWr.2.le.trans (hTrF.2.2.trans (hS.hXF s b hs_fit))
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_fin hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
      e bSum A Q_dom qBufOK E EC (adm_noTbl (A2RIn ℓ Pt) rfl) RL (2 ^ 20) (advXP_tight ℓ n_red q) (advXR_tight q) A2QZero.qTotal
      k hk snap (s, (idA, idB)) b hNE (fun g => g.isLeft = true) hPA_left hD.hU_RL.finish (by rw [hD.hZ1F]; exact Nat.zero_le _)
      hD.hLF hD.hΔF (hD.hGenHT.finish hXFSum) hCanonF hinv htch hFitsF hXFLe (wireQDom_of_wTagGame_zero C encT hw0 RL.finish ρ_F hD.hGF)
    exact ⟨hH, hC, mkZeroQB R_tight.finishP R_tight.tFin snap [b] RL.finish ρ_F _ _ hD.hU_RL.finish hD.hZ1F hOKG⟩

private theorem s2TwoStage_advPhaseHyps_core_body (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (cs : A2ExtPhases ℓ Pt C encT) (rl : A2DynPhases ℓ w Pt C encT (pos_of_ramWordWindow hWin))
    (hDynCost : rl.1.cost ≤ 5 * (500 + fsQ q) + 50 ∧ rl.2.1.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
      rl.2.2.1.cost ≤ 100 ∧ rl.2.2.2.1.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
      rl.2.2.2.2.1.cost ≤ 150 ∧ rl.2.2.2.2.2.cost ≤ 550)
    (hD : A2DynHyps (n_red := n_red) (q := q) hWin C encT ansSlot bPrim cs rl)
    (hBridge : ∀ idA idB, ∃ st : A2StPhases ℓ w Pt C encT (pos_of_ramWordWindow hWin),
      A2StaticBridge (n_red := n_red) (q := q) C encT (pos_of_ramWordWindow hWin) cs idA idB st) :
    let hw0 := pos_of_ramWordWindow hWin; let xM := fsOtherXMax ℓ n_red q
    s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl
      (compileRed2B 35 w (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) (A2RLOf rl)
        (nativeRC2 (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) (A2RLOf rl)
          (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
          (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q)
          (fsRatchetCCF ℓ Pt w hw0) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM))
      bPrim := by
  intro hw0 xM
  let RL := A2RLOf rl; let R_tight := A2RTightOf ℓ w n_red q Pt C encT hw0 rl
  let Q_pre := A2QPre ℓ w n_red q Pt C encT hw0 rl; let Q_res := A2QRes ℓ w q Pt C encT hw0 rl
  let wP := wTagPrim (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (hw0 := hw0)
  let rc_orig := nativeRC2 (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) RL
    (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
    (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q)
    (fsRatchetCCF ℓ Pt w hw0) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM
  let R_orig := compileRed2B 35 w (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) RL rc_orig
  refine s2TwoStage_AdvPhaseHyps_of_eq ansSlot primImpl bPrim
    (compileRed2B_nativeRC2_eq_mk w (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) RL _ _ _ _ _ _
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM (2 ^ 20) (advXP_tight ℓ n_red q) 0 (advXR_tight q) 0 0) ?_
  have hRC_all := nativeRC2_compilePhase_and_fuel (w := w) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) RL
    (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
    (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (2 ^ 20) (advXP_tight ℓ n_red q) 0 (advXR_tight q) 0 0 xM xM xM xM xM xM
    (advXI_tight_le_fsOtherXMax ℓ n_red q) (advXP_tight_le_fsOtherXMax ℓ n_red q) (Nat.zero_le _)
    (advXR_tight_le_fsOtherXMax ℓ n_red q) (Nat.zero_le _) (Nat.zero_le _)
  have hle_one : ∀ g : (A2I ℓ Pt C encT w hw0).Tag, wP g ≤ 1 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _)
    · dsimp only [wP, wTagPrim]; omega
    · exact nomatch hs
    · dsimp only [wP, wTagPrim]; omega
    · dsimp only [wP, wTagPrim]; omega
  obtain ⟨hBud, _⟩ := s2TwoStage_advCore_budget_and_deltas (ℓ := ℓ) (Pt := Pt) (n_red := n_red) (qep := qep) (q := q) hw0 hℓ
    R_tight.tInit R_tight.tPre R_tight.tCD R_tight.tRes R_tight.tPost R_tight.tFin
    RL.init.cost RL.handlePre.cost RL.chDone.cost RL.resume.cost RL.handlePost.cost RL.finish.cost
    (RL.handlePre.queries wP (fun _ => 0)) (RL.resume.queries wP (fun _ => 0))
    hDynCost.1 hDynCost.2.1 hDynCost.2.2.1 hDynCost.2.2.2.1 hDynCost.2.2.2.2.1 hDynCost.2.2.2.2.2
    (((comp_queries_mono_tags hle_one RL.handlePre).trans (comp_queries_one_le_cost RL.handlePre)).trans hDynCost.2.1)
    (((comp_queries_mono_tags hle_one RL.resume).trans (comp_queries_one_le_cost RL.resume)).trans hDynCost.2.2.2.1)
    hRC_all.2.2.1 hRC_all.2.2.2.1 hRC_all.2.2.2.2.1 hRC_all.2.2.2.2.2.1 hRC_all.2.2.2.2.2.2.1 hRC_all.2.2.2.2.2.2.2
  have hExec := fun (x : (IdentityKey × IdentityKey) × Unit) (hx_len : (BitCodec.encode x).length ≤ 4096) =>
    Exists.elim (hBridge x.1.1 x.1.2) fun st hS =>
      s2TwoStage_advCore_exec_all hWin hLaw hPtF hℓ hW C encT ansSlot hSlotPos hSlotCap bPrim hbMin hbCap
        x.1.1 x.1.2 hx_len cs rl st hD hS
  exact ⟨sessAdv2Spec_hQOutSem_of_qGame_le
      (Q_init := A2QZero) (Q_pre := Q_pre) (Q_res := Q_res) (Q_post := A2QZero) (Q_cd := A2QZero) (Q_fin := A2QZero)
      hRC_all.2.1.1 (fun gq _ _ => hRC_all.2.1.2.1 gq) hRC_all.2.1.2.2.1
      (fun gq _ _ => hRC_all.2.1.2.2.2.1 gq) hRC_all.2.1.2.2.2.2.1 hRC_all.2.1.2.2.2.2.2
      (by dsimp only [A2QZero, Q_pre, Q_res, A2QPre, A2QRes]; split_ifs <;> simp)
      (fun x hx4 => by
        obtain ⟨hI, hPr, hPo, hCD, hPF, hFn⟩ := hExec x hx4
        exact ⟨⟨hI.1, hI.2.2⟩,
          fun f1 sn hinv gq hp hlen => ⟨ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
            (fun outBits snap' hout => by cases outBits with | nil => exact hout | cons b _ => cases b; exact hout; exact ⟨hout.1, hout.2.2⟩)
            (hPr f1 sn hinv gq hp hlen).1, (hPr f1 sn hinv gq hp hlen).2.2⟩,
          fun f2 sn hinv gq hp hlen => ⟨(hPo f2 sn hinv gq hp hlen).1, (hPo f2 sn hinv gq hp hlen).2.2⟩,
          fun f1 sn hinv b => ⟨(hCD f1 sn hinv b).1, (hCD f1 sn hinv b).2.2⟩, hPF,
          fun sn hinv b => ⟨(hFn sn hinv b).1, (hFn sn hinv b).2.2⟩⟩),
    ⟨R_tight.tInit, R_tight.tPre, R_tight.tRes, R_tight.tPost, R_tight.tCD, R_tight.tFin,
     A2QZero, Q_pre, Q_res, A2QZero, A2QZero, A2QZero,
     A2InvPre ℓ w n_red q Pt, A2InvPost ℓ w n_red q Pt, A2InvFin ℓ w n_red q Pt,
     hRC_all.2.1.1, fun gq _ _ => hRC_all.2.1.2.1 gq, hRC_all.2.1.2.2.1,
     fun gq _ _ => hRC_all.2.1.2.2.2.1 gq, hRC_all.2.1.2.2.2.2.1, hRC_all.2.1.2.2.2.2.2,
     hBud.1, hBud.2.1, Nat.zero_le 4, Nat.le_succ 1, by dsimp only [Q_res, A2QRes]; split_ifs <;> exact Nat.zero_le 2,
     Nat.zero_le 2, Nat.zero_le 4, Nat.zero_le 4, le_rfl, le_rfl, by dsimp only [Q_res, A2QRes]; split_ifs <;> exact le_rfl,
     le_rfl, le_rfl, le_rfl, hBud.2.2, hExec⟩⟩

private theorem s2TwoStage_advPhaseHyps_core (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (la isAuth : Bool)
    (cs : A2ExtPhases ℓ Pt C encT)
    (hR_ext_dyn :
      ({ σ := HybStT ℓ Pt, π := .unit, init := cs.1, handlePre := cs.2.1, chDone := cs.2.2.1,
         resume := cs.2.2.2.1, handlePost := cs.2.2.2.2.1, finish := cs.2.2.2.2.2 } : A2ExtRed ℓ Pt C encT) =
      adv2_R_ext (Pt := Pt) (ℓ := ℓ) C encT q la isAuth) :
    s2TwoStage_AdvPhaseHyps ℓ Pt ansSlot w n_red qep q primImpl
      (advCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin)
        { σ := HybStT ℓ Pt, π := .unit, init := cs.1, handlePre := cs.2.1, chDone := cs.2.2.1,
          resume := cs.2.2.2.1, handlePost := cs.2.2.2.2.1, finish := cs.2.2.2.2.2 })
      bPrim := by
  let hw0 := pos_of_ramWordWindow hWin; obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  let hI := slotOtccaWireSurjR ℓ Pt w hw0; let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI
  let I_slot := A2I ℓ Pt C encT w hw0; let e := WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (A2I0 ℓ Pt w hw0) hI)
  let R_ext : A2ExtRed ℓ Pt C encT := { σ := HybStT ℓ Pt, π := .unit, init := cs.1, handlePre := cs.2.1, chDone := cs.2.2.1, resume := cs.2.2.2.1, handlePost := cs.2.2.2.2.1, finish := cs.2.2.2.2.2 }
  let RL := A2RL ℓ Pt C encT w hw0 R_ext
  have hRL_eq : RL = adv2_RL (Pt := Pt) (ℓ := ℓ) C encT hw0 q la isAuth := congrArg (A2RL ℓ Pt C encT w hw0) hR_ext_dyn
  have hR_ext_eq := adv2_R_ext_eq (q := q) hℓ C encT la isAuth
  have hStr : ExtAdv2Structural R_ext := by
    dsimp only [R_ext]; rw [hR_ext_dyn, ← hR_ext_eq]; exact extAdv2Structural_multiRed C encT (fsQ q) la isAuth
  have hLay := layoutOK_of_extAdv2Structural (n_red := n_red) C encT hw0 hWin.1 R_ext hStr
  have hDQ := s2TwoStage_advCore_dynCost_and_queries (Pt := Pt) (n_red := n_red) (q := q) hWin hℓ C encT la isAuth
  dsimp only at hDQ; rw [← hRL_eq] at hDQ; obtain ⟨hDynCost, hZ1, hQG⟩ := hDQ
  have hDeltas := (s2TwoStage_advCore_budget_and_deltas (ℓ := ℓ) (Pt := Pt) (n_red := n_red) (qep := qep) (q := q) hw0 hℓ
    0 0 0 0 0 0 RL.init.cost RL.handlePre.cost RL.chDone.cost RL.resume.cost RL.handlePost.cost RL.finish.cost 0 0
    hDynCost.1 hDynCost.2.1 hDynCost.2.2.1 hDynCost.2.2.2.1 hDynCost.2.2.2.2.1 hDynCost.2.2.2.2.2
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).2
  let P_short := ShortAnsAt (wireSpec I_slot) (ansBudgetSum bPrim ansSlot ∘ e.toQ)
  have hPA_left := slotShortAns_to_fsSlotPadA (n_red := n_red) C encT hw0 hbCap hSlotCap
  have hGenHT : RedGenOK2HTSum P_short 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) RL := by
    rw [hRL_eq]; dsimp only [adv2_RL, A2RL]; rw [← hR_ext_eq]; cases isAuth
    · simpa only [Bool.false_eq_true, ↓reduceIte, A2E, A2EC, dynFsCompileCodeInst, dynFsMultiRed] using
        dynMultiRed_genHTSum (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW) la
          P_short (fun o x' y' hp => hPA_left (.inl (.inl o)) x' y' rfl hp) (fun g₀ x' y' hp => hPA_left (.inl (.inr (.inr g₀))) x' y' rfl hp)
    · simpa only [↓reduceIte, A2E, A2EC, dynFsCompileCodeInst, dynFsMultiRedAuth] using
        dynMultiRedAuth_genHTSum (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW) la
          P_short (fun o x' y' hp => hPA_left (.inl (.inl o)) x' y' rfl hp) (fun g₀ x' y' hp => hPA_left (.inl (.inr (.inr g₀))) x' y' rfl hp)
  have hOpsRL : Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL := by
    rw [hRL_eq]; dsimp only [adv2_RL, A2RL]; rw [← hR_ext_eq]; cases isAuth
    · exact dynFsMultiRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la
    · exact dynFsMultiRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) la
  have hU_RL := redQueriesIn2_liftRestRed2_isLeft (I := A2I0 ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _) (padRestL ℓ Pt (SlotG Pt ℓ) fsCov)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  let rl : A2DynPhases ℓ w Pt C encT hw0 := ⟨RL.init, RL.handlePre, RL.chDone, RL.resume, RL.handlePost, RL.finish⟩
  have hRL_mk : RL = A2RLOf rl := rfl
  have hCompEq : advCompiledAt ℓ w n_red q Pt C encT hw0 R_ext =
      compileRed2B 35 w (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) (A2RLOf rl)
        (nativeRC2 (A2E ℓ Pt C encT w) (A2EC ℓ Pt C encT w hw0 n_red) (A2RLOf rl)
          (fsRatchetCCI ℓ Pt (A2RIn ℓ Pt) (adm_noTbl _ rfl) w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
          (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q) (fsRatchetCCO ℓ Pt w hw0 n_red q)
          (fsRatchetCCF ℓ Pt w hw0) (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
          (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)
          (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)) := by
    dsimp only [advCompiledAt]; rw [show A2RL ℓ Pt C encT w hw0 R_ext = A2RLOf rl from hRL_mk]
  exact s2TwoStage_AdvPhaseHyps_of_eq ansSlot primImpl bPrim hCompEq
    (s2TwoStage_advPhaseHyps_core_body hWin hLaw hPtF hℓ hW C encT ansSlot hSlotPos hSlotCap bPrim hbMin hbCap
      primImpl cs rl hDynCost
      { hNoI := hStr.1.1, hNoP := hStr.1.2.1, hNoC := hStr.1.2.2.1, hNoR := hStr.1.2.2.2.1, hNoO := hStr.1.2.2.2.2.1, hNoF := hStr.1.2.2.2.2.2,
        hLI := hLay.1, hLP := hLay.2.1, hLC := hLay.2.2.1, hLR := hLay.2.2.2.1, hLO := hLay.2.2.2.2.1, hLF := hLay.2.2.2.2.2,
        hΔI := hDeltas.1, hΔP := hDeltas.2.1, hΔC := hDeltas.2.2.1, hΔR := hDeltas.2.2.2.1, hΔO := hDeltas.2.2.2.2.1, hΔF := hDeltas.2.2.2.2.2,
        hZ1I := hZ1.1, hZ1C := hZ1.2.1, hZ1O := hZ1.2.2.1, hZ1F := hZ1.2.2.2,
        hGI := hQG.1, hGP := hQG.2.1, hGC := hQG.2.2.1, hGR := hQG.2.2.2.1, hGO := hQG.2.2.2.2.1, hGF := hQG.2.2.2.2.2,
        hGenHT := hGenHT, hOpsRL := hOpsRL, hU_RL := hU_RL,
        hWrapI := rfl, hWrapP := rfl, hWrapC := rfl, hWrapR := rfl, hWrapO := rfl, hWrapF := rfl }
      (fun idA idB => s2TwoStage_advCore_staticBridge (n_red := n_red) (qep := qep) (q := q)
        hWin hPtF hℓ hW C encT hq32 la isAuth cs hR_ext_dyn idA idB))

end AdvExecCore

private theorem sessSlotAnsCap_le_fsSlotAnsCap {ℓ : ℕ} {Pt : Type}
    (g₀ : (slotOtccaTargetIface ℓ Pt).Tag) (x : ((slotOtccaTargetIface ℓ Pt).dom g₀).denote) :
    sessSlotAnsCap ℓ ((slotOtccaWireBij ℓ Pt).toQ g₀ x) ≤ fsSlotAnsCap ℓ g₀ := by
  rcases g₀ with _ | _ <;> rcases x with ⟨_, _⟩ <;> exact Nat.le_refl _

end AdvPhaseClose

public section

/-! ## §8. Exported `SessAdv2Spec` Closed Theorems -/

private theorem s2TwoStage_multiRed_advPhaseHyps_std {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (isAuth la : Bool) :
    s2TwoStage_AdvPhaseHyps ℓ Pt (sessSlotAnsCap ℓ) w n_red qep q primImpl
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  let ansSlot := sessSlotAnsCap (Pt := Pt) ℓ
  let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  cases isAuth
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let R1 := fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
    have hEq : (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRed la =
        advCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin) R1 := by
      have h : dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la = R1 := ite_pos_local hℓ _ _
      exact congrArg (advCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin)) h
    exact s2TwoStage_AdvPhaseHyps_of_eq ansSlot primImpl bPrim hEq
      (s2TwoStage_advPhaseHyps_core hWin hLaw hPtF hℓ hW C encT ansSlot
        (fun gq => sessSlotAnsCap_pos ℓ gq) (fun g₀ x => sessSlotAnsCap_le_fsSlotAnsCap g₀ x)
        bPrim (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1) (fun o _ ho => s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho)
        hq32 primImpl la false ⟨R1.init, R1.handlePre, R1.chDone, R1.resume, R1.handlePost, R1.finish⟩ rfl)
  · simp only [↓reduceIte]
    let R1 := fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la
    have hEq : (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).multiRedAuth la =
        advCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin) R1 := by
      have h : dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la = R1 := ite_pos_local hℓ _ _
      exact congrArg (advCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin)) h
    exact s2TwoStage_AdvPhaseHyps_of_eq ansSlot primImpl bPrim hEq
      (s2TwoStage_advPhaseHyps_core hWin hLaw hPtF hℓ hW C encT ansSlot
        (fun gq => sessSlotAnsCap_pos ℓ gq) (fun g₀ x => sessSlotAnsCap_le_fsSlotAnsCap g₀ x)
        bPrim (fun pq => sessAllPrimCap_ge_1024 ℓ pq.1) (fun o _ ho => s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho)
        hq32 primImpl la true ⟨R1.init, R1.handlePre, R1.chDone, R1.resume, R1.handlePost, R1.finish⟩
        (fsMultiRedAuthAtomicExt_eq_with_finish C encT (fsQ q) la))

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
