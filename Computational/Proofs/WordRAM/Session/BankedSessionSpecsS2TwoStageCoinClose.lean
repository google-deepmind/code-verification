/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.WordRAM.Session.BankedSessionSpecs -- proof-setup: allow-public-import SessCoin2Spec, sessAllPrimCap, sessPhaseTimePrg2, sessPubAnsCap, sessPubQPred, sessQueryMaxPub appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage -- proof-setup: allow-public-import s2TwoStage_CoinPhaseHyps appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.FsPhaseCodec -- proof-setup: allow-public-import fsRatchetRTSer appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSim2Base -- proof-setup: allow-public-import RatchetSizeOK and RatchetTagMatch appear in exported theorem signatures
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
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim2Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimW
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SessionTouchedSlicesKSer
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Unconditional `#22` Slice `s2` Two-Stage Coin Phase Specs (`BankedSessionSpecsS2TwoStageCoinClose`)

**Not trusted.** Discharges `BankedSessionSpecsS2TwoStage.s2TwoStage_CoinPhaseHyps` unconditionally
(`0` open hypothesis bundles, `0` epoch-width binders, `0` wire-floor or wire-ceiling binders,
`0` `[SampleableType Pt]`) for `(dynFsCompiledReds …).prgRedZero m` and
`(dynFsCompiledReds …).prgRedAuth m`:

* `fsRatchetRTSer_encode_sigma_eq`, `fsRatchetRTSer_bits_len_le_sessPubAnsCap`,
* `s2TwoStage_prgRedZero_coinPhaseHyps_at`, `s2TwoStage_prgRedZero_coinPhaseHyps`,
* `s2TwoStage_prgRedAuth_coinPhaseHyps_at`, `s2TwoStage_prgRedAuth_coinPhaseHyps`,
* `s2TwoStage_prgRedZero_at_closed`, `s2TwoStage_prgRedZero_closed_at`, **`s2TwoStage_prgRedZero_closed`**,
* `s2TwoStage_prgRedAuth_at_closed`, `s2TwoStage_prgRedAuth_closed_at`, **`s2TwoStage_prgRedAuth_closed`**,
* **`s2TwoStage_coinClose_witness_regimeA`** (`w = 64, n_red = 2 ^ 20, ℓ = 999999`, `q = 8` & `q = 100`) &
  **`s2TwoStage_coinClose_witness_regimeB`** (`w = 192, n_red = 2 ^ 130, ℓ = 999999, q = 2 ^ 30`)
  — closed `0`-binder ground `X25519Pt` + `realPEParams` `SessCoin2Spec` witnesses across all
  `m < 2 * (fsQ q + maxForwardJumps + 2)`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD.Costed (FSort fsStateSampleSort ratchetCodec ratchetQ ratchetR)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE
  anyUncompInTransitBody anyUncompInTransitE appendKcE beqBoolE callC callE challengeBody
  chainFromBody chainFromC challsContainsBody corruptReceiverDBody corruptReceiverResumeBody
  corruptSenderBody decIdxBody deliverBody encIdxBody eqAdE eqCE eqME findInTransitBody
  findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls hsCorrAt hsCorrKey hsEnded
  hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin hybChDoneC
  hybFinishAuthC hybFinishC hybHandlePostC hybHandlePreC hybResumeC initHSE injectBody
  isCompromisedBody isCompromisedE isSomeE maxNatE mkHS orE prependNewSkippedBody prgGenE
  prgRedAuthProg prgRedZeroProg recAd recCt recIdx recMatchesE recMsg receiveBody
  removeFromTransitBody removeFromTransitE revealBody senderKeyBody skippedContainsE
  skippedRemoveBody skippedRemoveE stTy transmitBody withKcE withSkippedE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (idealSamplers)
open CryptoGames.PRG.Costed (prgIface)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal)
open CryptoVerification.E2E (fsRatchetCostBudgetN idsOf ratchetCostBudgetN
  ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (instBitCodecX25519PtAbstract instInhabitedX25519PtAbstract)
open CryptoVerification.E2E.RAM (FsPubG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt evalRAMPhase
  ramRunPhase restrictAnsAt stepFuel)
open MainSecurity.RAMBound (nativeWire ramQueryIOK ramTime ramTime0 ramTimeK)
open ReductionDsl (AtomicBaseUnif AtomicSymOp B BV256 Comp Env Expr GameCodec Iface Ops PlainT PtT
  Sig TwoStageCostedReduction Ty U32 U64 UniformSamplerTag Var anyML atomicFsOps atomicSig bits
  coinOnlyBaseIface consumeFirstML fig8HdrT fig8PubAdOfV fig8PubAdT fig8PubAdV findML foldML
  fsaeadRatchetCodec get_liftRen iterM lctOfV lctT lctV liftRen lpubT mapML one_le_bits slotAdT
  unifSamplers wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp instBitCodecSessCod sessPrimSpec)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (chainGenExpr_size exprCostBoundUB
  exprWkTop1_size hybHandlePreC_cost_le hybOpCU hybOpMacro_cost_le hybOpMacro_size_le
  hybResumeC_cost_le lHeaderExpr_size prgSC prgSampMacro_cost_le saltOfSlotAdExpr_size
  signalEncodeSerOnlyExpr_size)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsPrgRedAuthAtomic
  fsPrgRedZeroAtomic hybBaseTy hybOpMacro prgZeroMacroBundle)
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
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl ptEncTbl
  symTbl)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC WireQDom compQFit_of_queriesIn
  ramPhaseCanonQueriesWhere_of_desSerOK_wireIso ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
  wireQDom_of_compQFit)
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
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr ValFitsW exprFitsW
  gsupp numRegs regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono compOps_inlR compOps_liftC
  exprOps_renameM tblPostOps_of_some)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navSteps)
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
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQBound CoinPhaseQSpec)
open Computational.Proofs.WordRAM.Link.BankedChainStages (primCallWords)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserNat nserOpt nserPrefixed
  nserProd nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_lct_layEnc sessCodIn
  sessCodLay_layEnc sessCodTy)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPtDesLen
  sLayPt_layEnc_eq_sLay sLayPt_layOK sLayPt_layW sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer prefixedFlatSer regQ_ge13
  sEnc_eq_aEnc sessDomSer sessDomTy sessDom_tyFlat sessOpFlat tyFlat tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (phaseOKG_wCost_ramRunPhase_q
  primCallWords_le_div primQWithin_restrictAnsAt_iff_wCost2 wCost_evalRAMPhase_wireIso)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessCoin2Spec pubNatFit60 pubQueryFit
  sessAllPrimCap sessAllPrimCap_ge_1024 sessPhaseTimePrg2 sessPubAnsCap sessPubAnsCap_pos
  sessPubQPred sessPubQPred_encode_le sessQueryMaxPub sessQueryMaxSlot sessSendMaxPub
  shortAnsNonemptyAt_sessPrim_of_ge_1024)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStage (s2TwoStage_CoinPhaseHyps
  s2TwoStage_bank_headroom s2TwoStage_coinQBufOK s2TwoStage_compileComp_fsEMF_canonSum
  s2TwoStage_fsCoinQC_canonOn s2TwoStage_prgRedAuth s2TwoStage_prgRedAuth_at s2TwoStage_prgRedZero
  s2TwoStage_prgRedZero_at s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey
  defaultIdOf dynExtOps dynInTy elimDynComp elimDynExpr elimDynExpr_cost_le_of_noLIds elimDynRed2
  instDynComp instDynComp_cost instDynExpr instDynExpr_cost instDynRed2 liftC_elimDynComp_queries_eq
  liftStaticC liftStaticE noLIdsC noLIdsE pureOpLiftFs qFree_elimDynExpr_eq ren2 ren3 ren4)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsPrgRedAuth dynFsPrgRedAuthExt
  dynFsPrgRedAuthExt_inst_fs dynFsPrgRedAuthR_ops dynFsPrgRedZero dynFsPrgRedZeroExt
  dynFsPrgRedZeroExt_inst_fs dynFsPrgRedZeroR_ops fsPrgRedAuthAtomicExt fsPrgRedZeroAtomicExt
  hybOpMacroExt prgZeroMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst
  dynFsCompiledReds)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftE_elimDynExpr_le exprExtra_elimDynExpr_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (bdd_fold_local
  compFitsW_inlR_iff compFitsW_renameM_iff cons_appendEnv
  cost_inlR env_get_succ env_get_zero exprExtra_renameM_eq gsupp_inlR_eq nat_sSup_le
  reSampC_elimDynComp reSampC_instDynComp reSampC_renameM reSampR2_elimDynRed2
  reSampR2_instDynRed2 unpadEC wireEval_consume_mk_append wireEval_consume_p_append
  wireEval_lift1_wk1 wireEval_lift1_wk1_append wireEval_lift2_wk2_append wireEval_renameM_eq
  wireEval_wk1)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb cost_liftC_elimDynComp_le
  emb_qFree_pure liftE_of_qFree maxLIdsC_eq_zero_of_noLIds maxLIdsE_eq_zero_of_noLIds pureOpEmbFs
  wireEval_liftC_elimDynComp_eq wireEval_liftE_elimDynExpr_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN fin2PCN fsCoinQC fsCovPrimCode fsDst
  fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsRatchetPreBitTSer
  fsRatchetPreBitTSer_bits_inl fsRatchetPreBitTSer_bits_inr nativeRC2 prePCN resPCN)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp compOps_reSampC
  fsCoinSampCode fsCoinSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR fsOpB fsPreOpB fsPreOpB0 fsPureOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum fsEMF_eq_fsEMF0 iterSum)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC liftC_compilePureComp_cost_le5
  liftC_renameM_cost liftE_renameM_cost loopFreeE ovE_le_nine_mul_size postC_fsTbl)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assoc6Val assoc6Val_fsRatchetQLOfQ
  assocSumCode_length flatNSer fsRatchetQL fsRatchetQLOfQ fsRatchetQL_adm
  fsRatchetQL_layEnc fsRatchetRTSer fsRatchetRTSer_bits_arm0 fsRatchetRTSer_bits_arm1
  fsRatchetRTSer_bits_arm2 fsRatchetRTSer_bits_arm3 fsRatchetRTSer_bits_inl_none ofNSerI
  phaseDesAssoc6Code phaseDesAssoc6Len phaseDesCode phaseDesLen singlePhaseCodecCode sumL6 sumR6
  tserPrefixed tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (coinOnlyBaseIfaceR fsCoinBijR fsCoinPadIfaceR
  fsLiftCoin2R fsSampFn liftC_reSampC_cost)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch
  cBranches cDepth cDepth_compilePureComp_le_branches cDepth_inlR cDepth_liftC_le cDepth_reSampC
  cDepth_renameM compQFit_inlR_isLeft compReq_asm_le_cDepth compXB_le_dynX_of_fsOpB eBranches
  eDepth eDepth_pos eDepth_renameM fits_hmax_fsRatchetDelta fits_of_lt_2pow64 fsQ_lt_pow31
  fsRatchetDelta fsRatchetPreBitTSer_tS_ok fsRatchetRTSer_decR_eq fsRatchetRTSer_tS_ok
  fsTbl_postE_eDepth_le inOK_fsHB_of_le mem_gsupp_query_iff pubQueryFit_encode_le)
open Computational.Proofs.WordRAM.Session.FsSim2Inst (HOps0 HSig0 HybHsOK HybPrePost HybReach1
  HybReach2 HybReachP HybSlotOK HybStT challengeBody_compXBSum coinSampleIdeal_ok
  coinSampleIdeal_sum corruptReceiverResumeBody_ok corruptSenderBody_ok deliverBody_ok hybCompOK
  hybHandlePreC_ok hyb_reachOK2QYT injectBody_ok liftC_ite_hyb_ok liftC_ret_noOpE_hyb_ok
  liftE_noOpE_hyb_ok mkHybMacroBundle prgInit_ok prgQueryM prgQueryOps prgSampL prgSampOps
  transmitBody_compXBSum valFitsW_qenc_of_pubQIn)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fs2LiftKit WireSaltCtBound coinLiftKit
  liftC_noStbl_renameM pubQIn_challenge pubQIn_deliver pubQIn_inject pubQIn_transmit valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.FsSimBase (blockAt_rc2_cd_des blockAt_rc2_cd_ser
  blockAt_rc2_fin_des blockAt_rc2_fin_ser blockAt_rc2_init_des blockAt_rc2_init_ser
  blockAt_rc2_post_des blockAt_rc2_post_ser blockAt_rc2_pre_des blockAt_rc2_pre_ser
  blockAt_rc2_res_des blockAt_rc2_res_ser coinDomCodecR coinPairCodecR desSerOKG_cdN
  desSerOKG_fin2N desSerOKG_preN desSerOKG_resN flatDesConst fsCoinPadA fsPubG_sigma_split
  redQueriesIn2_liftRestRed2_isLeft)
open Computational.Proofs.WordRAM.Session.FsSimW (ReachOK2QYT)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (nativeRC2_cd_touched_lt
  nativeRC2_fin_touched_lt nativeRC2_init_touched_lt nativeRC2_post_touched_lt
  nativeRC2_pre_touched_lt nativeRC2_res_touched_lt ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWire (dynPrgRedAuth_genHTSum
  dynPrgRedZero_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsCodecs (sLayPt_desFOKNT_flat)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsExt (keep_fp_st_ok)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFsPhase (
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
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStageCoinClose
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (comp_renameM_queries_eq
  queriesIn_true)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (add_max_right_local
  cDepth_elimDynComp_le_two_mul_inst compXBSum_exactXSum comp_queries_one_le_cost
  cost_liftC_elimDynComp_noLIds_le exactXSum exactXSum_inlR_eq exactXSum_le_of_compXBSum
  exactXSum_liftC_elimDynComp_noLIds_le exactXSum_renameM_eq gsuppFiniteAll_unpad
  hybOpMacro_eDepth_le_local hybOpMacro_lift_le_local max_add_right_local noLIdsC_compilePureComp
  noLIdsC_liftStaticC noLIdsC_reSampC noLIdsE_hybOpMacroExt wCost_of_compXBSum_div
  wCost_wireEval_queries_tag wCost_zero_of_one_zero)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage (compileRed2B_nativeRC2_eq_mk
  exprFitsW_anyUncompInTransitE exprOps_hybOpMacro_local flatDesConst_fsRatchetQL_le
  fsRatchetDelta_four_lt_bankSz fsRatchetQL_flat fsRatchetRTSer_bits_len_le_sessPubAnsCap
  fsRatchetRTSer_encode_sigma_eq ite_neg_local ite_pos_local
  mul_1024_wtExtra_le_fsCoinQC_XQ natLeavesFit_fsRatchetQLOfQ nativeRC2_compilePhase_and_fuel
  sessPubQPred_to_pubQIn ts2_phase_cd ts2_phase_fin ts2_phase_init ts2_phase_post ts2_phase_pre
  ts2_phase_res valFitsW_of_layEnc_flat wrap2_chDone wrap2_finish wrap2_handlePost wrap2_handlePre
  wrap2_init wrap2_resume)


/-! ## §1. `FsPubG` Output Sigma-Encoding & `sessPubAnsCap` Length Bounds for `fsRatchetRTSer` -/

private theorem ite_pos_c {α : Sort _} {P : Prop} [h : Decidable P] (hp : P) {a b : α} :
    (if P then a else b) = a := ite_pos_local hp a b

private theorem ite_neg_c {α : Sort _} {P : Prop} [h : Decidable P] (hnp : ¬ P) {a b : α} :
    (if P then a else b) = b := ite_neg_local hnp a b

private theorem wCost_wireEval_queries_one {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ρ : Env Γ) :
    WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval c ρ)
      (c.queries (fun _ => 1) (fun _ => 0)) :=
  wCost_wireEval_queries_tag A (fun _ => 1) c ρ

private theorem noLIdsC_prgSampMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ s, noLIdsC ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = true :=
  fun _ => noLIdsC_liftStaticC _


private theorem prgSampMacro_cDepth_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (s) :
    cDepth ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ 35 := by
  rcases s with (e | ⟨⟨⟩⟩) | (_ | _ | b)
  · exact nomatch e
  · dsimp only [prgZeroMacroBundle, sampleIdealComp, sampleU64Comp, signalEncodeSerOnlyExpr,
      exprWkTop1, Expr.renameM, lHeaderExpr, saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr,
      opPure, opPtEncPk, opSym, cDepth, eDepth]
    decide
  · dsimp only [prgZeroMacroBundle, cDepth, eDepth]; decide
  · dsimp only [prgZeroMacroBundle, cDepth, eDepth]; decide
  · cases b <;> (dsimp only [prgZeroMacroBundle, cDepth, eDepth]; decide)

private theorem static_prgRed_cDepth_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR m : ℕ) :
    let Rz := fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf qR m
    let Ra := fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR m
    cDepth Rz.init ≤ 320 ∧ cDepth Rz.handlePre ≤ 320 ∧ cDepth Rz.chDone ≤ 320 ∧
    cDepth Rz.resume ≤ 320 ∧ cDepth Rz.handlePost ≤ 320 ∧ cDepth Rz.finish ≤ 320 ∧
    cDepth Ra.finish ≤ 320 := by
  intro Rz Ra
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  have hM : ∀ {Γ t} (c : Comp _ _ Γ t),
      cDepth (compilePureComp M c) ≤ 2 * cDepth c + 35 * cBranches c :=
    cDepth_compilePureComp_le_branches M (hybOpMacro_eDepth_le_local C encT idOf)
      (prgSampMacro_cDepth_le_local C encT idOf) (fun g => nomatch g)
  let I₀' := Iface.withSamp
    (prgIface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ))
    (idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  let la := isLookaheadHop m
  let sampId : ∀ {Δ}, Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        Δ (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun ia => Comp.sample
      (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' (Pt := Pt) C ℓ encT idOf)
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' (Pt := Pt) C ℓ encT)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia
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
    have := Computational.Proofs.WordRAM.Session.FsSim2Base.eBranches_pos s
    dsimp only [genUpToC, genUpToBody, withKcE, hsNKeys, hsKeysT, callC]
    generalize hbs : genStepKcBody (I₀ := I₀') ae G 1 1 (Γ := _) = bs
    have hbs_b : cDepth bs ≤ 20 ∧ cBranches bs ≤ 1 := by rw [← hbs]; exact hGenStep
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hEncIdx : ∀ {Δ},
      cDepth (encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        ae G 1 1 0 sampId none (Γ := Δ)) ≤ 25 ∧
      cBranches (encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        ae G 1 1 0 sampId none (Γ := Δ)) ≤ 1 := by
    intro Δ
    dsimp only [encIdxBody, sampId, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt,
      aeadEncE, callE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hDecIdx : ∀ {Δ},
      cDepth (decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        ae G 1 1 0 none (Γ := Δ)) ≤ 25 ∧
      cBranches (decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        ae G 1 1 0 none (Γ := Δ)) ≤ 1 := by
    intro Δ
    dsimp only [decIdxBody, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt,
      aeadDecE, callE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hPrep : ∀ {Δ},
      cDepth (prependNewSkippedBody
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        ae G 1 1 maxForwardJumps (Γ := Δ)) ≤ 15 ∧
      cBranches (prependNewSkippedBody
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        ae G 1 1 maxForwardJumps (Γ := Δ)) ≤ 1 := by
    intro Δ
    dsimp only [prependNewSkippedBody, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  have hRecv : ∀ {Δ},
      cDepth (receiveBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 la none (Γ := Δ)) ≤ 45 ∧
      cBranches (receiveBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 la none (Γ := Δ)) ≤ 2 := by
    intro Δ
    unfold receiveBody
    dsimp only [skippedContainsE, skippedRemoveE, skippedRemoveBody, withSkippedE,
      hsSkipped, hsRecvIdx, hsLastSent, isCompromisedE, isCompromisedBody, hsCorrAt, orE, callE, callC]
    generalize hg0 : genUpToC (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2)
      (.fst (.snd (.snd (.fst .v0)))) (.snd .v0) = g0
    generalize hd0 : decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      ae G 1 1 0 none (Γ := _) = d0
    generalize hd0' : decIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      ae G 1 1 0 none (Γ := _) = d0'
    generalize hp0 : prependNewSkippedBody
      (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      ae G 1 1 maxForwardJumps (Γ := _) = p0
    have hg0_b : cDepth g0 ≤ 31 ∧ cBranches g0 ≤ 1 := by
      rw [← hg0]
      exact ⟨(hGenUp (m / 2) _ _).1.trans
          (by simp only [Expr.v0, eDepth, max_add_right_local, Nat.reduceAdd, Nat.max_le]; omega),
        (hGenUp (m / 2) _ _).2.trans
          (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
    have hd0_b : cDepth d0 ≤ 25 ∧ cBranches d0 ≤ 1 := by rw [← hd0]; exact hDecIdx
    have hd0'_b : cDepth d0' ≤ 25 ∧ cBranches d0' ≤ 1 := by rw [← hd0']; exact hDecIdx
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
      cDepth (transmitBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 sampId none (Γ := Δ)) ≤ 45 ∧
      cBranches (transmitBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 sampId none (Γ := Δ)) ≤ 2 := by
    intro Δ
    unfold transmitBody
    dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
      hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
    generalize hg0 : genUpToC (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) _ _ = g0
    generalize he0 : encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      ae G 1 1 0 sampId none (Γ := _) = e0
    have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
      rw [← hg0]
      exact ⟨(hGenUp (m / 2) _ _).1.trans
          (by simp only [Expr.v0, eDepth, max_add_right_local, Nat.reduceAdd, Nat.max_le]; omega),
        (hGenUp (m / 2) _ _).2.trans
          (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
    have he0_b : cDepth e0 ≤ 25 ∧ cBranches e0 ≤ 1 := by rw [← he0]; exact hEncIdx
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hCh : ∀ {Δ},
      cDepth (challengeBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 sampId none (Γ := Δ)) ≤ 45 ∧
      cBranches (challengeBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 sampId none (Γ := Δ)) ≤ 2 := by
    intro Δ
    unfold challengeBody
    dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
      hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, orE, isSomeE, callC]
    generalize hg0 : genUpToC (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) _ _ = g0
    generalize he0 : encIdxBody (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      ae G 1 1 0 sampId none (Γ := _) = e0
    have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
      rw [← hg0]
      exact ⟨(hGenUp (m / 2) _ _).1.trans
          (by simp only [Expr.v0, eDepth, max_add_right_local, Nat.reduceAdd, Nat.max_le]; omega),
        (hGenUp (m / 2) _ _).2.trans
          (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
    have he0_b : cDepth e0 ≤ 25 ∧ cBranches e0 ≤ 1 := by rw [← he0]; exact hEncIdx
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hDl : ∀ {Δ},
      cDepth (deliverBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR (m / 2) 0 la none (Γ := Δ)) ≤ 60 ∧
      cBranches (deliverBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR (m / 2) 0 la none (Γ := Δ)) ≤ 5 := by
    intro Δ
    unfold deliverBody
    dsimp only [findInTransitE, findInTransitBody, recMatchesE, eqAdE, eqCE, eqME,
      recIdx, recAd, recMsg, recCt, isCompromisedE, isCompromisedBody, challsContainsBody,
      removeFromTransitE, removeFromTransitBody, maxNatE, orE, mkHS, hsB, hsLastSent, hsCorrAt,
      hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey,
      hsSkipped, callE, callC]
    generalize hr0 : receiveBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 la none (Γ := _) = r0
    have hr0_b : cDepth r0 ≤ 45 ∧ cBranches r0 ≤ 2 := by rw [← hr0]; exact hRecv
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, add_max_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, add_max_right_local,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hIj : ∀ {Δ},
      cDepth (injectBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR (m / 2) 0 la none (Γ := Δ)) ≤ 60 ∧
      cBranches (injectBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR (m / 2) 0 la none (Γ := Δ)) ≤ 5 := by
    intro Δ
    unfold injectBody
    dsimp only [anyInTransitE, anyInTransitBody, recMatchesE, eqAdE, eqCE,
      recIdx, recAd, recCt, isCompromisedE, isCompromisedBody, removeFromTransitE,
      removeFromTransitBody, maxNatE, orE, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded,
      hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callE, callC]
    generalize hr0 : receiveBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 la none (Γ := _) = r0
    have hr0_b : cDepth r0 ≤ 45 ∧ cBranches r0 ≤ 2 := by rw [← hr0]; exact hRecv
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, add_max_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, add_max_right_local,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hPreDB : cDepth (hybHandlePreC (I₀ := I₀') ae G 1 1 maxForwardJumps qR (m / 2) 0 la sampId none none) ≤ 70 ∧
      cBranches (hybHandlePreC (I₀ := I₀') ae G 1 1 maxForwardJumps qR (m / 2) 0 la sampId none none) ≤ 5 := by
    unfold hybHandlePreC
    dsimp only [anyUncompInTransitE, anyUncompInTransitBody, isCompromisedE,
      isCompromisedBody, recIdx, hsEnded, hsChalls, hsInTransit, hsCorrAt, orE, callE, callC]
    generalize htr0 : transmitBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 sampId none (Γ := _) = tr0
    generalize hch0 : challengeBody (I₀ := I₀') ae G 1 1 maxForwardJumps (m / 2) 0 sampId none (Γ := _) = ch0
    generalize hcs0 : corruptSenderBody (I₀ := I₀') ae G 1 1 qR la (Γ := _) = cs0
    generalize hdl0 : deliverBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR (m / 2) 0 la none (Γ := _) = dl0
    generalize hij0 : injectBody (I₀ := I₀') ae G 1 1 maxForwardJumps qR (m / 2) 0 la none (Γ := _) = ij0
    have htr0_b : cDepth tr0 ≤ 45 ∧ cBranches tr0 ≤ 2 := by rw [← htr0]; exact hTr
    have hch0_b : cDepth ch0 ≤ 45 ∧ cBranches ch0 ≤ 2 := by rw [← hch0]; exact hCh
    have hcs0_b : cDepth cs0 ≤ 35 ∧ cBranches cs0 ≤ 2 := by rw [← hcs0]; exact hCs
    have hdl0_b : cDepth dl0 ≤ 60 ∧ cBranches dl0 ≤ 5 := by rw [← hdl0]; exact hDl
    have hij0_b : cDepth ij0 ≤ 60 ∧ cBranches ij0 ≤ 5 := by rw [← hij0]; exact hIj
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
    exact ⟨by simp only [cDepth, eDepth, max_add_right_local, add_max_right_local, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega,
      by simp only [cBranches, eBranches, add_max_right_local,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]; omega⟩
  have hResDB : cDepth (hybResumeC (I₀ := I₀') ae G 1 1 maxForwardJumps qR la) ≤ 45 ∧
      cBranches (hybResumeC (I₀ := I₀') ae G 1 1 maxForwardJumps qR la) ≤ 3 := by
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
  dsimp only [Rz, Ra, fsPrgRedZeroAtomic, fsPrgRedAuthAtomic, compilePureTwoStageRed]
  refine ⟨(hM _).trans ?_, (hM _).trans ?_, (hM _).trans ?_, (hM _).trans ?_,
    (hM _).trans ?_, (hM _).trans ?_, (hM _).trans ?_⟩
  · dsimp only [prgRedZeroProg, initHSE, mkHS, Expr.v0, Expr.v1, cDepth, eDepth, cBranches, eBranches]
    omega
  · dsimp only [prgRedZeroProg]
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 hPreDB.1) (Nat.mul_le_mul_left 35 hPreDB.2)).trans
      (by omega)
  · dsimp only [prgRedZeroProg, hybChDoneC, cDepth, eDepth, cBranches, eBranches]; omega
  · dsimp only [prgRedZeroProg]
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 hResDB.1) (Nat.mul_le_mul_left 35 hResDB.2)).trans
      (by omega)
  · dsimp only [prgRedZeroProg, hybHandlePostC, Expr.v0, cDepth, eDepth, cBranches, eBranches]; omega
  · dsimp only [prgRedZeroProg, hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE, Expr.v0, Expr.v1,
      cDepth, eDepth, cBranches, eBranches]; omega
  · dsimp only [prgRedAuthProg, hybFinishAuthC, cDepth, eDepth, cBranches, eBranches]; omega

/-- Bundle of `noLIdsC = true` and instantiated `cDepth ≤ 320` across all 6 phases of `R_ext`. -/
def ExtCoin2Structural {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool) :
    Prop :=
  let R0 := instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext
  (noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handlePre = true ∧
   noLIdsC R_ext.chDone = true ∧ noLIdsC R_ext.resume = true ∧
   noLIdsC R_ext.handlePost = true ∧ noLIdsC R_ext.finish = true) ∧
  (cDepth R0.init ≤ 320 ∧ cDepth R0.handlePre ≤ 320 ∧
   cDepth R0.chDone ≤ 320 ∧ cDepth R0.resume ≤ 320 ∧
   cDepth R0.handlePost ≤ 320 ∧ cDepth R0.finish ≤ 320)


theorem extCoin2Structural_prgRedZero {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR m : ℕ) :
    ExtCoin2Structural (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR m) := by
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    noLIdsC_compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (noLIdsC_prgSampMacroExt C encT) (fun g => nomatch g)
  have hInst := dynFsPrgRedZeroExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey qR m
  have hSt := static_prgRed_cDepth_le (Pt := Pt) (ℓ := ℓ) C encT (idsOf defaultIdKey defaultIdKey) qR m
  by_cases hG : ℓ < 10 ^ 6 ∧ m ≤ 2 * (qR + maxForwardJumps + 1)
  · have hExt : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR m =
        fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT qR m := ite_pos_c hG
    have hFs : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT
          (idsOf defaultIdKey defaultIdKey) qR).prgRedZero m =
        fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m :=
      ite_pos_c hG
    unfold ExtCoin2Structural
    rw [hInst, hExt, hFs]
    dsimp only [fsPrgRedZeroAtomicExt, compilePureTwoStageRed,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
    exact ⟨⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩,
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1⟩⟩
  · have hExt : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR m =
        dummyTwoStageRed (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) :=
      ite_neg_c hG
    have hFs : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT
          (idsOf defaultIdKey defaultIdKey) qR).prgRedZero m =
        dummyTwoStageRed (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) :=
      ite_neg_c hG
    unfold ExtCoin2Structural
    rw [hInst, hExt, hFs]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]; decide

theorem extCoin2Structural_prgRedAuth {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (qR m : ℕ) :
    ExtCoin2Structural (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR m) := by
  have hNo : ∀ {Γ t} (c : Comp _ _ Γ t),
      noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
    noLIdsC_compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (noLIdsE_hybOpMacroExt C encT) (noLIdsC_prgSampMacroExt C encT) (fun g => nomatch g)
  have hInst := dynFsPrgRedAuthExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey qR m
  have hSt := static_prgRed_cDepth_le (Pt := Pt) (ℓ := ℓ) C encT (idsOf defaultIdKey defaultIdKey) qR m
  by_cases hG : ℓ < 10 ^ 6 ∧ m ≤ 2 * (qR + maxForwardJumps + 1)
  · have hExt : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR m =
        fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT qR m := ite_pos_c hG
    have hFs : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT
          (idsOf defaultIdKey defaultIdKey) qR).prgRedAuth m =
        fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m :=
      ite_pos_c hG
    unfold ExtCoin2Structural
    rw [hInst, hExt, hFs]
    dsimp only [fsPrgRedAuthAtomicExt, compilePureTwoStageRed,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle]
    have hAuthEq :
        (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).init =
          (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).init ∧
        (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).handlePre =
          (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).handlePre ∧
        (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).chDone =
          (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).chDone ∧
        (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).resume =
          (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).resume ∧
        (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).handlePost =
          (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) qR m).handlePost :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hAuthEq.1, hAuthEq.2.1, hAuthEq.2.2.1, hAuthEq.2.2.2.1, hAuthEq.2.2.2.2]
    exact ⟨⟨hNo _, hNo _, hNo _, hNo _, hNo _, hNo _⟩,
      ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.2⟩⟩
  · have hExt : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR m =
        dummyTwoStageRed (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) :=
      ite_neg_c hG
    have hFs : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT
          (idsOf defaultIdKey defaultIdKey) qR).prgRedAuth m =
        dummyTwoStageRed (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) :=
      ite_neg_c hG
    unfold ExtCoin2Structural
    rw [hInst, hExt, hFs]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, cDepth, eDepth]; decide

/-- Unfold only the outer `elimDynRed2` `.bind`/`.ret`/`.caseSum` wrappers on an opaque `R0`
so callers never trigger `whnf` on large `R0.handlePre` / `R0.resume` bodies. -/
private theorem fsLiftCoin2R_elimDynRed2_wrappers {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (R0 : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R0))
    (RL.init.cost ≤
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.init).renameM
              (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)])))))).cost + 50 ∧
     RL.handlePre.cost ≤
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.handlePre).renameM
              (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])))))).cost + 50 ∧
     RL.chDone.cost ≤
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.chDone).renameM
              (ren3 (Γ := [RL.σ, .bool])))))).cost + 50 ∧
     RL.resume.cost ≤
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.resume).renameM
              (ren4 (Γ := [RL.σ, RL.π, .unit])))))).cost + 50 ∧
     RL.handlePost.cost ≤
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.handlePost).renameM
              (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])))))).cost + 50 ∧
     RL.finish.cost ≤
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.finish).renameM
              (ren4 (Γ := [RL.σ, .bool, .unit])))))).cost + 50) ∧
    (RL.init.queries (fun _ => 1) (fun _ => 0) =
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.init).renameM
              (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)])))))).queries
        (fun _ => 1) (fun _ => 0) ∧
     RL.chDone.queries (fun _ => 1) (fun _ => 0) =
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.chDone).renameM
              (ren3 (Γ := [RL.σ, .bool])))))).queries (fun _ => 1) (fun _ => 0) ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) =
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.handlePost).renameM
              (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])))))).queries (fun _ => 1) (fun _ => 0) ∧
     RL.finish.queries (fun _ => 1) (fun _ => 0) =
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.finish).renameM
              (ren4 (Γ := [RL.σ, .bool, .unit])))))).queries (fun _ => 1) (fun _ => 0)) := by
  intro RL
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.cost, Expr.cost,
      Expr.v0, Expr.v1, Expr.v2]; omega
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.cost, Expr.cost,
      Expr.v0, Expr.v2, Expr.v4, Nat.max_def, Nat.reduceAdd, Nat.reduceLeDiff]; omega
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, ↓reduceIte, Comp.cost, Expr.cost, Expr.v0, Expr.v2]; omega
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.cost, Expr.cost,
      Expr.v0, Expr.v3, Expr.v4]; omega
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.cost, Expr.cost,
      Expr.v0, Expr.v2, Expr.v3]; omega
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, ↓reduceIte, Comp.cost, Expr.cost, Expr.v0, Expr.v3]; omega
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.queries,
      Expr.v0, Expr.v1, Expr.v2]; omega
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, ↓reduceIte, Comp.queries, Expr.v0, Expr.v2]; omega
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, Comp.queries,
      Expr.v0, Expr.v2, Expr.v3]; omega
  · simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2, Comp.inlR, liftC,
      reSampC, liftE, guardQ, qFree, ↓reduceIte, Comp.queries, Expr.v0, Expr.v3]; omega

/-- Opaque-variable `compilePhase` & `phaseFuel` monotonicity lemmas on `nativeRC2` so callers
never unfold `phaseDesAssoc6Code` (`ccP.des`, `ccO.des`) or `RL`. -/

private theorem fsLiftCoin2R_elimDynRed2_phase_eqs {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (R0 : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R0))
    RL.init = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
        (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.init).renameM
                (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)]))))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) ∧
    RL.handlePre = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.handlePre).renameM
                (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]))))))
          (.caseSum (.var .zero)
            (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
            (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) ∧
    RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.chDone).renameM
                (ren3 (Γ := [RL.σ, .bool])))))))) ∧
    RL.resume = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.resume).renameM
                (ren4 (Γ := [RL.σ, RL.π, .unit]))))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) ∧
    RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.handlePost).renameM
                (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]))))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ∧
    RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R0.finish).renameM
                (ren4 (Γ := [RL.σ, .bool, .unit]))))))))) := by
  intro RL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RL, fsLiftCoin2R, liftRestRed2, reSampR2, elimDynRed2,
      Comp.inlR, liftC, reSampC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]


private theorem layoutOK_of_extCoin2Structural {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (hStr : ExtCoin2Structural R_ext) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw0) (fsCoinQC ℓ Pt C encT w hw0 n_red)
      concreteCompMapCfmCode
    let RL := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    (compReq E EC RL.init ≤ 25400 ∧
     compReq E EC RL.handlePre ≤ 25400 ∧
     compReq E EC RL.chDone ≤ 25400 ∧
     compReq E EC RL.resume ≤ 25400 ∧
     compReq E EC RL.handlePost ≤ 25400 ∧
     compReq E EC RL.finish ≤ 25400) ∧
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
  have hscR : ∀ s, (fsCoinSampCode ℓ Pt C encT w hw0).rS s ≤ 5 :=
    fun _ => show 1 ≤ 5 by decide
  have hqcR : ∀ g, (fsCoinQC ℓ Pt C encT w hw0 n_red).rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | g₀) | _)
    · exact show 1 ≤ 5 by decide
    · exact nomatch hs
    · exact nomatch g₀
    · exact show 1 ≤ 5 by decide
  have hReqC : ∀ {Γ t} (cm : Comp _ _ Γ t),
      compReq E EC cm ≤ 7 * cDepth cm :=
    compReq_asm_le_cDepth E hExtR (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n_red) hscR hqcR
  have hTopD : ∀ {Γ t}
      (cm : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      cDepth (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl _) (reSampC (fsSampFn ℓ Pt w hw0) cm))) ≤
        5 * cDepth cm + 10 := by
    intro Γ t cm
    rw [cDepth_inlR]
    have h1 := cDepth_liftC_le (coinOnlyBaseIfaceR ℓ Pt w hw0)
      (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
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
  have hDI : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).init ≤ 650 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.init)
      (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v1, Expr.v2]; omega
  have hDP : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePre ≤ 650 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.handlePre)
      (ren3 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v2, Expr.v4]; omega
  have hDC : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).chDone ≤ 650 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.chDone)
      (ren3 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), .bool]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v2]; omega
  have hDR : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).resume ≤ 650 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.resume)
      (ren4 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), R_ext.π, .unit]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v3, Expr.v4]; omega
  have hDO : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePost ≤ 650 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.handlePost)
      (ren3 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v2, Expr.v3]; omega
  have hDF : cDepth (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).finish ≤ 650 := by
    have := cDepth_renameM (elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.finish)
      (ren4 (Γ := [.prod R_ext.σ (IdsT ℓ Pt), .bool, .unit]))
    dsimp only [elimDynRed2, cDepth, eDepth, Expr.v0, Expr.v3]; omega
  have hLI : compReq E EC RL.init ≤ 25400 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).init)).trans (by omega))
  have hLP : compReq E EC RL.handlePre ≤ 25400 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePre)).trans (by omega))
  have hLC : compReq E EC RL.chDone ≤ 25400 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).chDone)).trans (by omega))
  have hLR : compReq E EC RL.resume ≤ 25400 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).resume)).trans (by omega))
  have hLO : compReq E EC RL.handlePost ≤ 25400 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).handlePost)).trans (by omega))
  have hLF : compReq E EC RL.finish ≤ 25400 :=
    (hReqC _).trans ((Nat.mul_le_mul_left 7
      (hTopD (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext).finish)).trans (by omega))
  have hLay : ∀ {rm : ℕ}, rm ≤ 25400 → LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst rm := by
    intro rm hrm; dsimp only [LayoutOK, fsHB, fsFB, fsDst]; omega
  exact ⟨⟨hLI, hLP, hLC, hLR, hLO, hLF⟩,
    ⟨hLay hLI, hLay hLP, hLay hLC, hLay hLR, hLay hLO, hLay hLF⟩⟩


private theorem comp_inlR_queries_one_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (Rt : RestQ S T)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    (Comp.inlR I Rt cm).queries (fun _ => 1) (fun _ => 0) =
      cm.queries (fun _ => 1) (fun _ => 0) := by
  induction cm <;> simp_all [Comp.inlR, Comp.queries]

private theorem fsCoin_lift_elimDyn_transfer {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) (hWin : RAMWordWindow w)
    (idA idB : IdentityKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t)
    (hno : noLIdsC c = true)
    (ρ_st : Env Γ) (ρ_dyn : Env Δ)
    (hren : ∀ ⦃u⦄ (v : Var (Γ ++ [IdsT ℓ Pt]) u),
      ρ_dyn.get (ren v) = (appendEnv ρ_st (.cons (idA, idB) .nil)).get v) :
    let L := pureOpLiftFs ℓ Pt C encT
    let f := fsSampFn ℓ Pt w hw0
    let I_rs := reSampI (coinOnlyBaseIface ℓ Pt) f
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw0) (fsCoinQC ℓ Pt C encT w hw0 n_red)
      concreteCompMapCfmCode
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let c_dyn := Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC I_rs (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl I_rs)
        (reSampC f ((elimDynComp L c).renameM ren)))
    let c_st := Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC I_rs (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl I_rs)
        (reSampC f (instDynComp L idA idB c)))
    (compFitsW w (aEnc ℓ Pt) A c_st ρ_st → compFitsW w (aEnc ℓ Pt) A c_dyn ρ_dyn) ∧
    gsupp _ A (wireEval c_dyn ρ_dyn) = gsupp _ A (wireEval c_st ρ_st) ∧
    exactXSum A E EC c_dyn ρ_dyn ≤ exactXSum A E EC c_st ρ_st ∧
    c_dyn.cost ≤ c_st.cost ∧
    c_dyn.queries (fun _ => 1) (fun _ => 0) = c_st.queries (fun _ => 1) (fun _ => 0) := by
  intro L f I_rs E EC A c_dyn c_st
  let emb := pureOpEmbFs ℓ Pt C encT
  let c_rs := reSampC f c
  have hno_rs : noLIdsC c_rs = true := (noLIdsC_reSampC f c).trans hno
  have hTbl : ∀ p, (fsTblCoin ℓ Pt C encT (emb.toOp p)).isSome = false := fun _ => rfl
  have hPure := emb_qFree_pure emb (fsTblCoin ℓ Pt C encT) hTbl
  let hK := coinLiftKit ℓ Pt C encT w hw0 n_red
  let I_wq := withOpQ I_rs (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl I_rs)
  let A₀ : AnsPred I_wq := fun g x y => A (.inl g) x y
  have hfin₀ : GsuppFiniteAll I_wq A₀ :=
    gsuppFiniteAll_unpad (O := atomicFsOps ℓ Pt C encT) I_wq (padRestC ℓ Pt fsCov) A hK.hfin
  have hReE : reSampC f ((elimDynComp L c).renameM ren) = (elimDynComp L c_rs).renameM ren := by
    rw [reSampC_renameM, reSampC_elimDynComp]
  have hReI : reSampC f (instDynComp L idA idB c) = instDynComp L idA idB c_rs :=
    reSampC_instDynComp L f idA idB c
  have hPostRen := (coinLiftKit ℓ Pt C encT w hw0 n_red).tbl_postE_renameM
  have hc_dyn_eq : c_dyn = Comp.inlR I_wq (padRestC ℓ Pt fsCov)
      ((liftC I_rs (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl I_rs)
        (elimDynComp L c_rs)).renameM ren) := by
    dsimp only [c_dyn]
    rw [hReE, liftC_noStbl_renameM I_rs (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
      hPostRen ren (elimDynComp L c_rs)]
  have hc_st_eq : c_st = Comp.inlR I_wq (padRestC ℓ Pt fsCov)
      (liftC I_rs (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl I_rs)
        (instDynComp L idA idB c_rs)) := by
    dsimp only [c_st]; rw [hReI]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hfit
    have hfit0 := (compFitsW_inlR_iff (I := I_wq) (Rt := padRestC ℓ Pt fsCov)
      (w := w) (enc := aEnc ℓ Pt) (A := A) _ ρ_st).mp (hc_st_eq ▸ hfit)
    rw [hc_dyn_eq]
    refine (compFitsW_inlR_iff (I := I_wq) (Rt := padRestC ℓ Pt fsCov)
      (w := w) (enc := aEnc ℓ Pt) (A := A) _ ρ_dyn).mpr ?_
    refine (compFitsW_renameM_iff (I := I_wq) w (aEnc ℓ Pt) A₀
      ren _ hren).mpr ?_
    exact compFitsW_liftC_elimDynComp emb hWin I_rs (coinEmb (sessPrimSpec ℓ Pt))
      (fsTblCoin ℓ Pt C encT) (noStbl I_rs) hTbl A₀ idA idB
      c_rs ρ_st hfit0
  · rw [hc_dyn_eq, hc_st_eq]
    refine Eq.trans (gsupp_inlR_eq I_wq (padRestC ℓ Pt fsCov) A _ ρ_dyn)
      (Eq.trans ?_ (gsupp_inlR_eq I_wq (padRestC ℓ Pt fsCov) A _ ρ_st).symm)
    rw [wireEval_renameM_eq ren _ hren,
      wireEval_liftC_elimDynComp_eq emb I_rs (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt C encT) (noStbl I_rs) hTbl idA idB c_rs ρ_st]
  · rw [hc_dyn_eq, hc_st_eq]
    refine (exactXSum_inlR_eq I_wq (padRestC ℓ Pt fsCov) A E EC _ ρ_dyn).trans_le
      (le_trans ?_ (exactXSum_inlR_eq I_wq (padRestC ℓ Pt fsCov) A E EC _ ρ_st).symm.le)
    refine (exactXSum_renameM_eq (I := I_wq) A₀ E
      (unpadEC I_wq (padRestC ℓ Pt fsCov) EC) ren _ hren).trans_le ?_
    exact exactXSum_liftC_elimDynComp_noLIds_le emb I_rs (coinEmb (sessPrimSpec ℓ Pt))
      (fsTblCoin ℓ Pt C encT) (noStbl I_rs) hTbl A₀ hfin₀ E
      (unpadEC I_wq (padRestC ℓ Pt fsCov) EC) idA idB c_rs hno_rs ρ_st
  · rw [hc_dyn_eq, hc_st_eq, cost_inlR, cost_inlR, Comp.renameM_cost]
    exact cost_liftC_elimDynComp_noLIds_le emb I_rs (coinEmb (sessPrimSpec ℓ Pt))
      (fsTblCoin ℓ Pt C encT) (noStbl I_rs) hTbl idA idB c_rs hno_rs
  · rw [hc_dyn_eq, hc_st_eq, comp_inlR_queries_one_zero, comp_inlR_queries_one_zero,
      comp_renameM_queries_eq]
    exact Computational.Proofs.WordRAM.Session.DynIdBase.liftC_elimDynComp_queries_eq
      L I_rs (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl I_rs) hPure
      idA idB (fun _ => 1) (fun _ => 0) c_rs


section CoinPhaseClose

def coinXP_tight (ℓ n_red q : ℕ) : ℕ :=
  fsQ q * 2 ^ 30 + 360 * sessQueryMaxPub ℓ n_red + 1220000 * ℓ + (2 ^ 36 + 2 ^ 35)

private theorem coinXP_tight_le_fsOtherXMax (ℓ n_red q : ℕ) :
    coinXP_tight ℓ n_red q ≤ fsOtherXMax ℓ n_red q := by
  dsimp only [coinXP_tight, fsOtherXMax, sessQueryMaxPub]
  omega

private theorem fsOtherXMax_zero_le (ℓ n_red q : ℕ) :
    fsOtherXMax ℓ 0 q ≤ fsOtherXMax ℓ n_red q := by
  dsimp only [fsOtherXMax]; omega


private theorem coinShortAns_to_fsCoinPadA {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0)
    ∀ (g : I_coin.Tag) (x : (I_coin.dom g).denote) (y : (I_coin.cod g).denote),
      g.isLeft = true →
      ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ) ⟨g, x⟩ y →
      fsCoinPadA ℓ Pt C encT w hw0 n_red g x y := by
  intro _ _ I_coin e g x y hU hS
  let B := fsCoinBijR ℓ Pt C encT w hw0
  rcases g with (⟨op, ho⟩ | ⟨_, hs⟩ | g₀) | r
  · rcases op with _ | (ptOp | symOp)
    · exact nomatch ho
    · cases ptOp
      let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
          (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
        ⟨.inr (.inl .ptEncPk), ho⟩
      let gTag : I_coin.Tag := .inl (.inl o')
      unfold ShortAnsAt at hS
      have hsp : BitCodec.encode
          (⟨⟨gTag, x⟩, y⟩ : Σ q : (Σ g : I_coin.Tag, (I_coin.dom g).denote),
            (wireSpec I_coin).Range q) =
          BitCodec.encode (B.toQ gTag x) ++
            (instBitCodecSessCod ℓ Pt .ptEnc).encode (sessCodIn ℓ Pt .ptEnc y) := rfl
      have hdom : BitCodec.encode (⟨gTag, x⟩ : (wireSpec I_coin).Domain) =
          BitCodec.encode (B.toQ gTag x) := rfl
      rw [hsp, hdom, List.length_append] at hS
      change _ ≤ (BitCodec.encode (B.toQ gTag x)).length + bPrim ⟨.ptEnc, x⟩ at hS
      have hcap := hbCap .ptEnc x rfl
      have hlen : ((instBitCodecSessCod ℓ Pt .ptEnc).encode
          (sessCodIn ℓ Pt .ptEnc y)).length ≤ fsPrimAnsCap ℓ n_red .ptEnc :=
        (show _ ≤ bPrim ⟨.ptEnc, x⟩ by omega).trans hcap
      exact hlen
    · let o' : { o : (atomicFsOps ℓ Pt C encT).Op //
          (fsTbl ℓ Pt (primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true } :=
        ⟨.inr (.inr symOp), ho⟩
      let gTag : I_coin.Tag := .inl (.inl o')
      unfold ShortAnsAt at hS
      have hsp : BitCodec.encode
          (⟨⟨gTag, x⟩, y⟩ : Σ q : (Σ g : I_coin.Tag, (I_coin.dom g).denote),
            (wireSpec I_coin).Range q) =
          BitCodec.encode (B.toQ gTag x) ++
            (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y) := by
        cases symOp <;> rfl
      have hdom : BitCodec.encode (⟨gTag, x⟩ : (wireSpec I_coin).Domain) =
          BitCodec.encode (B.toQ gTag x) := rfl
      have hBeq : e.toQ ⟨gTag, x⟩ = ⟨.sym symOp, (B.toQ gTag x).2⟩ := by
        cases symOp <;> rfl
      rw [hsp, hdom, List.length_append] at hS
      dsimp only [Function.comp_apply] at hS
      change _ ≤ (BitCodec.encode (B.toQ gTag x)).length + bPrim (e.toQ ⟨gTag, x⟩) at hS
      rw [hBeq] at hS
      have hcap := hbCap (.sym symOp) (B.toQ gTag x).2 rfl
      have hlen : ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
          (sessCodIn ℓ Pt (.sym symOp) y)).length ≤ fsPrimAnsCap ℓ n_red (.sym symOp) :=
        (show _ ≤ bPrim ⟨.sym symOp, (B.toQ gTag x).2⟩ by omega).trans hcap
      exact hlen
  · exact nomatch hs
  · exact nomatch g₀
  · exact Bool.noConfusion hU


private theorem compOps_liftC_hyb_local {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw0 : 0 < w)
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf)
      ((Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t) :
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (K.liftC (compilePureComp MB c)) := by
  intro K sampL queryM MB
  have hPost : ∀ (o : (atomicFsOps ℓ Pt C encT).Op)
      (io : Computational.Proofs.ReductionDsl.OpQuery.OpQ (atomicFsOps ℓ Pt C encT)
        (unifSpec + sessPrimSpec ℓ Pt) o),
      fsTblCoin ℓ Pt C encT o = some io →
      ExprOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) io.post := by
    intro o io h
    rcases o with _ | (⟨⟩ | symOp)
    · exact nomatch h
    · dsimp only [fsTblCoin, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, Option.map] at h
      injection h with h'; subst h'; trivial
    · cases symOp <;>
        (dsimp only [fsTblCoin, fsTbl, OpQTbl.sum, OpQTbl.none', symTbl, Option.map] at h
         injection h with h'; subst h'; trivial)
  have hPre : ∀ o : (atomicFsOps ℓ Pt C encT).Op,
      fsPreOpB C encT o →
      (fsTblCoin ℓ Pt C encT o).isSome = true ∨
        fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) o := by
    rintro (p | (⟨⟩ | symOp)) hp
    · exact Or.inr hp
    · exact Or.inl rfl
    · cases symOp <;> exact Or.inl rfl
  have hSmp0 := prgSampOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  have hQry0 := prgQueryOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  exact (compOps_inlR _ K.Rt _).2
    (compOps_liftC (I := K.I₀R) (Emb := K.Emb) (tbl := K.tbl) (stbl := noStbl K.I₀R)
      (tblPostOps_of_some hPost) _
      (CompOps.mono hPre _
        (compOps_reSampC (fsSampFn ℓ Pt w hw0) _
          (compOps_compilePureComp MB (exprOps_hybOpMacro_local C encT idOf)
            (fun s => by
              rcases s with s₀ | (_ | _ | (_ | _))
              · exact hSmp0 s₀
              all_goals trivial)
            hQry0 c))))

private theorem coin2_hOK_le {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg := (Iface.withSamp (prgIface (HSig0 Pt ℓ))
        (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    ∀ {Δ u P Q B} (c : Comp (HOps0 C ℓ encT idOf) I_prg Δ u),
      hybCompOK idOf K sampL queryM P c Q B →
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB c)) ρ ≤ B := by
  intro hw0 idOf K sampL queryM MB E I_prg Δ u P Q B c hok ρ hP hρ
  have hdyn := hok.dyn ρ hP hρ
  obtain ⟨X0, hX0, hle0⟩ := compXB_le_dynX_of_fsOpB hWin.1 K.A K.hfin K.EC
    (K.liftC (compilePureComp MB c))
    (compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 c)
  exact (exactXSum_le_of_compXBSum (CompXBSum.of_compXB hX0) ρ).trans ((hle0 ρ).trans hdyn)

private theorem coin2_callPair_exactXSum_le {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg := (Iface.withSamp (prgIface (HSig0 Pt ℓ))
        (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    ∀ {Δ u v} (arg : Expr (HOps0 C ℓ encT idOf) Δ u)
      (body : Comp (HOps0 C ℓ encT idOf) I_prg (u :: Δ) v)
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
  intro hw0 idOf K sampL queryM MB E I_prg Δ u v arg body retE hqArg hArgEx hqRet hRetEx ρ B_arm hBody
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

private theorem coin2_caseStep_exactXSum_eq {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg := (Iface.withSamp (prgIface (HSig0 Pt ℓ))
        (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    ∀ {Δ a b u} (v : Var Δ (.sum a b))
      (l : Comp (HOps0 C ℓ encT idOf) I_prg (a :: Δ) u)
      (r : Comp (HOps0 C ℓ encT idOf) I_prg (b :: Δ) u)
      (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)),
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB (.caseSum (.var v) l r))) ρ =
        Sum.elim
          (fun x => exactXSum K.A E K.EC (K.liftC (compilePureComp MB l)) (.cons x ρ))
          (fun y => exactXSum K.A E K.EC (K.liftC (compilePureComp MB r)) (.cons y ρ))
          (ρ.get (mapPureVar _ v)) := by
  intro hw0 idOf K sampL queryM MB E I_prg Δ a b u v l r ρ
  dsimp (config := { zeta := false }) only [Fs2LiftKit.liftC]
  rw [exactXSum_inlR_eq]
  simp (config := { zeta := false }) only [compilePureComp, compilePureExpr, reSampC, liftC,
    qFree, ↓reduceIte, exactXSum, exprExtra, Expr.eval, Nat.zero_add]
  rcases ρ.get (mapPureVar MB.baseTy v) with x | y <;>
    dsimp (config := { zeta := false }) only [Sum.elim] <;>
    exact (exactXSum_inlR_eq _ K.Rt K.A E K.EC _ _).symm

private theorem coin2_caseSum6_exactXSum_le {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg := (Iface.withSamp (prgIface (HSig0 Pt ℓ))
        (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let trQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.base FSort.msg)
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    let r3Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum dlQTy dlQTy)
    let r4Ty : Ty (HSig0 Pt ℓ) := .sum dlQTy dlQTy
    let outTy : Ty (HSig0 Pt ℓ) := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))
    ∀ (c0 : Comp (HOps0 C ℓ encT idOf) I_prg [trQTy, stTy, ratchetQ] outTy)
      (c1 : Comp (HOps0 C ℓ encT idOf) I_prg [chQTy, r1Ty, stTy, ratchetQ] outTy)
      (c2 : Comp (HOps0 C ℓ encT idOf) I_prg [.unit, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (c3 : Comp (HOps0 C ℓ encT idOf) I_prg [.unit, r3Ty, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (c4 : Comp (HOps0 C ℓ encT idOf) I_prg [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ] outTy)
      (c5 : Comp (HOps0 C ℓ encT idOf) I_prg [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ] outTy)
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
  intro hw0 idOf K sampL queryM MB E I_prg trQTy chQTy dlQTy r1Ty r2Ty r3Ty r4Ty outTy
    c0 c1 c2 c3 c4 c5 s t B h0 h1 h2 h3 h4 h5
  refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
    hWin C encT idA idB (.succ .zero) _ _ _).trans_le ?_
  rcases t with (((((⟨a, m_pt⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · change Sum.elim _ _ (Sum.inl (fig8PubAdV a, m_pt)) ≤ _
    exact h0 a m_pt rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inl (fig8PubAdV a, (m0, m1)))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inl (fig8PubAdV a, (m0, m1))) ≤ _
    exact h1 a m0 m1 rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inl ()))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inl ())) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inl ()) ≤ _
    exact h2 rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inl ()))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inl ())) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inl ()) ≤ _
    exact h3 rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (fig8PubAdV a, lctV c)))))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (fig8PubAdV a, lctV c))))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inl (fig8PubAdV a, lctV c)))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inl (fig8PubAdV a, lctV c))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inl (fig8PubAdV a, lctV c)) ≤ _
    exact h4 a c rfl
  · change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (fig8PubAdV a, lctV c)))))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (fig8PubAdV a, lctV c))))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (Sum.inr (fig8PubAdV a, lctV c)))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (Sum.inr (fig8PubAdV a, lctV c))) ≤ _
    dsimp only [Sum.elim]
    refine (coin2_caseStep_exactXSum_eq (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt)
      hWin C encT idA idB .zero _ _ _).trans_le ?_
    change Sum.elim _ _ (Sum.inr (fig8PubAdV a, lctV c)) ≤ _
    exact h5 a c rfl

private theorem coin2_arm_tr_exactXSum_le {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg0 := Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let I_prg := I_prg0.withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let trQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.base FSort.msg)
    ∀ k a m_pt s,
      PubQIn Pt ℓ w n_red (.inl (.inl (.inl (.inl (.inl (a, m_pt)))))) → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let vTr : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) trQTy).denote := (fig8PubAdV a, m_pt)
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inl vTr
      exactXSum K.A E K.EC (K.liftC (compilePureComp (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) MB
        (.bind (callC (.pair .v0 .v1)
          (transmitBody (I₀ := I_prg0) (Γ := [trQTy, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            maxForwardJumps (m / 2) 0
            (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg)
              (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
            none))
          (.ret (.inl (.pair (.inl (.fst .v0)) (.snd .v0)))))))
        (.cons vTr (.cons s (.cons q0 .nil))) ≤ coinXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB E I_prg0 I_prg trQTy k a m_pt s ht hk hs vTr q0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hSkip : maxForwardJumps ≤ 25000 := le_rfl
  have hm60 : m / 2 < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl; omega
  have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ q0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hv_fit : ValFitsW w (aEnc ℓ Pt) _ vTr := hq0_fit
  obtain ⟨Xtr, hTrSum, hTrLe⟩ := transmitBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
    (prgSampOps hw0) (prgQueryOps hw0) maxForwardJumps (fsQ q) (m / 2) 0 hSkip hqR32 hm60
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none
    (fun ia hno P hia => coinSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia)
    (fun _ h => by cases h)
    (Γ := [trQTy, stTy, ratchetQ])
  let ρ_tr : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [trQTy, stTy, ratchetQ]) :=
    .cons vTr (.cons s (.cons q0 .nil))
  let ρ_tr1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.prod trQTy stTy, trQTy, stTy, ratchetQ]) :=
    .cons (vTr, s) ρ_tr
  have h1 := (exactXSum_le_of_compXBSum hTrSum ρ_tr1).trans
    (hTrLe _ ⟨(pubQIn_transmit ht).1, hHs1, hs.2.2⟩
      ⟨⟨hv_fit, hs.1⟩, hv_fit, hs.1, hq0_fit, trivial⟩)
  have h2 := coin2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    (.pair .v0 .v1) _ (.inl (.pair (.inl (.fst .v0)) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl) ρ_tr h1
  refine h2.trans ?_; clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub]; omega

private theorem coin2_arm_ch_exactXSum_le {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg0 := Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let I_prg := I_prg0.withSamp
      (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    ∀ k a m0 m1 s,
      PubQIn Pt ℓ w n_red (.inl (.inl (.inl (.inl (.inr (a, m0, m1)))))) → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let vCh : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) chQTy).denote := (fig8PubAdV a, (m0, m1))
      let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inl vCh
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
      exactXSum K.A E K.EC (K.liftC (compilePureComp (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) MB
        (.bind (callC (.pair .v0 .v2)
          (challengeBody (I₀ := I_prg0) (Γ := [chQTy, r1Ty, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            maxForwardJumps (m / 2) 0
            (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg)
              (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
            none))
          (.ret (.inl (.pair (.inl (.fst .v0)) (.snd .v0)))))))
        (.cons vCh (.cons r1 (.cons s (.cons q0 .nil)))) ≤ coinXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB E I_prg0 I_prg chQTy dlQTy r1Ty k a m0 m1 s ht hk hs vCh r1 q0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hSkip : maxForwardJumps ≤ 25000 := le_rfl
  have hm60 : m / 2 < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl; omega
  have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ q0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hr1_fit : ValFitsW w (aEnc ℓ Pt) _ r1 := hq0_fit
  have hv_fit : ValFitsW w (aEnc ℓ Pt) _ vCh := hr1_fit
  obtain ⟨Xch, hChSum, hChLe⟩ := challengeBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW
    (prgSampOps hw0) (prgQueryOps hw0) maxForwardJumps (fsQ q) (m / 2) 0 hSkip hqR32 hm60
    (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg)
      (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none
    (fun ia hno P hia => coinSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia)
    (fun _ h => by cases h)
    (Γ := [chQTy, r1Ty, stTy, ratchetQ])
  let ρ_ch : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [chQTy, r1Ty, stTy, ratchetQ]) :=
    .cons vCh (.cons r1 (.cons s (.cons q0 .nil)))
  let ρ_ch1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.prod chQTy stTy, chQTy, r1Ty, stTy, ratchetQ]) :=
    .cons (vCh, s) ρ_ch
  have h1 := (exactXSum_le_of_compXBSum hChSum ρ_ch1).trans
    (hChLe _ ⟨(pubQIn_challenge ht).1, hHs1, hs.2.2⟩
      ⟨⟨hv_fit, hs.1⟩, hv_fit, hr1_fit, hs.1, hq0_fit, trivial⟩)
  have h2 := coin2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    (.pair .v0 .v2) _ (.inl (.pair (.inl (.fst .v0)) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl) ρ_ch h1
  refine h2.trans ?_; clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub]; omega

private theorem coin2_arm_cs_exactXSum_le {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg0 := Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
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
          (corruptSenderBody (I₀ := I_prg0) (Γ := [.unit, r2Ty, r1Ty, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
            (lChainPRG C.F) 1 1 (fsQ q) (isLookaheadHop m)))
          (.ret (.inl (.pair (.inr (.inl (.fst .v0))) (.snd .v0)))))))
        (.cons () (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))) ≤ coinXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB E I_prg0 chQTy dlQTy r1Ty r2Ty k s hk hs r2 r1 q0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  have hCsOK := corruptSenderBody_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM
    hWin hℓ hW maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (isLookaheadHop m) hu hqR32
    (Γ := [.unit, r2Ty, r1Ty, stTy, ratchetQ])
  let ρ_cs : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.unit, r2Ty, r1Ty, stTy, ratchetQ]) :=
    .cons () (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))
  let ρ_cs1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [stTy, .unit, r2Ty, r1Ty, stTy, ratchetQ]) :=
    .cons s ρ_cs
  have h1 := coin2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    _ hCsOK ρ_cs1
    ⟨hs.2.1, hs.2.2⟩ ⟨hs.1, trivial, trivial, trivial, hs.1, trivial, trivial⟩
  have h2 := coin2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    .v3 _ (.inl (.pair (.inr (.inl (.fst .v0))) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl) ρ_cs h1
  refine h2.trans ?_; clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub]; omega

private theorem coin2_arm_cr_exactXSum_le {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg := (Iface.withSamp (prgIface (HSig0 Pt ℓ))
        (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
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
            Comp (HOps0 C ℓ encT idOf) I_prg [.unit, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]
              (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))))
        (.cons () (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil)))))) ≤ coinXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB E I_prg chQTy dlQTy r1Ty r2Ty r3Ty k s hs r3 r2 r1 q0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hqR64 : fsQ q < 2 ^ 64 := by omega
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hCrOK : hybCompOK (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy)))
      idOf K sampL queryM
      (fun _ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          [.unit, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]) =>
        True)
      (.ite
        (orE (hsEnded (.fst .v4))
          (orE (.lt (.nat 0) (.len (hsChalls (.fst .v4)))) (anyUncompInTransitE (fsQ q) (.fst .v4))))
        (.ret (.inl (.pair (.inl .none) .v4)))
        (.ret (.inr (.pair .unit (.pair .unit .v4)))))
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
  let ρ_cr : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.unit, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]) :=
    .cons () (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil)))))
  have h1 := coin2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    _ hCrOK ρ_cr
    trivial ⟨trivial, trivial, trivial, trivial, hs.1, trivial, trivial⟩
  refine h1.trans ?_; clear * - hℓ; dsimp only [coinXP_tight, sessQueryMaxPub]; omega

private theorem coin2_arm_dl_exactXSum_le {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg0 := Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    let r3Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum dlQTy dlQTy)
    let r4Ty : Ty (HSig0 Pt ℓ) := .sum dlQTy dlQTy
    ∀ k a c s, PubQIn Pt ℓ w n_red (.inl (.inr (a, c))) → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let vDl : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) dlQTy).denote := (fig8PubAdV a, lctV c)
      let r4 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r4Ty).denote := Sum.inl vDl
      let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inr r4
      let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
      let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
      exactXSum K.A E K.EC (K.liftC (compilePureComp (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) MB
        (.bind (callC (.pair .v0 .v5)
          (deliverBody (I₀ := I_prg0) (Γ := [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            maxForwardJumps (fsQ q) (m / 2) 0 (isLookaheadHop m) none))
          (.ret (.inl (.pair (.inr (.inr (.inr (.fst .v0)))) (.snd .v0)))))))
        (.cons vDl (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))) ≤
        coinXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB E I_prg0 chQTy dlQTy r1Ty r2Ty r3Ty r4Ty k a c s ht hk hs
    vDl r4 r3 r2 r1 q0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hSkip : maxForwardJumps ≤ 25000 := le_rfl
  have hm60 : m / 2 < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl; omega
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  have hDlOK := deliverBody_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM
    hWin hPtF hℓ hW maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (m / 2) 0 (isLookaheadHop m)
    hSkip hu hqR32 hm60 (by decide) none (fun _ h => by cases h)
    (Γ := [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ])
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ q0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hv_fit : ValFitsW w (aEnc ℓ Pt) _ vDl := hq0_fit
  have hq := pubQIn_deliver ht
  have h1_idx := hq.1
  have h23 := hq.2.2.1
  let ρ_dl : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]) :=
    .cons vDl (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))
  let ρ_dl1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      [.prod dlQTy stTy, dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]) :=
    .cons (vDl, s) ρ_dl
  have h1 := coin2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    _ hDlOK ρ_dl1
    ⟨h1_idx,
     by change (BitCodec.encode (fig8PubAdOfV (fig8PubAdV a))).length ≤ _; omega,
     by change 9 * (lctV c).2.1.1.length + 1 ≤ _; omega,
     hs.2.1, hs.2.2⟩
    ⟨⟨hv_fit, hs.1⟩, hv_fit, hv_fit, hv_fit, hv_fit, hv_fit, hs.1, hq0_fit, trivial⟩
  have h2 := coin2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    (.pair .v0 .v5) _ (.inl (.pair (.inr (.inr (.inr (.fst .v0)))) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl) ρ_dl h1
  refine h2.trans ?_; clear * - hℓ
  dsimp only [coinXP_tight, sessQueryMaxPub,
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]
  omega

private theorem coin2_arm_ij_exactXSum_le {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let I_prg0 := Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    let r3Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum dlQTy dlQTy)
    let r4Ty : Ty (HSig0 Pt ℓ) := .sum dlQTy dlQTy
    ∀ k a c s, PubQIn Pt ℓ w n_red (.inr (a, c)) → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      let vIj : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) dlQTy).denote := (fig8PubAdV a, lctV c)
      let r4 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r4Ty).denote := Sum.inr vIj
      let r3 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r3Ty).denote := Sum.inr r4
      let r2 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r2Ty).denote := Sum.inr r3
      let r1 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) r1Ty).denote := Sum.inr r2
      let q0 : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ratchetQ).denote := Sum.inr r1
      exactXSum K.A E K.EC (K.liftC (compilePureComp (t := .sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))) MB
        (.bind (callC (.pair .v0 .v5)
          (injectBody (I₀ := I_prg0) (Γ := [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
            maxForwardJumps (fsQ q) (m / 2) 0 (isLookaheadHop m) none))
          (.ret (.inl (.pair (.inr (.inr (.inr (.fst .v0)))) (.snd .v0)))))))
        (.cons vIj (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))) ≤
        coinXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB E I_prg0 chQTy dlQTy r1Ty r2Ty r3Ty r4Ty k a c s ht hk hs
    vIj r4 r3 r2 r1 q0
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hSkip : maxForwardJumps ≤ 25000 := le_rfl
  have hm60 : m / 2 < 2 ^ 60 := by
    have : maxForwardJumps = 25000 := rfl; omega
  have hu : fsQ q - (k + 1) < fsQ q := by omega
  have hIjOK := injectBody_ok (qep := qep) (q := q) (n := n_red) idOf K sampL queryM
    hWin hPtF hℓ hW maxForwardJumps (fsQ q) (fsQ q - (k + 1)) (m / 2) 0 (isLookaheadHop m)
    hSkip hu hqR32 hm60 (by decide) none (fun _ h => by cases h)
    (Γ := [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ])
  have hq0_fit : ValFitsW w (aEnc ℓ Pt) _ q0 := valFitsW_qenc_of_pubQIn hWin hℓ hW ht
  have hv_fit : ValFitsW w (aEnc ℓ Pt) _ vIj := hq0_fit
  have hq := pubQIn_inject ht
  have h1_idx := hq.1
  have h23 := hq.2.2.1
  let ρ_ij : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      [dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]) :=
    .cons vIj (.cons r4 (.cons r3 (.cons r2 (.cons r1 (.cons s (.cons q0 .nil))))))
  let ρ_ij1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      [.prod dlQTy stTy, dlQTy, r4Ty, r3Ty, r2Ty, r1Ty, stTy, ratchetQ]) :=
    .cons (vIj, s) ρ_ij
  have h1 := coin2_hOK_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    _ hIjOK ρ_ij1
    ⟨h1_idx,
     by change (BitCodec.encode (fig8PubAdOfV (fig8PubAdV a))).length ≤ _; omega,
     by change 9 * (lctV c).2.1.1.length + 1 ≤ _; omega,
     hs.2.1, hs.2.2⟩
    ⟨⟨hv_fit, hs.1⟩, hv_fit, hv_fit, hv_fit, hv_fit, hv_fit, hs.1, hq0_fit, trivial⟩
  have h2 := coin2_callPair_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    (.pair .v0 .v5) _ (.inl (.pair (.inr (.inr (.inr (.fst .v0)))) (.snd .v0)))
    rfl (fun _ => rfl) rfl (fun _ => rfl) ρ_ij h1
  refine h2.trans ?_; clear * - hℓ
  dsimp only [coinXP_tight, sessQueryMaxPub,
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]
  omega

/-- Static `exactXSum ≤ coinXP_tight ℓ n_red q` on `RL_st.handlePre` across all 6 `FsPubG` arms. -/
private theorem coin2_static_handlePre_exactXSum_le {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
    let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
    let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    ∀ k t s, PubQIn Pt ℓ w n_red t → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      exactXSum K.A E K.EC (K.liftC (compilePureComp MB P0.handlePre))
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤
        coinXP_tight ℓ n_red q := by
  intro hw0 idOf K sampL queryM MB P0 E k t s ht hk hs
  dsimp only [P0, prgRedZeroProg, hybHandlePreC]
  exact coin2_caseSum6_exactXSum_le (ℓ := ℓ) (w := w) (n_red := n_red) (Pt := Pt) hWin C encT idA idB
    _ _ _ _ _ _ s t (coinXP_tight ℓ n_red q)
    (fun a m_pt hteq => coin2_arm_tr_exactXSum_le (qep := qep) (q := q) (m := m)
      hWin hPtF hℓ hq32 hW hm C encT idA idB k a m_pt s (hteq ▸ ht) hk hs)
    (fun a m0 m1 hteq => coin2_arm_ch_exactXSum_le (qep := qep) (q := q) (m := m)
      hWin hPtF hℓ hq32 hW hm C encT idA idB k a m0 m1 s (hteq ▸ ht) hk hs)
    (fun _ => coin2_arm_cs_exactXSum_le (qep := qep) (q := q) (m := m)
      hWin hℓ hq32 hW C encT idA idB k s hk hs)
    (fun _ => coin2_arm_cr_exactXSum_le (n_red := n_red) (q := q)
      hWin hℓ hq32 C encT idA idB k s hs)
    (fun a c hteq => coin2_arm_dl_exactXSum_le (qep := qep) (q := q) (m := m)
      hWin hPtF hℓ hq32 hW hm C encT idA idB k a c s (hteq ▸ ht) hk hs)
    (fun a c hteq => coin2_arm_ij_exactXSum_le (qep := qep) (q := q) (m := m)
      hWin hPtF hℓ hq32 hW hm C encT idA idB k a c s (hteq ▸ ht) hk hs)


private theorem prgSampMacro_lift_le_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
      (noStbl (coinOnlyBaseIface ℓ Pt))
      ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * prgSC s := by
  have hc := prgSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := coinOnlyBaseIface ℓ Pt) (E := coinEmb (sessPrimSpec ℓ Pt))
    (tbl := fsTblCoin ℓ Pt C encT) (stbl := noStbl (coinOnlyBaseIface ℓ Pt))
    ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with (e | u) | (_ | N | (_ | _))
  · exact nomatch e
  · cases u
    let pe := primEmbR (sessPrimSpec ℓ Pt)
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
    have hov : ovC (fsTblCoin ℓ Pt C encT)
        ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (.inl (.inr ()))) ≤ 2500 := by
      dsimp only [prgZeroMacroBundle, fsTblCoin, sampleIdealComp, sampleU64Comp]
      simp only [ovC, ovG, qFree, opPure, fsTbl, OpQTbl.sum, OpQTbl.none', ↓reduceIte, Nat.zero_add]
      exact hret
    have hl' := hl.trans (Nat.add_le_add_left hov _)
    dsimp only [prgSC] at hc ⊢; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega

/-- SampleableType-free static phase step-cost bounds (`prgRedZero` & `prgRedAuth`). -/
private theorem coin2_static_phase_costs {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let RLz := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) m))
    let RLa := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT idOf (fsQ q) m))
    (RLz.init.cost ≤ 5 * (500 + fsQ q) ∧
     RLz.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
     RLz.chDone.cost ≤ 50 ∧
     RLz.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
     RLz.handlePost.cost ≤ 100 ∧
     RLz.finish.cost ≤ 500) ∧
    (RLa.init.cost ≤ 5 * (500 + fsQ q) ∧
     RLa.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
     RLa.chDone.cost ≤ 50 ∧
     RLa.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
     RLa.handlePost.cost ≤ 100 ∧
     RLa.finish.cost ≤ 500) := by
  intro RLz RLa
  have hmfj : maxForwardJumps = 25000 := rfl
  have hm2 : m / 2 ≤ fsQ q + 25002 := by omega
  have hpowJ : ∀ k : ℕ, k + 25002 < 2 ^ (k + 15) := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
        rw [show k + 1 + 15 = (k + 15) + 1 by omega, Nat.pow_succ]
        omega
  have hbJ : bits (m / 2) ≤ fsQ q + 15 := by
    rcases Nat.eq_zero_or_pos (m / 2) with h0 | hpos
    · rw [h0]; change 1 ≤ _; omega
    · have hlt : m / 2 < 2 ^ (fsQ q + 15) := lt_of_le_of_lt hm2 (hpowJ (fsQ q))
      have hlog : Nat.log 2 (m / 2) < fsQ q + 15 := Nat.log_lt_of_lt_pow (by omega) hlt
      change Nat.log 2 (m / 2) + 1 ≤ _; omega
  have hb0 : bits 0 = 1 := rfl
  let I₀' := Iface.withSamp
    (prgIface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ))
    (idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀') (sC := prgSC) (qC := Empty.elim)
    (by dsimp [prgSC]; omega) (by dsimp [prgSC]; omega) (mSlot := 0) hm2 (Nat.zero_le _)
    (isLookaheadHop m)
    (fun {Δ} ia =>
      Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none none
    (fun {Δ} ia => by
      change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000
      omega)
    trivial trivial
  have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀') (sC := prgSC) (qC := Empty.elim)
    (by dsimp [prgSC]; omega) (fsQ q) (isLookaheadHop m)
  have h5 : ∀ {Γ t} (c : Comp _ _ Γ t) (hc : cleanC c = true),
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
        (noStbl (coinOnlyBaseIface ℓ Pt))
        (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤
      5 * compCostBound hybOpCU prgSC Empty.elim c := fun c hc =>
    liftC_compilePureComp_cost_le5 _ _ _ _ _ _
      (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le_local C encT idOf _ (primEmbR (sessPrimSpec ℓ Pt)) hℓ)
      (prgSampMacro_lift_le_local C encT idOf hℓ)
      (fun e => nomatch e) hc
  have hRsEq : ∀ {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t),
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) c))).cost =
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
        (noStbl (coinOnlyBaseIface ℓ Pt)) c).cost := by
    intro Γ t c
    rw [cost_inlR]
    exact liftC_reSampC_cost (fsSampFn ℓ Pt w hw0)
      (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) c
  have hcI : RLz.init.cost ≤ 5 * (500 + fsQ q) := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic,
      compilePureTwoStageRed]
    rw [hRsEq]
    refine (h5 _ rfl).trans (Nat.mul_le_mul_left 5 ?_)
    dsimp only [prgRedZeroProg, initHSE, mkHS, Expr.v0, Expr.v1, compCostBound, exprCostBound, prgSC]
    simp only [hb0]; omega
  have hcP : RLz.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic,
      compilePureTwoStageRed]
    rw [hRsEq]
    exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5 hh)
  have hcC : RLz.chDone.cost ≤ 50 := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic,
      compilePureTwoStageRed]
    rw [hRsEq]
    refine (h5 _ rfl).trans ?_
    have : compCostBound hybOpCU prgSC Empty.elim
        (prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m).chDone ≤ 10 := by
      dsimp only [prgRedZeroProg, hybChDoneC, compCostBound, exprCostBound]; omega
    omega
  have hcR : RLz.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic,
      compilePureTwoStageRed]
    rw [hRsEq]
    exact (h5 _ rfl).trans (Nat.mul_le_mul_left 5 hr)
  have hcO : RLz.handlePost.cost ≤ 100 := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic,
      compilePureTwoStageRed]
    rw [hRsEq]
    refine (h5 _ rfl).trans ?_
    have : compCostBound hybOpCU prgSC Empty.elim
        (prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m).handlePost ≤ 20 := by
      dsimp only [prgRedZeroProg, hybHandlePostC, Expr.v0, compCostBound, exprCostBound]; omega
    omega
  have hcFz : RLz.finish.cost ≤ 500 := by
    dsimp only [RLz, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedZeroAtomic,
      compilePureTwoStageRed]
    rw [hRsEq]
    refine (h5 _ rfl).trans ?_
    have : compCostBound hybOpCU prgSC Empty.elim
        (prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m).finish ≤ 100 := by
      dsimp only [prgRedZeroProg, hybFinishC, hsLf, hsB, hsWin, orE, beqBoolE, Expr.v0, Expr.v1,
        compCostBound, exprCostBound]; omega
    omega
  have hcFa : RLa.finish.cost ≤ 500 := by
    dsimp only [RLa, fsLiftCoin2R, liftRestRed2, reSampR2, fsPrgRedAuthAtomic,
      compilePureTwoStageRed]
    rw [hRsEq]
    refine (h5 _ rfl).trans ?_
    have : compCostBound hybOpCU prgSC Empty.elim
        (prgRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m).finish ≤ 100 := by
      dsimp only [prgRedAuthProg, hybFinishAuthC, compCostBound, exprCostBound]; omega
    omega
  exact ⟨⟨hcI, hcP, hcC, hcR, hcO, hcFz⟩, ⟨hcI, hcP, hcC, hcR, hcO, hcFa⟩⟩

private theorem coin2_lift_phases {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w)
    (pInit : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [.prod (.base FSort.ss) (.base FSort.rs)] (.prod .unit stTy))
    (pPre : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, ratchetQ] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
    (pCD : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool] .unit)
    (pRes : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .unit, .unit] (.prod ratchetR stTy))
    (pPost : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, ratchetQ] (.prod ratchetR stTy))
    (pFin : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp
        (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool, .unit] .bool) :
    let K := coinLiftKit ℓ Pt C encT w hw n
    let MB := mkHybMacroBundle C encT idOf K _
      (prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
      (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (C₁ := ratchetCodec)
          (rIn₁ := .prod (.base FSort.ss) (.base FSort.rs))
          (fsaeadRatchetCodec ℓ Pt)
          (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          { σ := stTy, π := .unit, init := pInit, handlePre := pPre,
            chDone := pCD, resume := pRes, handlePost := pPost, finish := pFin }))
    RL.init = K.liftC (compilePureComp MB pInit) ∧
    RL.handlePre = K.liftC (compilePureComp MB pPre) ∧
    RL.chDone = K.liftC (compilePureComp MB pCD) ∧
    RL.resume = K.liftC (compilePureComp MB pRes) ∧
    RL.handlePost = K.liftC (compilePureComp MB pPost) ∧
    RL.finish = K.liftC (compilePureComp MB pFin) := by
  dsimp only [reSampR2, compilePureTwoStageRed]
  have hMB : prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf =
      mkHybMacroBundle C encT idOf
        (coinLiftKit ℓ Pt C encT w hw n)
        (Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (w := w) (n := n) hw)
        (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (w := w) (n := n) hw) := by
    dsimp only [prgZeroMacroBundle, mkHybMacroBundle, prgSampL, prgQueryM]
    congr 1
    · funext s
      rcases s with (e | ⟨⟩) | (_ | _ | ⟨_ | _⟩)
      · exact nomatch e
      all_goals rfl
    · funext g; exact nomatch g
  have hCg : ∀ {Γ t} (p : Comp (HOps0 C ℓ encT idOf)
        ((Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
          (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t)
      (M₁ M₂ : PureMacroBundle (HOps0 C ℓ encT idOf) (atomicFsOps ℓ Pt C encT)
        ((Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
          (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (coinOnlyBaseIface ℓ Pt))
      (hM : M₁ = M₂),
      HEq ((coinLiftKit ℓ Pt C encT w hw n).liftC (compilePureComp M₁ p))
          ((coinLiftKit ℓ Pt C encT w hw n).liftC (compilePureComp M₂ p)) := by
    intro _ _ _ _ _ hM; subst hM; rfl
  exact ⟨eq_of_heq (hCg pInit _ _ hMB), eq_of_heq (hCg pPre _ _ hMB),
    eq_of_heq (hCg pCD _ _ hMB), eq_of_heq (hCg pRes _ _ hMB),
    eq_of_heq (hCg pPost _ _ hMB), eq_of_heq (hCg pFin _ _ hMB)⟩


private def coinCompiledAt (ℓ w n_red q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool) :
    MainSecurity.TwoStageRAMTransducer :=
  let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
    (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
  let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
  let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
  let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
    fsLiftCoin2R ℓ Pt C encT w hw0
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

private theorem dynFsCompiledReds_prgRedZero_eq_at {ℓ w n_red q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (hR : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext) :
    (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).prgRedZero m =
      coinCompiledAt ℓ w n_red q Pt C encT hw0 R_ext := by
  cases hR
  rfl

private theorem dynFsCompiledReds_prgRedAuth_eq_at {ℓ w n_red q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (hR : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext) :
    (dynFsCompiledReds ℓ Pt C encT w hw0 n_red q).prgRedAuth m =
      coinCompiledAt ℓ w n_red q Pt C encT hw0 R_ext := by
  cases hR
  rfl

private theorem s2TwoStage_CoinPhaseHyps_of_eq {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt]
    {R₁ R₂ : MainSecurity.TwoStageRAMTransducer}
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hEq : R₁ = R₂)
    (h₂ : s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q R₂ bPrim) :
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q R₁ bPrim :=
  hEq ▸ h₂

private theorem fuel_bound_subst {t tD c cMax x tS : ℕ}
    (ht : t ≤ tD + 35 * c + x + tS + 64) (hc : c ≤ cMax) :
    t ≤ tD + 35 * cMax + x + tS + 64 :=
  ht.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 35 hc) tD) x) tS) 64)

/-- Edge-index `dummyTwoStageRed` discharge of `s2TwoStage_CoinPhaseHyps` when
`¬ (m ≤ 2 * (fsQ q + maxForwardJumps + 1))` (e.g. `m = 2 * (fsQ q + maxForwardJumps + 1) + 1`). -/
private theorem coinCompiledAt_eq_of_RL_eq {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (RL₁ RL₂ : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt)
      (dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)) .unit .bool .unit .unit .bool)
    (h : RL₁ = RL₂) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let xM := fsOtherXMax ℓ n_red q
    compileRed2B 35 w E EC RL₁
      (nativeRC2 E EC RL₁ (fsRatchetCCI ℓ Pt rIn hrIn w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
        (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q)
        (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
        (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM) =
    compileRed2B 35 w E EC RL₂
      (nativeRC2 E EC RL₂ (fsRatchetCCI ℓ Pt rIn hrIn w hw0) (fsRatchetCCP ℓ Pt w hw0 n_red q)
        (fsRatchetCCC ℓ Pt w hw0) (fsRatchetCCR ℓ Pt w hw0 q)
        (fsRatchetCCO ℓ Pt w hw0 n_red q) (fsRatchetCCF ℓ Pt w hw0)
        (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM) := by
  subst h; rfl


private theorem dummy_RL_phase_eqs {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
    let R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
      dummyTwoStageRed .unit (.inl .none) .unit (.bool false)
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      fsLiftCoin2R ℓ Pt C encT w hw0
        (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    RL.init = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
      (.bind (.ret (.pair .unit .unit)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) ∧
    RL.handlePre = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (.ret (.inl (.pair (.inl .none) .unit)))
        (.caseSum (.var .zero)
          (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
          (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) ∧
    RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (.ret .unit))) ∧
    RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (.ret (.pair (.inl .none) .unit)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ∧
    RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (.ret (.bool false))))) := by
  intro I_coin rIn R_ext RL
  have h := fsLiftCoin2R_elimDynRed2_phase_eqs C encT hw0 R_ext
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine h.1.trans (congrArg (Comp.bind _) (congrArg (Comp.bind _)
      (congrArg (fun c => Comp.bind c _) ?_)))
    dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM,
      elimDynComp, elimDynExpr, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ rfl]; rfl
  · refine h.2.1.trans (congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg (Comp.bind _)
      (congrArg (fun c => Comp.bind c _) ?_))))
    dsimp only [R_ext, dummyTwoStageRed, reSampR2, elimDynRed2, Expr.wkClosed, Expr.renameM, Comp.renameM,
      elimDynComp, elimDynExpr, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ rfl]; rfl
  · refine h.2.2.1.trans (congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg (Comp.bind _) ?_)))
    dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM,
      elimDynComp, elimDynExpr, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ rfl]; rfl
  · refine h.2.2.2.2.1.trans (congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg (Comp.bind _)
      (congrArg (fun c => Comp.bind c _) ?_))))
    dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM,
      elimDynComp, elimDynExpr, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ rfl]; rfl
  · refine h.2.2.2.2.2.trans (congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg (Comp.bind _)
      (congrArg (Comp.bind _) ?_))))
    dsimp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM,
      elimDynComp, elimDynExpr, reSampC, liftC]
    rw [liftE_of_qFree _ _ _ _ _ rfl]; rfl


private theorem coin2_hQok {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    ∀ t : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red t →
      InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
      ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) ∧
      66 * (BitCodec.encode t).length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16 ≤
        fsOtherTD ℓ n_red - 108 := by
  intro t htQ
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

private theorem coin2_val_rIn {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256)
    (hx_len : (BitCodec.encode ((idA, idB), rc)).length ≤ 4096) :
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) ∧
    ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc ∧
    ValFitsW w (aEnc ℓ Pt) rIn ((idA, idB), rc) ∧
    BitCodec.encode ((idA, idB), rc) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn rfl)) ((idA, idB), rc) ∧
    66 * (BitCodec.encode ((idA, idB), rc)).length + flatDesConst rIn + w + 16 ≤ 2 ^ 20 - 4 ∧
    InOK w (fsHB ℓ n_red) (BitCodec.encode ((idA, idB), rc)) := by
  intro rIn
  have hw192 : w ≤ 192 := hWin.2
  have hrc_fit : ValFitsW w (aEnc ℓ Pt) (.prod BV256 BV256) rc :=
    ⟨valFitsW_bv256 hWin rc.1, valFitsW_bv256 hWin rc.2⟩
  have hlay_x : layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn rfl)) ((idA, idB), rc) =
      BitCodec.encode ((idA, idB), rc) :=
    (sLayPt_layEnc_eq_sLay rIn (adm_noTbl rIn rfl) ((idA, idB), rc)).trans
      (sLay_layEnc rIn (adm_noTbl rIn rfl) ((idA, idB), rc))
  have hin_x : InOK w (fsHB ℓ n_red) (BitCodec.encode ((idA, idB), rc)) :=
    inOK_fsHB_of_le hWin hℓ hW (hx_len.trans (by
      dsimp only [sessQueryMaxPub, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]; omega))
  have hlen_split : (BitCodec.encode idA).length + (BitCodec.encode idB).length ≤ 4096 := by
    change ((BitCodec.encode idA ++ BitCodec.encode idB) ++
      (BitCodec.encode rc.1 ++ BitCodec.encode rc.2)).length ≤ 4096 at hx_len
    rw [List.length_append, List.length_append] at hx_len; omega
  have hfitA : Fits w ((aEnc ℓ Pt) .idKey idA).length :=
    fits_of_lt_2pow64 hWin (by change (BitCodec.encode idA).length < 2 ^ 64; omega)
  have hfitB : Fits w ((aEnc ℓ Pt) .idKey idB).length :=
    fits_of_lt_2pow64 hWin (by change (BitCodec.encode idB).length < 2 ^ 64; omega)
  have hvIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := ⟨hfitA, hfitB⟩
  have hdc_x : flatDesConst rIn ≤ 1024 := Nat.le_of_ble_eq_true rfl
  exact ⟨hvIds, hrc_fit, ⟨hvIds, hrc_fit⟩, hlay_x.symm, by omega, hin_x⟩

private theorem coin2_mkQBound {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o) :
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let e := WireIso.ofBij (fsCoinBijR ℓ Pt C encT w hw0)
    ∀ ⦃Γ t β⦄ (p : RAMProgram numRegs) (fuel : ℕ)
      (snap : RAMSnapshot numRegs) (bs : List Bool)
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_coin Γ t) (ρ : Env Γ)
      (mapOut : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
      (qs : CoinPhaseQSpec),
      qs.bPrimWords = 512 →
      QueriesIn (fun (g : I_coin.Tag) => g.isLeft = true) cm →
      PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A p fuel snap bs cm ρ mapOut Rel →
      WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval cm ρ) qs.qPrim →
      WCost (fun qy y => A qy.1 qy.2 y)
        (fun qy => primCallWords w bPrim (e.toQ qy) - 512) (wireEval cm ρ) qs.wPrimExtra →
      CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p fuel qs snap bs := by
  intro _ _ I_coin A e Γ t β p fuel snap bs cm ρ mapOut Rel qs hbw hU hOKG hW1 hWEx
  let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
  have hPA_left := coinShortAns_to_fsCoinPadA (n_red := n_red) C encT hw0 hbCap
  unfold CoinPhaseQBound
  rw [hbw]
  change Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ.PrimQWithin w bPrim 512 _ _ _
  rw [primQWithin_restrictAnsAt_iff_wCost2]
  have hQfit : compQFit A (fun g _ => g.isLeft = true) cm ρ :=
    compQFit_of_queriesIn I_coin cm ρ hU
  exact ⟨wCost_evalRAMPhase_wireIso e bPrim (fun _ => 1) w p fuel snap bs (fun _ => 1)
      (fun _ _ => le_rfl) qs.qPrim
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true)
        p fuel snap bs cm ρ mapOut Rel hOKG P_short
        (fun g x' y' hg hp => hPA_left g x' y' hg hp) hQfit (fun _ => 1) qs.qPrim hW1),
    wCost_evalRAMPhase_wireIso e bPrim (fun pq => primCallWords w bPrim pq - 512)
      w p fuel snap bs (fun qy => primCallWords w bPrim (e.toQ qy) - 512)
      (fun _ _ => le_rfl) qs.wPrimExtra
      (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A (fun g _ => g.isLeft = true)
        p fuel snap bs cm ρ mapOut Rel hOKG P_short
        (fun g x' y' hg hp => hPA_left g x' y' hg hp) hQfit _ qs.wPrimExtra hWEx)⟩

private theorem coin2_wireTrue {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {Γ' t'} (cm : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw0) Γ' t') (ρ : Env Γ') :
    WireQDom (fsCoinPadIfaceR ℓ Pt C encT w hw0) (fsCoinPadA ℓ Pt C encT w hw0 n_red)
      (fun _ _ => True) (wireEval cm ρ) :=
  wireQDom_of_compQFit _ cm ρ
    (compQFit_of_queriesIn _ cm ρ (Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true cm))

private theorem s2TwoStage_dummy_phases_post_cd_fin {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256)
    (pI : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)] (.prod .unit (.prod .unit (IdsT ℓ Pt))))
    (pP : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod .unit (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod .unit (IdsT ℓ Pt))))))
    (pC : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), .bool] .unit)
    (pR : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod .unit (IdsT ℓ Pt))))
    (pO : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod .unit (IdsT ℓ Pt))))
    (pF : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), .bool, .unit] .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let B := fsCoinBijR ℓ Pt C encT w hw0
    let e := WireIso.ofBij B
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod .unit (IdsT ℓ Pt), π := .unit, init := pI, handlePre := pP,
        chDone := pC, resume := pR, handlePost := pO, finish := pF }
    let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst 0 0 0 0 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    let qF := fsQ q
    let Q_zero : CoinPhaseQSpec := ⟨0, 512, 0⟩
    let Δ := fsRatchetDelta ℓ n_red q
    let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
    let castSnap : RAMSnapshot numRegs → RAMSnapshot numRegs := id
    let InvPre : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₁ sn =>
        fuel₁ ≤ qF ∧
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁ + qF + 1) (castSnap sn) ((), x.1) ∧
        ∀ a ∈ (castSnap sn).touched, a < B_rc2
    let InvPost : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₂ sn =>
        fuel₂ ≤ qF ∧
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ (castSnap sn) ((), x.1) ∧
        ∀ a ∈ (castSnap sn).touched, a < B_rc2
    let InvFin : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → RAMSnapshot numRegs → Prop :=
      fun x sn =>
        ∃ k ≤ qF,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k (castSnap sn) ((), x.1) ∧
          ∀ a ∈ (castSnap sn).touched, a < B_rc2
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish) →
    (RL.chDone.cost ≤ 60 ∧ RL.handlePost.cost ≤ 60 ∧ RL.finish.cost ≤ 60) →
    RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 →
    RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 →
    RL.finish.queries (fun _ => 1) (fun _ => 0) = 0 →
    Computational.Proofs.WordRAM.Session.SessionTouchedLWire.RedGenOK2HTSum
      P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_coin.Tag => g.isLeft = true) RL →
    RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (.ret .unit))) →
    RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (.ret (.pair (.inl .none) .unit)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) →
    RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (.ret (.bool false))))) →
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) →
    (∀ (fuel₂' : ℕ) (snap : RAMSnapshot numRegs),
      InvPost ((idA, idB), rc) (fuel₂' + 1) snap →
      ∀ gq : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red gq →
        (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.handlePostP R_tight.tPost Q_zero.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq outBits⟩ :
                Σ q', (FsPubG Pt ℓ).Range q') =
              BitCodec.encode gq ++ outBits ∧
            InvPost ((idA, idB), rc) fuel₂' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
          (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
            qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
          R_tight.handlePostP R_tight.tPost bPrim snap (BitCodec.encode gq) ∧
        CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
          R_tight.handlePostP R_tight.tPost Q_zero snap (BitCodec.encode gq)) ∧
    (∀ (fuel₁ : ℕ) (snap : RAMSnapshot numRegs),
      InvPre ((idA, idB), rc) fuel₁ snap →
      ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.chDoneP R_tight.tCD Q_zero.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ snap' => InvFin ((idA, idB), rc) snap') snap [b] ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
          (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
            qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
          R_tight.chDoneP R_tight.tCD bPrim snap [b] ∧
        CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
          R_tight.chDoneP R_tight.tCD Q_zero snap [b]) ∧
    (∀ (snap : RAMSnapshot numRegs),
      InvFin ((idA, idB), rc) snap →
      ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.finishP R_tight.tFin Q_zero.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap [b] ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
          (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
            qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
          R_tight.finishP R_tight.tFin bPrim snap [b] ∧
        CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
          R_tight.finishP R_tight.tFin Q_zero snap [b]) := by
  intro hw0 _ _ I_coin B e A E EC rIn hrIn RL P_short ccI ccP ccC ccR ccO ccF rc_tight R_tight
    qF Q_zero Δ B_rc2 castSnap InvPre InvPost InvFin
    hLC hLO hLF hCostCOF hZeroQ_C hZeroQ_O hZeroQ_F hGenHT hOpsRL hU_RL hWrapC hWrapO hWrapF hvIds
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW
  have hPA_left := coinShortAns_to_fsCoinPadA (n_red := n_red) C encT hw0 hbCap
  let K := coinLiftKit ℓ Pt C encT w hw0 n_red
  have hXCSum := compXBSum_exactXSum K.hfin E EC RL.chDone
  have hXOSum := compXBSum_exactXSum K.hfin E EC RL.handlePost
  have hXFSum := compXBSum_exactXSum K.hfin E EC RL.finish
  have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35
      (fsCoinSampCode ℓ Pt C encT w hw0) := by
    rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hw64 A
  have hqcCanon := s2TwoStage_fsCoinQC_canonOn (n := n_red) C encT hw0 hw192 hLaw hPtEq hcapP P_short
  have hNE := shortAnsNonemptyAt_sessPrim_of_ge_1024
    (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans (hk.trans (by decide))) hbMin
  have hΔC : ccC.tD + (35 * RL.chDone.cost + 0) ≤ Δ := by
    have := hCostCOF.1; dsimp only [ccC, fsRatchetCCC, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
  have hΔO : ccO.tD + (35 * RL.handlePost.cost + 0) ≤ Δ := by
    have := hCostCOF.2.1; dsimp only [ccO, fsRatchetCCO, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
  have hΔF : ccF.tD + (35 * RL.finish.cost + 0) ≤ Δ := by
    have := hCostCOF.2.2; dsimp only [ccF, fsRatchetCCF, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
  have hQok := coin2_hQok (Pt := Pt) hWin hℓ hW
  have mkQB := coin2_mkQBound (n_red := n_red) C encT hw0 bPrim hbCap
  refine ⟨?_, ?_, ?_⟩
  · rintro fuel₂' snap ⟨_, hinv, htch⟩ gq htQ _
    have hk_lt : fuel₂' < qF := by omega
    have htP := sessPubQPred_to_pubQIn hWin htQ
    let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
    let ρ_O : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons ((), (idA, idB)) (.cons qv .nil)
    have hWr := wrap2_handlePost (w := w) (A := A) (E := E) (EC := EC)
      (stTy := .unit) (.ret (.pair (.inl .none) .unit)) idA idB () qv hvIds trivial
      (valFitsW_qenc_of_pubQIn hWin hℓ hW htP) ⟨trivial, trivial⟩
    have hFitsO : compFitsW w (aEnc ℓ Pt) A RL.handlePost ρ_O := by rw [hWrapO]; exact hWr.1
    have hXOLe : exactXSum A E EC RL.handlePost ρ_O ≤ 0 := by rw [hWrapO, hWr.2.1]; exact le_rfl
    have hGsuppO : ∀ z ∈ gsupp I_coin A (wireEval RL.handlePost ρ_O), z = (.inl none, ((), (idA, idB))) := by
      intro z hz; rw [hWrapO] at hz
      obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [mem_gsupp_pure hv]; rfl
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_post hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
      e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL 0 0 0 Q_zero.qPrim
      fuel₂' hk_lt snap ((), (idA, idB)) gq htQ (fun outBits snap' =>
        outBits.length ≤ sessPubAnsCap ℓ q gq ∧
        BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq outBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
          BitCodec.encode gq ++ outBits ∧
        InvPost ((idA, idB), rc) fuel₂' snap') hNE (fun g => g.isLeft = true) hPA_left
      hU_RL.handlePost (by rw [hZeroQ_O]) hLO hΔO (hGenHT.handlePost hXOSum)
      (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXOSum hOpsRL.2.2.2.2.1 hU_RL.handlePost)
      hQok hinv htch hFitsO hXOLe (coin2_wireTrue C encT hw0 _ _)
      (fun z hz => by rw [hGsuppO z hz]; exact fsRatchetRTSer_tS_ok (q := q) (r := .inl none) trivial)
      (fun outBits snap' z hz hob hinv' htch' => by
        rw [hGsuppO z hz] at hob hinv'
        rw [hob]
        exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap hℓ w [] gq (.inl none) (Or.inl rfl) trivial,
          fsRatchetRTSer_encode_sigma_eq w [] gq (.inl none) (Or.inl rfl),
          by omega, hinv', htch'⟩)
    have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.handlePost ρ_O) 0 :=
      hZeroQ_O ▸ wCost_wireEval_queries_one A RL.handlePost ρ_O
    exact ⟨hH, hC, mkQB R_tight.handlePostP R_tight.tPost snap (BitCodec.encode gq) RL.handlePost ρ_O
      _ _ Q_zero rfl hU_RL.handlePost hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
  · rintro fuel₁ snap ⟨hfuel1, hinv, htch⟩ b
    let ρ_C : Env [RL.σ, .bool] := .cons ((), (idA, idB)) (.cons b .nil)
    have hWr := wrap2_chDone (w := w) (A := A) (E := E) (EC := EC)
      (stTy := .unit) (.ret .unit) idA idB () b hvIds trivial trivial
    have hFitsC : compFitsW w (aEnc ℓ Pt) A RL.chDone ρ_C := by rw [hWrapC]; exact hWr.1
    have hXCLe : exactXSum A E EC RL.chDone ρ_C ≤ 0 := by rw [hWrapC, hWr.2]; exact le_rfl
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_cd hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
      e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL 0 0 0 Q_zero.qPrim
      fuel₁ hfuel1 snap ((), (idA, idB)) b (fun _ snap' => InvFin ((idA, idB), rc) snap') hNE (fun g => g.isLeft = true) hPA_left
      hU_RL.chDone (by rw [hZeroQ_C]) hLC hΔC (hGenHT.chDone hXCSum)
      (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXCSum hOpsRL.2.2.1 hU_RL.chDone)
      hinv htch hFitsC hXCLe (coin2_wireTrue C encT hw0 _ _)
      (fun _ snap' hinv' htch' => ⟨qF, le_rfl, hinv', htch'⟩)
    have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.chDone ρ_C) 0 :=
      hZeroQ_C ▸ wCost_wireEval_queries_one A RL.chDone ρ_C
    exact ⟨hH, hC, mkQB R_tight.chDoneP R_tight.tCD snap [b] RL.chDone ρ_C
      _ _ Q_zero rfl hU_RL.chDone hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
  · rintro snap ⟨k, hk, hinv, htch⟩ b
    let ρ_F : Env [RL.σ, .bool, .unit] := .cons ((), (idA, idB)) (.cons b (.cons () .nil))
    have hWr := wrap2_finish (w := w) (A := A) (E := E) (EC := EC)
      (stTy := .unit) (.ret (.bool false)) idA idB () b hvIds trivial trivial
    have hFitsF : compFitsW w (aEnc ℓ Pt) A RL.finish ρ_F := by rw [hWrapF]; exact hWr.1
    have hXFLe : exactXSum A E EC RL.finish ρ_F ≤ 0 := by rw [hWrapF, hWr.2]; exact le_rfl
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_fin hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
      e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL 0 0 0 Q_zero.qPrim
      k hk snap ((), (idA, idB)) b hNE (fun g => g.isLeft = true) hPA_left
      hU_RL.finish (by rw [hZeroQ_F]) hLF hΔF (hGenHT.finish hXFSum)
      (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXFSum hOpsRL.2.2.2.2.2 hU_RL.finish)
      hinv htch hFitsF hXFLe (coin2_wireTrue C encT hw0 _ _)
    have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.finish ρ_F) 0 :=
      hZeroQ_F ▸ wCost_wireEval_queries_one A RL.finish ρ_F
    exact ⟨hH, hC, mkQB R_tight.finishP R_tight.tFin snap [b] RL.finish ρ_F
      _ _ Q_zero rfl hU_RL.finish hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩

private theorem s2TwoStage_dummy_coinPhaseHyps_body {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (pI : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)] (.prod .unit (.prod .unit (IdsT ℓ Pt))))
    (pP : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod .unit (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod .unit (IdsT ℓ Pt))))))
    (pC : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), .bool] .unit)
    (pR : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod .unit (IdsT ℓ Pt))))
    (pO : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod .unit (IdsT ℓ Pt))))
    (pF : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod .unit (IdsT ℓ Pt), .bool, .unit] .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let B := fsCoinBijR ℓ Pt C encT w hw0
    let e := WireIso.ofBij B
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod .unit (IdsT ℓ Pt), π := .unit, init := pI, handlePre := pP,
        chDone := pC, resume := pR, handlePost := pO, finish := pF }
    let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish)) →
    (RL.init.cost ≤ 60 ∧ RL.handlePre.cost ≤ 60 ∧ RL.chDone.cost ≤ 60 ∧
     RL.resume.cost ≤ 60 ∧ RL.handlePost.cost ≤ 60 ∧ RL.finish.cost ≤ 60) →
    (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) →
    Computational.Proofs.WordRAM.Session.SessionTouchedLWire.RedGenOK2HTSum
      P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_coin.Tag => g.isLeft = true) RL →
    (RL.init = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
        (.bind (.ret (.pair .unit .unit)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) ∧
     RL.handlePre = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (.ret (.inl (.pair (.inl .none) .unit)))
          (.caseSum (.var .zero)
            (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
            (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) ∧
     RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (.ret .unit))) ∧
     RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (.ret (.pair (.inl .none) .unit)) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ∧
     RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (.ret (.bool false)))))) →
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      (compileRed2B 35 w E EC RL
        (nativeRC2 E EC RL
          (fsRatchetCCI ℓ Pt rIn hrIn w hw0)
          (fsRatchetCCP ℓ Pt w hw0 n_red q)
          (fsRatchetCCC ℓ Pt w hw0)
          (fsRatchetCCR ℓ Pt w hw0 q)
          (fsRatchetCCO ℓ Pt w hw0 n_red q)
          (fsRatchetCCF ℓ Pt w hw0)
          (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
          (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)
          (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)))
      bPrim := by
  intro hw0 _ _ I_coin B e A E EC rIn hrIn RL P_short
  rintro ⟨hLI, hLP, hLC, hLO, hLF⟩ hDynCost hZeroQ hGenHT hOpsRL hU_RL hWrapP
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hW
  have hPA_left : ∀ g x' y', g.isLeft = true → P_short ⟨g, x'⟩ y' → A g x' y' :=
    coinShortAns_to_fsCoinPadA C encT hw0 hbCap
  let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
  let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
  let ccC := fsRatchetCCC ℓ Pt w hw0
  let ccR := fsRatchetCCR ℓ Pt w hw0 q
  let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
  let ccF := fsRatchetCCF ℓ Pt w hw0
  let xM := fsOtherXMax ℓ n_red q
  let rc_orig := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM
  let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst 0 0 0 0 0 0
  let R_tight := compileRed2B 35 w E EC RL rc_tight
  have hRC_all := nativeRC2_compilePhase_and_fuel (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst 0 0 0 0 0 0 xM xM xM xM xM xM
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  let R_orig := compileRed2B 35 w E EC RL rc_orig
  have hR_orig_eq : R_orig =
      { r := numRegs,
        initP := R_tight.initP, handlePreP := R_tight.handlePreP,
        chDoneP := R_tight.chDoneP, resumeP := R_tight.resumeP,
        handlePostP := R_tight.handlePostP, finishP := R_tight.finishP,
        tInit := R_orig.tInit, tPre := R_orig.tPre, tCD := R_orig.tCD,
        tRes := R_orig.tRes, tPost := R_orig.tPost, tFin := R_orig.tFin,
        tPreK := R_orig.tPreK, tPostK := R_orig.tPostK } :=
    compileRed2B_nativeRC2_eq_mk w E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM 0 0 0 0 0 0
  refine s2TwoStage_CoinPhaseHyps_of_eq bPrim hR_orig_eq ?_
  let qF := fsQ q
  let Q_zero : CoinPhaseQSpec := ⟨0, 512, 0⟩
  let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hBank : B_rc2 ≤ bankSz w := fsRatchetDelta_four_lt_bankSz hWin hℓ hW
  have hWH : Fits w B_rc2 := by
    refine fits_mono (fits_hmax_fsRatchetDelta hWin hℓ hW (le_rfl : fsOtherTS ℓ q ≤ fsOtherTS ℓ q)) ?_
    have hqF_le : qF ≤ q + 2 := Nat.min_le_right _ _
    dsimp only [B_rc2, Hmax]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right Δ (by omega)) _) _
  have hWH_16 : Fits w (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16) :=
    fits_mono hWH (by dsimp only [B_rc2, fsOtherTS]; omega)
  have hB_16 : Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16 ≤ B_rc2 := by
    dsimp only [B_rc2, fsOtherTS]; omega
  let castSnap : RAMSnapshot numRegs → RAMSnapshot numRegs := id
  let InvPre : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
    fun x fuel₁ sn =>
      fuel₁ ≤ qF ∧
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁ + qF + 1) (castSnap sn) ((), x.1) ∧
      ∀ a ∈ (castSnap sn).touched, a < B_rc2
  let InvPost : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
    fun x fuel₂ sn =>
      fuel₂ ≤ qF ∧
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ (castSnap sn) ((), x.1) ∧
      ∀ a ∈ (castSnap sn).touched, a < B_rc2
  let InvFin : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → RAMSnapshot numRegs → Prop :=
    fun x sn =>
      ∃ k ≤ qF,
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k (castSnap sn) ((), x.1) ∧
        ∀ a ∈ (castSnap sn).touched, a < B_rc2
  dsimp only [s2TwoStage_CoinPhaseHyps]
  refine ⟨R_tight.tInit, R_tight.tPre, R_tight.tRes, R_tight.tPost, R_tight.tCD, R_tight.tFin,
    Q_zero, Q_zero, Q_zero, Q_zero, Q_zero, Q_zero,
    InvPre, InvPost, InvFin,
    hRC_all.2.1.1,
    fun gq _ _ => hRC_all.2.1.2.1 gq,
    hRC_all.2.1.2.2.1,
    fun gq _ _ => hRC_all.2.1.2.2.2.1 gq,
    hRC_all.2.1.2.2.2.2.1,
    hRC_all.2.1.2.2.2.2.2,
    ?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  · have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
    obtain ⟨htI0, htP0, htC0, htR0, htO0, htF0⟩ := hRC_all.2.2
    have htI := fuel_bound_subst htI0 hDynCost.1
    have htP := fuel_bound_subst htP0 hDynCost.2.1
    have htC := fuel_bound_subst htC0 hDynCost.2.2.1
    have htR := fuel_bound_subst htR0 hDynCost.2.2.2.1
    have htO := fuel_bound_subst htO0 hDynCost.2.2.2.2.1
    have htF := fuel_bound_subst htF0 hDynCost.2.2.2.2.2
    have hccI_t : ccI.tD = 2 ^ 20 ∧ ccI.tS = 2 ^ 16 := ⟨rfl, rfl⟩
    have hccP_t : ccP.tD = fsOtherTD ℓ n_red ∧ ccP.tS = fsOtherTS ℓ q := ⟨rfl, rfl⟩
    have hccC_t : ccC.tD = 2 ^ 20 ∧ ccC.tS = 2 ^ 16 := ⟨rfl, rfl⟩
    have hccR_t : ccR.tD = 2 ^ 20 ∧ ccR.tS = fsOtherTS ℓ q := ⟨rfl, rfl⟩
    have hccO_t : ccO.tD = fsOtherTD ℓ n_red ∧ ccO.tS = fsOtherTS ℓ q := ⟨rfl, rfl⟩
    have hccF_t : ccF.tD = 2 ^ 20 ∧ ccF.tS = 2 ^ 16 := ⟨rfl, rfl⟩
    rw [hccI_t.1, hccI_t.2] at htI
    rw [hccP_t.1, hccP_t.2] at htP
    rw [hccC_t.1, hccC_t.2] at htC
    rw [hccR_t.1, hccR_t.2] at htR
    rw [hccO_t.1, hccO_t.2] at htO
    rw [hccF_t.1, hccF_t.2] at htF
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add htI (Nat.mul_le_mul_left (fsQ q) htP)) htR)
      (Nat.mul_le_mul_left (fsQ q) htO)) htC) htF).trans ?_
    dsimp only [fsOtherTD, fsOtherTS, sessPhaseTimePrg2]
    generalize fsRatchetCostBudgetN (fsQ q) (qep + 1) = cm_val
    generalize fsQ q = qF0 at hfsQ ⊢
    have hq2 : qF0 ^ 2 ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hq1 : qF0 + 1 ≤ (q + 3) ^ 2 := by clear * - hfsQ; nlinarith
    have hql : qF0 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ hfsQ
    have h2l : 2 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    clear * - hfsQ hq2 hq1 hql h2l
    nlinarith
  · dsimp only [Q_zero]; omega
  · dsimp only [Q_zero]; omega
  · change ∀ x : (IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256),
      (BitCodec.encode x).length ≤ 4096 → _

    intro x hx_len
    rcases x with ⟨⟨idA, idB⟩, rc⟩
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    have hXISum := compXBSum_exactXSum K.hfin E EC RL.init
    have hXPSum := compXBSum_exactXSum K.hfin E EC RL.handlePre
    have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
        (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35
        (fsCoinSampCode ℓ Pt C encT w hw0) := by
      rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hw64 A
    have hqcCanon := s2TwoStage_fsCoinQC_canonOn (n := n_red) C encT hw0 hw192 hLaw hPtEq hcapP P_short
    have hNE := shortAnsNonemptyAt_sessPrim_of_ge_1024
      (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans (hk.trans (by decide))) hbMin
    have hΔI : ccI.tD + (35 * RL.init.cost + 0) ≤ Δ := by
      have := hDynCost.1; dsimp only [ccI, fsRatchetCCI, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hΔP : ccP.tD + (35 * RL.handlePre.cost + 0) + 2 ≤ Δ := by
      have := hDynCost.2.1; dsimp only [ccP, fsRatchetCCP, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hQok := coin2_hQok (Pt := Pt) hWin hℓ hW
    have mkQB := coin2_mkQBound (n_red := n_red) C encT hw0 bPrim hbCap
    obtain ⟨hvIds, hrc_fit, hvf_x, hlay_x, htd_x, hin_x⟩ := coin2_val_rIn (Pt := Pt) hWin hℓ hW idA idB rc hx_len
    obtain ⟨hPhO, hPhC, hPhF⟩ := s2TwoStage_dummy_phases_post_cd_fin hWin hLaw hPtF hℓ hW C encT
      bPrim hbMin hbCap idA idB rc pI pP pC pR pO pF hLC hLO hLF
      ⟨hDynCost.2.2.1, hDynCost.2.2.2.2.1, hDynCost.2.2.2.2.2⟩
      hZeroQ.2.2.1 hZeroQ.2.2.2.1 hZeroQ.2.2.2.2 hGenHT hOpsRL hU_RL
      hWrapP.2.2.1 hWrapP.2.2.2.1 hWrapP.2.2.2.2 hvIds
    refine ⟨?_, ?_, hPhO, hPhC, ?_, hPhF⟩
    · let ρ_I : Env [rIn] := .cons ((idA, idB), rc) .nil
      have hWr := wrap2_init (w := w) (A := A) (E := E) (EC := EC)
        (inTy := .prod BV256 BV256) (stTy := .unit) (.ret (.pair .unit .unit)) idA idB rc hvIds hrc_fit ⟨trivial, trivial⟩
      have hFitsI : compFitsW w (aEnc ℓ Pt) A RL.init ρ_I := by rw [hWrapP.1]; exact hWr.1
      have hXILe : exactXSum A E EC RL.init ρ_I ≤ 0 := by rw [hWrapP.1, hWr.2.1]; exact le_rfl
      have hGsuppI : ∀ z ∈ gsupp I_coin A (wireEval RL.init ρ_I), z = ((), ((), (idA, idB))) := by
        intro z hz; rw [hWrapP.1] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [mem_gsupp_pure hv]
      obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_init hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
        e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC (rIn := rIn) rfl rfl RL 0 0 0
        Q_zero.qPrim (BitCodec.encode ((idA, idB), rc)) ((idA, idB), rc) (fun _ snap₀ => InvPre ((idA, idB), rc) qF snap₀) hNE (fun g => g.isLeft = true)
        hPA_left hU_RL.init (by rw [hZeroQ.1]) hLI hΔI (hGenHT.init hXISum)
        (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXISum hOpsRL.1 hU_RL.init)
        hin_x hlay_x hvf_x htd_x hFitsI hXILe (coin2_wireTrue C encT hw0 _ _)
        (fun _ snap₀ z hz hinv₀ htch₀ => by rw [hGsuppI z hz] at hinv₀; exact ⟨le_rfl, hinv₀, htch₀⟩)
      have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.init ρ_I) 0 :=
        hZeroQ.1 ▸ wCost_wireEval_queries_one A RL.init ρ_I
      exact ⟨hH, hC, mkQB R_tight.initP R_tight.tInit (RAMSnapshot.empty numRegs)
        (BitCodec.encode ((idA, idB), rc)) RL.init ρ_I _ _ Q_zero rfl hU_RL.init hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
    · rintro fuel₁' snap ⟨_, hinv, htch⟩ gq htQ _
      have hk_lt : fuel₁' < qF := by omega
      have htP := sessPubQPred_to_pubQIn hWin htQ
      let qv := (fsaeadRatchetCodec ℓ Pt).qenc gq
      let ρ_P : Env [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q] := .cons ((), (idA, idB)) (.cons qv .nil)
      have hWr := wrap2_handlePre (w := w) (A := A) (E := E) (EC := EC)
        (stTy := .unit) (.ret (.inl (.pair (.inl .none) .unit))) idA idB () qv hvIds trivial
        (valFitsW_qenc_of_pubQIn hWin hℓ hW htP) ⟨trivial, trivial⟩
      have hFitsP : compFitsW w (aEnc ℓ Pt) A RL.handlePre ρ_P := by rw [hWrapP.2.1]; exact hWr.1
      have hXPLe : exactXSum A E EC RL.handlePre ρ_P ≤ 0 := by rw [hWrapP.2.1, hWr.2.1]; exact le_rfl
      have hGsuppPL : ∀ r sd', .inl (r, sd') ∈ gsupp I_coin A (wireEval RL.handlePre ρ_P) →
          r = .inl none ∧ sd' = ((), (idA, idB)) := by
        intro r sd' hz; rw [hWrapP.2.1] at hz
        obtain ⟨s', rfl, hv⟩ := hWr.2.2.1 r sd' hz
        have h := Sum.inl.inj (mem_gsupp_pure hv)
        exact ⟨congrArg Prod.fst h, congrArg (·, (idA, idB)) (congrArg Prod.snd h)⟩
      have hGsuppPR : ∀ c pv sd', .inr (c, pv, sd') ∈ gsupp I_coin A (wireEval RL.handlePre ρ_P) → False := by
        intro c pv sd' hz; rw [hWrapP.2.1] at hz
        obtain ⟨_, _, hv⟩ := hWr.2.2.2 c pv sd' hz; exact nomatch mem_gsupp_pure hv
      obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_pre hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
        e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL 0 0 0 Q_zero.qPrim
        fuel₁' hk_lt snap ((), (idA, idB)) gq htQ (fun outBits snap' =>
        match outBits with
        | true :: _ =>
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.resumeP R_tight.tRes Q_zero.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun respBits snap₁ =>
                respBits.length ≤ sessPubAnsCap ℓ q gq ∧
                BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
                  BitCodec.encode gq ++ respBits ∧
                InvPost ((idA, idB), rc) qF snap₁) snap' [] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
              (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
              R_tight.resumeP R_tight.tRes bPrim snap' [] ∧
            CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim R_tight.resumeP R_tight.tRes Q_zero snap' []
        | false :: respBits =>
            respBits.length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
              BitCodec.encode gq ++ respBits ∧
            InvPre ((idA, idB), rc) fuel₁' snap'
        | [] =>
            ([] : List Bool).length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq []⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
              BitCodec.encode gq ∧
            InvPre ((idA, idB), rc) fuel₁' snap') hNE (fun g => g.isLeft = true) hPA_left
        hU_RL.handlePre (by rw [hZeroQ.2.1]) hLP hΔP (hGenHT.handlePre hXPSum)
        (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXPSum hOpsRL.2.1 hU_RL.handlePre)
        hQok hinv htch hFitsP hXPLe (coin2_wireTrue C encT hw0 _ _)
        (fun r sd' hz => by rw [(hGsuppPL r sd' hz).1]; exact fsRatchetPreBitTSer_tS_ok (q := q) (v := .inl (.inl none)) trivial)
        (fun resp r sd' snap' hz hresp hinv' htch' => by
          obtain ⟨rfl, rfl⟩ := hGsuppPL r sd' hz; rw [hresp]
          exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap hℓ w [true] gq (.inl none) (Or.inl rfl) trivial,
            fsRatchetRTSer_encode_sigma_eq w [true] gq (.inl none) (Or.inl rfl), by omega, hinv', htch'⟩)
        (fun _ c pv sd' _ hz _ _ => absurd hz (hGsuppPR c pv sd'))
      have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.handlePre ρ_P) 0 :=
        hZeroQ.2.1 ▸ wCost_wireEval_queries_one A RL.handlePre ρ_P
      exact ⟨hH, hC, mkQB R_tight.handlePreP R_tight.tPre snap (BitCodec.encode gq) RL.handlePre ρ_P
        _ _ Q_zero rfl hU_RL.handlePre hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
    · rintro k _ ⟨hf, hi, ht⟩; exact ⟨k, hf, hi, ht⟩

private theorem ite_eq_of2_local {α₁ α₂ β : Type} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    (hc : c₁ ↔ c₂) (g₁ : α₁ → β) (g₂ : α₂ → β) {a₁ b₁ : α₁} {a₂ b₂ : α₂}
    (ha : g₁ a₁ = g₂ a₂) (hb : g₁ b₁ = g₂ b₂) :
    g₁ (if c₁ then a₁ else b₁) = g₂ (if c₂ then a₂ else b₂) := by
  by_cases h₁ : c₁
  · have h₂ := hc.mp h₁
    simp only [h₁, h₂, ↓reduceIte, ha]
  · have h₂ := mt hc.mpr h₁
    simp only [h₁, h₂, ↓reduceIte, hb]

private theorem liftE_reSampI_queries_zero_s {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE (reSampI I f) E tbl (noStbl (reSampI I f)) e).queries (fun _ => 1) (fun _ => 0) =
      (liftE I E tbl (noStbl I) e).queries (fun _ => 1) (fun _ => 0) := by
  induction e with
  | op o a iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · simp [h, Comp.queries, iha]
    · simp only [h, Bool.false_eq_true, ↓reduceDIte, guardQ]
      exact ite_eq_of2_local Iff.rfl (Comp.queries (fun _ => 1) (fun _ => 0))
        (Comp.queries (fun _ => 1) (fun _ => 0)) rfl
        (by simp [Comp.queries, iha])
  | _ =>
    simp [liftE, guardQ]
    try split_ifs
    all_goals
      simp [Comp.queries, Comp.wk1, Comp.wk2, *]

private theorem liftC_reSampC_queries_zero_s {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f c)).queries
        (fun _ => 1) (fun _ => 0) =
      (liftC I E tbl (noStbl I) c).queries (fun _ => 1) (fun _ => 0) := by
  induction c with
  | ret e => exact liftE_reSampI_queries_zero_s f E tbl e
  | sample s e =>
    simp only [reSampC, liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]
    refine ite_eq_of2_local Iff.rfl (Comp.queries (fun _ => 1) (fun _ => 0))
      (Comp.queries (fun _ => 1) (fun _ => 0)) rfl ?_
    simp [Comp.queries]
    exact liftE_reSampI_queries_zero_s f E tbl e
  | query g e =>
    dsimp only [reSampC, liftC]
    refine ite_eq_of2_local Iff.rfl (Comp.queries (fun _ => 1) (fun _ => 0))
      (Comp.queries (fun _ => 1) (fun _ => 0)) rfl ?_
    simp [Comp.queries]
    exact liftE_reSampI_queries_zero_s f E tbl e
  | _ =>
    simp [reSampC, liftC]
    try split_ifs
    all_goals
      simp [Comp.queries, Comp.wk1, liftE_reSampI_queries_zero_s f E tbl, *]

/-- Opaque-reduction transfer of static phase costs and 0-query equations onto `RL`,
keeping `R_ext` and `R_st` completely opaque so `whnf` never unfolds `hybHandlePreC` / `hybResumeC`. -/
private theorem coin2_dyn_costs_and_zeroQ {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (R_st : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (hStr : ExtCoin2Structural R_ext)
    (hInst : instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey R_ext = R_st)
    (hStCosts :
      let RL_s := fsLiftCoin2R ℓ Pt C encT w hw0 (reSampR2 (fsSampFn ℓ Pt w hw0) R_st)
      RL_s.init.cost ≤ 5 * (500 + fsQ q) ∧
      RL_s.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
      RL_s.chDone.cost ≤ 50 ∧
      RL_s.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
      RL_s.handlePost.cost ≤ 100 ∧
      RL_s.finish.cost ≤ 500)
    (hStZeroQ :
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
        (noStbl _) R_st.init).queries (fun _ => 1) (fun _ => 0) = 0 ∧
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
        (noStbl _) R_st.chDone).queries (fun _ => 1) (fun _ => 0) = 0 ∧
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
        (noStbl _) R_st.handlePost).queries (fun _ => 1) (fun _ => 0) = 0 ∧
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
        (noStbl _) R_st.finish).queries (fun _ => 1) (fun _ => 0) = 0) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    (RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧
     RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
     RL.chDone.cost ≤ 100 ∧
     RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
     RL.handlePost.cost ≤ 150 ∧
     RL.finish.cost ≤ 550) ∧
    (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) := by
  intro RL
  have hWrapAll := fsLiftCoin2R_elimDynRed2_wrappers C encT hw0 R_ext
  let emb := pureOpEmbFs ℓ Pt C encT
  have hTbl : ∀ p, (fsTblCoin ℓ Pt C encT (emb.toOp p)).isSome = false := fun _ => rfl
  have hPure := emb_qFree_pure emb (fsTblCoin ℓ Pt C encT) hTbl
  have hPostRen := (coinLiftKit ℓ Pt C encT w hw0 n_red).tbl_postE_renameM
  have hCostPh : ∀ {Γ Δ t} (ren : ∀ ⦃v⦄, Var (Γ ++ [IdsT ℓ Pt]) v → Var Δ v)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      noLIdsC c = true →
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0)
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ren)))).cost ≤
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0)
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey c)))).cost := by
    intro Γ Δ t ren c hno
    dsimp only [coinOnlyBaseIfaceR]
    rw [cost_inlR, cost_inlR, reSampC_renameM, reSampC_elimDynComp, reSampC_instDynComp,
      liftC_noStbl_renameM _ _ _ hPostRen ren _, Comp.renameM_cost]
    exact cost_liftC_elimDynComp_noLIds_le emb _ _ _ _ hTbl defaultIdKey defaultIdKey _
      ((noLIdsC_reSampC _ c).trans hno)
  have hI0 := hCostPh (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)])) R_ext.init hStr.1.1
  have hP0 := hCostPh (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R_ext.handlePre hStr.1.2.1
  have hC0 := hCostPh (ren3 (Γ := [RL.σ, .bool])) R_ext.chDone hStr.1.2.2.1
  have hR0 := hCostPh (ren4 (Γ := [RL.σ, RL.π, .unit])) R_ext.resume hStr.1.2.2.2.1
  have hO0 := hCostPh (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R_ext.handlePost hStr.1.2.2.2.2.1
  have hF0 := hCostPh (ren4 (Γ := [RL.σ, .bool, .unit])) R_ext.finish hStr.1.2.2.2.2.2
  have hI_st := (congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0
    (reSampR2 (fsSampFn ℓ Pt w hw0) R)).init.cost) hInst).trans_le hStCosts.1
  have hP_st := (congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0
    (reSampR2 (fsSampFn ℓ Pt w hw0) R)).handlePre.cost) hInst).trans_le hStCosts.2.1
  have hC_st := (congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0
    (reSampR2 (fsSampFn ℓ Pt w hw0) R)).chDone.cost) hInst).trans_le hStCosts.2.2.1
  have hR_st := (congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0
    (reSampR2 (fsSampFn ℓ Pt w hw0) R)).resume.cost) hInst).trans_le hStCosts.2.2.2.1
  have hO_st := (congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0
    (reSampR2 (fsSampFn ℓ Pt w hw0) R)).handlePost.cost) hInst).trans_le hStCosts.2.2.2.2.1
  have hF_st := (congrArg (fun R => (fsLiftCoin2R ℓ Pt C encT w hw0
    (reSampR2 (fsSampFn ℓ Pt w hw0) R)).finish.cost) hInst).trans_le hStCosts.2.2.2.2.2
  have hPh0 : ∀ {Γ' Δ' t'} (ren : ∀ ⦃v⦄, Var (Γ' ++ [IdsT ℓ Pt]) v → Var Δ' v)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ' t'),
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0)
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) c).renameM ren)))).queries
        (fun _ => 1) (fun _ => 0) =
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
        (noStbl _) (instDynComp (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey c)).queries
        (fun _ => 1) (fun _ => 0) := by
    intro _ _ _ ren c
    let I_rs := reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
    dsimp only [coinOnlyBaseIfaceR]
    rw [comp_inlR_queries_one_zero, reSampC_renameM, reSampC_elimDynComp,
        liftC_noStbl_renameM I_rs (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) hPostRen ren _,
        comp_renameM_queries_eq]
    refine (Computational.Proofs.WordRAM.Session.DynIdBase.liftC_elimDynComp_queries_eq
      (pureOpLiftFs ℓ Pt C encT) I_rs (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
      (noStbl I_rs) hPure defaultIdKey defaultIdKey (fun _ => 1) (fun _ => 0)
      (reSampC (fsSampFn ℓ Pt w hw0) c)).trans ?_
    rw [← reSampC_instDynComp]
    exact liftC_reSampC_queries_zero_s (I := coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
      (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) _
  have hqI0 := (hPh0 (ren2 (Γ := [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)])) R_ext.init).trans
    ((congrArg (fun R => (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (fsTblCoin ℓ Pt C encT) (noStbl _) R.init).queries (fun _ => 1) (fun _ => 0)) hInst).trans
      hStZeroQ.1)
  have hqC0 := (hPh0 (ren3 (Γ := [RL.σ, .bool])) R_ext.chDone).trans
    ((congrArg (fun R => (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (fsTblCoin ℓ Pt C encT) (noStbl _) R.chDone).queries (fun _ => 1) (fun _ => 0)) hInst).trans
      hStZeroQ.2.1)
  have hqO0 := (hPh0 (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])) R_ext.handlePost).trans
    ((congrArg (fun R => (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (fsTblCoin ℓ Pt C encT) (noStbl _) R.handlePost).queries (fun _ => 1) (fun _ => 0)) hInst).trans
      hStZeroQ.2.2.1)
  have hqF0 := (hPh0 (ren4 (Γ := [RL.σ, .bool, .unit])) R_ext.finish).trans
    ((congrArg (fun R => (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (fsTblCoin ℓ Pt C encT) (noStbl _) R.finish).queries (fun _ => 1) (fun _ => 0)) hInst).trans
      hStZeroQ.2.2.2)
  exact ⟨⟨hWrapAll.1.1.trans (Nat.add_le_add_right (hI0.trans hI_st) 50),
      hWrapAll.1.2.1.trans (Nat.add_le_add_right (hP0.trans hP_st) 50),
      hWrapAll.1.2.2.1.trans (Nat.add_le_add_right (hC0.trans hC_st) 50),
      hWrapAll.1.2.2.2.1.trans (Nat.add_le_add_right (hR0.trans hR_st) 50),
      hWrapAll.1.2.2.2.2.1.trans (Nat.add_le_add_right (hO0.trans hO_st) 50),
      hWrapAll.1.2.2.2.2.2.trans (Nat.add_le_add_right (hF0.trans hF_st) 50)⟩,
    ⟨hWrapAll.2.1.trans hqI0, hWrapAll.2.2.1.trans hqC0,
      hWrapAll.2.2.2.1.trans hqO0, hWrapAll.2.2.2.2.trans hqF0⟩⟩


private theorem s2TwoStage_dummy_coinPhaseHyps {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (hm_gt : ¬ m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (isAuth : Bool) :
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      (coinCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin)
        (dummyTwoStageRed .unit (.inl .none) .unit (.bool false)))
      bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hW
  let _ := coinDomCodecR ℓ Pt C encT w hw0
  let _ := coinPairCodecR ℓ Pt C encT w hw0
  let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
  let B := fsCoinBijR ℓ Pt C encT w hw0
  let e := WireIso.ofBij B
  let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
  let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
    (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
  let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
  have hcond_f : ¬ (ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)) := fun hc => hm_gt hc.2
  let R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
    dummyTwoStageRed .unit (.inl .none) .unit (.bool false)
  have hR_ext_dyn : R_ext =
      (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
       else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m) := by
    cases isAuth <;> exact (ite_neg_c hcond_f).symm
  let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
    fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  have hStr : ExtCoin2Structural R_ext := by
    cases isAuth
    · rw [hR_ext_dyn]; exact extCoin2Structural_prgRedZero C encT (fsQ q) m
    · rw [hR_ext_dyn]; exact extCoin2Structural_prgRedAuth C encT (fsQ q) m
  obtain ⟨_, hLI, hLP, hLC, _, hLO, hLF⟩ :=
    layoutOK_of_extCoin2Structural (n_red := n_red) C encT hw0 hWin.1 R_ext hStr
  have hWrap := (fsLiftCoin2R_elimDynRed2_wrappers C encT hw0 R_ext).1
  have hDynCost :
      RL.init.cost ≤ 60 ∧ RL.handlePre.cost ≤ 60 ∧ RL.chDone.cost ≤ 60 ∧
      RL.resume.cost ≤ 60 ∧ RL.handlePost.cost ≤ 60 ∧ RL.finish.cost ≤ 60 := by
    refine ⟨hWrap.1.trans ?_, hWrap.2.1.trans ?_, hWrap.2.2.1.trans ?_,
      hWrap.2.2.2.1.trans ?_, hWrap.2.2.2.2.1.trans ?_, hWrap.2.2.2.2.2.trans ?_⟩ <;>
    · simp only [R_ext, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, Comp.renameM,
        elimDynComp, elimDynExpr, reSampC, liftC, liftE, guardQ, qFree, Bool.and_self,
        ↓reduceIte, Comp.inlR, Comp.cost, Expr.cost]; omega
  have hWrapQ := (fsLiftCoin2R_elimDynRed2_wrappers C encT hw0 R_ext).2
  have hZeroQ :
      RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      RL.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      RL.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have hZ4 :
        (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
            (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.init).renameM
                (ren2 (Γ := [rIn])))))).queries (fun _ => 1) (fun _ => 0) = 0 ∧
        (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
            (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.chDone).renameM
                (ren3 (Γ := [RL.σ, .bool])))))).queries (fun _ => 1) (fun _ => 0) = 0 ∧
        (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
            (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.handlePost).renameM
                (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])))))).queries (fun _ => 1) (fun _ => 0) = 0 ∧
        (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt))
            (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) R_ext.finish).renameM
                (ren4 (Γ := [RL.σ, .bool, .unit])))))).queries (fun _ => 1) (fun _ => 0) = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp (config := { zeta := false }) only [R_ext, dummyTwoStageRed, Expr.wkClosed,
          Expr.renameM, Comp.renameM, elimDynComp, elimDynExpr, reSampC, liftC, liftE, guardQ,
          qFree, Bool.and_self, ↓reduceIte, Comp.inlR, Comp.queries]
    have hZP : RL.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 := by
      dsimp only [RL, R_ext]
      simp (config := { zeta := false }) only [reSampR2,
        elimDynRed2, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, elimDynComp, elimDynExpr,
        Comp.renameM, reSampC, liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte,
        Comp.inlR, coinOnlyBaseIfaceR, Comp.queries, Expr.v0, Expr.v2, Expr.v4, max_self, Nat.add_zero]
    exact ⟨hWrapQ.1.trans hZ4.1, hZP, hWrapQ.2.1.trans hZ4.2.1,
      hWrapQ.2.2.1.trans hZ4.2.2.1, hWrapQ.2.2.2.trans hZ4.2.2.2⟩
  let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
  have hPA_left : ∀ g x' y', g.isLeft = true → P_short ⟨g, x'⟩ y' → A g x' y' :=
    coinShortAns_to_fsCoinPadA C encT hw0 hbCap
  have hPA_prim : ∀ o x' y', P_short ⟨.inl (.inl o), x'⟩ y' → A (.inl (.inl o)) x' y' :=
    fun o x' y' hp => hPA_left (.inl (.inl o)) x' y' rfl hp
  have hGenHT : Computational.Proofs.WordRAM.Session.SessionTouchedLWire.RedGenOK2HTSum
      P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL := by
    cases isAuth
    · have hRL0 : RL = fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
            (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m))) :=
        congrArg (fun R => fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))) hR_ext_dyn
      rw [hRL0]
      exact dynPrgRedZero_genHTSum (q := q) C encT hw0 hw64 hw192 hLaw hPtEq hcapP m P_short hPA_prim
    · have hRL1 : RL = fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
            (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m))) :=
        congrArg (fun R => fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))) hR_ext_dyn
      rw [hRL1]
      exact dynPrgRedAuth_genHTSum (q := q) C encT hw0 hw64 hw192 hLaw hPtEq hcapP m P_short hPA_prim
  have hOpsRL : Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL := by
    cases isAuth
    · have hRL0 : RL = fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
            (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m))) :=
        congrArg (fun R => fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))) hR_ext_dyn
      rw [hRL0]; exact dynFsPrgRedZeroR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
    · have hRL1 : RL = fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
            (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m))) :=
        congrArg (fun R => fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))) hR_ext_dyn
      rw [hRL1]; exact dynFsPrgRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
  have hU_RL := redQueriesIn2_liftRestRed2_isLeft
    (I := coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
    (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw0)) (padRestC ℓ Pt fsCov)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  have hRL_mk : RL = ({ σ := .prod .unit (IdsT ℓ Pt), π := .unit, init := RL.init, handlePre := RL.handlePre, chDone := RL.chDone, resume := RL.resume, handlePost := RL.handlePost, finish := RL.finish } : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) := rfl
  exact s2TwoStage_CoinPhaseHyps_of_eq bPrim
    (coinCompiledAt_eq_of_RL_eq (n_red := n_red) (q := q) C encT hw0 RL _ hRL_mk)
    (s2TwoStage_dummy_coinPhaseHyps_body hWin hLaw hPtF hℓ hW C encT bPrim hbMin hbCap
      RL.init RL.handlePre RL.chDone RL.resume RL.handlePost RL.finish
      ⟨hLI, hLP, hLC, hLO, hLF⟩ hDynCost hZeroQ hGenHT hOpsRL hU_RL (dummy_RL_phase_eqs C encT hw0))

/-- Opaque-reduction wrapper around `coin2_dyn_costs_and_zeroQ` for `prgRedZero` and `prgRedAuth`. -/
private theorem coin2_core_dyn_costs_and_zeroQ {ℓ w n_red q m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hℓ : ℓ < 10 ^ 6) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (isAuth : Bool)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (hStr : ExtCoin2Structural R_ext)
    (hR_ext_dyn : R_ext =
      (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
       else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m)) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    (RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧
     RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
     RL.chDone.cost ≤ 100 ∧
     RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
     RL.handlePost.cost ≤ 150 ∧
     RL.finish.cost ≤ 550) ∧
    (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) := by
  intro RL
  have hcond : ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1) := ⟨hℓ, hm_le⟩
  have hStCosts0 := coin2_static_phase_costs (Pt := Pt) C encT (idsOf defaultIdKey defaultIdKey)
    hw0 hℓ hm_le
  cases isAuth
  · exact coin2_dyn_costs_and_zeroQ (n_red := n_red) C encT hw0 R_ext
      (fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q) m)
      hStr
      ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey)
        hR_ext_dyn).trans
        ((dynFsPrgRedZeroExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey (fsQ q) m).trans
          (ite_pos_c hcond)))
      hStCosts0.1
      ⟨rfl, rfl, rfl, by
        dsimp only [fsPrgRedZeroAtomic, compilePureTwoStageRed, prgRedZeroProg, hybFinishC]
        cases isLookaheadHop m <;> rfl⟩
  · exact coin2_dyn_costs_and_zeroQ (n_red := n_red) C encT hw0 R_ext
      (fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT (idsOf defaultIdKey defaultIdKey) (fsQ q) m)
      hStr
      ((congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) defaultIdKey defaultIdKey)
        hR_ext_dyn).trans
        ((dynFsPrgRedAuthExt_inst_fs (Pt := Pt) ℓ C encT defaultIdKey defaultIdKey (fsQ q) m).trans
          (ite_pos_c hcond)))
      hStCosts0.2
      ⟨rfl, rfl, rfl, rfl⟩

/-- Existentially-abstracted static `K.ok` & `exactXSum` bridge for `prgRedZero` and `prgRedAuth`,
hiding `prgRedZeroProg` / `prgRedAuthProg` behind opaque `sI..sF` witnesses so `whnf` in
`s2TwoStage_coinPhaseHyps_core` never unfolds `hybHandlePreC` or `hybResumeC`. -/
private theorem red2_phases_eq_of_eq {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {G : OracleSpec κ} {I : Iface S T} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out σ₀ π₀ : Ty S}
    {i₁ i₂ : Comp O I [rIn] (.prod aIn σ₀)}
    {p₁ p₂ : Comp O I [σ₀, Cd.Q] (.sum (.prod Cd.R σ₀) (.prod ch (.prod π₀ σ₀)))}
    {c₁ c₂ : Comp O I [σ₀, aOut] ch}
    {r₁ r₂ : Comp O I [σ₀, π₀, rIn2] (.prod Cd.R σ₀)}
    {o₁ o₂ : Comp O I [σ₀, Cd.Q] (.prod Cd.R σ₀)}
    {f₁ f₂ : Comp O I [σ₀, aOut, rIn2] out}
    (h : ({ σ := σ₀, π := π₀, init := i₁, handlePre := p₁, chDone := c₁,
            resume := r₁, handlePost := o₁, finish := f₁ } :
            TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) =
         { σ := σ₀, π := π₀, init := i₂, handlePre := p₂, chDone := c₂,
           resume := r₂, handlePost := o₂, finish := f₂ }) :
    i₁ = i₂ ∧ p₁ = p₂ ∧ c₁ = c₂ ∧ r₁ = r₂ ∧ o₁ = o₂ ∧ f₁ = f₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem s2TwoStage_coin_static_bridge {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey)
    (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256)
    (isAuth : Bool)
    (cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [.prod BV256 BV256] (.prod .unit (HybStT ℓ Pt)))
    (cP : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt))
        (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .bool] .unit)
    (cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool)
    (hR_ext_dyn :
      ({ σ := HybStT ℓ Pt, π := .unit,
         init := cI, handlePre := cP, chDone := cC,
         resume := cR, handlePost := cO, finish := cF } :
        TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
          (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool) =
      (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
       else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m)) :
    let hw0 := pos_of_ramWordWindow hWin
    let qF := fsQ q
    let x0 := fsOtherXMax ℓ 0 q
    let xP_t := coinXP_tight ℓ n_red q
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    ∃ (sI : Comp (atomicFsOps ℓ Pt C encT) K.padI [.prod BV256 BV256] (.prod .unit (HybStT ℓ Pt)))
      (sP : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
        (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt))
          (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
      (sC : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, .bool] .unit)
      (sR : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, .unit, .unit]
        (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
      (sO : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
        (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
      (sF : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, .bool, .unit] .bool),
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cI))) = sI ∧
       Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cP))) = sP ∧
       Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cC))) = sC ∧
       Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cR))) = sR ∧
       Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cO))) = sO ∧
       Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cF))) = sF) ∧
      (CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sI ∧
       CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sC ∧
       CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sR ∧
       CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sO ∧
       CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sF) ∧
      K.ok (fun ρ => ρ = .cons rc .nil) sI
        (fun _ y => HybHsOK ℓ maxForwardJumps qF 0 y.2.1 ∧ HybSlotOK y.2.2) x0 ∧
      (∀ k t s, PubQIn Pt ℓ w n_red t → k < qF →
        HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
        K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) sP
          (fun _ y => HybPrePost maxForwardJumps qF k t y)
          (qF * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n_red + 5000 * ℓ + 2 ^ 47))) ∧
      (∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) sC (fun _ _ => True) 0) ∧
      (∀ t pv s y, PubQIn Pt ℓ w n_red t →
        HybReachP ℓ w maxForwardJumps qF Pt t pv s →
        K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) sR
          (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qF v.1) x0) ∧
      (∀ s t,
        K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) sO
          (fun _ v => v.1 = .inl none) 0) ∧
      (∀ s b y,
        K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) sF (fun _ _ => True) 0) ∧
      (∀ k gq s, PubQIn Pt ℓ w n_red gq → k < qF →
        HybReach1 ℓ w maxForwardJumps qF Pt (k + 1) s →
        exactXSum A E EC sP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc gq) .nil)) ≤ xP_t) := by
  intro hw0 qF x0 xP_t K A E EC
  let R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
    { σ := HybStT ℓ Pt, π := .unit,
      init := cI, handlePre := cP, chDone := cC,
      resume := cR, handlePost := cO, finish := cF }
  have hmfj : maxForwardJumps = 25000 := rfl
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hm60 : m / 2 < 2 ^ 60 := by omega
  have hqR32 : qF < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  have hcond : ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1) := ⟨hℓ, hm_le⟩
  let idOf := idsOf idA idB
  let sampL := prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let queryM := prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n_red) hw0
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let P0 := prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps m
  let Pa := prgRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1 qF maxForwardJumps m
  let I_prg := (Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
  let sI := K.liftC (compilePureComp MB P0.init)
  let sP := K.liftC (compilePureComp MB P0.handlePre)
  let sC := K.liftC (compilePureComp MB P0.chDone)
  let sR := K.liftC (compilePureComp MB P0.resume)
  let sO := K.liftC (compilePureComp MB P0.handlePost)
  let sF := K.liftC (compilePureComp MB (if isAuth then Pa.finish else P0.finish))
  refine ⟨sI, sP, sC, sR, sO, sF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let liftAtom : ∀ {Γ t},
        Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t →
        Comp (atomicFsOps ℓ Pt C encT) K.padI Γ t :=
      fun c => Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) c))
    cases isAuth
    · have hInst0 : instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext =
          fsPrgRedZeroAtomic (Pt := Pt) C ℓ encT idOf qF m :=
        (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hR_ext_dyn).trans
          ((dynFsPrgRedZeroExt_inst_fs (Pt := Pt) ℓ C encT idA idB qF m).trans
            (ite_pos_c hcond))
      have ⟨hI, hP, hC, hR, hO, hF⟩ := red2_phases_eq_of_eq hInst0
      have hPh0 := coin2_lift_phases (w := w) (n := n_red) C encT idOf hw0
        P0.init P0.handlePre P0.chDone P0.resume P0.handlePost P0.finish
      exact ⟨(congrArg liftAtom hI).trans hPh0.1,
        (congrArg liftAtom hP).trans hPh0.2.1,
        (congrArg liftAtom hC).trans hPh0.2.2.1,
        (congrArg liftAtom hR).trans hPh0.2.2.2.1,
        (congrArg liftAtom hO).trans hPh0.2.2.2.2.1,
        (congrArg liftAtom hF).trans hPh0.2.2.2.2.2⟩
    · have hInst1 : instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB R_ext =
          fsPrgRedAuthAtomic (Pt := Pt) C ℓ encT idOf qF m :=
        (congrArg (instDynRed2 (pureOpLiftFs ℓ Pt C encT) idA idB) hR_ext_dyn).trans
          ((dynFsPrgRedAuthExt_inst_fs (Pt := Pt) ℓ C encT idA idB qF m).trans
            (ite_pos_c hcond))
      have ⟨hI, hP, hC, hR, hO, hF⟩ := red2_phases_eq_of_eq hInst1
      have hPh1 := coin2_lift_phases (w := w) (n := n_red) C encT idOf hw0
        Pa.init Pa.handlePre Pa.chDone Pa.resume Pa.handlePost Pa.finish
      have hPaI : K.liftC (compilePureComp MB Pa.init) = sI :=
        congrArg (fun c => K.liftC (compilePureComp MB c)) (rfl : Pa.init = P0.init)
      have hPaP : K.liftC (compilePureComp MB Pa.handlePre) = sP :=
        congrArg (fun c => K.liftC (compilePureComp MB c)) (rfl : Pa.handlePre = P0.handlePre)
      have hPaC : K.liftC (compilePureComp MB Pa.chDone) = sC :=
        congrArg (fun c => K.liftC (compilePureComp MB c)) (rfl : Pa.chDone = P0.chDone)
      have hPaR : K.liftC (compilePureComp MB Pa.resume) = sR :=
        congrArg (fun c => K.liftC (compilePureComp MB c)) (rfl : Pa.resume = P0.resume)
      have hPaO : K.liftC (compilePureComp MB Pa.handlePost) = sO :=
        congrArg (fun c => K.liftC (compilePureComp MB c)) (rfl : Pa.handlePost = P0.handlePost)
      exact ⟨(congrArg liftAtom hI).trans (hPh1.1.trans hPaI),
        (congrArg liftAtom hP).trans (hPh1.2.1.trans hPaP),
        (congrArg liftAtom hC).trans (hPh1.2.2.1.trans hPaC),
        (congrArg liftAtom hR).trans (hPh1.2.2.2.1.trans hPaR),
        (congrArg liftAtom hO).trans (hPh1.2.2.2.2.1.trans hPaO),
        (congrArg liftAtom hF).trans hPh1.2.2.2.2.2⟩
  · exact ⟨compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 P0.init,
      compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 P0.chDone,
      compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 P0.resume,
      compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 P0.handlePost,
      compOps_liftC_hyb_local (n_red := n_red) C encT idOf hw0 (if isAuth then Pa.finish else P0.finish)⟩
  · have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
    have hFitJ : Fits w (m / 2) := fits_of_lt_2pow64 hWin (by omega)
    dsimp only [sI, MB]
    change hybCompOK (Γ := [.prod (.base FSort.ss) (.base FSort.rs)]) (t := .prod .unit stTy)
      idOf K sampL queryM _
      (.bind (Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg) (Sum.inr .bool) .unit)
        (.ret (.pair .unit (.pair (initHSE .v0) (.inr (.inr (.pair (.nat (m / 2)) .v1)))))))
      _ x0
    apply hybCompOK.weaken_B
    · exact Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_bind_hyb_ok idOf K sampL queryM
        (Qa := fun _ _ => True)
        (Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_sampleBool_hyb_ok idOf K sampL queryM _)
        (Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_ret_noOpE_hyb_ok idOf K sampL queryM
          (e := .pair .unit (.pair (initHSE .v0) (.inr (.inr (.pair (.nat (m / 2)) .v1))))) rfl
          (fun _ _ _ => ⟨trivial,
            ⟨⟨⟨⟨⟨trivial, hFit0⟩, ⟨trivial, hFit0⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
              ⟨⟨trivial, trivial⟩, ⟨⟨hFit0, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩,
              ⟨hFitJ, trivial⟩⟩⟩)
          (fun ρ1 _ _ => by
            cases ρ1 with | cons b ρ0 => cases ρ0 with | cons mt _ =>
              dsimp only [HybHsOK, HybSlotOK, initHSE, mkHS, Expr.v0, Expr.v1, compilePureExpr,
                mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]
              refine ⟨⟨le_rfl, fun _ h => (by cases h), le_rfl, le_rfl,
                  fun _ h => (by cases h), le_rfl, fun _ h => (by cases h),
                  le_rfl, fun _ h => Bool.noConfusion h⟩,
                fun pm hpm => ?_⟩
              injection hpm with h1; injection h1 with h2; subst h2
              exact hm60))
    · dsimp only [x0, fsOtherXMax]; omega
  · intro k t s ht hk hs
    exact hybHandlePreC_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW
      maxForwardJumps qF k (m / 2) 0 (isLookaheadHop m) le_rfl hk hqR32 hm60 (by decide)
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_prg)
        (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
      none none
      (fun ia hno _ hia => coinSampleIdeal_ok idOf hw0 hWin hPtF hℓ hW ia hno hia)
      (fun _ h => by cases h) (fun _ h => by cases h) t ht s ⟨hs.2.1, hs.2.2⟩
  · intro s b
    dsimp only [sC, MB]
    change hybCompOK (Γ := [stTy, .bool]) (t := .unit) idOf K sampL queryM _ (.ret .unit) _ 0
    exact Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_ret_noOpE_hyb_ok idOf K sampL
      queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  · intro t pv s y _ hp
    obtain ⟨⟨uCr, rfl⟩, _, hHs, hSl⟩ := hp
    have hHsQ : HybHsOK ℓ maxForwardJumps qF qF s.1 := by simpa using hHs
    dsimp only [sR, MB]
    change hybCompOK idOf K sampL queryM _
      (corruptReceiverResumeBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (Γ := [.unit, .unit]) maxForwardJumps qF (isLookaheadHop m)) _ x0
    exact (Computational.Proofs.WordRAM.Session.FsSim2Inst.corruptReceiverResumeBody_ok
      (qep := qep) (q := q) idOf K sampL queryM hWin hℓ hW maxForwardJumps qF (isLookaheadHop m) le_rfl hqR32
      (Γ := [.unit, .unit])).conseq
      (fun ρ hρ => by subst hρ; exact ⟨hHsQ, hSl⟩)
      (fun _ v _ hv => by
        obtain ⟨⟨o, ho⟩, hsz⟩ := hv
        refine ⟨Or.inr ⟨o, ho⟩, ?_⟩
        rw [ho]
        rcases h : o with _ | ⟨⟨wA, ls⟩, ⟨wB, ⟨rv, sk⟩⟩⟩
        · trivial
        · exact hsz _ (ho.trans (by rw [h])))
      (by
        rw [hmfj]
        dsimp only [x0, fsOtherXMax, qF]; omega)
  · intro s t
    dsimp only [sO, MB]
    change hybCompOK (Γ := [stTy, ratchetQ]) (t := .prod ratchetR stTy)
      idOf K sampL queryM _ (.ret (.pair (.inl .none) .v0)) _ 0
    exact Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_ret_noOpE_hyb_ok idOf K sampL
      queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl)
  · intro s b y
    dsimp only [sF, MB]
    cases isAuth
    · change hybCompOK (Γ := [stTy, .bool, .unit]) (t := .bool) idOf K sampL queryM _
        (.ret (.ite (.bool (isLookaheadHop m)) (hsLf (.fst .v0))
          (orE (beqBoolE (hsB (.fst .v0)) .v1) (hsWin (.fst .v0))))) _ 0
      exact Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_ret_noOpE_hyb_ok idOf K sampL
        queryM rfl
        (fun _ _ _ => by
          dsimp only [orE, beqBoolE, hsLf, hsB, hsWin, Expr.v0, Expr.v1, compilePureExpr,
            mkHybMacroBundle, exprFitsW]
          repeat' first
            | exact trivial
            | refine ⟨?_, ?_⟩
            | split)
        (fun _ _ _ => trivial)
    · change hybCompOK (Γ := [stTy, .bool, .unit]) (t := .bool)
        idOf K sampL queryM _ (.ret (.var (.succ .zero))) _ 0
      exact Computational.Proofs.WordRAM.Session.FsSim2Inst.liftC_ret_noOpE_hyb_ok idOf K sampL
        queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  · intro k gq s htP hk_lt hR1
    exact coin2_static_handlePre_exactXSum_le hWin hPtF hℓ hq32 hW hm_le C encT idA idB
      k gq s htP hk_lt hR1

/-- Core parameterized `s2TwoStage_CoinPhaseHyps` proof covering both `prgRedZero` and
`prgRedAuth`, taking opaque phase computations `cI..cF` so `whnf` can never unfold `hybHandlePreC`. -/

private theorem s2TwoStage_core_phase_resume {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256)
    (cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (pI : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)] (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (pP : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))))
    (pC : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] .unit)
    (pR : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (pO : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (pF : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] .bool)
    (sR : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt))) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let B := fsCoinBijR ℓ Pt C encT w hw0
    let e := WireIso.ofBij B
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit, init := pI, handlePre := pP,
        chDone := pC, resume := pR, handlePost := pO, finish := pF }
    let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let x0 := fsOtherXMax ℓ 0 q
    let xP_t := coinXP_tight ℓ n_red q
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst x0 xP_t 0 x0 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    let qF := fsQ q
    let Q_res : CoinPhaseQSpec :=
      if qF = 0 then ⟨0, 512, 0⟩
      else ⟨RL.resume.queries (fun _ => 1) (fun _ => 0), 512, x0 / 1024⟩
    let Δ := fsRatchetDelta ℓ n_red q
    let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
    let castSnap : RAMSnapshot numRegs → RAMSnapshot numRegs := id
    let InvPost : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₂ sn =>
        fuel₂ ≤ qF ∧
        ∃ s : (HybStT ℓ Pt).denote,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ (castSnap sn) (s, x.1) ∧
          HybReach2 ℓ w Pt fuel₂ s ∧
          ∀ a ∈ (castSnap sn).touched, a < B_rc2
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    noLIdsC cR = true →
    Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0) (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cR))) = sR →
    CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sR →
    (∀ t pv s y, PubQIn Pt ℓ w n_red t →
      HybReachP ℓ w maxForwardJumps qF Pt t pv s →
      K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) sR
        (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ qF v.1) x0) →
    (∀ t pv s, PubQIn Pt ℓ w n_red t → HybReachP ℓ w maxForwardJumps qF Pt t pv s →
      ∀ y : Unit, True →
      ∀ v ∈ gsupp I_coin A (wireEval sR (.cons s (.cons pv (.cons y .nil)))),
        HybReach2 ℓ w Pt qF v.2) →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume) →
    RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 →
    Computational.Proofs.WordRAM.Session.SessionTouchedLWire.RedGenOK2HTSum
      P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_coin.Tag => g.isLeft = true) RL →
    RL.resume = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cR).renameM
              (ren4 (Γ := [RL.σ, RL.π, .unit]))))))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) →
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) →
    ∀ (gq : (FsPubG Pt ℓ).Domain), PubQIn Pt ℓ w n_red gq →
      qF ≠ 0 → ∀ (snap' : RAMSnapshot numRegs) (pv : Unit) (s' : (HybStT ℓ Pt).denote),
      InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) (.prod RL.π RL.σ)
        (qF + 1) snap' (pv, (s', (idA, idB))) →
      HybReachP ℓ w maxForwardJumps qF Pt gq pv s' →
      (∀ a ∈ snap'.touched, a < B_rc2) →
      RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.resumeP R_tight.tRes Q_res.qPrim
        (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun respBits snap₁ =>
          respBits.length ≤ sessPubAnsCap ℓ q gq ∧
          BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ :
              Σ q', (FsPubG Pt ℓ).Range q') =
            BitCodec.encode gq ++ respBits ∧
          InvPost ((idA, idB), rc) qF snap₁)
        snap' [] ∧
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
        (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
          qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
        R_tight.resumeP R_tight.tRes bPrim snap' [] ∧
      CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
        R_tight.resumeP R_tight.tRes Q_res snap' [] := by
  intro hw0 _ _ I_coin B e A E EC rIn hrIn RL P_short ccI ccP ccC ccR ccO ccF x0 xP_t rc_tight
    R_tight qF Q_res Δ B_rc2 castSnap InvPost K
    hStrR hStResEq hOps_st_R hResOK hReach_rRes hLR hCostR hGenHT hOpsRL hU_RL hWrapR hvIds
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW
  have hPA_left := coinShortAns_to_fsCoinPadA (n_red := n_red) C encT hw0 hbCap
  have hXRSum := compXBSum_exactXSum K.hfin E EC RL.resume
  have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35
      (fsCoinSampCode ℓ Pt C encT w hw0) := by
    rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hw64 A
  have hqcCanon := s2TwoStage_fsCoinQC_canonOn (n := n_red) C encT hw0 hw192 hLaw hPtEq hcapP P_short
  have hNE := shortAnsNonemptyAt_sessPrim_of_ge_1024
    (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans (hk.trans (by decide))) hbMin
  have hΔR : ccR.tD + (35 * RL.resume.cost + x0) ≤ Δ := by
    have := fsOtherXMax_zero_le ℓ n_red q
    dsimp only [ccR, fsRatchetCCR, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
  have mkQB := coin2_mkQBound (n_red := n_red) C encT hw0 bPrim hbCap
  have hXQ1024 := mul_1024_wtExtra_le_fsCoinQC_XQ C encT hw0 hw64 hbCap
  intro gq htP hqF_ne snap' pv s' hinvR hReachP htchR
  let ρ_R : Env [RL.σ, RL.π, .unit] := .cons (s', (idA, idB)) (.cons pv (.cons () .nil))
  let ρ_R_st : Env [HybStT ℓ Pt, .unit, .unit] := .cons s' (.cons pv (.cons () .nil))
  have hEnvR_st : EnvFitsW w (aEnc ℓ Pt) ρ_R_st := ⟨hReachP.2.1, trivial, trivial, trivial⟩
  have hResOK_at := hResOK gq pv s' () htP hReachP
  have hStXR : exactXSum A E EC sR ρ_R_st ≤ x0 := by
    obtain ⟨X0, hX0, hle0⟩ := compXB_le_dynX_of_fsOpB hw64 K.A K.hfin K.EC sR hOps_st_R
    exact (exactXSum_le_of_compXBSum (CompXBSum.of_compXB hX0) ρ_R_st).trans ((hle0 ρ_R_st).trans (hResOK_at.dyn ρ_R_st rfl hEnvR_st))
  let ρ_R_dyn : Env (HybStT ℓ Pt :: .unit :: .unit :: IdsT ℓ Pt :: [RL.σ, RL.π, .unit]) :=
    Env.cons s' (.cons pv (.cons () (.cons (idA, idB) ρ_R)))
  have hTrR := fsCoin_lift_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren4
    cR hStrR ρ_R_st ρ_R_dyn (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
  dsimp only at hTrR; rw [hStResEq] at hTrR
  let coreR := Comp.inlR _ (padRestC ℓ Pt fsCov)
    (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
      (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
      (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cR).renameM (ren4 (Γ := [RL.σ, RL.π, .unit])))))
  have hWr := wrap2_resume (w := w) (A := A) (E := E) (EC := EC) coreR idA idB s' pv hvIds hReachP.2.1 (hTrR.1 (hResOK_at.fits ρ_R_st rfl hEnvR_st))
  have hFitsR : compFitsW w (aEnc ℓ Pt) A RL.resume ρ_R := by rw [hWrapR]; exact hWr.1
  have hXRLe : exactXSum A E EC RL.resume ρ_R ≤ x0 := by
    rw [hWrapR, hWr.2.1]; exact hTrR.2.2.1.trans hStXR
  have hGsuppR : ∀ z ∈ gsupp I_coin A (wireEval RL.resume ρ_R),
      ∃ v ∈ gsupp I_coin A (wireEval sR ρ_R_st), z = (v.1, (v.2, (idA, idB))) := by
    intro z hz; rw [hWrapR] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrR.2.1] at hv; exact ⟨v, hv, rfl⟩
  have hQres_qPrim : Q_res.qPrim = RL.resume.queries (fun _ => 1) (fun _ => 0) := by
    dsimp only [Q_res]; rw [ite_neg_c hqF_ne]
  have hQres_bw : Q_res.bPrimWords = 512 := by dsimp only [Q_res]; rw [ite_neg_c hqF_ne]
  have hQres_wEx : Q_res.wPrimExtra = x0 / 1024 := by dsimp only [Q_res]; rw [ite_neg_c hqF_ne]
  obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_res hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
    e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_res.qPrim
    (Nat.pos_of_ne_zero hqF_ne) snap' pv (s', (idA, idB)) (fun respBits snap₁ =>
      respBits.length ≤ sessPubAnsCap ℓ q gq ∧
      BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
        BitCodec.encode gq ++ respBits ∧
      InvPost ((idA, idB), rc) qF snap₁) hNE (fun g => g.isLeft = true) hPA_left
    hU_RL.resume (by rw [hQres_qPrim]) hLR hΔR (hGenHT.resume hXRSum)
    (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXRSum hOpsRL.2.2.2.1 hU_RL.resume)
    hinvR htchR hFitsR hXRLe (coin2_wireTrue C encT hw0 _ _)
    (fun z hz => by obtain ⟨v, hv, rfl⟩ := hGsuppR z hz; exact fsRatchetRTSer_tS_ok (hResOK_at.post ρ_R_st rfl hEnvR_st v hv).2)
    (fun respBits snap₁ z hz hrb hinv₁ htch₁ => by
      obtain ⟨v, hv, rfl⟩ := hGsuppR z hz
      have htag := hResOK_at.post ρ_R_st rfl hEnvR_st v hv
      rw [hrb]
      exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap hℓ w [] gq v.1 htag.1 htag.2,
        fsRatchetRTSer_encode_sigma_eq w [] gq v.1 htag.1,
        le_rfl, v.2, hinv₁, hReach_rRes gq pv s' htP hReachP () trivial v hv, htch₁⟩)
  have hW1R : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.resume ρ_R) Q_res.qPrim :=
    hQres_qPrim ▸ wCost_wireEval_queries_one A RL.resume ρ_R
  have hWExR : WCost (fun qy y => A qy.1 qy.2 y)
      (fun qy => primCallWords w bPrim (e.toQ qy) - 512) (wireEval RL.resume ρ_R) Q_res.wPrimExtra := by
    rw [hQres_wEx]
    exact wCost_mono
      (wCost_of_compXBSum_div (I := I_coin) (A := A) (E := E)
        (sc := fsCoinSampCode ℓ Pt C encT w hw0) (qc := fsCoinQC ℓ Pt C encT w hw0 n_red)
        (mc := concreteCompMapCfmCode) (Uq := fun g => g.isLeft = true)
        (wt := fun qy => primCallWords w bPrim (e.toQ qy) - 512)
        (by decide : 0 < 1024) hXQ1024 hXRSum hU_RL.resume ρ_R)
      (Nat.div_le_div_right hXRLe)
  exact ⟨hH, hC, mkQB R_tight.resumeP R_tight.tRes snap' [] RL.resume ρ_R _ _ Q_res hQres_bw
    hU_RL.resume hOKG hW1R hWExR⟩

private theorem s2TwoStage_core_phases_post_cd_fin {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (idA idB : IdentityKey) (rc : BitVec 256 × BitVec 256)
    (cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .bool] .unit)
    (cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool)
    (pI : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)] (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (pP : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))))
    (pC : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] .unit)
    (pR : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (pO : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (pF : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] .bool)
    (sC : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [HybStT ℓ Pt, .bool] .unit)
    (sO : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (sF : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [HybStT ℓ Pt, .bool, .unit] .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let B := fsCoinBijR ℓ Pt C encT w hw0
    let e := WireIso.ofBij B
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit, init := pI, handlePre := pP,
        chDone := pC, resume := pR, handlePost := pO, finish := pF }
    let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
    let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
    let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
    let ccC := fsRatchetCCC ℓ Pt w hw0
    let ccR := fsRatchetCCR ℓ Pt w hw0 q
    let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
    let ccF := fsRatchetCCF ℓ Pt w hw0
    let x0 := fsOtherXMax ℓ 0 q
    let xP_t := coinXP_tight ℓ n_red q
    let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst x0 xP_t 0 x0 0 0
    let R_tight := compileRed2B 35 w E EC RL rc_tight
    let qF := fsQ q
    let Q_zero : CoinPhaseQSpec := ⟨0, 512, 0⟩
    let Δ := fsRatchetDelta ℓ n_red q
    let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
    let castSnap : RAMSnapshot numRegs → RAMSnapshot numRegs := id
    let InvPre : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₁ sn =>
        fuel₁ ≤ qF ∧
        ∃ s : (HybStT ℓ Pt).denote,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁ + qF + 1) (castSnap sn) (s, x.1) ∧
          HybReach1 ℓ w maxForwardJumps qF Pt fuel₁ s ∧
          ∀ a ∈ (castSnap sn).touched, a < B_rc2
    let InvPost : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
      fun x fuel₂ sn =>
        fuel₂ ≤ qF ∧
        ∃ s : (HybStT ℓ Pt).denote,
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ (castSnap sn) (s, x.1) ∧
          HybReach2 ℓ w Pt fuel₂ s ∧
          ∀ a ∈ (castSnap sn).touched, a < B_rc2
    let InvFin : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → RAMSnapshot numRegs → Prop :=
      fun x sn =>
        ∃ (k : ℕ) (s : (HybStT ℓ Pt).denote),
          k ≤ qF ∧
          InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k (castSnap sn) (s, x.1) ∧
          ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s ∧
          ∀ a ∈ (castSnap sn).touched, a < B_rc2
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    noLIdsC cC = true → noLIdsC cO = true → noLIdsC cF = true →
    Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0) (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cC))) = sC →
    Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0) (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cO))) = sO →
    Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0) (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB cF))) = sF →
    CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sC →
    CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sO →
    CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) sF →
    (∀ s b, K.ok (fun ρ => ρ = .cons s (.cons b .nil)) sC (fun _ _ => True) 0) →
    (∀ s t, K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) sO
      (fun _ v => v.1 = .inl none) 0) →
    (∀ s b y, K.ok (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) sF (fun _ _ => True) 0) →
    (∀ n s, n < qF → HybReach2 ℓ w Pt (n + 1) s → ∀ t, PubQIn Pt ℓ w n_red t →
      ∀ v ∈ gsupp I_coin A (wireEval sO (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))),
        HybReach2 ℓ w Pt n v.2) →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) →
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish) →
    (RL.chDone.cost ≤ 100 ∧ RL.handlePost.cost ≤ 150 ∧ RL.finish.cost ≤ 550) →
    RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 →
    RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 →
    RL.finish.queries (fun _ => 1) (fun _ => 0) = 0 →
    Computational.Proofs.WordRAM.Session.SessionTouchedLWire.RedGenOK2HTSum
      P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_coin.Tag => g.isLeft = true) RL →
    RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cC).renameM (ren3 (Γ := [RL.σ, .bool])))))))) →
    RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
      (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cO).renameM
              (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]))))))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) →
    RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
      (Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0)
            ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cF).renameM
              (ren4 (Γ := [RL.σ, .bool, .unit]))))))))) →
    ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) →
    (∀ (fuel₂' : ℕ) (snap : RAMSnapshot numRegs),
      InvPost ((idA, idB), rc) (fuel₂' + 1) snap →
      ∀ gq : (FsPubG Pt ℓ).Domain, sessPubQPred ℓ n_red gq →
        (BitCodec.encode gq).length ≤ sessQueryMaxPub ℓ n_red →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.handlePostP R_tight.tPost Q_zero.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq outBits⟩ :
                Σ q', (FsPubG Pt ℓ).Range q') =
              BitCodec.encode gq ++ outBits ∧
            InvPost ((idA, idB), rc) fuel₂' snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
          (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
            qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
          R_tight.handlePostP R_tight.tPost bPrim snap (BitCodec.encode gq) ∧
        CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
          R_tight.handlePostP R_tight.tPost Q_zero snap (BitCodec.encode gq)) ∧
    (∀ (fuel₁ : ℕ) (snap : RAMSnapshot numRegs),
      InvPre ((idA, idB), rc) fuel₁ snap →
      ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.chDoneP R_tight.tCD Q_zero.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ snap' => InvFin ((idA, idB), rc) snap') snap [b] ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
          (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
            qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
          R_tight.chDoneP R_tight.tCD bPrim snap [b] ∧
        CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
          R_tight.chDoneP R_tight.tCD Q_zero snap [b]) ∧
    (∀ (snap : RAMSnapshot numRegs),
      InvFin ((idA, idB), rc) snap →
      ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.finishP R_tight.tFin Q_zero.qPrim
          (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap [b] ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
          (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
            qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
          R_tight.finishP R_tight.tFin bPrim snap [b] ∧
        CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
          R_tight.finishP R_tight.tFin Q_zero snap [b]) := by
  intro hw0 _ _ I_coin B e A E EC rIn hrIn RL P_short ccI ccP ccC ccR ccO ccF x0 xP_t rc_tight
    R_tight qF Q_zero Δ B_rc2 castSnap InvPre InvPost InvFin K
    hStrC hStrO hStrF hStCDEq hStPostEq hStFinEq hOps_st_C hOps_st_O hOps_st_F
    hCDOK hPostOK hFinOK0 hReach_rPost hLC hLO hLF hCostCOF hZeroQ_C hZeroQ_O hZeroQ_F
    hGenHT hOpsRL hU_RL hWrapC hWrapO hWrapF hvIds
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP := fits_fsPrimAnsCap hWin hℓ hW
  have hPA_left := coinShortAns_to_fsCoinPadA (n_red := n_red) C encT hw0 hbCap
  have hXCSum := compXBSum_exactXSum K.hfin E EC RL.chDone
  have hXOSum := compXBSum_exactXSum K.hfin E EC RL.handlePost
  have hXFSum := compXBSum_exactXSum K.hfin E EC RL.finish
  have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35
      (fsCoinSampCode ℓ Pt C encT w hw0) := by
    rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hw64 A
  have hqcCanon := s2TwoStage_fsCoinQC_canonOn (n := n_red) C encT hw0 hw192 hLaw hPtEq hcapP P_short
  have hNE := shortAnsNonemptyAt_sessPrim_of_ge_1024
    (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans (hk.trans (by decide))) hbMin
  have hΔC : ccC.tD + (35 * RL.chDone.cost + 0) ≤ Δ := by
    have := hCostCOF.1; dsimp only [ccC, fsRatchetCCC, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
  have hΔO : ccO.tD + (35 * RL.handlePost.cost + 0) ≤ Δ := by
    have := hCostCOF.2.1; dsimp only [ccO, fsRatchetCCO, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
  have hΔF : ccF.tD + (35 * RL.finish.cost + 0) ≤ Δ := by
    have := hCostCOF.2.2; dsimp only [ccF, fsRatchetCCF, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
  have hQok := coin2_hQok (Pt := Pt) hWin hℓ hW
  have mkQB := coin2_mkQBound (n_red := n_red) C encT hw0 bPrim hbCap
  have hOK_x : ∀ {Γ' t' P' Q' B'} (cm : Comp (atomicFsOps ℓ Pt C encT) K.padI Γ' t'),
      CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cm →
      K.ok P' cm Q' B' → ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exactXSum A E EC cm ρ ≤ B' := by
    intro _ _ _ _ _ cm hOps hok ρ hP hρ
    obtain ⟨X0, hX0, hle0⟩ := compXB_le_dynX_of_fsOpB hw64 K.A K.hfin K.EC cm hOps
    exact (exactXSum_le_of_compXBSum (CompXBSum.of_compXB hX0) ρ).trans ((hle0 ρ).trans (hok.dyn ρ hP hρ))
  refine ⟨?_, ?_, ?_⟩
  · rintro fuel₂' snap ⟨_, s, hinv, hR2, htch⟩ gq htQ _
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
    have hTrO := fsCoin_lift_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren3
      cO hStrO ρ_O_st ρ_O_dyn (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
    dsimp only at hTrO; rw [hStPostEq] at hTrO
    let coreO := Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cO).renameM (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])))))
    have hWr := wrap2_handlePost (w := w) (A := A) (E := E) (EC := EC) coreO idA idB s qv hvIds hR2 hqv_fit (hTrO.1 (hPostOK_at.fits ρ_O_st rfl hEnvO_st))
    have hFitsO : compFitsW w (aEnc ℓ Pt) A RL.handlePost ρ_O := by rw [hWrapO]; exact hWr.1
    have hXOLe : exactXSum A E EC RL.handlePost ρ_O ≤ 0 := by
      rw [hWrapO, hWr.2.1]; exact hTrO.2.2.1.trans (hOK_x sO hOps_st_O hPostOK_at ρ_O_st rfl hEnvO_st)
    have hGsuppO : ∀ z ∈ gsupp I_coin A (wireEval RL.handlePost ρ_O),
        ∃ v ∈ gsupp I_coin A (wireEval sO ρ_O_st), z = (v.1, (v.2, (idA, idB))) := by
      intro z hz; rw [hWrapO] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrO.2.1] at hv; exact ⟨v, hv, rfl⟩
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_post hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
      e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_zero.qPrim
      fuel₂' hk_lt snap (s, (idA, idB)) gq htQ (fun outBits snap' =>
        outBits.length ≤ sessPubAnsCap ℓ q gq ∧
        BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq outBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
          BitCodec.encode gq ++ outBits ∧
        InvPost ((idA, idB), rc) fuel₂' snap') hNE (fun g => g.isLeft = true) hPA_left
      hU_RL.handlePost (by rw [hZeroQ_O]) hLO hΔO (hGenHT.handlePost hXOSum)
      (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXOSum hOpsRL.2.2.2.2.1 hU_RL.handlePost)
      hQok hinv htch hFitsO hXOLe (coin2_wireTrue C encT hw0 _ _)
      (fun z hz => by
        obtain ⟨v, hv, rfl⟩ := hGsuppO z hz
        rw [hPostOK_at.post ρ_O_st rfl hEnvO_st v hv]
        exact fsRatchetRTSer_tS_ok (q := q) (r := .inl none) trivial)
      (fun outBits snap' z hz hob hinv' htch' => by
        obtain ⟨v, hv, rfl⟩ := hGsuppO z hz
        have hv1 : v.1 = .inl none := hPostOK_at.post ρ_O_st rfl hEnvO_st v hv
        rw [hob, hv1]
        exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap hℓ w [] gq (.inl none) (Or.inl rfl) trivial,
          fsRatchetRTSer_encode_sigma_eq w [] gq (.inl none) (Or.inl rfl),
          by omega, v.2, hinv', hReach_rPost fuel₂' s hk_lt hR2 gq htP v hv, htch'⟩)
    have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.handlePost ρ_O) 0 :=
      hZeroQ_O ▸ wCost_wireEval_queries_one A RL.handlePost ρ_O
    exact ⟨hH, hC, mkQB R_tight.handlePostP R_tight.tPost snap (BitCodec.encode gq) RL.handlePost ρ_O
      _ _ Q_zero rfl hU_RL.handlePost hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
  · rintro fuel₁ snap ⟨hfuel1, s, hinv, hR1, htch⟩ b
    let ρ_C : Env [RL.σ, .bool] := .cons (s, (idA, idB)) (.cons b .nil)
    let ρ_C_st : Env [HybStT ℓ Pt, .bool] := .cons s (.cons b .nil)
    have hEnvC_st : EnvFitsW w (aEnc ℓ Pt) ρ_C_st := ⟨hR1.1, trivial, trivial⟩
    let ρ_C_dyn : Env (HybStT ℓ Pt :: .bool :: IdsT ℓ Pt :: [RL.σ, .bool]) := Env.cons s (.cons b (.cons (idA, idB) ρ_C))
    have hTrC := fsCoin_lift_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren3
      cC hStrC ρ_C_st ρ_C_dyn (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
    dsimp only at hTrC; rw [hStCDEq] at hTrC
    let coreC := Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cC).renameM (ren3 (Γ := [RL.σ, .bool])))))
    have hWr := wrap2_chDone (w := w) (A := A) (E := E) (EC := EC) coreC idA idB s b hvIds hR1.1 (hTrC.1 ((hCDOK s b).fits ρ_C_st rfl hEnvC_st))
    have hFitsC : compFitsW w (aEnc ℓ Pt) A RL.chDone ρ_C := by rw [hWrapC]; exact hWr.1
    have hXCLe : exactXSum A E EC RL.chDone ρ_C ≤ 0 := by
      rw [hWrapC, hWr.2]; exact hTrC.2.2.1.trans (hOK_x sC hOps_st_C (hCDOK s b) ρ_C_st rfl hEnvC_st)
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_cd hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
      e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_zero.qPrim
      fuel₁ hfuel1 snap (s, (idA, idB)) b (fun _ snap' => InvFin ((idA, idB), rc) snap') hNE (fun g => g.isLeft = true) hPA_left
      hU_RL.chDone (by rw [hZeroQ_C]) hLC hΔC (hGenHT.chDone hXCSum)
      (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXCSum hOpsRL.2.2.1 hU_RL.chDone)
      hinv htch hFitsC hXCLe (coin2_wireTrue C encT hw0 _ _)
      (fun _ snap' hinv' htch' => ⟨qF, s, le_rfl, hinv', hR1.1, htch'⟩)
    have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.chDone ρ_C) 0 :=
      hZeroQ_C ▸ wCost_wireEval_queries_one A RL.chDone ρ_C
    exact ⟨hH, hC, mkQB R_tight.chDoneP R_tight.tCD snap [b] RL.chDone ρ_C
      _ _ Q_zero rfl hU_RL.chDone hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
  · rintro snap ⟨k, s, hk, hinv, hs_fit, htch⟩ b
    let ρ_F : Env [RL.σ, .bool, .unit] := .cons (s, (idA, idB)) (.cons b (.cons () .nil))
    let ρ_F_st : Env [HybStT ℓ Pt, .bool, .unit] := .cons s (.cons b (.cons () .nil))
    have hEnvF_st : EnvFitsW w (aEnc ℓ Pt) ρ_F_st := ⟨hs_fit, trivial, trivial, trivial⟩
    let ρ_F_dyn : Env (HybStT ℓ Pt :: .bool :: .unit :: IdsT ℓ Pt :: [RL.σ, .bool, .unit]) :=
      Env.cons s (.cons b (.cons () (.cons (idA, idB) ρ_F)))
    have hTrF := fsCoin_lift_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren4
      cF hStrF ρ_F_st ρ_F_dyn (fun _ v => by rcases v with _ | _ | _ | _ | v <;> first | rfl | nomatch v)
    dsimp only at hTrF; rw [hStFinEq] at hTrF
    let coreF := Comp.inlR _ (padRestC ℓ Pt fsCov)
      (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
        (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cF).renameM (ren4 (Γ := [RL.σ, .bool, .unit])))))
    have hWr := wrap2_finish (w := w) (A := A) (E := E) (EC := EC) coreF idA idB s b hvIds hs_fit (hTrF.1 ((hFinOK0 s b ()).fits ρ_F_st rfl hEnvF_st))
    have hFitsF : compFitsW w (aEnc ℓ Pt) A RL.finish ρ_F := by rw [hWrapF]; exact hWr.1
    have hXFLe : exactXSum A E EC RL.finish ρ_F ≤ 0 := by
      rw [hWrapF, hWr.2]; exact hTrF.2.2.1.trans (hOK_x sF hOps_st_F (hFinOK0 s b ()) ρ_F_st rfl hEnvF_st)
    obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_fin hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
      e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_zero.qPrim
      k hk snap (s, (idA, idB)) b hNE (fun g => g.isLeft = true) hPA_left
      hU_RL.finish (by rw [hZeroQ_F]) hLF hΔF (hGenHT.finish hXFSum)
      (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXFSum hOpsRL.2.2.2.2.2 hU_RL.finish)
      hinv htch hFitsF hXFLe (coin2_wireTrue C encT hw0 _ _)
    have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.finish ρ_F) 0 :=
      hZeroQ_F ▸ wCost_wireEval_queries_one A RL.finish ρ_F
    exact ⟨hH, hC, mkQB R_tight.finishP R_tight.tFin snap [b] RL.finish ρ_F
      _ _ Q_zero rfl hU_RL.finish hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩

private theorem s2TwoStage_coinPhaseHyps_core_body {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (isAuth : Bool)
    (cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [.prod BV256 BV256] (.prod .unit (HybStT ℓ Pt)))
    (cP : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt))
            (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .bool] .unit)
    (cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool)
    (hR_ext_dyn :
      ({ σ := HybStT ℓ Pt, π := .unit,
         init := cI, handlePre := cP, chDone := cC,
         resume := cR, handlePost := cO, finish := cF } :
        TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
          (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool) =
      (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
       else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m))
    (pI : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)] (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (pP : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt)))
            (.prod .unit (.prod .unit (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))))
    (pC : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool] .unit)
    (pR : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (pO : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (.prod (HybStT ℓ Pt) (IdsT ℓ Pt))))
    (pF : Comp (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w (pos_of_ramWordWindow hWin))
      [.prod (HybStT ℓ Pt) (IdsT ℓ Pt), .bool, .unit] .bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
    let B := fsCoinBijR ℓ Pt C encT w hw0
    let e := WireIso.ofBij B
    let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
    let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
    let hrIn : rIn.NoTbl := adm_noTbl rIn rfl
    let R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
        (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
      { σ := HybStT ℓ Pt, π := .unit,
        init := cI, handlePre := cP, chDone := cC,
        resume := cR, handlePost := cO, finish := cF }
    let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ)
        (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
      { σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit, init := pI, handlePre := pP,
        chDone := pC, resume := pR, handlePost := pO, finish := pF }
    let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
    ExtCoin2Structural R_ext →
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePre) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.chDone) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.resume) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.handlePost) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC RL.finish)) →
    ((RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧
      RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
      RL.chDone.cost ≤ 100 ∧
      RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
      RL.handlePost.cost ≤ 150 ∧
      RL.finish.cost ≤ 550) ∧
     (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      RL.finish.queries (fun _ => 1) (fun _ => 0) = 0)) →
    Computational.Proofs.WordRAM.Session.SessionTouchedLWire.RedGenOK2HTSum
      P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL →
    Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL →
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2
      (fun g : I_coin.Tag => g.isLeft = true) RL →
    (RL.init = .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
        (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cI).renameM
                (ren2 (Γ := [rIn]))))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2))))) ∧
     RL.handlePre = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cP).renameM
                (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]))))))
          (.caseSum (.var .zero)
            (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
            (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4))))))))) ∧
     RL.chDone = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cC).renameM
                (ren3 (Γ := [RL.σ, .bool])))))))) ∧
     RL.resume = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cR).renameM
                (ren4 (Γ := [RL.σ, RL.π, .unit]))))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4))))))) ∧
     RL.handlePost = .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
        (.bind (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cO).renameM
                (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q]))))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) ∧
     RL.finish = .bind (.ret (.snd .v0)) (.bind (.ret .v3) (.bind (.ret .v3) (.bind (.ret (.fst .v3))
        (Comp.inlR _ (padRestC ℓ Pt fsCov)
          (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
            (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
            (reSampC (fsSampFn ℓ Pt w hw0)
              ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cF).renameM
                (ren4 (Γ := [RL.σ, .bool, .unit])))))))))) →
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      (compileRed2B 35 w E EC RL
        (nativeRC2 E EC RL
          (fsRatchetCCI ℓ Pt rIn hrIn w hw0)
          (fsRatchetCCP ℓ Pt w hw0 n_red q)
          (fsRatchetCCC ℓ Pt w hw0)
          (fsRatchetCCR ℓ Pt w hw0 q)
          (fsRatchetCCO ℓ Pt w hw0 n_red q)
          (fsRatchetCCF ℓ Pt w hw0)
          (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
          (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)
          (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)))
      bPrim := by
  intro hw0 _ _ I_coin B e A E EC rIn hrIn R_ext RL P_short
  rintro hStr ⟨hLI, hLP, hLC, hLR, hLO, hLF⟩ ⟨hDynCost, hZeroQ⟩ hGenHT hOpsRL hU_RL hWrapP
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hW
  have hPA_left : ∀ g x' y', g.isLeft = true → P_short ⟨g, x'⟩ y' → A g x' y' :=
    coinShortAns_to_fsCoinPadA C encT hw0 hbCap
  let ccI := fsRatchetCCI ℓ Pt rIn hrIn w hw0
  let ccP := fsRatchetCCP ℓ Pt w hw0 n_red q
  let ccC := fsRatchetCCC ℓ Pt w hw0
  let ccR := fsRatchetCCR ℓ Pt w hw0 q
  let ccO := fsRatchetCCO ℓ Pt w hw0 n_red q
  let ccF := fsRatchetCCF ℓ Pt w hw0
  let xM := fsOtherXMax ℓ n_red q
  let x0 := fsOtherXMax ℓ 0 q
  let xP_t := coinXP_tight ℓ n_red q
  let rc_orig := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM
  let rc_tight := nativeRC2 E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst x0 xP_t 0 x0 0 0
  let R_tight := compileRed2B 35 w E EC RL rc_tight
  have hRC_all := nativeRC2_compilePhase_and_fuel (w := w) E EC RL ccI ccP ccC ccR ccO ccF
    (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst x0 xP_t 0 x0 0 0 xM xM xM xM xM xM
    (fsOtherXMax_zero_le ℓ n_red q) (coinXP_tight_le_fsOtherXMax ℓ n_red q)
    (Nat.zero_le _) (fsOtherXMax_zero_le ℓ n_red q) (Nat.zero_le _) (Nat.zero_le _)
  let R_orig := compileRed2B 35 w E EC RL rc_orig
  have hR_orig_eq : R_orig =
      { r := numRegs,
        initP := R_tight.initP, handlePreP := R_tight.handlePreP,
        chDoneP := R_tight.chDoneP, resumeP := R_tight.resumeP,
        handlePostP := R_tight.handlePostP, finishP := R_tight.finishP,
        tInit := R_orig.tInit, tPre := R_orig.tPre, tCD := R_orig.tCD,
        tRes := R_orig.tRes, tPost := R_orig.tPost, tFin := R_orig.tFin,
        tPreK := R_orig.tPreK, tPostK := R_orig.tPostK } :=
    compileRed2B_nativeRC2_eq_mk w E EC RL ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst xM xM xM xM xM xM x0 xP_t 0 x0 0 0
  refine s2TwoStage_CoinPhaseHyps_of_eq bPrim hR_orig_eq ?_
  -- Fuel and `CoinPhaseQSpec` witnesses:
  let qF := fsQ q
  let c_map := fsRatchetCostBudgetN qF (qep + 1)
  let Q_zero : CoinPhaseQSpec := ⟨0, 512, 0⟩
  let Q_pre : CoinPhaseQSpec := ⟨RL.handlePre.queries (fun _ => 1) (fun _ => 0), 512, xP_t / 1024⟩
  let Q_res : CoinPhaseQSpec :=
    if qF = 0 then ⟨0, 512, 0⟩
    else ⟨RL.resume.queries (fun _ => 1) (fun _ => 0), 512, x0 / 1024⟩
  let Δ := fsRatchetDelta ℓ n_red q
  let B_rc2 := Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + fsOtherTS ℓ q
  have hBank : B_rc2 ≤ bankSz w := fsRatchetDelta_four_lt_bankSz hWin hℓ hW
  have hWH : Fits w B_rc2 := by
    refine fits_mono (fits_hmax_fsRatchetDelta hWin hℓ hW (le_rfl : fsOtherTS ℓ q ≤ fsOtherTS ℓ q)) ?_
    have hqF_le : qF ≤ q + 2 := Nat.min_le_right _ _
    dsimp only [B_rc2, Hmax]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right Δ (by omega)) _) _
  have hts0 : 2 ^ 16 ≤ fsOtherTS ℓ q := by dsimp only [fsOtherTS]; omega
  have hWH_16 : Fits w (Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16) :=
    fits_mono hWH (by dsimp only [B_rc2]; omega)
  have hB_16 : Hmax (fsHB ℓ n_red) Δ (qF + qF + 1) + 2 ^ 16 ≤ B_rc2 := by
    dsimp only [B_rc2]; omega
  -- `RL.σ = .prod (HybStT ℓ Pt) (IdsT ℓ Pt)` and `RL.π = .unit` hold definitionally (`rfl`)!
  let castSnap : RAMSnapshot numRegs → RAMSnapshot numRegs := id
  let InvPre : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
    fun x fuel₁ sn =>
      fuel₁ ≤ qF ∧
      ∃ s : (HybStT ℓ Pt).denote,
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ (fuel₁ + qF + 1) (castSnap sn) (s, x.1) ∧
        HybReach1 ℓ w maxForwardJumps qF Pt fuel₁ s ∧
        ∀ a ∈ (castSnap sn).touched, a < B_rc2
  let InvPost : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → ℕ → RAMSnapshot numRegs → Prop :=
    fun x fuel₂ sn =>
      fuel₂ ≤ qF ∧
      ∃ s : (HybStT ℓ Pt).denote,
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ fuel₂ (castSnap sn) (s, x.1) ∧
        HybReach2 ℓ w Pt fuel₂ s ∧
        ∀ a ∈ (castSnap sn).touched, a < B_rc2
  let InvFin : ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256)) → RAMSnapshot numRegs → Prop :=
    fun x sn =>
      ∃ (k : ℕ) (s : (HybStT ℓ Pt).denote),
        k ≤ qF ∧
        InvN w (aEnc ℓ Pt) (fsHB ℓ n_red) Δ (qF + qF + 1) RL.σ k (castSnap sn) (s, x.1) ∧
        ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s ∧
        ∀ a ∈ (castSnap sn).touched, a < B_rc2
  -- Witness the existential in `s2TwoStage_CoinPhaseHyps`:
  dsimp only [s2TwoStage_CoinPhaseHyps]
  refine ⟨R_tight.tInit, R_tight.tPre, R_tight.tRes, R_tight.tPost, R_tight.tCD, R_tight.tFin,
    Q_zero, Q_pre, Q_res, Q_zero, Q_zero, Q_zero,
    InvPre, InvPost, InvFin,
    hRC_all.2.1.1,
    fun gq _ _ => hRC_all.2.1.2.1 gq,
    hRC_all.2.1.2.2.1,
    fun gq _ _ => hRC_all.2.1.2.2.2.1 gq,
    hRC_all.2.1.2.2.2.2.1,
    hRC_all.2.1.2.2.2.2.2,
    ?_, ?_, le_rfl, le_rfl, (by dsimp only [Q_res]; split_ifs <;> exact le_rfl),
    le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  · -- `tInit + qF * tPre + tRes + qF * tPost + tCD + tFin ≤ sessPhaseTimePrg2`:
    have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
    obtain ⟨htI0, htP0, htC0, htR0, htO0, htF0⟩ := hRC_all.2.2
    have htI := fuel_bound_subst htI0 hDynCost.1
    have htP := fuel_bound_subst htP0 hDynCost.2.1
    have htC := fuel_bound_subst htC0 hDynCost.2.2.1
    have htR := fuel_bound_subst htR0 hDynCost.2.2.2.1
    have htO := fuel_bound_subst htO0 hDynCost.2.2.2.2.1
    have htF := fuel_bound_subst htF0 hDynCost.2.2.2.2.2
    have hccI_t : ccI.tD = 2 ^ 20 ∧ ccI.tS = 2 ^ 16 := ⟨rfl, rfl⟩
    have hccP_t : ccP.tD = fsOtherTD ℓ n_red ∧ ccP.tS = fsOtherTS ℓ q := ⟨rfl, rfl⟩
    have hccC_t : ccC.tD = 2 ^ 20 ∧ ccC.tS = 2 ^ 16 := ⟨rfl, rfl⟩
    have hccR_t : ccR.tD = 2 ^ 20 ∧ ccR.tS = fsOtherTS ℓ q := ⟨rfl, rfl⟩
    have hccO_t : ccO.tD = fsOtherTD ℓ n_red ∧ ccO.tS = fsOtherTS ℓ q := ⟨rfl, rfl⟩
    have hccF_t : ccF.tD = 2 ^ 20 ∧ ccF.tS = 2 ^ 16 := ⟨rfl, rfl⟩
    rw [hccI_t.1, hccI_t.2] at htI
    rw [hccP_t.1, hccP_t.2] at htP
    rw [hccC_t.1, hccC_t.2] at htC
    rw [hccR_t.1, hccR_t.2] at htR
    rw [hccO_t.1, hccO_t.2] at htO
    rw [hccF_t.1, hccF_t.2] at htF
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add htI (Nat.mul_le_mul_left (fsQ q) htP)) htR)
      (Nat.mul_le_mul_left (fsQ q) htO)) htC) htF).trans ?_
    dsimp only [x0, xP_t, coinXP_tight, fsOtherTD, fsOtherTS, fsOtherXMax,
      sessQueryMaxPub, sessPhaseTimePrg2]
    generalize fsRatchetCostBudgetN (fsQ q) (qep + 1) = cm_val
    generalize fsQ q = qF0 at hfsQ ⊢
    have hq2 : qF0 ^ 2 ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hq1 : qF0 + 1 ≤ (q + 3) ^ 2 := by clear * - hfsQ; nlinarith
    have hql : qF0 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ hfsQ
    have h2l : 2 * ℓ ≤ (q + 2) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    clear * - hfsQ hq2 hq1 hql h2l
    nlinarith
  · -- `qPrim` sum `≤ c_map`:
    have hqP_le : RL.handlePre.queries (fun _ => 1) (fun _ => 0) ≤ 5 * (60000000 + 2000 * fsQ q) + 50 :=
      (comp_queries_one_le_cost RL.handlePre).trans hDynCost.2.1
    have hqR_le : RL.resume.queries (fun _ => 1) (fun _ => 0) ≤ 5 * (20000 + 12000000 * fsQ q) + 50 :=
      (comp_queries_one_le_cost RL.resume).trans hDynCost.2.2.2.1
    have hmfj : maxForwardJumps = 25000 := rfl
    have hlog : 1 ≤ Nat.log 2 (qep + 1) + 1 := by omega
    dsimp only [Q_zero, Q_pre, Q_res, qF]
    generalize RL.handlePre.queries (fun _ => 1) (fun _ => 0) = qP_n at hqP_le ⊢
    generalize RL.resume.queries (fun _ => 1) (fun _ => 0) = qR_n at hqR_le ⊢
    rcases Nat.eq_zero_or_pos (fsQ q) with hq0 | hqPos
    · simp only [hq0, ↓reduceIte]; omega
    · dsimp only [fsRatchetCostBudgetN, ratchetCostBudgetN]
      simp only [Nat.ne_of_gt hqPos, ↓reduceIte]
      rw [hmfj]
      generalize fsQ q = qF0 at hqPos hqP_le hqR_le ⊢
      generalize Nat.log 2 (qep + 1) + 1 = lg at hlog ⊢
      have hmulP : qF0 * qP_n ≤ qF0 * (5 * (60000000 + 2000 * qF0) + 50) :=
        Nat.mul_le_mul_left _ hqP_le
      clear * - hqPos hqP_le hqR_le hlog hmulP
      refine le_min ?_ ?_
      · have hbase : 2 ^ 12 * (qF0 + 1) ^ 2 * 25001 ≤
            2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · have hbase : 2 ^ 15 * (qF0 + 1) * 25001 ≤
            2 ^ 15 * (qF0 + 1) * (25000 + lg) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
  · -- `wPrimExtra` sum `≤ 64 * c_map + 4 * (qF + 1) * (n_red + 1)`:
    have hmfj : maxForwardJumps = 25000 := rfl
    have hlog : 1 ≤ Nat.log 2 (qep + 1) + 1 := by omega
    dsimp only [Q_zero, Q_pre, Q_res, qF]
    generalize RL.resume.queries (fun _ => 1) (fun _ => 0) = qR_n
    rcases Nat.eq_zero_or_pos (fsQ q) with hq0 | hqPos
    · simp only [hq0, ↓reduceIte]; omega
    · simp only [Nat.ne_of_gt hqPos, ↓reduceIte]
      have hxP_div : xP_t / 1024 ≤ fsQ q * 2 ^ 20 + 2 * n_red + 1350000000 := by
        dsimp only [xP_t, coinXP_tight, sessQueryMaxPub,
          Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxPub]
        omega
      have hx0_div : x0 / 1024 ≤ 2 ^ 27 * (fsQ q + 1) + 2100000000 := by
        dsimp only [x0, fsOtherXMax]; omega
      have hmulP := Nat.mul_le_mul_left (fsQ q) hxP_div
      have h64 : 2 ^ 20 * (fsQ q + 1) ^ 2 + 2000000000 * (fsQ q + 1) ≤
          64 * fsRatchetCostBudgetN (fsQ q) (qep + 1) := by
        dsimp only [fsRatchetCostBudgetN, ratchetCostBudgetN]
        rw [hmfj]
        generalize fsQ q = qF0
        generalize Nat.log 2 (qep + 1) + 1 = lg at hlog ⊢
        clear * - hlog
        have hsq : qF0 + 1 ≤ (qF0 + 1) ^ 2 := by nlinarith
        rcases le_total
          (2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg))
          (2 ^ 14 * (qF0 + 1) ^ 2 + 2 ^ 15 * (qF0 + 1) * (25000 + lg))
          with hm1 | hm2
        · rw [min_eq_left hm1]
          have h1 : 2 ^ 12 * (qF0 + 1) ^ 2 * 25001 ≤
              2 ^ 12 * (qF0 + 1) ^ 2 * (25000 + lg) :=
            Nat.mul_le_mul_left _ (by omega)
          nlinarith
        · rw [min_eq_right hm2]
          have h2 : 2 ^ 15 * (qF0 + 1) * 25001 ≤
              2 ^ 15 * (qF0 + 1) * (25000 + lg) :=
            Nat.mul_le_mul_left _ (by omega)
          nlinarith
      generalize xP_t / 1024 = xPd at hxP_div hmulP ⊢
      generalize x0 / 1024 = x0d at hx0_div ⊢
      generalize fsRatchetCostBudgetN (fsQ q) (qep + 1) = cm_val at h64 ⊢
      generalize fsQ q = qF0 at hqPos hxP_div hx0_div hmulP h64 ⊢
      clear * - hqPos hxP_div hx0_div hmulP h64
      nlinarith
  · -- Per-input 6-phase execution obligations:
    change ∀ x : (IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256),
      (BitCodec.encode x).length ≤ 4096 → _
    intro x hx_len
    rcases x with ⟨⟨idA, idB⟩, rc⟩
    let K := coinLiftKit ℓ Pt C encT w hw0 n_red
    obtain ⟨hvIds, hrc_fit, hvf_x, hlay_x, htd_x, hin_x⟩ := coin2_val_rIn (Pt := Pt) hWin hℓ hW idA idB rc hx_len
    obtain ⟨sI, sP, sC, sR, sO, sF,
        ⟨hStInitEq, hStPreEq, hStCDEq, hStResEq, hStPostEq, hStFinEq⟩,
        hOps_st, hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK0, hStXP_fn⟩ :=
      s2TwoStage_coin_static_bridge hWin hPtF hℓ hq32 hW hm_le C encT idA idB rc isAuth cI cP cC cR cO cF hR_ext_dyn
    have hReach := hyb_reachOK2QYT (qep := qep) (q := q) K hWin hℓ hW hrc_fit
      sI sP sC sR sO sF _ hInitOK hPreOK hResOK (fun _ t s _ _ _ => hPostOK s t)
    have hXISum := compXBSum_exactXSum K.hfin E EC RL.init
    have hXPSum := compXBSum_exactXSum K.hfin E EC RL.handlePre
    have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
        (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35
        (fsCoinSampCode ℓ Pt C encT w hw0) := by
      rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hw64 A
    have hqcCanon := s2TwoStage_fsCoinQC_canonOn (n := n_red) C encT hw0 hw192 hLaw hPtEq hcapP P_short
    have hNE := shortAnsNonemptyAt_sessPrim_of_ge_1024
      (by obtain ⟨k, hk, hp⟩ := hPtF; exact fun p => (hp p).le.trans (hk.trans (by decide))) hbMin
    have hΔI : ccI.tD + (35 * RL.init.cost + x0) ≤ Δ := by
      have := hDynCost.1; have := fsOtherXMax_zero_le ℓ n_red q
      dsimp only [ccI, fsRatchetCCI, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hΔP : ccP.tD + (35 * RL.handlePre.cost + xP_t) + 2 ≤ Δ := by
      have := hDynCost.2.1; have := coinXP_tight_le_fsOtherXMax ℓ n_red q
      dsimp only [ccP, fsRatchetCCP, singlePhaseCodecCode, Δ, fsRatchetDelta, fsOtherTD]; omega
    have hQok := coin2_hQok (Pt := Pt) hWin hℓ hW
    have mkQB := coin2_mkQBound (n_red := n_red) C encT hw0 bPrim hbCap
    have hXQ1024 := mul_1024_wtExtra_le_fsCoinQC_XQ C encT hw0 hw64 hbCap
    have hRunResume := s2TwoStage_core_phase_resume hWin hLaw hPtF hℓ hW C encT bPrim hbMin hbCap
      idA idB rc cR pI pP pC pR pO pF sR hStr.1.2.2.2.1 hStResEq hOps_st.2.2.1 hResOK hReach.rRes
      hLR hDynCost.2.2.2.1 hGenHT hOpsRL hU_RL hWrapP.2.2.2.1 hvIds
    obtain ⟨hPhO, hPhC, hPhF⟩ := s2TwoStage_core_phases_post_cd_fin hWin hLaw hPtF hℓ hW C encT
      bPrim hbMin hbCap idA idB rc cC cO cF pI pP pC pR pO pF sC sO sF
      hStr.1.2.2.1 hStr.1.2.2.2.2.1 hStr.1.2.2.2.2.2 hStCDEq hStPostEq hStFinEq
      hOps_st.2.1 hOps_st.2.2.2.1 hOps_st.2.2.2.2 hCDOK hPostOK hFinOK0 hReach.rPost
      hLC hLO hLF ⟨hDynCost.2.2.1, hDynCost.2.2.2.2.1, hDynCost.2.2.2.2.2⟩
      hZeroQ.2.1 hZeroQ.2.2.1 hZeroQ.2.2.2 hGenHT hOpsRL hU_RL
      hWrapP.2.2.1 hWrapP.2.2.2.2.1 hWrapP.2.2.2.2.2 hvIds
    refine ⟨?_, ?_, hPhO, hPhC, ?_, hPhF⟩
    · let ρ_I : Env [rIn] := .cons ((idA, idB), rc) .nil
      let ρ_I_st : Env (S := atomicSig ℓ Pt) [.prod BV256 BV256] := .cons rc .nil
      have hEnvI_st : EnvFitsW w (aEnc ℓ Pt) ρ_I_st := ⟨hrc_fit, trivial⟩
      have hStXI : exactXSum A E EC sI ρ_I_st ≤ x0 := by
        obtain ⟨X0, hX0, hle0⟩ := compXB_le_dynX_of_fsOpB hw64 K.A K.hfin K.EC sI hOps_st.1
        exact (exactXSum_le_of_compXBSum (CompXBSum.of_compXB hX0) ρ_I_st).trans ((hle0 ρ_I_st).trans (hInitOK.dyn ρ_I_st rfl hEnvI_st))
      let ρ_I_dyn : Env (.prod BV256 BV256 :: IdsT ℓ Pt :: [rIn]) := Env.cons rc (.cons (idA, idB) ρ_I)
      have hTrI := fsCoin_lift_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren2
        cI hStr.1.1 ρ_I_st ρ_I_dyn (fun _ v => by rcases v with _ | _ | v <;> first | rfl | nomatch v)
      dsimp only at hTrI; rw [hStInitEq] at hTrI
      let coreI := Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cI).renameM (ren2 (Γ := [rIn])))))
      have hWr := wrap2_init (w := w) (A := A) (E := E) (EC := EC) coreI idA idB rc hvIds hrc_fit (hTrI.1 (hInitOK.fits ρ_I_st rfl hEnvI_st))
      have hFitsI : compFitsW w (aEnc ℓ Pt) A RL.init ρ_I := by rw [hWrapP.1]; exact hWr.1
      have hXILe : exactXSum A E EC RL.init ρ_I ≤ x0 := by rw [hWrapP.1, hWr.2.1]; exact hTrI.2.2.1.trans hStXI
      have hGsuppI : ∀ z ∈ gsupp I_coin A (wireEval RL.init ρ_I),
          ∃ v ∈ gsupp I_coin A (wireEval sI ρ_I_st), z = (v.1, (v.2, (idA, idB))) := by
        intro z hz; rw [hWrapP.1] at hz; obtain ⟨v, hv, rfl⟩ := hWr.2.2 z hz; rw [hTrI.2.1] at hv; exact ⟨v, hv, rfl⟩
      obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_init hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
        e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC (rIn := rIn) rfl rfl RL x0 xP_t x0
        Q_zero.qPrim (BitCodec.encode ((idA, idB), rc)) ((idA, idB), rc) (fun _ snap₀ => InvPre ((idA, idB), rc) qF snap₀) hNE (fun g => g.isLeft = true)
        hPA_left hU_RL.init (by rw [hZeroQ.1]) hLI hΔI (hGenHT.init hXISum)
        (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXISum hOpsRL.1 hU_RL.init)
        hin_x hlay_x hvf_x htd_x hFitsI hXILe (coin2_wireTrue C encT hw0 _ _)
        (fun _ snap₀ z hz hinv₀ htch₀ => by
          obtain ⟨v, hv, rfl⟩ := hGsuppI z hz
          exact ⟨le_rfl, v.2, hinv₀, hReach.rInit v hv, htch₀⟩)
      have hW1 : WCost (fun qy y => A qy.1 qy.2 y) (fun _ => 1) (wireEval RL.init ρ_I) 0 :=
        hZeroQ.1 ▸ wCost_wireEval_queries_one A RL.init ρ_I
      exact ⟨hH, hC, mkQB R_tight.initP R_tight.tInit (RAMSnapshot.empty numRegs)
        (BitCodec.encode ((idA, idB), rc)) RL.init ρ_I _ _ Q_zero rfl hU_RL.init hOKG hW1 (wCost_zero_of_one_zero _ _ hW1)⟩
    · rintro fuel₁' snap ⟨_, s, hinv, hR1, htch⟩ gq htQ _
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
      have hTrP := fsCoin_lift_elimDyn_transfer (n_red := n_red) C encT hw0 hWin idA idB ren3
        cP hStr.1.2.1 ρ_P_st ρ_P_dyn (fun _ v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v)
      dsimp only at hTrP; rw [hStPreEq] at hTrP
      let coreP := Comp.inlR _ (padRestC ℓ Pt fsCov)
        (liftC (reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
          (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT) (noStbl _)
          (reSampC (fsSampFn ℓ Pt w hw0) ((elimDynComp (pureOpLiftFs ℓ Pt C encT) cP).renameM (ren3 (Γ := [RL.σ, (fsaeadRatchetCodec ℓ Pt).Q])))))
      have hWr := wrap2_handlePre (w := w) (A := A) (E := E) (EC := EC) coreP idA idB s qv hvIds hR1.1 hqv_fit (hTrP.1 (hPreOK_at.fits ρ_P_st rfl hEnvP_st))
      have hFitsP : compFitsW w (aEnc ℓ Pt) A RL.handlePre ρ_P := by rw [hWrapP.2.1]; exact hWr.1
      have hXPLe : exactXSum A E EC RL.handlePre ρ_P ≤ xP_t := by
        rw [hWrapP.2.1, hWr.2.1]; exact hTrP.2.2.1.trans (hStXP_fn fuel₁' gq s htP hk_lt hR1)
      have hGsuppPL : ∀ r sd', .inl (r, sd') ∈ gsupp I_coin A (wireEval RL.handlePre ρ_P) →
          ∃ s', sd' = (s', (idA, idB)) ∧ .inl (r, s') ∈ gsupp I_coin A (wireEval sP ρ_P_st) := by
        intro r sd' hz; rw [hWrapP.2.1] at hz; obtain ⟨s', rfl, hv⟩ := hWr.2.2.1 r sd' hz; rw [hTrP.2.1] at hv; exact ⟨s', rfl, hv⟩
      have hGsuppPR : ∀ c pv sd', .inr (c, pv, sd') ∈ gsupp I_coin A (wireEval RL.handlePre ρ_P) →
          ∃ s', sd' = (s', (idA, idB)) ∧ .inr (c, pv, s') ∈ gsupp I_coin A (wireEval sP ρ_P_st) := by
        intro c pv sd' hz; rw [hWrapP.2.1] at hz; obtain ⟨s', rfl, hv⟩ := hWr.2.2.2 c pv sd' hz; rw [hTrP.2.1] at hv; exact ⟨s', rfl, hv⟩
      obtain ⟨hH, hC, _, _, _, hOKG⟩ := ts2_phase_pre hWin hℓ hW hPtF C encT (sessPrimSpec ℓ Pt)
        e bPrim A (fun _ _ => True) (s2TwoStage_coinQBufOK ℓ Pt) E EC hrIn RL x0 xP_t x0 Q_pre.qPrim
        fuel₁' hk_lt snap (s, (idA, idB)) gq htQ (fun outBits snap' =>
        match outBits with
        | true :: _ =>
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w R_tight.resumeP R_tight.tRes Q_res.qPrim
              (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
              (fun respBits snap₁ =>
                respBits.length ≤ sessPubAnsCap ℓ q gq ∧
                BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
                  BitCodec.encode gq ++ respBits ∧
                InvPost ((idA, idB), rc) qF snap₁) snap' [] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
              (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
              R_tight.resumeP R_tight.tRes bPrim snap' [] ∧
            CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim R_tight.resumeP R_tight.tRes Q_res snap' []
        | false :: respBits =>
            respBits.length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq respBits⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
              BitCodec.encode gq ++ respBits ∧
            InvPre ((idA, idB), rc) fuel₁' snap'
        | [] =>
            ([] : List Bool).length ≤ sessPubAnsCap ℓ q gq ∧
            BitCodec.encode (⟨gq, (gameOf (FsPubG Pt ℓ)).decR gq []⟩ : Σ q', (FsPubG Pt ℓ).Range q') =
              BitCodec.encode gq ∧
            InvPre ((idA, idB), rc) fuel₁' snap') hNE (fun g => g.isLeft = true) hPA_left
        hU_RL.handlePre le_rfl hLP hΔP (hGenHT.handlePre hXPSum)
        (s2TwoStage_compileComp_fsEMF_canonSum hw64 hw192 _ _ hscOK hqcCanon hXPSum hOpsRL.2.1 hU_RL.handlePre)
        hQok hinv htch hFitsP hXPLe (coin2_wireTrue C encT hw0 _ _)
        (fun r sd' hz => by
          obtain ⟨s', _, hv⟩ := hGsuppPL r sd' hz
          exact fsRatchetPreBitTSer_tS_ok (q := q) (v := .inl r) (hPreOK_at.post ρ_P_st rfl hEnvP_st (.inl (r, s')) hv).1.2)
        (fun resp r sd' snap' hz hresp hinv' htch' => by
          obtain ⟨s', rfl, hv⟩ := hGsuppPL r sd' hz
          have hpost := hPreOK_at.post ρ_P_st rfl hEnvP_st (.inl (r, s')) hv
          rw [hresp]
          exact ⟨fsRatchetRTSer_bits_len_le_sessPubAnsCap hℓ w [true] gq r hpost.1.1 hpost.1.2,
            fsRatchetRTSer_encode_sigma_eq w [true] gq r hpost.1.1,
            by omega, s', hinv', hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inl (r, s')) hv, htch'⟩)
        (fun _ c pv sd' snap' hz hinv' htch' => by
          obtain ⟨s', rfl, hv⟩ := hGsuppPR c pv sd' hz
          exact hRunResume gq htP hqF_ne snap' pv s' hinv'
            (hReach.rPre fuel₁' s hk_lt hR1 gq htP (.inr (c, pv, s')) hv) htch')
      have hW1P := wCost_wireEval_queries_one A RL.handlePre ρ_P
      have hWExP := wCost_mono
        (wCost_of_compXBSum_div (I := I_coin) (A := A) (E := E)
          (sc := fsCoinSampCode ℓ Pt C encT w hw0) (qc := fsCoinQC ℓ Pt C encT w hw0 n_red)
          (mc := concreteCompMapCfmCode) (Uq := fun g => g.isLeft = true)
          (wt := fun qy => primCallWords w bPrim (e.toQ qy) - 512)
          (by decide : 0 < 1024) hXQ1024 hXPSum hU_RL.handlePre ρ_P)
        (Nat.div_le_div_right hXPLe)
      exact ⟨hH, hC, mkQB R_tight.handlePreP R_tight.tPre snap (BitCodec.encode gq) RL.handlePre ρ_P
        _ _ Q_pre rfl hU_RL.handlePre hOKG hW1P hWExP⟩
    · rintro k _ ⟨hf, s, hi, hr, ht⟩; exact ⟨k, s, hf, hi, hr, ht⟩

end CoinPhaseClose

public section

private theorem s2TwoStage_coinPhaseHyps_core {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbMin : ∀ pq, 1024 ≤ bPrim pq)
    (hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (isAuth : Bool)
    (cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [.prod BV256 BV256] (.prod .unit (HybStT ℓ Pt)))
    (cP : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt))
            (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cC : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .bool] .unit)
    (cR : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .unit, .unit] (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cO : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool)
    (hR_ext_dyn :
      ({ σ := HybStT ℓ Pt, π := .unit,
         init := cI, handlePre := cP, chDone := cC,
         resume := cR, handlePost := cO, finish := cF } :
        TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
          (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool) =
      (if isAuth then dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m
       else dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m)) :
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      (coinCompiledAt ℓ w n_red q Pt C encT (pos_of_ramWordWindow hWin)
        { σ := HybStT ℓ Pt, π := .unit,
          init := cI, handlePre := cP, chDone := cC,
          resume := cR, handlePost := cO, finish := cF })
      bPrim := by
  let hw0 := pos_of_ramWordWindow hWin
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtF
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hW
  let _ := coinDomCodecR ℓ Pt C encT w hw0
  let _ := coinPairCodecR ℓ Pt C encT w hw0
  let I_coin := fsCoinPadIfaceR ℓ Pt C encT w hw0
  let B := fsCoinBijR ℓ Pt C encT w hw0
  let e := WireIso.ofBij B
  let A := fsCoinPadA ℓ Pt C encT w hw0 n_red
  let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) (fsCoinSampCode ℓ Pt C encT w hw0)
    (fsCoinQC ℓ Pt C encT w hw0 n_red) concreteCompMapCfmCode
  let rIn := dynInTy (ℓ := ℓ) (Pt := Pt) (.prod BV256 BV256)
  let R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
    { σ := HybStT ℓ Pt, π := .unit,
      init := cI, handlePre := cP, chDone := cC,
      resume := cR, handlePost := cO, finish := cF }
  let RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool :=
    fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  have hStr : ExtCoin2Structural R_ext := by
    dsimp only [R_ext]
    rw [hR_ext_dyn]
    cases isAuth
    · exact extCoin2Structural_prgRedZero C encT (fsQ q) m
    · exact extCoin2Structural_prgRedAuth C encT (fsQ q) m
  obtain ⟨_, hLI, hLP, hLC, hLR, hLO, hLF⟩ :=
    layoutOK_of_extCoin2Structural (n_red := n_red) C encT hw0 hWin.1 R_ext hStr
  have hCostQ :
      (RL.init.cost ≤ 5 * (500 + fsQ q) + 50 ∧
       RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 50 ∧
       RL.chDone.cost ≤ 100 ∧
       RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 50 ∧
       RL.handlePost.cost ≤ 150 ∧
       RL.finish.cost ≤ 550) ∧
      (RL.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
       RL.chDone.queries (fun _ => 1) (fun _ => 0) = 0 ∧
       RL.handlePost.queries (fun _ => 1) (fun _ => 0) = 0 ∧
       RL.finish.queries (fun _ => 1) (fun _ => 0) = 0) :=
    coin2_core_dyn_costs_and_zeroQ (n_red := n_red) C encT hw0 hℓ hm_le isAuth R_ext hStr hR_ext_dyn
  have hWrapP := fsLiftCoin2R_elimDynRed2_phase_eqs C encT hw0 R_ext
  let P_short := ShortAnsAt (wireSpec I_coin) (bPrim ∘ e.toQ)
  have hPA_left : ∀ g x' y', g.isLeft = true → P_short ⟨g, x'⟩ y' → A g x' y' :=
    coinShortAns_to_fsCoinPadA C encT hw0 hbCap
  have hPA_prim : ∀ o x' y', P_short ⟨.inl (.inl o), x'⟩ y' → A (.inl (.inl o)) x' y' :=
    fun o x' y' hp => hPA_left (.inl (.inl o)) x' y' rfl hp
  have hGenHT : Computational.Proofs.WordRAM.Session.SessionTouchedLWire.RedGenOK2HTSum
      P_short 35 w RAMMacros.none (aEnc ℓ Pt) A E EC RL := by
    cases isAuth
    · have hRL0 : RL = fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
            (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m))) :=
        congrArg (fun R => fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))) hR_ext_dyn
      rw [hRL0]
      exact dynPrgRedZero_genHTSum (q := q) C encT hw0 hw64 hw192 hLaw hPtEq hcapP m P_short hPA_prim
    · have hRL1 : RL = fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
            (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m))) :=
        congrArg (fun R => fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))) hR_ext_dyn
      rw [hRL1]
      exact dynPrgRedAuth_genHTSum (q := q) C encT hw0 hw64 hw192 hLaw hPtEq hcapP m P_short hPA_prim
  have hOpsRL : Computational.Proofs.WordRAM.Compile.CodeSizeFuel.Red2Ops
      (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) RL := by
    cases isAuth
    · have hRL0 : RL = fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
            (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m))) :=
        congrArg (fun R => fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))) hR_ext_dyn
      rw [hRL0]; exact dynFsPrgRedZeroR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
    · have hRL1 : RL = fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
            (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m))) :=
        congrArg (fun R => fsLiftCoin2R ℓ Pt C encT w hw0
          (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))) hR_ext_dyn
      rw [hRL1]; exact dynFsPrgRedAuthR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
  have hU_RL := redQueriesIn2_liftRestRed2_isLeft
    (I := coinOnlyBaseIfaceR ℓ Pt w hw0) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
    (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw0)) (padRestC ℓ Pt fsCov)
    (reSampR2 (fsSampFn ℓ Pt w hw0) (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
  have hRL_mk : RL = ({ σ := .prod (HybStT ℓ Pt) (IdsT ℓ Pt), π := .unit, init := RL.init, handlePre := RL.handlePre, chDone := RL.chDone, resume := RL.resume, handlePost := RL.handlePost, finish := RL.finish } : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I_coin (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) := rfl
  exact s2TwoStage_CoinPhaseHyps_of_eq bPrim
    (coinCompiledAt_eq_of_RL_eq (n_red := n_red) (q := q) C encT hw0 RL _ hRL_mk)
    (s2TwoStage_coinPhaseHyps_core_body hWin hLaw hPtF hℓ hq32 hW C encT bPrim hbMin hbCap
      hm_le isAuth cI cP cC cR cO cF hR_ext_dyn
      RL.init RL.handlePre RL.chDone RL.resume RL.handlePost RL.finish
      hStr ⟨hLI, hLP, hLC, hLR, hLO, hLF⟩ hCostQ hGenHT hOpsRL hU_RL hWrapP)

/-- Parameterized unconditional `s2TwoStage_CoinPhaseHyps` discharge for `prgRedZero m`. -/

private theorem s2TwoStage_prgRed_coinPhaseHyps {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (isAuth : Bool) {m : ℕ} :
    s2TwoStage_CoinPhaseHyps ℓ Pt w n_red qep q
      (if isAuth then (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m
       else (dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  let bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1
  have hbMin : ∀ pq, 1024 ≤ bPrim pq := fun pq => sessAllPrimCap_ge_1024 ℓ pq.1
  have hbCap : ∀ o x, fsCov o = true → bPrim ⟨o, x⟩ ≤ fsPrimAnsCap ℓ n_red o :=
    fun o _ ho => s2TwoStage_sessAllPrimCap_le_fsPrimAnsCap ℓ n_red o ho
  cases isAuth
  · by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · let R0 := fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m
      exact s2TwoStage_CoinPhaseHyps_of_eq bPrim
        (dynFsCompiledReds_prgRedZero_eq_at C encT (pos_of_ramWordWindow hWin) R0 (ite_pos_c ⟨hℓ, hm_le⟩))
        (s2TwoStage_coinPhaseHyps_core hWin hLaw hPtF hℓ hq32 hW C encT bPrim hbMin hbCap
          hm_le false R0.init R0.handlePre R0.chDone R0.resume R0.handlePost R0.finish
          (ite_pos_c ⟨hℓ, hm_le⟩).symm)
    · exact s2TwoStage_CoinPhaseHyps_of_eq bPrim
        (dynFsCompiledReds_prgRedZero_eq_at C encT (pos_of_ramWordWindow hWin)
          (dummyTwoStageRed .unit (.inl .none) .unit (.bool false)) (ite_neg_c fun hc => hm_le hc.2))
        (s2TwoStage_dummy_coinPhaseHyps hWin hLaw hPtF hℓ hW C encT bPrim hbMin hbCap hm_le false)
  · by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · let R1 := fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m
      exact s2TwoStage_CoinPhaseHyps_of_eq bPrim
        (dynFsCompiledReds_prgRedAuth_eq_at C encT (pos_of_ramWordWindow hWin) R1 (ite_pos_c ⟨hℓ, hm_le⟩))
        (s2TwoStage_coinPhaseHyps_core hWin hLaw hPtF hℓ hq32 hW C encT bPrim hbMin hbCap
          hm_le true R1.init R1.handlePre R1.chDone R1.resume R1.handlePost R1.finish
          (ite_pos_c ⟨hℓ, hm_le⟩).symm)
    · exact s2TwoStage_CoinPhaseHyps_of_eq bPrim
        (dynFsCompiledReds_prgRedAuth_eq_at C encT (pos_of_ramWordWindow hWin)
          (dummyTwoStageRed .unit (.inl .none) .unit (.bool false)) (ite_neg_c fun hc => hm_le hc.2))
        (s2TwoStage_dummy_coinPhaseHyps hWin hLaw hPtF hℓ hW C encT bPrim hbMin hbCap hm_le true)

/-- **Closed `SessCoin2Spec` for `(dynFsCompiledReds …).prgRedZero m`** at default
`bPrim := fun pq => sessAllPrimCap ℓ pq.1`. -/
theorem s2TwoStage_prgRedZero_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedZero m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_prgRedZero hWin hℓ hW hPtF C encT hm
    (s2TwoStage_prgRed_coinPhaseHyps hWin hLaw hPtF hℓ hq32 hW C encT false)

/-- **Closed `SessCoin2Spec` for `(dynFsCompiledReds …).prgRedAuth m`** at default
`bPrim := fun pq => sessAllPrimCap ℓ pq.1`. -/
theorem s2TwoStage_prgRedAuth_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    {m : ℕ} (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    SessCoin2Spec ℓ Pt (FsPubG Pt ℓ)
      (sessPubAnsCap ℓ q) (sessQueryMaxPub ℓ n_red)
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimePrg2 ℓ q (fsQ q) (fsRatchetCostBudgetN (fsQ q) (qep + 1)) n_red)
      ((dynFsCompiledReds ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red q).prgRedAuth m)
      (sessPubQPred ℓ n_red) (fun pq => sessAllPrimCap ℓ pq.1) :=
  s2TwoStage_prgRedAuth hWin hℓ hW hPtF C encT hm
    (s2TwoStage_prgRed_coinPhaseHyps hWin hLaw hPtF hℓ hq32 hW C encT true)

end

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2TwoStageCoinClose
